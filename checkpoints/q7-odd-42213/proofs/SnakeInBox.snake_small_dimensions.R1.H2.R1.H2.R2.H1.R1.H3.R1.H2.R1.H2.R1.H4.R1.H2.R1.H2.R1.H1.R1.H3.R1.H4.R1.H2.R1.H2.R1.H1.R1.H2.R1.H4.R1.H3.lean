import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 483375) (lf 125358687682646) (lf 483375) (lf 483375)) (lf 8560262138234951729288) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 132506252353741) (lf 7584210993)) (node (node (lf 118209782145171) (lf 138549069316126) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 103972048137830297584173128) (lf 16577650871)) (node (node (lf 417827) (lf 12214362166) (lf 417827) (lf 417827)) (lf 55531042054213) (lf 6510338129) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 4094009381) (lf 15772450916) (lf 4094009381) (lf 4094009381)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 92368640737296) (lf 113810124955783) (lf 113810124955783)) (lf 12550856883) (lf 14295916691) (lf 958515)) (node (node (lf 102815008792731) (lf 14362001443) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 1827035) (lf 2072701)) (node (node (lf 88255274378863047984037892) (lf 123158187999296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182341) (lf 107598678076773038304280644) (lf 3490079))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (lf 6375989319) (lf 68726792429645)) (node (node (lf 3422740499) (lf 92369446043676) (lf 3422740499) (lf 3422740499)) (lf 11437512784544503480342) (lf 103366625961301253300994070) (lf 2056403)) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 16980385997) (lf 991345)) (node (node (lf 56627600613383) (lf 15301640259) (lf 56627600613383) (lf 56627600613383)) (lf 127007486189767) (lf 108203214782563297027211302) (lf 3260715))) (node (node (node (lf 2751602697) (lf 3244397) (lf 2751602697) (lf 2751602697)) (lf 35737416622121) (lf 53331750395977) (lf 1957999)) (node (node (lf 3557007365) (lf 138548935098396) (lf 3557007365) (lf 3557007365)) (lf 16711590057) (lf 48934106603593) (lf 2023543)) (node (node (lf 6510092321) (lf 100067638165556) (lf 6510092321) (lf 6510092321)) (lf 12953559217) (lf 6510338127) (lf 3162371)) (node (node (lf 26940786663433) (lf 126457259802696) (lf 26940786663433) (lf 26940786663433)) (lf 99135754527527676485877828) (lf 66528037642343) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 1417379) (lf 131955757547606) (lf 1417379) (lf 1417379)) (lf 745549) (lf 132506789404841)) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607889) (lf 123709085524113) (lf 132507192107185)) (node (node (lf 819742003734659206) (lf 12080930868) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570860085) (lf 123709622509769) (lf 16712016089)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (lf 55531042021381) (lf 15101321425) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 11879686309) (lf 15772467302) (lf 11879686309) (lf 11879686309)) (lf 1712333) (lf 1925227)) (node (node (lf 82208726765350394861289480) (lf 13087408144) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4094074917) (lf 8043744303020015894674) (lf 1007715)) (node (node (lf 4093911069) (lf 15301640227) (lf 4093911069) (lf 4093911069)) (lf 106115557073053) (lf 14967070931) (lf 16980484285)) (node (node (lf 125905424130181) (lf 15772155968) (lf 125905424130181) (lf 125905424130181)) (lf 8412670172895966150788) (lf 107598678076773038304034852) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3391845) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 14027448519) (lf 110016824881924623630434348)) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (lf 12819292327) (lf 103367511432038389123694614) (lf 1728691)) (node (node (lf 1318945) (lf 11274838056) (lf 1318945) (lf 1318945)) (lf 4228309023) (lf 14295867549) (lf 925761)) (node (node (lf 88859811084653856798556166) (lf 1925187) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007083520135) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (lf 26941055115281) (lf 53331750363153) (lf 7449927727)) (node (node (lf 3691175955) (lf 100066161770526) (lf 3691175955) (lf 3691175955)) (lf 1531963) (lf 6510288983) (lf 8121147447)) (node (node (lf 123705863954589) (lf 109963242962996) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 6376054863) (lf 3252619)) (node (node (lf 10920940892388331929608) (lf 136352864600136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 99135754527527676485877768) (lf 66527500754985) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 1925295) (lf 126458870415456) (lf 1925295) (lf 1925295)) (lf 1679555) (lf 132506789388489)) (node (node (lf 9961593105863934074886) (lf 3359103) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 5839167571) (lf 1085498367919587504)) (node (node (lf 5972877321) (lf 12886237248) (lf 5972877321) (lf 5972877321)) (lf 68723570810925) (lf 136904298930389) (lf 8389615675)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 117111747322053) (lf 15101206689) (lf 3375385))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 16107044971) (lf 11611185293) (lf 11611185293)) (lf 13758931085) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 123154966773776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 119311307530437) (lf 811059)) (node (node (lf 86441664369572614550798358) (lf 1925155) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971885) (lf 16980386011) (lf 778303)) (node (node (lf 125906229436549) (lf 13422362691) (lf 125906229436549) (lf 125906229436549)) (lf 47833655336967) (lf 1044961022799544484) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3539301) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 16040714439) (lf 139104396091597)) (node (node (lf 434195) (lf 117658213859356) (lf 434195) (lf 434195)) (lf 12953510069) (lf 135804250415255) (lf 8121131093)) (node (node (lf 2214846481) (lf 117659019165736) (lf 2214846481) (lf 2214846481)) (lf 106115691372703) (lf 1135030266031079580) (lf 8389599297)) (node (node (lf 127005875364007) (lf 16643981379) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 9076843046387410583718) (lf 3326257))) (node (node (node (lf 110512261177481) (lf 3506547) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 123709085573321) (lf 132507191861423)) (node (node (lf 3691175943) (lf 109961766567966) (lf 3691175943) (lf 3691175943)) (lf 3959840795) (lf 53332287332425) (lf 7986798679)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 811075) (lf 123710025162959) (lf 3350935)) (node (node (lf 97318121808009) (lf 125358553464916) (lf 97318121808009) (lf 97318121808009)) (lf 119311039013063) (lf 66527500738633) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3391821) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 1794243) (lf 128108474212521)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 92484965266054652776169490) (lf 5839151123) (lf 1085497268139327664)) (node (node (lf 32437673631771) (lf 13422362659) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 1117015867454570708) (lf 16980599003)) (node (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (lf 117111478853765) (lf 106993846205060452603936802) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 15906218125) (lf 16912449643) (lf 15906218125) (lf 15906218125)) (lf 1695823) (lf 2056427)) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 48934106488855) (lf 2023651)) (node (node (lf 87421577519247) (lf 16107462768) (lf 87421577519247) (lf 87421577519247)) (lf 9298010295745849426076) (lf 16980336797) (lf 1024121)) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 108203214782563847118798918) (lf 3522857))) (node (node (node (lf 4899020807) (lf 3457383) (lf 4899020807) (lf 4899020807)) (lf 16040583343) (lf 16040714383) (lf 139104127590573)) (node (node (lf 696349) (lf 10469859356) (lf 696349) (lf 696349)) (lf 16711688375) (lf 9076770979996205891734) (lf 8389566517)) (node (node (lf 4362346525) (lf 15771959336) (lf 4362346525) (lf 4362346525)) (lf 1581121) (lf 6510338139) (lf 8121098337)) (node (node (lf 8486285992611741450374) (lf 116561655005256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466157489704943750) (lf 62129454243941) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 132505178595473) (lf 1076488969238724782)) (node (node (lf 47832447049751) (lf 126454441230366) (lf 47832447049751) (lf 47832447049751)) (lf 16845873339) (lf 8120901717) (lf 16712130775)) (node (node (lf 864779649745649808) (lf 131953475846196) (lf 864779649745649808) (lf 864779649745649808)) (lf 1859779) (lf 122609976598687) (lf 3547567)) (node (node (lf 8560081976655523119240) (lf 131955623329876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114912455598217) (lf 66528037642281) (lf 3293509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375433) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 876603) (lf 126458199326806) (lf 876603) (lf 876603)) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 123709085556881) (lf 62129722499121)) (node (node (lf 118208171532423) (lf 11274616867) (lf 118208171532423) (lf 118208171532423)) (lf 9224227824150620029082) (lf 123709622509781) (lf 2039929)) (node (node (lf 811043) (lf 13087719478) (lf 811043) (lf 811043)) (lf 46734143692805) (lf 53332689952801) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 131956697071716) (lf 7315234853) (lf 7315234853)) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 113811198828687) (lf 98965710602256) (lf 113811198828687) (lf 113811198828687)) (lf 12282388627) (lf 14698602707) (lf 1007735)) (node (node (lf 120407194837147) (lf 14362632278) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138605) (lf 1794259) (lf 14020088513050675347516)) (node (node (lf 88255274414894044026257412) (lf 125357211287616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7822338331541218279556) (lf 107598678076773038304280612) (lf 3211553))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 7449731143) (lf 68726792429613)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 93696104730988573316399126) (lf 103367511432038939215151126) (lf 2056371)) (node (node (lf 8191210140627843104910) (lf 98967321215016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341815) (lf 15101173917) (lf 991329)) (node (node (lf 56628540203047) (lf 15302418532) (lf 56628540203047) (lf 56628540203047)) (lf 113812943986823) (lf 131407277777095) (lf 3309867))) (node (node (node (lf 4899086345) (lf 3211631) (lf 4899086345) (lf 4899086345)) (lf 26941189333009) (lf 44535388905489) (lf 7584211047)) (node (node (lf 5704687645) (lf 10940039198) (lf 5704687645) (lf 5704687645)) (lf 16711688361) (lf 66526426882133) (lf 991351)) (node (node (lf 87046201075363972919820304) (lf 105565196386356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953559201) (lf 6510338079) (lf 3187075)) (node (node (lf 10920688686960707141640) (lf 13422649416) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 99135164195684672269221896) (lf 62129454243913) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 1532077) (lf 136353804124246) (lf 1532077) (lf 1532077)) (lf 745551) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (lf 7084346957107568115856) (lf 132505178546321) (lf 132507057856689)) (node (node (lf 963870385950048390) (lf 12214255651) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738221977629) (lf 136904298930391) (lf 136905708339416)) (node (node (lf 1859747) (lf 123157516910646) (lf 1859747) (lf 1859747)) (lf 97926090784102505085681668) (lf 15101321377) (lf 3490065))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 12685025453) (lf 131956831289446) (lf 12685025453) (lf 12685025453)) (lf 15906513101) (lf 893035)) (node (node (lf 82209907429036952849072136) (lf 109960827043856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363716799950764785700) (lf 1744981) (lf 1007699)) (node (node (lf 10537361549) (lf 15302156388) (lf 10537361549) (lf 10537361549)) (lf 139101174472877) (lf 16846151899) (lf 139105000063164)) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (lf 1630279) (lf 130307766132933) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3424613) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 14966989007) (lf 139104396091621)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 12819292311) (lf 119311441748167) (lf 1126035161941164210)) (node (node (lf 2214846493) (lf 13087604776) (lf 2214846493) (lf 2214846493)) (lf 106115691405495) (lf 16980287645) (lf 794689)) (node (node (lf 88859811120685952352403462) (lf 1597547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127008023109831) (lf 9076870068535266394310) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 3359091) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 5838659603) (lf 105563719991326) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 66526426882121) (lf 974951)) (node (node (lf 106113677910161) (lf 116560312827956) (lf 106113677910161) (lf 106113677910161)) (lf 565315) (lf 6376054815) (lf 3260675)) (node (node (lf 10920940892388331913224) (lf 138551887888456) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 1532067) (lf 15033262176) (lf 1532067) (lf 1532067)) (lf 1794253) (lf 132506789388457)) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 1261056276323024904) (lf 1597475) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 68723570745373) (lf 136903762026697) (lf 1007707)) (node (node (lf 29139809902597) (lf 136351656640566) (lf 29139809902597) (lf 29139809902597)) (lf 125907840344261) (lf 1013431976446263456) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 16108052592) (lf 15906218149) (lf 15906218149)) (lf 1941709) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 15771762704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499191) (lf 14564368581) (lf 679987)) (node (node (lf 86441664369572614550765582) (lf 1335403) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971869) (lf 15101288605) (lf 8255168575)) (node (node (lf 6641602578041397330052) (lf 13423370312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56629748359175) (lf 1062975421309026468) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3359079) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 13893165199) (lf 139104396091565)) (node (node (lf 696339) (lf 123155772080156) (lf 696339) (lf 696339)) (lf 12282405033) (lf 9076798002144061571270) (lf 8121131061)) (node (node (lf 4362346527) (lf 123156577386536) (lf 4362346527) (lf 4362346527)) (lf 106115691307167) (lf 1135026967093543068) (lf 8389533793)) (node (node (lf 127005338427527) (lf 16644595832) (lf 127005338427527) (lf 127005338427527)) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3277107))) (node (node (node (lf 756683911430455428) (lf 3539315) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 131407143362735)) (node (node (lf 5838659591) (lf 116558836432926) (lf 5838659591) (lf 5838659591)) (lf 94905178124558541550665754) (lf 6510288981) (lf 7986798647)) (node (node (lf 123705863938193) (lf 126455917625396) (lf 123705863938193) (lf 123705863938193)) (lf 1614019) (lf 123710025162911) (lf 3416479)) (node (node (lf 11342749833) (lf 126458065109076) (lf 11342749833) (lf 11342749833)) (lf 114912455614601) (lf 66527500738601) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 138553498501216) (lf 3288703013) (lf 3288703013)) (lf 1053962173398220994) (lf 136905372803273)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 12282405043) (lf 6107586579) (lf 974965)) (node (node (lf 50029859676187) (lf 13423108168) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472891) (lf 1117012018962530504) (lf 16980598971)) (node (node (lf 55528357404677) (lf 109964048269376) (lf 55528357404677) (lf 55528357404677)) (lf 125907571875973) (lf 15504023779) (lf 3522841))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 16913358972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436465223) (lf 1941613)) (node (node (lf 188435) (lf 86871887822876) (lf 188435) (lf 188435)) (lf 11437512784544503578662) (lf 52232641470535) (lf 2023635)) (node (node (lf 122606218076303) (lf 16643981347) (lf 122606218076303) (lf 122606218076303)) (lf 1564735) (lf 15101239501) (lf 1024113)) (node (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (lf 98531217785703672605851654) (lf 108203214782563847118798886) (lf 3162411))) (node (node (node (lf 40134925950983) (lf 3506535) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 8781650092566125265038) (lf 8855504637150434525356)) (node (node (lf 434181) (lf 15771861020) (lf 434181) (lf 434181)) (lf 16711606441) (lf 9076798002144061472918) (lf 7852564565)) (node (node (lf 6509830173) (lf 131952670539816) (lf 6509830173) (lf 6509830173)) (lf 4362592305) (lf 53332690001999) (lf 8121098305)) (node (node (lf 1384489) (lf 117661166649416) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 66527500755045) (lf 3473717))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849681) (lf 123709085556937) (lf 1974385)) (node (node (lf 47832446984199) (lf 15771877406) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 6510288969) (lf 16712130743)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 1008928926708908190) (lf 3383707)) (node (node (lf 385069) (lf 136353669906516) (lf 385069) (lf 385069)) (lf 8560262142083443769540) (lf 62129453998121) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 10994736881380318609442) (lf 14362173526) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607913) (lf 132505178579089) (lf 132507192107241)) (node (node (lf 118209782210711) (lf 11275624488) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 119311441764553) (lf 13872496543863466164312)) (node (node (lf 1351843) (lf 109963377180726) (lf 1351843) (lf 1351843)) (lf 55530236715013) (lf 12986944728738332016672) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 136354743648356) (lf 7315365933) (lf 7315365933)) (lf 12249124497688531337228) (lf 8855486620552901755048)) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (lf 6863008549520194945170) (lf 14430134419) (lf 974931)) (node (node (lf 981886983818403986) (lf 15033172003) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138589) (lf 2056411) (lf 16980599021)) (node (node (lf 125905692598437) (lf 126456722931776) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 107598678058756990325784612) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 5302181903) (lf 59930162339885)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 12282388647) (lf 103367511405016791359471638) (lf 1859795)) (node (node (lf 8191210140627843072142) (lf 100066832859176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 34638307647519) (lf 16980385949) (lf 991297)) (node (node (lf 56628540137479) (lf 15435874371) (lf 56628540137479) (lf 56628540137479)) (lf 127008023060679) (lf 128108608413863) (lf 3326251))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 10182981059645553131524) (lf 92369580261406) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 105565331554472) (lf 5973401685) (lf 8121147495)) (node (node (lf 88521357631633) (lf 12080144436) (lf 88521357631633) (lf 88521357631633)) (lf 12953460897) (lf 6376087639) (lf 3195139)) (node (node (lf 10920940892388331929636) (lf 15772221512) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 99135754491495030974873608) (lf 62129454243881) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 1925293) (lf 138552827412566) (lf 1925293) (lf 1925293)) (lf 12175328519692063703106) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 3441021) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320616) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 270359) (lf 12215148598) (lf 270359) (lf 270359)) (lf 68723839311925) (lf 136903762043081) (lf 1024123)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 15101272273) (lf 3522833))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 15906250925) (lf 136354877866086) (lf 15906250925) (lf 15906250925)) (lf 1679557) (lf 909419)) (node (node (lf 82209907429036952849055752) (lf 116557896908816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12148170917) (lf 12544308436063486623812) (lf 1007667)) (node (node (lf 846764701413228684) (lf 15435874339) (lf 846764701413228684) (lf 846764701413228684)) (lf 139101174472861) (lf 14698569883) (lf 909407)) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (lf 47834058006599) (lf 1062977070778040516) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3457381) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 16040730831) (lf 132507057823949)) (node (node (lf 945853788618670227) (lf 109961632350236) (lf 945853788618670227) (lf 945853788618670227)) (lf 12282290327) (lf 119311441748119) (lf 8389599349)) (node (node (lf 18144022470673) (lf 109962437656616) (lf 18144022470673) (lf 18144022470673)) (lf 106115691405471) (lf 16980222109) (lf 8389599345)) (node (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (lf 118211393151111) (lf 9076870068535266394278) (lf 3244337))) (node (node (node (lf 110510650499205) (lf 3391859) (lf 110510650499205) (lf 110510650499205)) (lf 35737416572945) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 3691241495) (lf 10603749406) (lf 3691241495) (lf 3691241495)) (lf 4094124083) (lf 5973401673) (lf 974935)) (node (node (lf 123705863954577) (lf 117659824472116) (lf 123705863954577) (lf 123705863954577)) (lf 581699) (lf 123710025195735) (lf 3293443)) (node (node (lf 11342766245) (lf 117661971955796) (lf 11342766245) (lf 11342766245)) (lf 114912455614661) (lf 62129454227529) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 1925307) (lf 15772418144) (lf 1925307) (lf 1925307)) (lf 1695939) (lf 136904835899593)) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (lf 3959873587) (lf 5704933395) (lf 1085498367919390896)) (node (node (lf 1269787) (lf 1335363) (lf 1269787) (lf 1269787)) (lf 95509714830349899919622172) (lf 136904298930377) (lf 1007675)) (node (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (lf 112713432342661) (lf 1859683) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 12684992653) (lf 16643981419) (lf 12684992653) (lf 12684992653)) (lf 1679501) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 131951059927056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34638307680295) (lf 118761551708356) (lf 111830139851395718072385586)) (node (node (lf 88521357582479) (lf 1925283) (lf 88521357582479) (lf 88521357582479)) (lf 139100905906333) (lf 16980336853) (lf 7449862207)) (node (node (lf 8412526040113757855906) (lf 14227767363) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 56630687948871) (lf 1062977070777794724) (lf 3457321))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 16040845519) (lf 132507057627309)) (node (node (lf 237573) (lf 125354795368476) (lf 237573) (lf 237573)) (lf 16711606453) (lf 8191327264458147414166) (lf 8389566565)) (node (node (lf 6509830175) (lf 125355600674856) (lf 6509830175) (lf 6509830175)) (lf 864796144299327662) (lf 1826911) (lf 8389533761)) (node (node (lf 127005875298439) (lf 16912449603) (lf 127005875298439) (lf 127005875298439)) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3309875))) (node (node (node (lf 900812293645844612) (lf 3252619) (lf 900812293645844612) (lf 900812293645844612)) (lf 132503030849705) (lf 132506252353743) (lf 1080995317913796782)) (node (node (lf 5838921751) (lf 117658348077086) (lf 5838921751) (lf 5838921751)) (lf 12819341499) (lf 66526426865737) (lf 7986667575)) (node (node (lf 123708011454621) (lf 12080472116) (lf 123708011454621) (lf 123708011454621)) (lf 1630403) (lf 123710025097375) (lf 3482023)) (node (node (lf 11879653513) (lf 14227955796) (lf 11879653513) (lf 11879653513)) (lf 128106595147913) (lf 57731139051561) (lf 3195205)))) (node (node (node (node (lf 303109) (lf 3342673) (lf 303109) (lf 303109)) (node (lf 4094042157) (lf 126459138850916) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 136905372803241)) (node (node (lf 113811198713999) (lf 9663963152) (lf 113811198713999) (lf 113811198713999)) (lf 12550840499) (lf 14430150867) (lf 958563)) (node (node (lf 10404224882845128286226) (lf 14227767331) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665309) (lf 1117015867454554312) (lf 16846119099)) (node (node (lf 55528894275589) (lf 116561118134336) (lf 55528894275589) (lf 55528894275589)) (lf 125908377247941) (lf 8634112179769926238370) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 221203) (lf 10469269532) (lf 221203) (lf 221203)) (lf 11437512784544503578646) (lf 52232641372183) (lf 2023603)) (node (node (lf 7010483411371519295630) (lf 16644333688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356211759) (lf 16980386005) (lf 1024097)) (node (node (lf 30239321546759) (lf 15033172035) (lf 30239321546759) (lf 30239321546759)) (lf 98531217821735768159698950) (lf 108203214755541699262988326) (lf 3195179))) (node (node (node (lf 22541129293829) (lf 3539303) (lf 22541129293829) (lf 22541129293829)) (lf 8781505959783715618958) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 696325) (lf 131951865233436) (lf 696325) (lf 696325)) (lf 12953493673) (lf 9076798001593970114710) (lf 7852564533)) (node (node (lf 4362346513) (lf 136350717116456) (lf 4362346513) (lf 4362346513)) (lf 4362575905) (lf 6510338135) (lf 8120967233)) (node (node (lf 26940786663461) (lf 123158724870216) (lf 26940786663461) (lf 26940786663461)) (lf 40136939708425) (lf 57731273498697) (lf 3522869))) (node (node (node (lf 9887797121271134789636) (lf 3473785) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833321) (lf 132505178579145) (lf 7584211053)) (node (node (lf 100615985488019) (lf 131951999451166) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 8120967257) (lf 16577781975)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (lf 46734412161093) (lf 1004422578034032798) (lf 3490055)) (node (node (lf 368675) (lf 138552693194836) (lf 368675) (lf 368675)) (lf 7969930299079227113608) (lf 66527500509225) (lf 3211591))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 1433773) (lf 15772336214) (lf 1433773) (lf 1433773)) (lf 647245) (lf 132506789404873)) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (lf 132503030800529) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026781) (lf 136903762043093) (lf 16712130777)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (lf 55531042086981) (lf 15101321433) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 138553766936676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14027432133) (lf 9150634525732254580904)) (node (node (lf 44533509529617) (lf 9664225296) (lf 44533509529617) (lf 44533509529617)) (lf 1482805) (lf 14698569875) (lf 974899)) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 1794203) (lf 139105067180221)) (node (node (lf 125906229469349) (lf 12885778496) (lf 125906229469349) (lf 125906229469349)) (lf 8412670170696942895236) (lf 107598678076771388835266596) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3375461) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (lf 12282388631) (lf 103367511432038939215052822) (lf 1859763)) (node (node (lf 8191210140077751713934) (lf 105564391079976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228309039) (lf 16980287693) (lf 925793)) (node (node (lf 88858040197222780681601030) (lf 15436636262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118210990497927) (lf 127008828350631) (lf 3391789))) (node (node (node (lf 4899282953) (lf 3309935) (lf 4899282953) (lf 4899282953)) (lf 35737416605737) (lf 62128917192777) (lf 7449927759)) (node (node (lf 1237015) (lf 98966650126366) (lf 1237015) (lf 1237015)) (lf 136352328237224) (lf 53332287348809) (lf 8121147479)) (node (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 6376087583) (lf 3227907)) (node (node (lf 10920940888539839889416) (lf 131954818023496) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 99135754527523827993837576) (lf 66527500755017) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 1532079) (lf 125359358771296) (lf 1532079) (lf 1532079)) (lf 1695949) (lf 136905372803301)) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 1728595) (lf 1085498367919587536)) (node (node (lf 188425) (lf 12885426211) (lf 188425) (lf 188425)) (lf 35738221912093) (lf 123709622493385) (lf 8389615707)) (node (node (lf 29140078370853) (lf 15772074038) (lf 29140078370853) (lf 29140078370853)) (lf 97926681115943859833552900) (lf 15101272225) (lf 3277077))) (node (node (node (lf 882795696314450053) (lf 3490135) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12684992677) (lf 138553901154406) (lf 12684992677) (lf 12684992677)) (lf 15906480325) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 117657408552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058213) (lf 14564368595) (lf 811091)) (node (node (lf 1302559) (lf 15436374118) (lf 1302559) (lf 1302559)) (lf 103915996946589) (lf 15101288661) (lf 909375)) (node (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (lf 56630687899719) (lf 1062977070778040484) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3506533) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 14966972615) (lf 132507057823917)) (node (node (lf 237587) (lf 116558702215196) (lf 237587) (lf 237587)) (lf 9076653868811560468630) (lf 119311441649815) (lf 8121131109)) (node (node (lf 53328528793629) (lf 116559507521576) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372719) (lf 1135030266031145164) (lf 8389599329)) (node (node (lf 127005875314855) (lf 16107724912) (lf 127005875314855) (lf 127005875314855)) (lf 127007486173319) (lf 8781695141208057757862) (lf 3309873))) (node (node (node (lf 110512261111941) (lf 3473779) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446953) (lf 101553901350691461298487312) (lf 132507192058031)) (node (node (lf 5838725143) (lf 13087522846) (lf 5838725143) (lf 5838725143)) (lf 8254906427) (lf 8120901719) (lf 974903)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 680003) (lf 123710025195679) (lf 3326211)) (node (node (lf 11879653543) (lf 123159530176596) (lf 11879653543) (lf 11879653543)) (lf 119310502125765) (lf 62129454227497) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053944579064430754) (lf 131956428636256) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1794255) (lf 136904835899561)) (node (node (lf 113809185431687) (lf 3506559) (lf 113809185431687) (lf 113809185431687)) (lf 3691405331) (lf 6107619411) (lf 1085498367650955440)) (node (node (lf 17044376608787) (lf 1597603) (lf 17044376608787) (lf 17044376608787)) (lf 106115557187765) (lf 1008925627905638600) (lf 8255135803)) (node (node (lf 55528088969221) (lf 12885450816) (lf 55528088969221) (lf 55528088969221)) (lf 125908377215173) (lf 6913040483) (lf 3473689))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 16644923512) (lf 15906349229) (lf 15906349229)) (lf 15906480269) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 136349106503696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 1761367) (lf 2056439)) (node (node (lf 122606352326807) (lf 16107044899) (lf 122606352326807) (lf 122606352326807)) (lf 7084401006900703232156) (lf 14698586269) (lf 14093861976347205419070)) (node (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687883271) (lf 1892455) (lf 3506473))) (node (node (node (lf 2751537159) (lf 3424615) (lf 2751537159) (lf 2751537159)) (lf 16040452263) (lf 14966972559) (lf 139104127590605)) (node (node (lf 434205) (lf 126454307012636) (lf 434205) (lf 434205)) (lf 12953510057) (lf 9076798002144061571222) (lf 8389566549)) (node (node (lf 2214830097) (lf 126455112319016) (lf 2214830097) (lf 2214830097)) (lf 860289795624386718) (lf 53332690034775) (lf 8389402689)) (node (node (lf 6715398561535624495238) (lf 16913031292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486466154191170060422) (lf 1908841) (lf 3375413))) (node (node (node (lf 24740152582149) (lf 3375481) (lf 24740152582149) (lf 24740152582149)) (lf 106114751783057) (lf 123709085573265) (lf 1080995317913600174)) (node (node (lf 47832446984211) (lf 123155906297886) (lf 47832446984211) (lf 47832446984211)) (lf 12685107355) (lf 5973385289) (lf 16712130791)) (node (node (lf 123708011454609) (lf 15772057652) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 122610245099679) (lf 3514795)) (node (node (lf 15637749897) (lf 15772319828) (lf 15637749897) (lf 15637749897)) (lf 119311039013061) (lf 66528037642313) (lf 3227973)))) (node (node (node (node (lf 565253) (lf 3375445) (lf 565253) (lf 565253)) (node (lf 7315267629) (lf 15301697636) (lf 7315267629) (lf 7315267629)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 10939924496) (lf 96217938911367) (lf 96217938911367)) (lf 12148170899) (lf 14698586323) (lf 958547)) (node (node (lf 87421711769747) (lf 14228414548) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 12765696389844703002650) (lf 1135045110511911098)) (node (node (lf 88253503491431971867082756) (lf 117660629778496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125907840311429) (lf 1876069) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 679955) (lf 10940022812) (lf 679955) (lf 679955)) (lf 11437512780695877238806) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 8191075032088930599054) (lf 16912449571) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211743) (lf 15101239453) (lf 1024065)) (node (node (lf 56628540153895) (lf 15033983072) (lf 56628540153895) (lf 56628540153895)) (lf 118211393167559) (lf 108203214782563847118569510) (lf 3244331))) (node (node (node (lf 2751537157) (lf 3178861) (lf 2751537157) (lf 2751537157)) (lf 1450033) (lf 53331750412361) (lf 9298226494919463764140)) (node (node (lf 696373) (lf 136349911810076) (lf 696373) (lf 696373)) (lf 16711688373) (lf 1777753) (lf 7852433461)) (node (node (lf 6509830161) (lf 138549740404776) (lf 6509830161) (lf 6509830161)) (lf 12953575601) (lf 53332690001951) (lf 7584096321)) (node (node (lf 22542605918217) (lf 125357748158536) (lf 22542605918217) (lf 22542605918217)) (lf 57729259986953) (lf 57731273498665) (lf 3359031))) (node (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766673) (lf 114912724066449) (lf 62129856946225)) (node (node (lf 118208171532435) (lf 136350046027806) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 8120901705) (lf 16577781943)) (node (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (lf 55530505183301) (lf 1843297) (lf 3244301)) (node (node (lf 385059) (lf 123159664394326) (lf 385059) (lf 385059)) (lf 8560226109437932765320) (lf 132506789404901) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b2521c4910985 0x2122522c22f0462 0x1a942604a479116 0x1dec41484c1898e) (w 0x29260898791098f 0x20a2525c55f09d2 0x293e4018a4d9126 0x1f9c2de86b1057d)) (q (w 0x20bc3ba877710b2 0x17ac0df84c1105a 0x1f7a3bac6f5075e 0x294e3c88a519126) (w 0xa444c88b1111 0xaea52ac05700be 0x68410283470376 0x1d8c3b487a50f7e))) (q (q (w 0x1bbc00187610ece 0x22c04b80b08343 0x29343c840978836 0x18c27681130986) (w 0x15d42b7841a94af 0x1a9c35984c294b3 0x3e414882bc94b7 0x2246449889094bb)) (q (w 0x4b252fc1f30561 0x1aec26d4a61823e 0x15c41df84d589aa 0x298e1cc84b489b7) (w 0x25e44be864b12e1 0x27f432589f094cb 0xc9c3954a6793f2 0x26bc0b7890094d3)))) (q (q (q (w 0xd4c10b4a6b9436 0x165c2dc4a6d869a 0x25a4289896a94df 0x144c4ce4a7192f6) (w 0x26b2539c9ad1336 0x29d650c88ff02de 0x21ae3bd886b0d69 0x216453bc8691059)) (q (w 0x29ee35785a494f3 0x16b253ec88b1041 0x210441f4a7f8c96 0x2a061e284d8907f) (w 0x1352541c57309ad 0x176c5074a85878e 0x2a262438402950f 0x91e12482470575))) (q (q (w 0x1caa124c7df0575 0x20e440a4a8b8d86 0x2a36102840d0f86 0x1f12547c73d1481) (w 0x1f623e2c2050ee2 0x274c00b4a919116 0x210441249d3927a 0x2a562b984d49527)) (q (w 0x1a3a54bc89310a5 0x1d0450b4a998c96 0x2a763a089aa9537 0x81254fc5390835) (w 0x1d244ad47c38f86 0x1d144d04aa1928e 0x2a9622886789547 0x106a553c42f0d1d))))) (q (q (q (q (w 0x164c2278521085a 0x238c47780169553 0x75c10782a491df 0x2aae0c382e305be) (w 0x2ab637783410581 0x1c2a446c87b1119 0x137c2e28aaf8dee 0x25a4278896a9563)) (q (w 0x2ace1a082ba89e3 0x1f663ec888b0f65 0x1fa426487791061 0x2ade1cb85b0956b) (w 0x12fa55cc71d0d95 0x144c3854abb8aba 0x201e43d8806957b 0x21ec3f14abf907a))) (q (q (w 0x21d43b347e3912a 0x2b0e00187bf1583 0x16b42d882330cb9 0xc7c1988216958b) (w 0xc5608812958f 0xa441554ac1881a 0x2aee3768aba9593 0x2b2e410888b1009)) (q (w 0x16ba566c6570b59 0xa4415d4acf8cae 0xc8419a821695a3 0x2a7e2a68a9e866b) (w 0x51409f82fb06a9 0x1dbe3b8876e86ab 0x16823b8c29f0199 0x208442484ad0d5e)))) (q (q (q (w 0xa8436547738ee6 0x12b41bd85ac9093 0x2b56420882e95a7 0xb141724ad78fce) (w 0x1c643654ad9855a 0x268c1c0899a95b7 0x2b7e182836695bb 0x2b8634b822d0d1d)) (q (w 0x1302571c5070e15 0x1bd452e4ae595ae 0x1a3c570865e94bb 0xfc434b89f895cf) (w 0x7bc0eb4ae98a26 0x2b5c15f4aeb849e 0x3d414884c115db 0x2bc6376855d15df))) (q (q (w 0x292a579c99112f2 0x21044054a4b81de 0x2bde1f487b715eb 0x9bc2fd846703d2) (w 0x1e6e3bc879a95f3 0x2bee12f863b0d21 0x2bde2fa8af703cd 0x230a57ec3810959)) (q (w 0x1d9c0014aff81b2 0x1dec1244b018ed2 0x2c0e56583e68493 0x1a4434b842b0cbd) (w 0x2be60338af8960b 0x2c1e4aa89a31446 0x502584c5f507cd 0x1840894b0b8242)))))) (q (q (q (q (q (w 0x15742b188f4961b 0x2c462518ab8961f 0x25c2584c0671611 0x1ee2589c9690702) (w 0x1de43f447b98ef2 0x119c2fd83e88fd3 0x1de63bc87dc962b 0x8123eecac30409)) (q (w 0x1ac415d4ac38f7e 0x2c6603383e6962f 0x2c541f385f51445 0x204c2064b1b80ce) (w 0xc5e18b82169027 0x85c0eb871b1091 0x1a5c570824f03de 0x10b41d14b1d830e))) (q (q (w 0x2b6258fc5ad005a 0x291c4024ad983da 0x6d2591c5a91643 0x231a592c2af045e) (w 0x81c0eb4b2781b2 0x61c16f82d9036a 0x2a7c5934b2983da 0x2c943958b290c72)) (q (w 0x7b42558187163e 0x17d459183e6964b 0x2b744a386db00ce 0x7b40c68b291346) (w 0x6cc0038aaa9647 0xab616282ad15b2 0x195c20d87190d96 0x18cc31d82331646)))) (q (q (q (w 0xeac1ba874b164a 0x2aae0f68053030e 0xab60f681870559 0x194456cc74713cd) (w 0xab436587190836 0xab637b89e50466 0x2ca4591c74b1335 0x132c55582ad163e)) (q (w 0x14c37b83750e16 0x12ac55885c70b8a 0x79a156c3cb078a 0x17d4555c80d0f72) (w 0x2aac58a4b1b9636 0x251c4d580670bf6 0x3644664aab9336 0x2c9652387b2963f))) (q (q (w 0x19c58383811635 0x2ace3778ab29637 0x37c594c74b12c5 0x2022595c2e305c2) (w 0x2cbe3cb8b2d90d2 0xa92598c0df15fd 0xa3c15840c98192 0x2cd632c85ae9667)) (q (w 0x2cde37780ed0581 0x266c16f80df12d1 0x2cee1e2874b1673 0x2cf602984291639) (w 0x25e458381951635 0x106c5678b3d12b6 0xb1436586390e32 0xeac1ba82d905aa))))) (q (q (q (q (w 0x17242e286f70372 0x2b3e1e58ab10b8e 0x1bdc56784cb0e15 0x64c0d04acf8b8a) (w 0x2c6e06f8978960f 0xdd416f8a9f1661 0x14c0c381d70422 0x2d063a58b26967f)) (q (w 0x231a5a1c74b128d 0x2d025a2c16102b6 0xf2c1ba8b3f153e 0x14c0c381d70422) (w 0x2cac3a38b3b159e 0x294c08942ad855a 0x2cae53e8792959f 0x1d863b187610005))) (q (q (w 0x25f23b1c2d9135d 0x26bc16f8b3b81be 0xd2459b4b3f8e96 0x2c1e0ca8b069683) (w 0xab639e82ad167d 0x58459fc2df135d 0x20a43bd87910226 0x2d1e37a80f5098a)) (q (w 0x2ac41d582d5132a 0x2d261568a0d0922 0x289c2d883ef0e15 0x1da43df82050322) (w 0xa5414b8a550ece 0x20bc3bb87e7057e 0x1bd407a823d098a 0x61c1d5899503ae)))) (q (q (q (w 0x24fc51c80530372 0x27ac0c6849113aa 0x1bdc16a895f00ce 0xb8455885c70b8a) (w 0xfbe1568a0d1692 0x28fc56285ef144d 0x122c1f6847f03ca 0x59410280b504ce)) (q (w 0x3643b488e10f7e 0x24044f588b90ece 0x18452a8255049e 0x75c19e833f00ce) (w 0xb7c17089af12be 0xb0415f8295052e 0x1dec3bb87b10fce 0x3d42628829105e))) (q (q (w 0x61c1d589950dea 0x171c2e280530372 0x24fc51d8a391562 0x2d1c02a849113aa) (w 0xeac1f782d5132a 0xab450684911562 0xfbe43487b4867b 0x2bc44ca447f8f2e)) (q (w 0xcf619e8b3a8ecf 0xa443b4caed0989 0x26ba3dac6f501ea 0x3c408947bf8e96) (w 0xcf639e833c9053 0x1e5252ac1230835 0x61c575479590f6 0xb0435382b895d7))))))) (q (q (q (q (q (q (w 0x267c16c89888573 0x258c07188c68583 0x26a44bf82d5153e 0x2a7e07788e88d4f) (w 0xb645a3c0df12c1 0x1a9e1ba86a705be 0x2bbc5a4c74712f1 0x2bbe37781b90aba)) (q (w 0xb7c57787471411 0x2d2e3a389aa95df 0xacc575869715de 0xfc41e0874b0d4e) (w 0xab419e870b0a2e 0x15fc37b83ab0956 0x2ac42e485c500a6 0x1d1c34b89aa855b))) (q (q (w 0xcf628983d30892 0x14c1ba899d0a0e 0x1a9e28983d287e3 0xfc2577c37513da) (w 0xab42e4824f0e96 0x2d362e286f70e16 0x26725a7c4af0d95 0xab41ba874b067a)) (q (w 0x171402984b70e16 0x2aaa19ec6f70b92 0x258c4d18513032a 0x2cd43af899d128e) (w 0xeac33d828d0452 0xab455885c70372 0x2d340eb82d50e16 0x1bdc2e28053030e)))) (q (q (q (w 0x1b045a7433d867a 0x144c1e98449163a 0x1d2c4ce89a91356 0xdd40eb82c5067a) (w 0x171c2e48053030e 0x171437b870b055a 0xf4a19ec4b7169a 0x19ec34b8ae90892)) (q (w 0xeac5794aab86ea 0x2ba638584b71556 0x73c17081ef0e8e 0x172402981b9067a) (w 0x171437b82ad1562 0xf1428989ec839f 0xab43af899c867b 0x141c3af899e95e7))) (q (q (w 0x1bdc38581cf15e6 0x2aac5044af38b8a 0x2d463a5899c969f 0x7bc5798b4f15c6) (w 0x1c2c15685c900a6 0x2bce0e785c50dee 0x27e438c8b3d0835 0xf2c2658af90d96)) (q (w 0x26744a7851713b2 0x15fc1d5837513ee 0x171c2e485c50372 0x14c0c381d7058a) (w 0x28242578b1c967b 0x281c4ed844915f2 0x141c4cf895115de 0x73c19e8af3167a))))) (q (q (q (q (w 0x14c0dc83ab169a 0xab455885c70b92 0x73e2e286f70e16 0x12be3858ae9169d) (w 0x3c41a1826b160d 0xaec0f481e701d2 0x1ddc3ef87b7057e 0x2c54401880b0ef6)) (q (w 0xa4403385fb0dde 0x2ba614882be8eef 0x1c2c2838747095d 0x299c0ca8af6895f) (w 0x27e458e869108ba 0x276426580670eee 0x25ac578833d13da 0x26d44fa894f130e))) (q (q (w 0x75c10884af123a 0xb8c16f82d915d6 0x1bdc1d5870b039e 0x171402981b9030e) (w 0xab455885c70b92 0xe842d841cf8e42 0x12be3af8a3e867b 0x2b8a2e3c73d1329)) (q (w 0x12ba3bbc5c50dee 0x171439e83f11556 0x14c0e782ad0b92 0x93c2e286f70e16) (w 0x75a1f8c2df0eee 0x61c17083f105aa 0x1cf44fe43f180a6 0x73c15683f1095f)))) (q (q (q (w 0x6542fa81e687e3 0x1dec3ef82be8eef 0x73c15684ae8ef7 0x1d9e3b38a0c855b) (w 0x1dda533cb2f0225 0x15744a84aab80ce 0x128415186ca95df 0x2bce08f80cc95e3)) (q (w 0xb644af8af9135d 0x6e43b34af785b6 0x2be606b88e08ecf 0xa2c480814502ca) (w 0x58434b8ae11496 0x257c4d78a3f00ce 0xb6416482cd15ee 0x27ac3b382db03a2))) (q (q (w 0xf0439e897d141a 0x113c22484530796 0x17242e283ab0372 0x73e1f881cf1562) (w 0xdd43858ae30d4d 0x14c37b82ad039e 0x224c40141cf8b8a 0x210442785a8855b)) (q (w 0x16a644987b087e3 0x1bd43b445c58fbe 0x1d9e24e84d68d4f 0x1da618082ff0d95) (w 0xb0c3efcad70989 0xc8c18b484f8dea 0x25ac272896c862f 0x5042298a548647)))))) (q (q (q (q (q (w 0x292e1ba8a59028a 0x29562d8842f0b5d 0x12d2558c7b903c9 0x2b3c59b4af7893a) (w 0x145a567c34101da 0x7a2583c3cb0782 0x2c762fd8b1580ce 0x1302597c73b12f1)) (q (w 0x2cf627683af0ad6 0x2d3626286af0b71 0x23125a7c73b1321 0x46c5464b5381b2) (w 0x1cec520411b8232 0x1004243862296ab 0x1cec51e4b5787fa 0x2d5e2848b5696b3))) (q (q (w 0x1bdc300859b0ba1 0x2b2e56583ea96b7 0x212a5aec25906ad 0x15c4269484b911a) (w 0x2d7e2818af6911b 0x2d86251856d09a5 0x1c0408084a509b1 0x2d9608089d296c7)) (q (w 0x2d9e03380611155 0x2da61938a3b062d 0x85a5b5c84110b5 0x1fd218cc3190652) (w 0x2dac40547f5910a 0x202453b84c49017 0x2dae44588549013 0xf9a5b6c4510ced)))) (q (q (q (w 0x20241f34b219642 0x2dbe52783e69013 0xf6c2488add1011 0x2dc62cd85cc9013) (w 0xb0a404c4e11011 0x22543f287370d5a 0x215c42c887b10d2 0x210442d85bc8587)) (q (w 0x1314427882f0d62 0x1cec4a0482f8de2 0xb0e16185ba909f 0x644391884b0b45) (w 0x28ca425c6d50c86 0x164a42bc9e50c36 0x2964473487b8aaa 0x216244ac96712ee))) (q (q (w 0x2dac4104a5990d2 0x2dae23a85929043 0x212a5b9c5730b25 0x15c42c943138626) (w 0x16a4429484b88ea 0x276430d89f88b53 0x23404787dc96eb 0x4c40998119022e)) (q (w 0x1ab439b408f829a 0x2dde39d89f8829b 0x2de6506856b1201 0x28ca1f8c3f11049) (w 0x21a442648258e76 0x2dee5268876909b 0xc0a5bec3ab0b79 0x140c3b34b7f8242))))) (q (q (q (q (w 0x17f42f489e08ecf 0x1b3436889fc9703 0x2e16325872a9707 0x18e4319872b1475) (w 0x2e2639c89fc970f 0x289a5c5c73913d5 0x1ce45174b8d8e72 0x2e4639c8994971f)) (q (w 0x1a5a5c9c46b07d5 0xa5cac611090e 0x1bf42e8476f8ede 0x2e662cd85ff172f) (w 0x28ea5cdc06507d5 0xebc4174b9d8e72 0x2e8604a80b4973f 0x26ba5d1c73f1359))) (q (q (w 0x165c2dd4ba58e72 0x2ea617c86ca974f 0xebc5d5c5970b79 0x29dc5214bad8de2) (w 0x13b44f4485990b2 0x214c15683e694ef 0x214e2708a42855b 0x16b25d7c7391281)) (q (w 0x25f25d8c64d0726 0xc6c10b4bb38e72 0x83c19c4bb58656 0x166c2e54339840e) (w 0x2ee61d784be976f 0x28fa5ddc2711355 0x279a3adc7510eb6 0x16ca5dec5fd0bf2)))) (q (q (q (w 0xe045134bbf8d7e 0x8c40db4bc193d6 0xa925e1c1850052 0x18e438f42a58312) (w 0x19e631a86788e3f 0x19d21ecc37507b1 0xdd41ea46758c6a 0x16761bc859c87ab)) (q (w 0x12a21e9c37507a5 0xdcc1d444a986ee 0xe8e1b983a28753 0xe9a1d2c3730749) (w 0x142426d43a786e6 0x75e0c381d689b7 0xf5a0ecc18703b1 0x18d433b43d786ea))) (q (q (w 0x196e319865a8cef 0x197a32ec6330cb9 0x6140db465f8c66 0x6ce0c281b2836f) (w 0x2a920dac1850369 0x1be45714aa58c6a 0x32617f80c895c7 0x192217fc63516d9)) (q (w 0x18ac32346498c56 0x71e0bf81c68c8f 0x7220e5c17f0395 0x60414c41c982fe) (w 0xe3e1b5838e8533 0xee21c6c36b0719 0xdb41de43b986da 0xeee1b683ba877b)))))))) (q (q (q (q (q (q (q (w 0xe2a0cfc17d033d 0x18b4335438b86d6 0x166631785988cd7 0x2eb20d1c17d0345) (w 0x3bc59e4b6d8bba 0x2aa61b98aa8967b 0x2b3a525c1691495 0x1bcc1614bad82a6)) (q (w 0x25e00880968587 0xa0d0c17d0341 0x1d94001476d8eda 0xe3b580028ecb) (w 0x812020c77d0081 0x1ef4102476b8f76 0x8163e082048efb 0xa62113c7c7044d))) (q (q (w 0x1f5414c47bb8fa6 0xbce3f582f28533 0x10323dec80f0819 0x205420647c19022) (w 0x103640b840c8f8f 0x147a212c8190849 0x20dc28f47d3906a 0x166642285988a3f)) (q (w 0x1ad23eac86d0d69 0x21c435a47eb90e6 0x1ad643786b4901f 0x1f4a3cfc8930f3d) (w 0x222c11347d39126 0xbce44582f2844f 0x147a212c88b0849 0x222c3ea451f9116)))) (q (q (q (w 0x1e2643487888fab 0x1e623c5c8410f15 0x21043d047999082 0x10642080408f43) (w 0x1daa3c6c7f10f19 0x220c3de476b9106 0x1d9644287648f7b 0x1f023bec8850ef9)) (q (w 0x21d43d347c1910a 0x1fc643a87f68f4f 0xa3fbc8750ffd 0x2194102400390ca) (w 0x1e1641c8784840b 0x1db23fcc8390ff1 0x20e43e3476d9072 0x1e1e3f787868f8f))) (q (q (w 0x1f423d5c7ef0f55 0x105400b47d18fde 0xdde1bb8016882b 0x5a1b9c373002d) (w 0x272c00b47ef9226 0xda61b480168fff 0x5a1bac375002d 0x104400b437986f2)) (q (w 0x106620c80168823 0x5a408c94b002d 0x26cc00b48159386 0x20664db8016902f) (w 0x5a41ac999002d 0x273c00b483793ae 0x21064dd80169073 0x5a422c983002d))))) (q (q (q (q (w 0x26fc00b4865938e 0x21b64b3801690d3 0x5a437c8a9002d 0x5420d40179196) (w 0x21c648b841a802b 0x106a005c00b0835 0x24d443840118022 0x16760c5859c8837)) (q (w 0x1fba064c1890191 0x24cc3ff417b82f6 0xda648a83688fdf 0x16621bcc18b06f1) (w 0x241440845998306 0x204649588148fff 0x206240ac91b102d 0x244441a4817923e))) (q (q (w 0x20d64a088369033 0x210241bc9391071 0x243442248399246 0x211649788649083) (w 0x21b2432c92710d1 0x227c43748699212 0x5e45f801690db 0x277a04bc005012d)) (q (w 0x1012437c5fd0be6 0x21c62438611072e 0x274a439c025036d 0x28dc0058011002a) (w 0x220e52385a290eb 0xaf2442c6ff0ba1 0xd2452e488b8fd2 0x121c30f84029127)))) (q (q (q (w 0x138c27589d8913f 0x1b4436789f09153 0x87c2118a8c9197 0x244e2d185a50c56) (w 0x130424c83b11601 0x118c21249178986 0x1ee320837f00f6 0x10964bc866312e5)) (q (w 0x246e37384e31485 0x24d636686cf144d 0x252e4b485f112e1 0x259e51385f113d5) (w 0x2b024c1c7f30715 0x85a4ccc4950926 0x2c0213fc27f04ee 0xa5448949b381d2))) (q (q (w 0x6fc2dd49b78d62 0x2e9a4ddc5970cc6 0xa745bf49bf837e 0x270e1b3827f0e36) (w 0xaec0cb82950fb9 0x5f40f249c783ce 0x3fc06649cb82fe 0x47c14f89cf894a)) (q (w 0x65c31f8ac093af 0x2f1e078876e978b 0x2f2608980dd01a6 0x2f2e02f80570edd) (w 0xaf25e6c0d31792 0x1f143b7829501d2 0x65c0c881bd0376 0xaf25e7c1eb03d2)))))) (q (q (q (q (q (w 0x2f4e0748bd1852e 0x2f2e5e98bcb179d 0xaf25e7c2d11325 0x6341584bd58d66) (w 0x1e3e001878e97af 0x165c5ecc1bf0b79 0x2f761a0899697b7 0x21d24ddc6ef1375)) (q (w 0x15dc43a4bdf885a 0x33c3b64be18af2 0x2f9629a887497c7 0x151c5f084d3077e) (w 0x5440c4be7893a 0x26da5f4c00b0022 0xe041f54beb83ba 0x6f415f4bed80ce))) (q (q (w 0x1fc03680b697df 0x1a60348ba097e3 0x5f40c185a31251 0x26ce07889b29743) (w 0xaf25f9c0670225 0x40c5424bf581da 0x44c06a8bc6950b 0x14145f34bc7819e)) (q (w 0x13742a38be097cf 0x27a4033811301ce 0x16825fbc49d17ce 0xdc44e089d50c7a) (w 0xcec1b34bf986d6 0x2fc403489d297f7 0x2fc629b887480d3 0x2ff607f810313a5)))) (q (q (q (w 0x12b25b2c10716c9 0xb9a5ffc36f06d6 0x79a600c2b10536 0x1e6c02b81130076) (w 0x217c3244c038f72 0x87c2108c058f7a 0x18ac6024c078c56 0x9cc3b587c8980b)) (q (w 0x1ef63de881a8f93 0xf14269481b88da 0x87c3244c098dfa 0xe2c3b787fa8c93) (w 0x135a605c36b003e 0x2cca606c49d0a0a 0x168c3ea8c0f831a 0x1dbc4004c11948e))) (q (q (w 0x305611e82729827 0x61c31a8257158d 0x90411f82b8982f 0x5fc0be81e69833) (w 0x19041c387729837 0x3963c780e4983b 0x2e9a3c7c03d0b79 0x21f260fc243047e)) (q (w 0x165c38285a3109a 0x16e2610c6cf0dca 0xc944704447888e 0xec3c74c23864e) (w 0x44c3cd88808077 0x1084324478f8e0a 0x1ab41938c10984b 0xaea608c6b30d62))))) (q (q (q (q (w 0x1f3413982411666 0x86c0ee81971602 0xf145cb4b33831a 0x165c2d04b978c0e) (w 0x30a603381e6984f 0x11b2615c7cb04e5 0x1d92204c40b0812 0x29b2205c0f101d2)) (q (w 0x102c15f446d8ca6 0x1f2413982950f96 0x30b62ca85a28817 0xfa25d5c6e51755) (w 0xb41b94c2f80ce 0x30ce32981b69863 0x20a25ebcbd71805 0x740f3482980ae))) (q (q (w 0x30d606c88d49807 0x2c00a80111021 0x65c02f81ea986f 0x12742828a809873) (w 0x30f63728ba69877 0x2da261fcaf510fd 0x30c25b4c3271282 0x26a45f44c31830a)) (q (w 0x107c210877297d3 0x1d743a789ae9883 0x18ac31785a09887 0x311607682be8c5f) (w 0x21f63828a5910f9 0x11e409f812b0165 0x40c04a80110af2 0x26c23c80b28257)))) (q (q (q (w 0x19b41e5845a988f 0x31262bc809b08f2 0x312e44d854b1171 0x8ea626c01506e9) (w 0x204a627c0810ca6 0x11b434c4c518fee 0x99c3e1446d86ce 0x7442e64c5384c2)) (q (w 0x4441c4c558cde 0x315e50380150016 0x316626e86c50b95 0x1c041e3810709b1) (w 0xeac58184ac98b7 0xe0426b84d5091e 0x27a44fd851d0db6 0x317624984ac9607))) (q (q (w 0x317e2a6853910e9 0x1352630c7810121 0x26b2631cbfd17c2 0x44a632c7430e96) (w 0x1bcc4df4c678f36 0x31ae2d481e898d3 0x31b63cb8b2d07d5 0x6fc2d28b2503cd)) (q (w 0xf2c5f24c6f8b2e 0x107454b89bf145a 0x2f1c1f4840d1006 0x152c26e88df0756) (w 0x28d449d8b03093a 0x19c51285f513a2 0x16a40f34bc793d2 0x6340df89bf0b53))))))) (q (q (q (q (q (q (w 0x1af437e82b1145a 0x19c51285f5178e 0xdfc5604bc793d2 0x1e5c59683eb070a) (w 0x39c07480f1178e 0x17d44e88a351276 0x2f1e4f48067144a 0x30640ee86a1136d)) (q (w 0x291c52882b9057a 0x2f1c08987930f22 0x24ec2bf87310e5a 0x19c2fa84fb13a2) (w 0x15842ac8bcf0dde 0x1cf452083270aaa 0x28945058c6513d2 0x151c28e41dd8e86))) (q (q (w 0x19b42e1887509a6 0x1adc36087190c4e 0x194c39586990d2a 0x22dc0b5836714da) (w 0x97c0ee845d08d2 0x28dc49e81db0afe 0x290419389e91416 0x1d1c51e8c650e7a)) (q (w 0x1d0c2b188ff0aaa 0xfac1bf840c83bb 0x29441f78b2d1796 0x2f1c08987910f2e) (w 0x24ec2bf87310e5a 0x17d427d89d1146a 0x15544f48067144a 0x160437785590ac2)))) (q (q (q (w 0xc9c5058bcf03ba 0x1d0c632873d1482 0x16060df81e683bb 0x1bf41588a2d031a) (w 0x27ec47f8bf70d7a 0xfa45f680ed0756 0x1e6c3dc88070226 0x13ec2c28843107a)) (q (w 0x19aa2e1c0670bea 0x24439b878510ce 0xdc0df81bb0d5a 0x22440998b41057a) (w 0x44c3c8879f14a2 0xde377834901da 0x27ec3c2c0d911bd 0x21d42a3854d0f3f))) (q (q (w 0x1a5438c86270cda 0x29b4329872b0d32 0xdc47f816b06ce 0x11a422f88b70512) (w 0xb444c985c308ba 0x1cf4520832703ba 0x76c4f484fb00ce 0x282c5128a37127a)) (q (w 0x31943a38743147a 0x1cac38c8874806f 0xd9c5368653010a 0xa2451b893d1482) (w 0xc5c39e808582d6 0x2dc05a80990136 0x22dc144848b02d6 0x28dc49e805500c2))))) (q (q (q (q (w 0x3744fd41dd947a 0x3a40788c0d1602 0x170e4e8893b01ce 0xee40cb85a90b79) (w 0x165c07480f10ede 0xd0c3e145a9837e 0xaf40dd8bea900f 0x29441f782b91796)) (q (w 0x1e4c3c88797148e 0x204c20685c3179a 0x1b6c4e88a351276 0x18ec0c683f090cf) (w 0x123c39582b1095a 0xfc636d86c10d92 0x29f45288bd50959 0x26de08987930f22))) (q (q (w 0xefc1f884dd01ce 0x36446f853910ea 0x1b6c433841d070e 0x15843988be713f6) (w 0xc9c5e786ef0ab2 0xfc62aa856311fe 0x204c20687f70b51 0xaec3508c108b53)) (q (w 0x26fc42e88550fd2 0x6fc37787310e5a 0xa240b583668fef 0x28b431d87f690cf) (w 0xfc435b86fd0e56 0x2f3c39e8a41064e 0x149c5ef43f19416 0xf1c4e980cd096a)))) (q (q (q (w 0x303426a86bd077e 0x27ec24e8a6317fa 0x2662066c4df09e6 0x165405487d500ee) (w 0x6f415a85d10126 0x9a40c881e30372 0xd0c39983470f86 0x2c0203bc6db0dde)) (q (w 0xae45e981bd01ba 0xfbc3c486ef00ee 0x122c0b5846c80ef 0x294403b40a98512) (w 0x2f343c987910f2e 0x10343e385c30f02 0x28d449d88130f82 0xf1437e855513a2))) (q (q (w 0x116c0258aea80ef 0x11cc33686970ba6 0x36446f853910ea 0x2a445b8077083a) (w 0x29041938be713f6 0x28b437e83c50e7a 0x3341f885d70bbe 0x15642b188ff03ba)) (q (w 0x15545e782b30ac2 0x282c5128a37127a 0x31943a38743147a 0x110c2de4077806e) (w 0x1bcc2cb85df137e 0xd143ee41dd837e 0x311415c8295052e 0x87c2d142b581da)))))) (q (q (q (q (q (w 0xad4350819103ca 0x1fa43dc8a47188a 0x302215ac85d10aa 0xac21a2c505093a) (w 0x1adc35e872b1866 0x14d443a83bf09a6 0x1cf452083270a8e 0x76c24e850514c6)) (q (w 0xb415843f1947a 0x194410b83a9053a 0x1a641ff866f0ca6 0x110e30383c50d2e) (w 0x7742de88010771 0x20ec3cd8a97179a 0x11b60df85971086 0xee462088550b79))) (q (q (w 0x20042cb86db1036 0x2da204c81d0812 0xad447f816b010a 0x28d449d843903ba) (w 0x2904193828913a2 0x1dba042c1bf0b2e 0x1614042840901a6 0x110c51681bf08da)) (q (w 0x27ec39e8a41064e 0x24ec49e83f1010b 0x28944e88a37146a 0x1dc5e786ef07b6) (w 0x15c02f80551416 0x22dc2458c650512 0x1d1c3a18a3d00c2 0x1e1c04843f1806e)))) (q (q (q (w 0xee43d088010266 0x7742de86690fce 0x6fc15a82c31682 0xd141a48a2d0b2e) (w 0x44406689fb11fe 0x28d449d83f109e6 0x1bbc1ed8a2513a2 0x319401b8077179e)) (q (w 0x15c02f87431416 0x4d4058409180c2 0xac26e8109016e 0xea42518007000a) (w 0x1a64336842f10ea 0xf141a283ff0d2e 0x175c2ef8a2d0dfa 0x22dc144848b0122))) (q (q (w 0x28f4512805500c2 0x319401b8bcf0566 0x2463a387431416 0x39c09ac3ab09a9) (w 0x44c5298b4087e3 0x318c07388ff0ab3 0x14d443a83bf09aa 0x6fc39e8a410a8e)) (q (w 0x14145318345145a 0x19b443a4561893a 0x1b14251854d0b96 0x39c06c84dd11be) (w 0x1e122b1c6fd0226 0x194433688750a72 0x1caa2e1c6990d2e 0x6e438d85d30d12))))) (q (q (q (q (w 0xa0413c81e9042e 0x11742c2473384be 0xfbc399883d0b86 0xf142b187970f2a) (w 0x28dc49e86fd0c0e 0x3b42ac4733864e 0x1ad414a811c8ab3 0x215452c87130a3e)) (q (w 0x11942de89990b52 0x21d421c84090772 0x237c3ce85390a9a 0x2f2406c80031002) (w 0x44c41480d301ba 0x1bbc4e88a351276 0x6fc2ac85970db6 0xae407889c6823b))) (q (q (w 0x19a4397819117a6 0x2a5c1f789bf03ce 0x4743c8879714a2 0x274451a893b0b0a) (w 0x20a208ec1bf0dde 0x474421846d0f36 0x1cf45208733145a 0x274449d856113f6)) (q (w 0x1bbc1ed8a3d1416 0x2f460983b88813 0x4cc09881970072 0x29643d081e70b7a) (w 0x1f943f3866707de 0x165c0df8b410586 0xd141a480ed145a 0x13cc06689fb11fe)))) (q (q (q (w 0x282c4e8893b0812 0x75a05ec6ef07b6 0x21d42e9845b0096 0x1cac29386510d12) (w 0xd7c38d829d0606 0x170c1408279042e 0x1e5441e858508ba 0x1cf452083270ac6)) (q (w 0xf141a289fb09e6 0x175c2ef8a2d0dfa 0x2f3c1598091017a 0x289451b893d03b6) (w 0x1d1c3a18a3d1416 0x24603b803718ca 0x2f630383c50805 0x1a5405886530115))) (q (q (w 0x14d42bd845508ae 0x29042a3854b17c2 0x12742828a630e7a 0x122c1448a0b0afe) (w 0x28d449d893d010a 0xf6c51289d1146e 0x1dc0488bcf0dde 0x15c02f80551416)) (q (w 0x22dc2458c650512 0x1d1c3a18a3d00c2 0xc9c2214085806e 0x2f4282873d1482) (w 0x122c04285df145a 0x15403088b70512 0xdc5128a37127a 0x282c3a38a3d18ca))))))))) (q (q (q (q (q (q (q (q (w 0x198439b40858e86 0x6e415e85d30d5a 0xd242ac8a511122 0x2ff408988ff0f22) (w 0x141453184d901ce 0xf1437e86ef093a 0x11cc23e8874819b 0x23fc0dc85588813)) (q (w 0x19443448be10ba6 0x9e410b871b0e56 0x148420485c30502 0x27ec39e8a41064e) (w 0x1bf430383c5019a 0x2a3a066ca37127a 0x2f5c23644438a8e 0x1cac361811d1086))) (q (q (w 0x1cf452083270ca2 0x23fc5f0844313f6 0x28b42ef81bf0ab2 0x274449d8085019a) (w 0x2f3c37783db144a 0x319401b80770122 0x1d0c5058747147a 0x5ac21a80b6810b)) (q (w 0x45c3b240cd97c2 0x152c09887fd11be 0x16f452087a10772 0xad439e87e703ba) (w 0x33447f83491682 0x28b42ef8597037e 0x22dc144848b017a 0x17c02b80610222)))) (q (q (q (w 0x274451a893b00aa 0x27ec26f86ef07b6 0x1ca066ca0b09e6 0x115402186970512) (w 0x14d4204857b017a 0x13645fe873d1482 0x15fc37e8607078a 0x201a088c49d14c6)) (q (w 0x98c0cb89c70eda 0x1fa43dc81e903ce 0xe43ee411d8dde 0x65c0c880cf0232) (w 0x79c2de81310266 0x19a41f78a590f42 0x2d0416187e50fce 0x237c47f834901da))) (q (q (w 0x29042a3854b17c2 0x177c2cb81bf0e7a 0x27ec0668111145a 0x1bbc04284df09e6) (w 0xdc03b8091179e 0x28d449d81db18ca 0x28f45058a2513a2 0x2fc201bc7470e86)) (q (w 0x1fc05940778a92 0x4ac04d8479082a 0x24f403b85490a6e 0x1de14489d7146e) (w 0x4e42a784290165 0x2ff403f812d0a4e 0x28942bf87211606 0x317c5204085864a))))) (q (q (q (q (w 0xa2437e8c49010a 0x2a5c5be409180ee 0x21435e82b0819b 0x313c5364085864a) (w 0x6340428a4106ce 0x24f40488a2d18de 0x17d41448325146e 0x1dc4fd83810db6)) (q (w 0x4b203bca2513d2 0x20c24280b30276 0x13ec033807717c2 0x1de144832513d2) (w 0xa2403b848b00d1 0x23fc5e788b713ae 0x5540af88df135a 0xdc0a4815b02c2))) (q (q (w 0x1d1c3a18a0b147a 0x1a60338b22806f 0x12d403bc42d0749 0x1caa042c0070107) (w 0x294c5e940918e36 0xfbc1ad81e88223 0x194c39541398f2e 0x42209dc217158e)) (q (w 0x21426b84d300a2 0x12d41bd83e6810b 0xeac0898797165a 0x141c26b84d301ce) (w 0x25fa131c6f9093a 0xdc3a582b585aa 0x110e0088c3086b7 0x25fa232c00b0749)))) (q (q (q (w 0x10b4232446d8e96 0x1fa442e4485896a 0x44c52982b88a9f 0x2c0408881128ac3) (w 0x17d413141119366 0x1d2c4d1899b133a 0x44a131c069006e 0x2174561879b1366)) (q (w 0x2fb22b1c1970322 0x291c59685a1184a 0xa5415d87e10fca 0x65c08888611586) (w 0x1b6c2cb86f318de 0x158407883810bea 0x92612487b08b53 0x16a456181e9052a))) (q (q (w 0x31bc0cb81110322 0x3c436d83810bea 0x1692088c6f30ac2 0x5f40c18c1b164a) (w 0x170e5288ab28b53 0xf2c62c46b58f62 0x2afc2c247338cda 0x3124452846917da)) (q (w 0x158c4df47818bea 0x1cbc3c089a518de 0x243c1a183470e62 0x17d436d89a7132e) (w 0x14e42a68be90dde 0x364463873d135e 0x1be430287328ac7 0x47459981e88e67)))))) (q (q (q (q (q (w 0x26fc42e87e90f72 0x31bc08881910cd2 0x3a40788733134a 0x2fa42b1856101ce) (w 0x26bc19985390a9a 0x1bbc2ac873d11d6 0x269c4cb890f0cf6 0x231c4d185f50db6)) (q (w 0x6442d2411181b2 0x17443fe85950efa 0xf9c22f83ab077a 0x1e5c5238b2d17da) (w 0xd0c15b81130f26 0x6fc0dc85f50db6 0x2fa208ec1bd0376 0x26dc07387330a72))) (q (q (w 0x47439e89af0a9a 0x6fc4d286050dde 0x1b6c06c88c70222 0x243c4d3899b15ba) (w 0x1be4131874b1346 0x4461ad8069006e 0x15dc2bc854717d1 0x26940df855911d6)) (q (w 0x1cf457189af0c0a 0x1a401b874b133a 0x2fa208ec11106b6 0x26da131c5770af2) (w 0x98c47580ed0692 0x1bbc39e89af0a9a 0x2b7436d80d9118e 0x44408e874b1346)))) (q (q (q (w 0x16f2034c06906b6 0x165c37981bf18d6 0x13ec59141118bbe 0x1d7c4f3406980d2) (w 0x11fc089411d9336 0x27e21adc1e9056f 0x1d2c5a5447f8ebe 0x85a034c0690ac7)) (q (w 0x1372399c28104f2 0x27e23c0c0e70756 0x1cf451f47878e8e 0xb7c03447898e8e) (w 0x11240574069806e 0x134c03f80270136 0x14dc13183a517d2 0x127428384b5085a))) (q (q (w 0x2d1447588a50df2 0x5540b0814905be 0x90c205479582be 0x1ee454b81e9137e) (w 0x6fc40688030fd2 0x12b441089be8817 0xecc22d89990cc2 0x2fb458484610756)) (q (w 0x31bc0cb81910816 0x26c23c8c49134a 0x15341318be90872 0x1bbc39e89af0a72) (w 0x269c4cb890f168a 0x584452815511d6 0x1b6c1c085f502be 0x2d2c33d806709f6))))) (q (q (q (q (w 0x266c4ce82d512fe 0xb7c3ca81611346 0x3132034c03700d2 0x2f62131c3bf078e) (w 0x4441b440b8de6 0x298a230ca33002a 0x15e42694795893a 0xa74158479d877e)) (q (w 0x172c12b81d68f83 0x122c20147f78ba2 0x167631b859c900f 0x206e201802707f5) (w 0xfea410c73d135d 0x9b45dd483b8752 0x1d7c3ab8a3e907b 0x26bc3a989aa9123))) (q (q (w 0x39c15c48919122 0x25fc3af8990936f 0x271e2a782b8937f 0x1be4385861b0ac5) (w 0x1a601b80690a1a 0x1352529c5250e3d 0xdda1e3c3c7020e 0xb7c0344abf894a)) (q (w 0x2640594069806e 0x1d2c4cf4b0384f6 0x3b447a406980d2 0xdc16f80689667) (w 0xef640083bc806f 0x1b541bf86410b41 0x13f427d89e896fb 0x2f1e5ff89b49777)))) (q (q (q (w 0xafa5e4c42f0749 0x1db44d98bcb838a 0x16e25e6c7c31586 0x26c221fc43f0876) (w 0x2f5e1b6836b07c2 0x2f7e05a80230165 0x2f320cfc223033d 0x8c0454bcd8de6)) (q (w 0x164a011c0b3016a 0x2f962ba8be188e2 0x257a5f3c44f07b1 0x1d144ae4beb8e72) (w 0x2fde39f894697e3 0x6da604c73f12bd 0xe041f34c0d805a 0x304e32686989823))) (q (q (w 0x1682612caef12a5 0x254a620c5970c76 0x179c4ab4c458e86 0x1fcc1c64c4d929a) (w 0x1d1c4a9438d8ec2 0x193c0d685ae8fe7 0x31662fb895a989f 0x1732631c0f910a5)) (q (w 0x2bf20e7c5cb039e 0x166c2d74afd8db6 0x31ce52684c298e3 0x31d6300859b0b59) (w 0x290a63bc49d09b1 0x117434a4c798de2 0x166c0e74c7b8c76 0x1dba63ec6f70c02))))))) (q (q (q (q (q (q (w 0x103448b80eb01e6 0x29e42de49179026 0x2e4e0318b9298ff 0x2d365268a971699) (w 0x1a62640c24f03b1 0x17642d14c83890e 0x121c2c945d98b2e 0x1312643c509190b)) (q (w 0x18c4534c8981ea 0xdb422e848d07c6 0x294443b43e386d6 0x32362cd86ca9917) (w 0x1c2a647c3410579 0x1cfc4cb4c918c2a 0x32563a589969927 0x252264bc2e112c9))) (q (q (w 0x3266170811300ce 0x18744e28bd91291 0xf8423389cd0c0a 0xdc41b5836d0bae) (w 0x32221f0ca59165a 0x1bd41b7836d09ca 0x326e39c89d488cf 0x168264ec7431379)) (q (w 0x192c4e086cf0be2 0x327e1b8836b0c76 0x26c2650c745132d 0xf042e54ca3890e) (w 0x540058368994b 0x27242148475194f 0x32ae29e89b49953 0x32b636686d113aa)))) (q (q (q (w 0x4925f0c57117c1 0xf9a657c2f7064a 0x32c61b5836d0bfa 0x326a659c6fd09b1) (w 0x8cc0d94cb58a7a 0x2a0637e8a80996f 0x2f661b8836d17b1 0x20ea65cc3970969)) (q (w 0x1d044e6483b9036 0xf8e1f18ca29977 0x26f2445c88b1061 0x10a40054ca38e96) (w 0x32f620284010892 0x2732558cab110a1 0x11dc2c94cbf8e92 0x135c22784d89983))) (q (q (w 0x1be428384d69987 0x331e2a288c8998b 0x332616f80d712c9 0x2fd2541c50b1505) (w 0x182c5574ccb8522 0x333e06c88c8999b 0x2f62668c42d0969 0x265a669c6f30bd6)) (q (w 0x1cfc4ea4cd582c2 0x2fe266cc99719af 0x2f1a5fcc9c10daa 0x18143854cdb94fa) (w 0xb7c6494cdd8dee 0x337e3008aae9927 0xdbc1b680f50991 0x332e1a48cca99c3))))) (q (q (q (q (w 0xdbc14886d9101d 0x203e38686ef06e2 0x35c4da853f1191 0x14426b4ce381be) (w 0x1d244cb4ce589a6 0x40c1e684d499cf 0x12742838ce499d3 0x1be43854ceb8df2)) (q (w 0x33be3d087e699db 0x1c2a678c50d0e15 0x16ba679c6f90a16 0xe8c2d84cf58c96) (w 0xf9c5278c8899ef 0x25242fd806709da 0xdac1b7836d05c2 0x137c5ff4a4f8dea))) (q (q (w 0x2ffe233882b14fa 0x259416f8bdd0579 0x1fa45ff86a10dbe 0x26d407a84671062) (w 0x335236fc9b90dea 0x23225eecc9905be 0xd044cb8cc90a96 0xa4440782bd13aa)) (q (w 0x1fa43cd8bdd12ca 0x2aec07a883115aa 0x26c436f8511137a 0x137c37a836f06da) (w 0xb7c64a46df9372 0x293c4e6480f92ca 0x2aee15785ae949f 0x2f766558545199d)))) (q (q (q (w 0x1ed264cc0630225 0x25944a484e9037e 0xdbc1b682df05c6 0x13a464447b5992a) (w 0x325637a836f06da 0x1c12655c3cd09b9 0x1b046724cc98bfa 0x33bc15e4cd58d6e)) (q (w 0x15cc5424cef8262 0x2f5c2fb89cc99f3 0x33ee4d8845d07c6 0x17f43828c3f1961) (w 0x29f429f8bc6987f 0x1b4406c882b1192 0x143c4dc89b51912 0x1ba41b7836d0a12))) (q (q (w 0x1a62658c4df1302 0x27344a48c9f050a 0x1c142eb85f70bfa 0x213443c8c9f99f6) (w 0x26c44118a7d165a 0x2cb443b8c9e99f7 0x20ac4168a4d148e 0x2f1c28189b91912)) (q (w 0x1ba41b7836d19f6 0x32c44d8898109be 0x32b464d8745132e 0x32c666d8878993f) (w 0x32a261fc065187d 0x12ac6584ca98022 0x1fa45a04cb18da2 0x1ba443e8bd899b7)))))) (q (q (q (q (q (w 0x2f662f9870490fb 0x2f1a67dc6e90e09 0x1c1443c8a7d196a 0x328267eccad0dd2) (w 0x33f42f9894905ba 0x21c44d84cfd9302 0x26d4089805500c6 0x327c4408cb10f36)) (q (w 0x1c6c3994cb18292 0x192c19386990e56 0x1c142eb873913aa 0x23b445380ed1962) (w 0x1d144cb816f02ee 0x24542c88cfd1382 0x32b44c086e91392 0x32c638d8c9a8b23))) (q (q (w 0xc5c6588b851935 0x24544e4873304f2 0x329e0088ca69963 0x1a6434b843308aa) (w 0x252267ec5211392 0x17fc30989c510fa 0x32c467e487d8bae 0x2604656887d0b12)) (q (w 0x21f63748c3e8b13 0x229c43e82dd1291 0x164c243848d1362 0x32b42c88c9f0b12) (w 0x192c04845899302 0x11d44e48ca88123 0x335a61fc42910fb 0x16246504ca98a7a)))) (q (q (q (w 0x2f663748bd88b13 0x12fc4dc884b194d 0x14ec61f85930aaa 0x29f45268bc70a5e) (w 0x25245ec887910ee 0x27043a2899705ba 0x27241b685910b12 0x327c4c086e906de)) (q (w 0x27246534589995a 0x32d427c89b48b23 0x8e432e45898b12 0x16262c48cba978f) (w 0x30fe36884e30e09 0xea264fc4a11971 0x38c6634ca18a82 0x326c2c489b512ca))) (q (q (w 0x15b42b885908b13 0x162665a85889937 0x1f82653c3c107f5 0x2ad44494cad8faa) (w 0x334c4e2489381f2 0x2ad630d86051362 0x150c658cccf1369 0x5d41724cb58a76)) (q (w 0x232606b88c89977 0x323a663c4e11371 0x25944cb80f50522 0x2524647c2e105c6) (w 0x271433185c1037e 0x1b8437c86f71372 0x1fa442a837106da 0x1b6438687eb0faa))))) (q (q (q (q (w 0x1706148837106de 0x339a667c0f5057d 0x2744671896505be 0x224c4764ce38b12) (w 0xdbc1b6856f1127 0x15d44494ce78aaa 0xdbc1b68ce70b22 0x224e64d89b90aaa)) (q (w 0x338441887e91559 0x25244cb81bf01ea 0x224c4b282e105be 0x1bcc2aa8c9b1372) (w 0x265c5ee8cd69127 0x32ec4644aad85be 0x37c4da48c992ca 0x232417189971952))) (q (q (w 0x2ab44b2858913a2 0x33744e288930b26 0x274465a8ce3139a 0x1972449c9810b12) (w 0x14cc65848c9846e 0x2d6c5fc4aad8a5e 0x7a466981b9138a 0x200c3dc8a47152e)) (q (w 0x1941f2880d100a 0x26c445385fb04e2 0x11c423b8449139a 0xdac1b6859110fa) (w 0x224c556872108ba 0x2ab64c0858913a2 0x1b1457e84d3198d 0x27145ad85d51382)))) (q (q (q (w 0x2a5c0f48cd30372 0x201440187b914fa 0x9c403283e5101a 0x11244e689b1114e) (w 0x21f42388477089a 0x14f429889b50b22 0x11741b5836f06da 0x224c4c0870b0bae)) (q (w 0x16244e88aad13aa 0x334c0328c6a87cb 0x26c445385fb04e2 0x21f42388477139a) (w 0x27140df85310b22 0x2ab44ea83e50dee 0x224c2c489d11302 0x168433e89cc80cb))) (q (q (w 0x1c2c4e085d7156a 0x271439b86f7191a 0x6fc14786a10d5a 0x296444b82b9057a) (w 0x20b456a87e9148e 0xd2426488311056 0x14ac2b788ed01f2 0x26e42c886f50a52)) (q (w 0x1942aa8c9b0896 0xdc41b5836f06da 0x224c2c489d11302 0x274430e870a80cb) (w 0x32fc4cb43e58b12 0x16244e883e505c6 0x2f5a1f2c0651292 0x16e442d8af509da)))))))) (q (q (q (q (q (q (q (w 0xdc41b683db0bc6 0x198c37c89b90dc2 0x2752294c6f7138a 0x25942c885c10a62) (w 0x14a44d882e108e2 0x2524449845d1302 0x27441f286e100ca 0xb8c66c43e58b12)) (q (w 0xf944e6887d0a62 0x274403289491126 0x19644984290b12 0x37c4b28c9313a9) (w 0x27440328511136a 0x8a459a43e58b12 0x24439582170d7e 0x1a3c34c8253158e))) (q (q (w 0x24541f1864b0c1e 0x1b6c4e08a4f1392 0x37c4b283e517fe 0x1bd4644882d165a) (w 0x14544dc89b51362 0x19426f850b0a22 0xdbc1b6858913a2 0x1d1c4de40659302)) (q (w 0xc3415543e380ca 0x273430d870a87cb 0x14a628686f907c6 0x1c2c3da86f71389) (w 0x186c03289bd1302 0xf8c4e685291372 0x14ae0328ca28a53 0xb7c4da80df12c9)))) (q (q (q (w 0x14ac4cb85290a26 0x14ae06f8c968a53 0x325441887e9191d 0x260403289bd0dea) (w 0x1bdc36f870a8b13 0x16244a48cd3138a 0x32544168a5907c2 0x13ec4c084b70dea)) (q (w 0x1944de85291362 0x26d406f880e87c3 0x26f41f089b915c6 0xab455a458980ca) (w 0xdb403385890bae 0xf8c4e6898106d6 0x26f429489b109f6 0x2b8c4dc42ad80ca))) (q (q (w 0xab44a4861d07c2 0x26d21f0c3e3139a 0xab44a483e10a56 0x27440328c9c855b) (w 0x11343484065855a 0xe5c1fd42ad8d32 0xefc239861107c3 0x14a6338869087c7)) (q (w 0x134a295c1db0c4d 0x128c26b458987aa 0x170636285ac8b23 0x16b233ec2530cf1) (w 0x1b1436fc5b1196e 0x203e24384048f6b 0x131243ec8790e09 0xdbc1b6870516f6))))) (q (q (q (q (w 0x1c0416748938dce 0x15ee290857a914f 0xff243eca4710f9 0x1d5452048ed80da) (w 0xea24a4ca3d135a 0x26061fd881b085e 0x205a4d8ca5b057d 0x27dc008800b002a)) (q (w 0x135c1e88abe9383 0xf624e2c6fd09aa 0xfec2028451008e 0x173c37e83d2939b) (w 0x1bf461d4a4f8b9a 0x212637f8848955b 0x2ad61a183471519 0xe8a55fc5110e15))) (q (q (w 0x16bc0168bd7885a 0xb40d94bdd8b5a 0x8be2d6822f17f3 0xccc4634bff8b5e) (w 0x1a8434d82bc9877 0xbee17d812498d7 0x323e238847b0021 0xaf2649c6d30e09)) (q (w 0x3d437a8c9594b6 0x27e264bca4d14a2 0x35c06f88dd0a96 0x28cc00584609937) (w 0x1afc196872a88c3 0xafc01f84c4993b 0x220443b87e9149a 0x10ec1dd4ca381f6)))) (q (q (q (w 0x32c6377890a9953 0x17144e54cb585aa 0x186c49b826f1566 0x17160c0817f0bae) (w 0xeac49b88071139 0x16f44dd826d00aa 0xfbc52c89cb03ce 0x24b455985df0fca)) (q (w 0x32d42e2870b0dee 0x60c0be818102fe 0xb5448582df121e 0x290a2e2c2e11206) (w 0x1f9c56a88078aba 0x248437a80f5057e 0x144c2868925123a 0x242c2e284df0a2a))) (q (q (w 0x17160c0817f05aa 0x1b640be818107c9 0x1bc41d785bc87cb 0x30a244ec18302fe) (w 0x24ea614c17d02fe 0x14143ca4cb58e72 0x32de1c085a48f2b 0x32ee16a87451275)) (q (w 0x24fa65fc7431249 0x7445b84cc78e72 0x334e2d2892896e3 0x32ee65d82d1121d) (w 0x1f9466bca590b75 0x246430d893699b3 0x16ec44e866319c3 0x338e2eb818302fe)))))) (q (q (q (q (q (w 0x1c14673cc8b057d 0x5ea67ec18102fe 0x5ee0058011002a 0x22f235ac6b503cd) (w 0x14f448e854501b2 0x24b4379880699ff 0x3d467f892509d2 0x32e2680ccbb1216)) (q (w 0x34163858d038d76 0x2b54680891d0a26 0x5fc07a82bf0fce 0x24a449686f30302) (w 0x171665d890b0b8a 0x2484678c6f919e1 0x19c35a45c58b8a 0x24b42e289190bd6))) (q (q (w 0x243c0be818102fe 0x242c170890305be 0x2c1d145c59976 0x153433685390b5a) (w 0x36449b88bd0c96 0x1f941f78c1b0bf6 0x249463e859b1262 0x2464033891d19fe)) (q (w 0x34060d68b348d6b 0x2b8c28686b51565 0x6040bf8921006e 0xb8448182df121e) (w 0x32ec4858cff124a 0x1ad62e286f70e16 0x246428988071239 0x1e6456a811300ce)))) (q (q (q (w 0x1bd407a82bf0fce 0x1bdc38584df0d6a 0xb7c48781610b8a 0x32ec485818102fe) (w 0xb844818cff124a 0x182c671892c8b8b 0x29640f380671232 0x3d415f87e507de)) (q (w 0x240c0be818102fe 0x1bd42e285d705c2 0x24da35accbb1216 0x243c034860f0ebe) (w 0x240c2e286b505be 0x1a667f892505c2 0x1a449d8cff197d 0x12742828cb880d3))) (q (q (w 0x1ad665d8cb08b8b 0x170e0c0817f0b85 0x272c033826f19c1 0x170c3d881e704df) (w 0x5fc285870b0bae 0x1be465d890b02fa 0xb7c48782e11206 0x170c3ab89248b87)) (q (w 0x1a449f82df121e 0x1b5c24887d48b87 0x24a23afc1830302 0x17ac2ef89191972) (w 0x1545448918900f 0x16f460d889d0756 0x24b43a48937100e 0x144455f86bb0dee))))) (q (q (q (q (w 0x60c386875f123a 0xb844818069127e 0xfbc3f082df121e 0x3d415f87e514b2) (w 0x242c35a85c31242 0x1d7e0c0817f1976 0x1d7c2eb826f1835 0x3d415f87e507de)) (q (w 0xb8416f8903121e 0x32ec485818102fe 0x9be2e189210d6a 0x249416f874b121d) (w 0x1a4663426f84de 0x1372034c26f1276 0x18f45d0426f81ce 0x112452745c39252))) (q (q (w 0x1d3c49246b58b9e 0x168c320838a8ebf 0x60c0be80010b4a 0x603489070db2) (w 0x1734403c45107a5 0x1a41f28906913b 0x241c36c85c2949f 0x143c3af45c380d2)) (q (w 0x2a26494875f9972 0x291c48e87f50002 0x6040c187d5091e 0x1a448386d91232) (w 0x1d7e247875e8003 0x24c42a4853702f5 0x17cc544891882f7 0x461547f58bfa)))) (q (q (q (w 0x7fc0fe875f0b86 0x272c6148919148e 0x22043dc81e700c2 0x24ec3fa84ef0e0a) (w 0x1b643ea848f05b2 0x6040c18069120e 0x240c0be817f123a 0x2a44527890f05ae)) (q (w 0x3d42778cfc8003 0x32e41bd8cd283fb 0x60c0be8513096a 0x30a4171890283ff) (w 0x7f449d81ff1232 0xafc3f283ef0db2 0x5fc034890701ea 0xb8c65a41fd8302))) (q (q (w 0x31f4336817a83ff 0x24dc37b8abf124a 0x17ec494893b125a 0x240c2fa85fd0bd6) (w 0x24b20bdc5d703fe 0x32e449485df155e 0x175c3fa893b0a26 0x170c0ff89028b87)) (q (w 0x22f40fe817b1232 0x243c000890b01ae 0x6043ea848f149e 0x1a448386d90306) (w 0x1c345238a91123a 0x5ee16c8cb48003 0x175c30d8c291231 0x1d544928937157e))))))) (q (q (q (q (q (w 0xb6c37d89030eae 0x5ec48787511276 0x5ee00087b3123a 0x5fc0bd8ccf1215) (w 0x600087e10302 0x241a0bdc7531249 0x1c2a0bfc06901be 0x5fc00041838a2a)) (q (w 0x7f62a588bc8003 0x2474034890701ae 0x40ffc93f02fe 0x170e2598c748003) (w 0x23afc6ff16e1 0xfbc61440018dda 0xc2c0fe47f58fb6 0x1fd41f282ab127e))) (q (q (w 0x186c49489190dba 0x60457185d70c1e 0x2474034890702fa 0x5f6000892102fe) (w 0x5f4481861d15c5 0x4490817f123a 0x5f4171890e82fb 0x16a41bd84b482fb)) (q (w 0x24a448c80670dba 0x2b8c2eb860f0c36 0x5fc48e849d0a0e 0x1a4483817d1206) (w 0x24fa000c0011242 0x22f42a5853f02f6 0x24dc034890701ae 0x5fc48e40018002)))) (q (q (q (w 0x113433c40018002 0x2dca034c6910d32 0xb41d1417b891a 0x16bc2d6854d02fb) (w 0x1944240869882ff 0x4d609a85bc8303 0x60ff80011969 0x324091871f0d95)) (q (w 0xdc42cc40c98ed2 0x7f621b8bc68247 0x33e20ffc49d1989 0x143c438430b8a12) (w 0xf962ed8baa86e3 0x73a2ccc5db1879 0x1b9c61f41cf8dee 0x1fd63678bd88b53))) (q (q (w 0x3232438c6f91505 0x14141f148bd8dee 0x240e2f289ba87c7 0x301a483c5db1841) (w 0x1bd464446838d06 0x243e2fa8bec9217 0x30723b9c6db0ee5 0x1bc45a649198dae)) (q (w 0x248637a8ca2923b 0x26c2492c5df18dd 0x59c4e149298dea 0x4ae0b2812a925b) (w 0x173e2e786b90ba5 0x243a2e9c5df18d1 0xcb4496490f89ee 0x17a42f98a1c925b))))) (q (q (q (q (w 0x65436e85a49263 0x3545f149378b2e 0x54221493b8002 0x24fe5c08c4c8887) (w 0x1b942ed887d126d 0x26c653e8afc90fb 0xbac05d803b0fb9 0xafc0f282ab0482)) (q (w 0x1fa43dc877915a2 0x40df86f30522 0x79410e82aa8fbb 0xa443dc87790fba) (w 0x9240f247dd837e 0x1bcc2ef8c1f0496 0x1db2124c5d3037e 0xafc00f803b0176))) (q (q (w 0x1ec45238a510b4a 0x19414886dd0f66 0x65437985970566 0x7e00081bf0bbe) (w 0xacc03280190fb9 0x1c3c24a87ea8177 0x19fc324876d0716 0x244c00d83dd0846)) (q (w 0x2ec42885a50b46 0x7c0f381e5006a 0x1f0c3b587f910be 0x77415980650dba) (w 0x1bcc0df85df0b7a 0x65414882490b2e 0x192600085d30c5a 0x126e38b849b0fd5)))) (q (q (q (w 0x1c441c589990fd5 0x108c4098c050fe2 0x124c4c147dd8002 0x1c5c24d87eb0ec2) (w 0x19fc10f86490fba 0x16942d183dd0846 0x19436e80bb10a2 0x174c31681dd0566)) (q (w 0x16f40f3803503ca 0x165c37981bf0bbe 0x2b2c25640bb8002 0xf7624884e10702) (w 0x1a621c6c0010719 0xafa249c6530506 0x1514463449b837e 0x1c5e4d0867f81b2))) (w 0x2fa43eec66d039d 0xafc0df8539134a 0x1fae2a6828f0d8e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,1002839641639843438053548269609),(17,515044718053547161499015979150),(27,1026920227353051177),(29,108203214755541699262603271),(32,129659876868988179732037639),(50,1491011),(52,8892393620598848618670),(59,125357748953220),(61,126035128835749417312296977),(65,8412688192243150422148),(66,40878385809486463042676092985440387230),(71,3189150858733221330172583010611119795462086660),(72,1139543212245352635),(75,38884340957047103400135936313234882695),(84,42041724006838508032711102438137127057),(93,59488956659663841706005026728650768388),(94,72846304000439192561197192),(100,5111776354931606614421562975297691),(102,124828933210833736237334566),(114,207993875794582049011930284036),(136,31133566412661804285370376),(141,17613853160286055090968586459025743899),(142,1080973874617393224),(145,224307217989731),(149,40047739996674689580400780551530881159),(154,59487456041162078251922751362305900582),(156,84930876043463644256976904),(157,626473226634512921529914081442),(166,14093843957549575422003),(189,72846082639510304825008273),(190,954875284611965093),(191,626468995062080380995206971549),(192,9335137996365679403184),(193,1121531562716569801),(207,10773389459995748507652),(208,3456759802112509794809503356636015011421011972),(209,10773348927599370608644),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(227,10846928735012546469894),(228,10847144907794660253702),(229,10847144912193109417990),(231,9187550532977523703905),(235,819750800968704134),(236,1035923583082487942),(238,13208332683068297371689),(254,138554573168781),(255,1121518367436087446),(258,14794766160564486242338),(275,126034501461787381667758092),(279,584377824689863841435209760933),(291,11437512780695877312527),(292,886396201694677381888801579044),(305,579421832775745762476176982148),(311,9076798001593970114583),(319,8633945523490613641361),(332,14905230450026009223186),(338,837769598330101906),(342,1085497268139319472),(346,1121501872478748726),(347,1337617469988323336),(348,1396149973036613654),(352,1121513960731312182),(353,2231322579063310946018978504687638),(377,126035017979635242799349786),(381,981889732597473426),(383,131957435981998),(389,1013428127148531847),(393,309521885896220999687650746397),(395,8633945525140149616802),(396,8633945525139679756445),(401,963886880570155060),(410,9335106447525364908189),(412,1135011022027219100),(414,8560320698775009263749),(418,1040453574143418569),(426,549703412597448901392638066830),(429,257518126310462718574569111560),(436,80273342496835),(440,8892362091552025682056),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(453,11953868503918762827780),(454,247610980104290664207699984388),(455,11953940565911115702276),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404100),(468,1026937276964839556),(476,12027664488512367419398),(477,12027736546106405347334),(478,15053002578593220976646),(483,8191327264457543311495),(489,963883583378350214),(490,1035941177416278150),(491,1035945575462789254),(492,1035945575865442438),(494,287233524912152366926663327752),(496,70126147119328882568274118),(497,8892362086054467592393),(498,13208413748962578186278),(503,3481897),(504,999917878961037335),(516,9150670547930928717944),(517,108202698242201285109932073),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,986377388634980484),(525,119860593524899),(530,1080990366486618164),(543,108203214755541699263078479),(545,8634058124478226407589),(547,886400735277397600364078424134),(560,1080983771162443888),(562,70730573144651400432124101),(563,1540278907021320247),(566,105565330874422),(575,1080980465311711297),(578,579424855201029313284707827912),(585,9335137996364538290321),(589,93696104915636158038614038),(596,981902380739747986),(599,138552692973652),(608,12617996333166656798742),(611,15237433991633413128214),(618,999917878962077846),(621,1013428127551529110),(632,7822320306140880773172),(655,15385134048311459332122),(660,8892393620597305114799),(661,9150634525732254580777),(679,2941239),(684,3246874675845255127048),(688,26598655675505854201905160),(689,16107700321),(701,123160269275294),(704,89464348038150891455676424),(708,4990042282019735149658621567631494),(712,9076798003793396162710),(716,13208413752811003355174),(718,15436906723),(724,1693419987324821589),(736,1062977070777917636),(737,9187541525228378857685),(738,125908511531209),(739,138550679707702),(743,1071984270166769830),(745,13208364209366676987945),(748,107598678099293235598630948),(791,13134604256868827963460),(803,13429734148748914294828),(804,886396201694690895436865437737),(813,1080994217999302828),(814,1135039063399170220),(815,1135037413527748780),(821,13503521126143398363182),(826,131957436235950),(827,131957436039342),(828,131407076245678),(830,131407076245681),(831,1139534413668458560),(833,37480722203630075017445425),(851,217903744076384856869003640854),(858,589329584920792349826102902918),(879,70126147164355531113824388),(907,1139516265284149312),(911,138555311210682),(921,8892384591956164354210),(941,138554572218433),(943,8781695141208258961583),(944,14351864145614343290884),(945,1135044007576961088),(946,14499438098204019703812),(947,9076811516241478590614),(948,1108009767241474203),(949,14352044302795457003554),(950,14942159955973048942596),(951,15089733908562725355524),(952,945855437886111891),(953,126034501659974905216278596),(954,255044061096568090691153240086),(955,89464237222577360865640456),(956,3547445),(957,15237542059880044871702),(958,14499618255385133416482),(960,9076798001593969074199),(962,136349911810133),(963,131955623206996),(964,16913399905),(965,3514641),(966,3547409),(967,299617157098853705928763686920),(970,118211795820677),(972,3514649),(973,3547417),(974,74356907868128919269482655),(975,136353670201464),(976,3514655),(979,3252517),(981,3350821),(986,70126147096801536703266948),(988,3547433),(989,14757656497436332810258),(990,12433582936723997425730),(991,138551351017569),(992,103366643851428),(993,14905446625006743552034),(994,15089914065743839068194),(995,14942340130748496445506),(996,2271892338242268744948661323317264),(1000,3350833),(1001,15237560095721782919194),(1002,126035018231867610875183154),(1004,2531625),(1006,75264524646616316440600673),(1007,93998336303003415255498774),(1009,3137847),(1012,3547447),(1013,231992652648572054049963861851571576557624131448021014),(1015,80273342496875),(1016,3252549),(1017,123156577525800),(1018,13872496534515737878569),(1019,609136625549358428175966994566),(1023,756685010740740136),(1027,1076477972109123718),(1028,310369422497376567715888654382149180506120),(1029,2941257),(1031,72846340934460285912645768),(1032,1026900988382969956),(1033,14610298737421724516418),(1034,900800198816596040),(1035,954843394345042004),(1036,864771401797632064),(1037,8560262142083443769477),(1040,138551350796352),(1042,16108052605),(1044,10330573028283878998023),(1047,17282053251296826546188019068156821526),(1050,1134987379439861884),(1051,1080944183911415920),(1052,963850593599782998),(1053,574473094970082798742581878982),(1054,1080969466973855761),(1055,3514721),(1056,819735405523927094),(1058,1035908187637710950),(1060,9224412492627606724791),(1061,8892344072205848141984),(1062,3481957),(1063,16912769137),(1065,103367511432038389325045782),(1067,1121525515468800072),(1068,108505446165401113207676950),(1074,1008886589873487968),(1075,8892199942722308792465),(1076,810728206269186100),(1077,124826092412252981700476978),(1078,657604719426961424),(1079,1026930674324283433),(1080,9187491976835109216406),(1081,1026915284316102793),(1082,1117012568181407864),(1085,1013428677374115935),(1086,299616552156315041901262053417),(1089,126034796825896133218549796),(1090,8560329705973257527462),(1092,3416445),(1093,12654997893409333985302),(1094,74357239914028594649227462),(1096,138554572800097),(1097,36574286156390378748010518),(1098,8302039248048467902494),(1102,4990047236500344315685013342699654),(1103,72846082639502610793832584),(1107,7932955736241568268438),(1108,954873080286224471),(1118,9224493560170953719986),(1124,1135039063399170237),(1125,125358553636981),(1142,65289669010057028514750597),(1143,711649014467035166),(1153,13208377720165559099433),(1155,4464598511229095051300),(1157,12617969311018801217591),(1159,12101519022650443767849),(1163,31240913386210107012432263249245265173528812208132),(1164,126035128849273411341033549),(1165,12618117933655130808342),(1166,1022571721747150195846537592854),(1168,113944505517494023846510599),(1170,287233222680611878381157646344),(1172,846844682090604492249092112406),(1174,5132029043999939549621778342191249),(1176,1035953266741813289),(1178,138553766912117),(1179,107598235332395619655786537),(1181,222655534047238),(1183,1035937876733272169),(1188,1135043461646909560),(1189,8412616116501197168692),(1203,9298185943824139755625),(1216,586853704731496090487578239174),(1228,2150145892881844370974053398265860),(1240,15385039469420347015241),(1241,14647012062339642089476),(1243,1396198901773951014),(1247,1080969475899793462),(1248,981901280825409620),(1250,69823657410009289765077124),(1251,1616826354777767958),(1254,591805464962424588981524570308),(1255,968371787091099795),(1257,1116972980930379896),(1259,968373436358566035),(1313,103367511432038939215175702),(1314,779213455983091866),(1315,3416421),(1316,28413003779752411122548744),(1317,579423947990079194407487381654),(1318,3383639),(1320,3383607),(1321,16913490106),(1322,1044961022799618212),(1323,292182262238213492791027351569),(1324,3481959),(1325,12617996333166656643094),(1326,11437373172956055117855),(1327,846776247694729353),(1328,6936696435076882391180),(1329,972894631594893445),(1330,8744567407048492089396),(1331,1481732658064179208),(1332,1139548160517480629),(1333,9297884160865784561694),(1334,8633945526239057166495),(1335,108203214782563847118823494),(1336,8006697641899207491636),(1337,8006751685094735937600),(1338,9150310206077084893214),(1339,1117002666804453463),(1340,2941271),(1341,107598678058756989319151652),(1342,3416405),(1343,9335137996365948010692),(1344,8523368657784919367830),(1346,8191327264457543114887),(1347,8412724170455587283040),(1349,139104060145843),(1350,2150158270771006118241827568320546),(1351,138555109081185),(1352,3416373),(1353,3514709),(1354,8302007728899599098006),(1355,3383655),(1356,9335137999664684245200),(1357,131956428709984),(1358,131954281226304),(1359,819741999438938135),(1360,131954281611304),(1361,123158188204128),(1362,131407076188334),(1363,8892402627796627202245),(1364,70730462455180858096132256),(1365,10920927395334150496294),(1366,1040449725718405270),(1367,136904768807128),(1368,13171443669380897226788),(1369,1396151622304153638),(1370,2150158270771006118244576951369762),(1371,8560320698775009566884),(1372,9076816018191502762162),(1373,8707908163813707849909),(1374,1121531562716471497),(1375,1121531562716569813),(1376,2150158270771006118228631549427716),(1377,14610298719827390726178),(1378,623994323983129723818510745796),(1379,9335106447525834768546),(1380,11363716799950899028004),(1382,9335097462319832735940),(1383,26598766355970296459288584),(1384,11437512784544503603238),(1385,6896603643066257807943362297897042),(1386,3514711),(1387,2810167),(1388,131954817900616),(1389,9335160511064878760114),(1390,8412616123095850721344),(1391,869299193499615293),(1392,1085498367650955437),(1393,136904768676053),(1394,11474298200596664598550),(1395,623994626362167588914137268428),(1396,11437512780696078565398),(1397,100067437764742),(1398,12654997889560707645462),(1399,963862685744357416),(1400,9224480046622218576019),(1401,7748434239113395355795),(1402,3514697),(1403,118761685950660),(1404,138548935098421),(1405,1085498367650144305),(1406,12544240882069076066377),(1407,98966516178996),(1408,14647012050793696116740),(1409,72845455265533977341075596),(1410,623994626362167588914137006252),(1411,8523404687681584226503),(1412,99135643847059385736527913),(1413,67102393593621030745907350),(1414,10330573020586693541905),(1415,117658348167263),(1416,9076816018191838306482),(1417,8412616116498780954676),(1418,10920940906132697063462),(1419,11437512804885938495526),(1420,99135754527523827993837609),(1421,131953475846229),(1422,10920981438529343397926),(1423,109961632456776),(1424,107900466719729889510457352),(1425,109964048474184),(1426,2924841),(1427,105563585945664),(1428,105565196656692),(1429,2793753),(1430,3481929),(1431,131953475952692),(1432,12080873557),(1433,963857187447693335),(1434,9335097462319832473764),(1435,1396149973036613663),(1436,1121506264082874432),(1437,138550545711189),(1438,1540287703248609311),(1439,1135044007442743360),(1440,170427993604127),(1441,105564391350312),(1442,105563586043937),(1443,100067638419510),(1444,131953475723316),(1445,131954281029696),(1447,131953610170422),(1448,116561118240852),(1449,100066027806774),(1450,138555109081201),(1451,41210733388109899868707539066578862216),(1452,136355548995704),(1453,1121523316177813670),(1454,1076465326785740958),(1455,123709488275652),(1456,9076811514592278274246),(1457,972895730301067411),(1458,9150553435095270719608),(1459,109960826789897),(1460,869298644079460476),(1461,8892344075504450134176),(1462,13208332683068834390054),(1463,103669226351078687398985736),(1465,8302007728900270194847),(1466,9187528003976283455560),(1467,131955623436372),(1468,1135024764445753439),(1469,3088727),(1470,107599010100150317097787465),(1471,75564874335441879278280861),(1473,138552693170293),(1474,1139548160853319868),(1475,15772123260),(1476,138552693170260),(1477,138551887863880),(1478,138553766912100),(1479,138553901129830),(1480,138550679904310),(1481,99136086640982995342229521),(1482,8892402626148500578480),(1483,8892371099301170454694),(1484,8892371100950437871782),(1485,812120101089506725772176728081),(1486,16913358969),(1487,17282053251296826546201529867038933014),(1489,136352327770232),(1490,138551350992960),(1491,108203214782563847118823462),(1492,9076816013242291151026),(1494,3246919721187780321288),(1495,16912769145),(1496,8892375604550803497161),(1497,138550545686580),(1498,9335106449725394895010),(1499,9076870068535266418886),(1500,846786653983331405525146026057),(1501,136352864411737),(1502,1080973869852729385),(1503,1130533264211607716),(1504,9298185943824139460677),(1505,125355601207437),(1506,1260140484443277427039725808427555305501638662),(1508,1067478469435760772),(1509,93696104915636158038458375),(1510,3456759802610970293228846808983953707645419524),(1511,1116998822607650870),(1512,11437512784544503349267),(1513,1396180759832092691),(1514,11437512796089845473302),(1515,116561655931012),(1517,886400735277397602011667947561),(1518,8707908163813708038344),(1519,7674638256168252850309),(1520,8302007728900203421856),(1522,8302007724501753921695),(1523,1035950524204638342),(1524,981897982156210240),(1525,138549740380200),(1527,93696104699460626541625351),(1528,136350716665896),(1529,10330573038179483648022),(1530,11437512784544503578655),(1531,105564391579688),(1532,887308094182588581),(1533,869298093987987519),(1534,9150553421901131186296),(1535,71335183677961894706446504),(1536,9150449855054633828516),(1537,10920940888539839660037),(1538,307042983687519092713074475052),(1540,138549739921448),(1541,25390246441303525124358150),(1542,1026929028479910053),(1543,103366240133157),(1544,812120101569158107083049582600),(1545,8892375604549595537584),(1546,91884819155575961547014160),(1547,1139542110049312935),(1548,1396146124343336982),(1551,108203214755541699464142895),(1553,869298644079050780),(1554,1008923975550230568),(1555,107598678076773038438522948),(1558,107602773289988398068310052),(1559,99135754527527676485877801),(1560,108312969494662),(1561,76473450488747290592059524),(1562,125354795368533),(1563,8634103167071704154212),(1564,10920940921525859852293),(1565,9334917296341484306460),(1568,107603142224867673168977988),(1569,138551350992993),(1570,123156577591336),(1571,72845418376549429549342860),(1572,8892371093253319286929),(1573,959345893788844048),(1575,8892375604550803300525),(1576,12064648055249806393410),(1577,122105418783587037975224354),(1578,74357830281905344559374511),(1579,981902380337037398),(1580,8855193826645483528232),(1581,7969961829224622252167),(1582,12544308437712955416644),(1583,1139547058992291960),(1584,14462598659849064669190),(1585,846786653651258485350775316511),(1586,16644571233),(1587,1950107019310710792),(1589,1396180210076278806),(1590,84930876147055783683063816),(1592,1062977070912282788),(1593,124825944730198607066185750),(1594,1121526065091354820),(1595,9076770979996407218326),(1596,103366958029716727928627222),(1597,1085498363892047953),(1598,1121527164602982497),(1599,103669742931986839857840166),(1600,1035925232349929606),(1601,8892393620598513279152),(1602,8892344075504450085024),(1603,8892344075504382976160),(1605,3088695),(1606,9224480049372071608498),(1607,8634089656273023344775),(1608,1121531562515169481),(1609,13872496543862660726837),(1610,6937351642940008283642415571984406),(1611,15237433991633413062711),(1612,10330573038178879586321),(1613,139104327958581),(1614,1139540463332106397),(1615,1031443076219478163),(1616,9335079445721360408708),(1618,74357719601440902302261449),(1619,70126220906302428560302276),(1620,12027736547755672788998),(1621,74357129229057803783684231),(1622,93998484012079937745469490),(1623,8043649714781443809426),(1625,8523368657784919343254),(1627,881448370657337264749968695332),(1628,1031443076219551945),(1630,579426064126848921315872669829),(1632,8302034751047723122833),(1633,9076770979996205965462),(1636,113643491687329513744179241),(1637,1396180759362314271),(1638,136904701575369),(1640,118761551708365),(1642,1130525566757953671),(1643,128452722261108885795127334),(1644,93998336402091954316001318),(1645,238047958712351),(1646,136905372786904),(1647,136904701681880),(1650,9076798002144061571207),(1651,13909376486572957155350),(1652,8191327264457945768071),(1653,1121518367436087431),(1654,136904768684247),(1655,2393557084698662332589892580884502),(1656,136904768676041),(1657,136904768757975),(1658,9335137996365948010660),(1659,574473397570472581674774593668),(1661,13872496542763149099063),(1664,9335097462319832539309),(1665,1112515016539152585),(1666,9187523509729485299913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b41ff8ae110e5 0x16ba3fcc473160e 0x217e3258b850d7e 0x1c2c35f850d02fd) (w 0xdc37c864b170a 0xb844a38333133e 0x21ce2a289a10a96 0x5fc33883f70d1d)) (q (w 0x1afc10b870b0b5a 0x2445c281ad0d6e 0x2692489c3330c96 0x1a3c3fc86610ba6) (w 0x251c35b87250e16 0x1b2a4c1c4731346 0x1c1c3fc89bb8b3a 0x1c0128cbd0952))) (q (q (w 0x260c3958653036e 0x2bf4256899b06f6 0xac448989a30db6 0x1fa453e8a590fd6) (w 0x290c418882b105a 0x157424886f501ea 0x26a44888873096e 0x25fc17089470666)) (q (w 0x152c4ce84f305aa 0x15345f485451342 0x3d43ba47078a72 0x269401b899b0aba) (w 0x1c1c302860f0c36 0xb544a3897f09e6 0x152c4d0899d05c2 0x267459384f38a8a)))) (q (q (q (w 0xdc29e89a08e0f 0x292407a82b48fd7 0x14f44d08b450aba 0x1c1c3f583af09e6) (w 0x19c30289a50c1e 0x18744a3861b1336 0x266c38387eb09da 0x1874307861b128e)) (q (w 0x151c29a8be8856b 0x24a40dc85cf0cda 0xeac3c88a51149a 0x1dd45248113134a) (w 0x15742798b4500ce 0x3d429e89a109d2 0xb544bf8ae3133e 0x29344944707856a))) (q (q (w 0x1ca415847eb94a2 0x124c3478cb9036e 0x18420188a508a2 0x1fac3c8811300aa) (w 0x298c4d28473037e 0x1aec35e86f717d2 0x29cc38585470a6a 0x1c0c4a387071336)) (q (w 0x15742798b450956 0x3d429e89a109d2 0xb544bf8ae3133e 0x267215ac2e1056a) (w 0x13cc46382b501b2 0x168c12f8c7a856b 0x2cb442681eb07d2 0xbb415d44f387de))))) (q (q (q (q (w 0x2c5c2dd470785d6 0x21ce12182410ff3 0x254a2dcc3af0b71 0x244e4c58a110ba6) (w 0x28fa2dcc5970b71 0x130a494c7410e72 0x288461b49838aba 0x272e07584c29387)) (q (w 0x12fc07583b51581 0x1312527c00118f2 0xafa541c6f1075e 0x68a544c0f7052e) (w 0x1fac43b4ac18436 0x2b2e27780f50fea 0x2b8648d8b7b0b51 0x28ba58bc73d1419))) (q (q (w 0x1d6451f4b458e7a 0x1ba44c447598e72 0x1bd45054b4d8dce 0x286a5a6cb4d1326) (w 0x11c26a4b718e72 0xf145b04b7b8086 0x3e415c4b818dfa 0xe644764ba18692)) (q (w 0x2eae0b6813e91db 0x2a325e3c8010775 0x2f6600085650ad2 0x2f8e07781530225) (w 0x46a047c001011d 0x45e2411b8002 0x1d860008760978b 0x1d92001c0010005)))) (q (q (q (w 0x44cc47658002 0x1dbe000876e9333 0x1db2580c0011601 0x43e1476d8002) (w 0x1f1600087c48f87 0x1daa561c0011585 0x43be476b8002 0x81600082048efb)) (q (w 0x314a546c0011519 0x43e44bed8002 0x39600080e48f93 0x26ca603c0011815) (w 0x45e649b38002 0x245e0008916979b 0x722000c0011569 0x25420e4c76d0f5e))) (q (q (w 0x1a4a3d7ca01032a 0x285a349c2330452 0x219255ac7490e96 0x285400a800b0022) (w 0x306e3b7840c9817 0x16ea60ec17106cd 0x2a5c15f8c218d62 0x220443b87e91853)) (q (w 0x1c0408084d69857 0x192c34c4c37894a 0x30fe06f89d8987b 0x31360a881571175) (w 0x314e27f84f713f5 0x37c634c0d7119d 0x2c8659085a098df 0x135263dc4e51485)))))) (q (q (q (q (q (w 0xd9a644c9c507aa 0x19aa116c237045a 0x13d44f64ca38486 0x306a454c8a913b6) (w 0x1b1c1814cb186fa 0x1cec51d46c78d7e 0x1bd407a82bc996b 0x3bc2614cbb8522)) (q (w 0x2e7265ec6ed0ad6 0x2e7631986390e56 0x18e43954cbf946e 0x6540f54cc58c66) (w 0x173402985ca998f 0x28da667c6370c6a 0x6fc5684cd38e82 0x338e3a38c0a99c3))) (q (q (w 0x32d259bc1bf166d 0xb7c5fc4cb5998a 0x83430785ad0b5e 0x25da67cc6370c66) (w 0x1b343698a3b14d2 0x44a534c6330c72 0xd8465f4cfd82a2 0x162267cccf9197f)) (q (w 0x162637c8ceb093a 0x20965108cf91049 0x209451d83611989 0x33e60df8aca904b) (w 0x2e7267fc1bf03d1 0xc243e14b9d86c2 0x168c00f8249044a 0x2a445238a970556)))) (q (q (q (w 0x6540f287b30f62 0x6fc1488a3b0dba 0xb7c4c78cc512ee 0x18a412f82d906c2) (w 0x256441285df0b2e 0xd0c1128648803f 0x1bac1488ce10556 0x1ec454b8a511522)) (q (w 0x6543d98a470b46 0x168a124c5df0b2e 0x7c51b48259562 0x2da4662401f973a) (w 0x792558c2111476 0xb8c6694b698492 0x7e00f82851466 0x18e424e87010d95))) (q (q (w 0xb6457546398c6e 0x28cc1b08cb4973b 0x32d600f8a290c0a 0xa440f587d90555) (w 0x2e723ecc6dd032a 0x18d465a85cd199e 0x7c51486f70c6e 0x2e7607a87ea803f)) (q (w 0x7a265ac0f50981 0x14fc46d4cd380c2 0x2f1a683c11302ae 0x1d0c51b4bc78ede) (w 0x7e00f8cbe9a13 0x32fe2d78bf90b59 0x342e31b8633041a 0x26a2686c0f70985))))) (q (q (q (q (w 0x1a3a687c01f0e8a 0x73c50a8d11891a 0x344e31b86330c6a 0x3456028804d06a9) (w 0xa3431986351a21 0x7c108820d0516 0x34443ae8a149a23 0xa2c1468d13146e)) (q (w 0x84400f89a9041a 0x344e3a28a369a23 0x8341468d110c0a 0x344600f89a90422) (w 0xc36182830d170d 0x2e1e00f874b1351 0x2f544854d17942a 0x22043f480f517ab))) (q (q (w 0xf4a68cc877149a 0x173268dc50b0a2a 0x28dc37b860d03de 0x344431b86351a1e) (w 0x347604580ae9a23 0x12f61f284bd0571 0x88611082250b45 0xcda68fc74b1429)) (q (w 0x28ec1708cc50a8a 0x8343a5873f142a 0x28dc00f89a9042a 0x1b745b442159a1e) (w 0x2da62ef81bf032a 0x18d4347848d1a3d 0x834146828b0c66 0x85400f89a90422)))) (q (q (q (w 0xee43b78800842b 0x347e1c089369a1f 0x1fa40df84bd19f1 0x12f643b8a971102) (w 0x34860a980ef1491 0xe141bf8667122d 0x12fc2d285b9092e 0x1ec44168a47152e)) (q (w 0x6540f584f30f66 0xb544bb80670dba 0x97c4e486290c6a 0x165c4ac86eb0bae) (w 0x215c1d7860f1442 0x7c106828d0cf6 0x344451482150422 0x97c033811089e7))) (q (q (w 0x23ea314cd111452 0x15542b5859302da 0x18a44c784ed09e6 0x1a3414589590e12) (w 0x215c1d7860f1442 0x7c106828d0cf6 0x344451482150422 0xa3c155428b9a2e)) (q (w 0x347c4fb830d0c72 0x7ac3d98a91148e 0x2da436e8195131e 0x175c6888a2904be) (w 0xa2c503860f1442 0x215c4ac80671352 0x7c106828d0cf6 0x2a52186c2150422))))))) (q (q (q (q (q (q (w 0x2cdc15c88fb01ce 0x7a41d587b114a2 0x263c0df83410222 0x19c186897705aa) (w 0x281c5c38a150a16 0x183c42b8a210516 0x8344ac828d0cf6 0x7c4d4825f0422)) (q (w 0x8542eb8d111452 0xa2e3a48a32841b 0x7c4d4820d0c3a 0x19c0f5420d842a) (w 0x26a41068d12842b 0x1a44145401f803e 0x26a43198635003e 0x333c0eb420d85b2))) (q (q (w 0x236a145c6f70b9a 0x2ac4196897701ae 0x26a2146ca3b198a 0x28cc146830d8e92) (w 0x18cc31a801f0d22 0x84431a828a851b 0x2a5c2e942118c6e 0x17644128681108e)) (q (w 0x28840ca863d0b2e 0x28a40df85e51a16 0x25dc4ac86d90422 0x8464c782df05c6) (w 0xa3410887551351 0x7c3488a33041a 0xaaa106c6330c6a 0x1dda108c1950dba)))) (q (q (q (w 0x263c36e81bf0492 0xa2e16f82d912ee 0x14f446d80d913ed 0x13ce662832d051b) (w 0x215a2ecc04d07a9 0x28a430e89590516 0x28cc3078a210c0a 0x1514146428b841a)) (q (w 0x1d2c39f8a151476 0x19c14589a9051b 0x28cc30e895910ae 0x13cc50a420d841a) (w 0x83439d8a3b0e8e 0x13ce06f89f68517 0x836145830d0419 0x1352145ca151a12))) (q (q (w 0x281c47d85730a06 0x341c07380f501da 0x243c4fb88810f36 0x2bd461783ab1442) (w 0x29a4371870510fe 0x11741068a3709fe 0x1a442eb895900ce 0x18d434a848d1166)) (q (w 0x2ac2186c01f0c66 0x1ddc4bb86298e72 0x263c37f85d50372 0x30bc1d5828b061a) (w 0x220443f87b915ea 0x256427f80670e0a 0x181c3048a2113ca 0x29a437186370bfe))))) (q (q (q (q (w 0x175c4d4820d146e 0x18d434a845d0d22 0xc3600f86331466 0x28da31bc9b31585) (w 0x13ca314c20d0c52 0xebc1bd8a0716be 0x21fc57a83e907d6 0x18c31489771926)) (q (w 0x12344f288b309fe 0xc34514828b090e 0x1a4434a85d708ba 0x1b8c00f86330c6a) (w 0x83451b8a331352 0xa2e2ae8cb4803f 0x67e2d2819f0b41 0x3172149c2930555))) (q (q (w 0x99c0f5430d8702 0x1ef423744f38322 0xa8c07e8af28c53 0xe242d240fd8942) (w 0xedc1f24389832e 0xa3400f41c18382 0xa3603383ea803f 0x18ce56181bd1601)) (q (w 0x83451b8741003d 0x3ac079876e803f 0x18d62468694841b 0x16ea31cc6a90b75) (w 0x29ea340c2450496 0xfc0f4468d8702 0xeee1dd87bd806a 0x43c3b784c51002)))) (q (q (q (w 0x6f43b2482580ae 0xeec41287fd03d2 0x3740698c7b0882 0x119c24880f51216) (w 0xbc617887d28777 0x21aa1c3c3870959 0x80e31882030f76 0x204c52783b5088d)) (q (w 0x12440018b010406 0x1462001ca97149a 0x80e20083ff090e 0x8343b787bd0989) (w 0x119e2488afc888f 0x11045e3887914fa 0x26ba318c0d301ba 0x30ea3ddc99505a2))) (q (q (w 0xbc414c47bd864e 0x1c4c43542998d5a 0x1b9c15386d10532 0xc2d488770922) (w 0x165c1c483870eda 0x138c24886e70da2 0x291c53e8877054e 0x3cc07585a910f2)) (q (w 0x1ce43dd429995c2 0x7ac11f81ca85e3 0x32a42c2423f83ce 0x23142a2898b15fa) (w 0x1c0c3de8c0105a2 0x20fc43c8a7d0e8a 0x293427184bf10fe 0x834400810d01b2)))))) (q (q (q (q (q (w 0x634373849110ee 0x3743b287ad047e 0x3cc14c810f01d6 0x16a444087b915c2) (w 0x14cc2a18be8841b 0x1d1410682f08533 0x34c2b28002841b 0x165c0e08389070e)) (q (w 0x138c24886e70da2 0x21e45238a7d054e 0x8342d48877152e 0x131401f81e68007) (w 0x8fa0e0c0f300ae 0x1d9426287ad021e 0x1ee424881c10c62 0x37443b8a4d1102))) (q (q (w 0x1ef4600471381a6 0x3643818ba50fa7 0xc3a28713031a 0x1b9c27185a9041a) (w 0x15142ae898a8007 0x2652389c2d1118a 0x1c4c39c880185a2 0x83400180d9104b)) (q (w 0x19416889968007 0x12f439a85d2841b 0x293407a8c7b152e 0x12f637385a910ee) (w 0x644120838717b1 0x70415c829503d2 0x18c40de892100ae 0x1ee43f486d1097a)))) (q (q (q (w 0x242c43c8a7d1102 0x3d463d84e30922 0x1b9c2d48877149a 0x5245fd82b8897b) (w 0xeec41481bd04be 0x174c1c083250c62 0x18b431789a711b2 0x242c63d80d9097a)) (q (w 0x2a5c106800301ea 0x1e6c3dc8a47149a 0x220443c88770fd2 0x124437386d10b52) (w 0x2512001c74509c6 0x1d144a3820d85a2 0x151461243bb8006 0x3644608beb096e))) (q (q (w 0x21dc52680f518f6 0xc1dd86e70b52 0xeee3088c3c8007 0x107c2c285451341) (w 0x8fc1d784ad071a 0x1ee438187d3031a 0x20fc43c8a7d1102 0xdb43b287ad10fe)) (q (w 0x21dc52684e3097e 0x1b4437384910b52 0x7ec0e544bd918e 0x8fc56081a303d2) (w 0x1d1425e8ba483f7 0x36406e810d021e 0x3cc07580f50006 0x15144c544bd95c2))))) (q (q (q (q (w 0x12b41c6841f0b0a 0x21e453e82d1118a 0xebc368887f107e 0x1eb43b687a903f6) (w 0x22043dc836d0eca 0x1b9c27184bf054e 0x16a443b8a4d0922 0x374086810f05e2)) (q (w 0x3cc25e835901b2 0xc57080f501d6 0x231c2a289ae81d7 0x157439c87451342) (w 0x23da087c0d901d6 0x1eea0fdc16702ea 0x43a178c3590e26 0x3d406c80eb104a))) (q (q (w 0x1dbc56081c0871b 0xb9a223c7ab088e 0x303c0e044bd8566 0x293444087b91242) (w 0x1cd461041c190ee 0x2f1c0df82b9057e 0x1ce461182f10382 0x13142208a970fd2)) (q (w 0x220443b8a4d1126 0x1b4424885a90dce 0x151451c41c189c6 0x103450988d90e72) (w 0x12b40e0837d0aca 0x110406c887914fa 0x1b444498447098a 0x21dc52680dd01a6)))) (q (q (q (w 0xa9c2d488810f72 0x706373849109c6 0xbc60f38ac103d1 0xe34087855d0381) (w 0x832001c00301d6 0x1d144a340eb81ea 0x257a075c00301d6 0x23044a987390a8a)) (q (w 0x31ec577800301b2 0x16a443b8a4d01d6 0xe37384b70006 0x3ae18a82050fd9) (w 0x1ce44b7854512f9 0x1d0c00180df1662 0x181c24383fa8007 0x70614a87c2821f))) (q (q (w 0x300a102c1d50ba1 0x740f5420d8032 0x1eb411f43158032 0xdf63a28ba4847f) (w 0x686148818f0341 0x6821c6c6590b65 0x151446a41a1832a 0x16d2223ca0f0883)) (q (w 0xa4a2d4c64b0c22 0xbbc43542938612 0x151446e462d8576 0x1c4e2af89008c63) (w 0xf9a3d4c05503d1 0x16fa3d5c3b100b6 0x17fc2d645bf837e 0x3de07b8bd08f77)))))))) (q (q (q (q (q (q (q (w 0x1eea3e9c6590365 0x7c10b47bb8b36 0x25e00f8096842f 0x29b23f6c01f1551) (w 0x7c5824825803e 0xcd600f8334907f 0xc5a42bc01f1589 0x7c18c4317803e)) (q (w 0x21ae00f8a4a8633 0x2ed2449c01f15cd 0x7c56348b3803e 0x2e00f800a91b7) (w 0x9fa47dc01f1259 0x7c008427f803e 0x5600f80148023 0x4ea054c01f0151))) (q (q (w 0x7c095413b803e 0x121600f84848257 0x1cca232c01f08c9 0x7c1314733803e) (w 0x248600f8c8e84c7 0x18b200fc01f0885 0x2c4344443852a 0x24b65f28be88c5b)) (q (w 0x256600580151081 0x2c4bbc0151069 0x263e23d84711242 0x2c00a80111089) (w 0x26ac0b388dc932f 0x272603883fc9353 0x22ea4f2c6610d2d 0x7ee0fd88d302de)))) (q (q (q (w 0x54316c0110c59 0x281e2a28b3093ef 0x543ff4a1592de 0x165c2d147ff8016) (w 0x28a606f88e69443 0x25de005801112ed 0x16d2519c0df12dd 0x131251bc6130c96)) (q (w 0x165c2d24a3b8762 0x28ee07d8a3a9497 0x85a527c61f1905 0x7e413ec27504fa) (w 0x5d447541f98c3e 0x5bc4744a6982d2 0x54008801694db 0x1c3c28f4a7b8016))) (q (q (w 0x121c30f86968a3f 0x1ffe00887fe8e1f 0x444ac4a958a82 0x2aa61a5821692b3) (w 0x1c3a536ca6d1315 0x2ac6142861f139a 0x2b1616e8717135d 0x2b14563ca1512f9)) (q (w 0xe3a180030e72 0x25ba554c34f1551 0xe0c6584ac58e86 0x34c06e876e8707) (w 0xe1e53e838695c3 0xe06f87450005 0x2b0a573c54512a5 0x1ccc1b34aef8686))))) (q (q (q (q (w 0x2a0c53c8b6c95e7 0x227644e85d094f3 0x234a541c73f1481 0x36445d4b0581b2) (w 0x2e1e0d28b3496db 0x21d25d2c66f0b99 0x150c23a8bb58a66 0x31fc4854bd18b26)) (q (w 0x30062ba887497f7 0x20aa601c6710d29 0x19742da4c0f8ee6 0x192c30985ae9843) (w 0x9461288144984b 0x199633281c30b75 0x30ee29985430029 0x30f6461832d12c5))) (q (q (w 0x31aa63fc5cf1459 0x2dba647c8310fd2 0x28ee37a8a3b0762 0x44a5b7cb6f1215) (w 0xe8c42b4c6d98da 0x220e44187929953 0x2902658c7491359 0x150c5da4cb58a8a)) (q (w 0xc16e8ba2976b 0x32d665a8784998b 0x1d2c0018cc51432 0x331416e89ac998b) (w 0x28aa662c2e10006 0x1cec50b4ccf8e76 0x258a684ca1b1a0f 0x25ec39f8d0b85c6)))) (q (q (q (w 0x30ec3164d118006 0x454098462d8a66 0x3314688897c822b 0x25ba688ccc5140e) (w 0x342c6628d110e96 0x33160018cc512f6 0x27da688c74912f1 0xf62689c5310a82)) (q (w 0x345e20084050892 0x286268fc3411975 0x15d45da4d238e7a 0x11f434c4bd197a2) (w 0x331606f8cc49a4b 0x266a693ca831359 0x14546424d298e7e 0x1cfc39d89aa990b))) (q (q (w 0x34b63a48a3e9a57 0x34be39f873d1341 0x28fa698c74b1435 0xed460d4d338e8e) (w 0x26c05a43b5876e 0x222e4458a429837 0x34d6298854110e9 0x28f269bc3d30ba9)) (q (w 0x9f42944d398e8e 0xab2190c321066a 0x192c190809104fa 0xcec56f42ad8c26) (w 0x30940c083a88643 0x206c1fd81f303ea 0x2ea0c0c487113e 0x64c0d041f3952e)))))) (q (q (q (q (q (w 0x7d657684c28343 0x1a9a19ac6b71709 0x17342e581b90756 0xa6014812c95bf) (w 0x7ca576c4691735 0x168c42888470f72 0x7ce1488597032a 0x2d2a221ca510885)) (q (w 0x201c3fb4b9b856a 0x2c360af8b0c900f 0x239c19d814d17e9 0x19bc45980a906ce) (w 0xa2424586970cc2 0x1e6c44b8b0d1146 0x290c4188ad50fd2 0x1bb4484896101ea))) (q (q (w 0x1a620a6c60b0aba 0x16bc1fb8bf90502 0x182c325859b0b5a 0x34f606f814c9a77) (w 0x34f469fc0df1285 0xb643a38b1b198a 0x2c344514d3d85be 0x230c41881710f36)) (q (w 0x258407a80d91486 0x34fc69e80df1a83 0x1bb466282df05b2 0x1d1c58d4d3d8aba) (w 0x1c2c16f86051637 0x12dc2558d3d0a2e 0x122c4f24d3d8afe 0x186c45185bb0512)))) (q (q (q (w 0x1e443588969161a 0x6fc3f581f50eea 0x29644a189e581ea 0x258407a8a43105a) (w 0x350e24882df12e6 0x20b26a2c2df1635 0x7d452186b119ae 0x258421281bf01ea)) (q (w 0x1096376849112e6 0x1bb42ae8d431a89 0x331469e80df05b2 0x16bc2a0817c99af) (w 0x60a0bec64b18ea 0x14c43ff4d3d8c16 0xdac1c14d438a82 0xe0e16f896e86d7))) (q (q (w 0xe0e1c182df140d 0xb7c4a14d4581be 0x335e66b8d449a8f 0x16b42d7832b17f1) (w 0x21644f24bf9970a 0x25cc4b0842501ea 0xb7c2ae86ed0922 0x37c66b86fb0dee)) (q (w 0x109666280df1a8e 0x344a42cc1490b25 0x239c0b7851517ca 0x15ac1a4888a93cb) (w 0x37c21283829117 0xb7c16c89608707 0x60e30a8182884b 0x26ac3a383830e2d))))) (q (q (q (q (w 0xe0c06f8963056a 0x37c5cd8b288707 0x258633685ce8e2f 0x1402283a907fd) (w 0x2c6e69d8b1a9737 0x17bc4b9814d12f1 0x1bb42ae8d410bbe 0x1c2c58d8516829b)) (q (w 0xb8c2bf84b70956 0x2a45144b1b85be 0x6fc2f28b4112f2 0x2cc41968b1b12e6) (w 0x2c3445187e91212 0x1bb452188310f36 0x25c421280f50aba 0x145c1718943029a))) (q (q (w 0x15fc25b84ab0e16 0x37c2eb82df05b2 0x26120a6c7170706 0x351238bc98b0a2a) (w 0x37c4b14a29829a 0x335e4a382e11637 0x26aa69dc99b0bea 0x266c2eb85fb02fa)) (q (w 0x268c2558cd70b36 0x1c2c4d085151a76 0x28a41c1814d0bae 0x26942f58cd682fb) (w 0x268428a899b02fa 0x175c0a6870b1452 0x37c4b9414d8706 0x5340bec6f705be)))) (q (q (q (w 0x34ee0b788e49453 0x177c16f82e31a7d 0x2fe2514c3831452 0x37c4b8897914ca) (w 0x1adc2eb87210bca 0xb8c16f817d0d72 0x28a416f82e31a7e 0x26aa0bec14d0706)) (q (w 0x76c2f282e5056a 0x1bdc4d2838319ae 0x5360a686fb02fa 0x1a5a0bec2b512c5) (w 0x102439983838cda 0x24f438c871b10ea 0x29962a28a189453 0x5fa5fcc09f042d))) (q (q (w 0x5fe2cd864b0bfe 0x2f72445c0f91115 0x335e2cd864b0bfe 0x16c26a0c24f0b9d) (w 0x16c23e9c5ad0fa6 0x17421cdc39b0362 0x6c45eb4d45809e 0x2b9c4604d478b5a)) (q (w 0x1a62223c4470be6 0x1ccc1c9801f08e6 0x7e2d785ad0e32 0x2b9e4a985f3141d) (w 0x24142f98cf51255 0x24ae2eb81850316 0x23726a4cbbd1299 0x7a6a5c8c10bf2))))))) (q (q (q (q (q (q (w 0x192c5c280910d7e 0x25c42f98942803f 0x256c66b89549a9b 0x2f5c2d64d4f927e) (w 0x309432581a917af 0x7c51241a98b36 0x24f42f285df147a 0x1afc5694c258bae)) (q (w 0x2992569c64b170a 0x354651e8a658e8e 0x15141e085191301 0x102451488750e56) (w 0x146629c86070a9a 0x28a651e8a650f09 0x12dc25587850a32 0x53451689e90b3e))) (q (q (w 0x24f400f8a288a33 0x5344f48a250c06 0x14660a68a2d0a32 0x28a6193832d1661) (w 0x37c4bd45198a32 0x9a40f24a65829a 0x23ec0c687c3116e 0x3743c282b10eda)) (q (w 0xd1c49e89d1146a 0xae41db88ff0676 0x1fa452c85bd1742 0xa3c3588295052e) (w 0x7d4418882d0f62 0x5342488c790fd6 0x23ee0df80f50de2 0x7a63cc5450f09)))) (q (q (q (w 0x336415f401f8c22 0x286234ec6a10d3a 0x354e2ae8cd998f2 0x29940a68c2511f6) (w 0x23ee532814d179e 0x257406f82dd12f5 0x27a40a688fb184b 0xeea28cc519029a)) (q (w 0x28a428c43bb890e 0x264400f898c8a33 0x283a47dc90d130a 0x285c4ee8d55803e) (w 0x76c49589389aaf 0x7c6a6492b8bf2 0x17e40ed896912f2 0x76c2234d4d9256))) (q (q (w 0x17e400f86309ab3 0x2b4c5de46319256 0x1d0c6ab8d590c62 0x17cc2eb86d10922) (w 0x29f4001892b0bf2 0x23ec07a891b1056 0x17e42f980d905a2 0x18c600180df1a9a)) (q (w 0x3564466801f1a95 0x17cc0ed8d570a8a 0x3642ae892b0bf2 0x18c651486310006) (w 0x176c4b9866d1a25 0xa1400f870f12e2 0x250c4b4897912de 0x18c4001874301be))))) (q (q (q (q (w 0x7c06c844691f7 0x18c43a18003129a 0x3d40778a6c888f 0x23ec16e84469257) (w 0x111c16e895a888f 0x2422223c63111f6 0x111c48282dd01be 0x2852223c7410c62)) (q (w 0x111c28c463181be 0x6a44b944479452 0x37c2eb894b12f2 0x17dc2f885e71a9e) (w 0x12ac53280030bfa 0x28620d4c44707b6 0x11742c185550b26 0x44c48788530292))) (q (q (w 0x26c43c988051056 0x12ac1ed851b0922 0x146607a8067096e 0x1e14516817f1aa1) (w 0x3d425583db0eea 0x1bb428c8a251aa6 0x1cca0bfc447029a 0x5fc5e745198122)) (q (w 0x534612814d0352 0x12ac16e8d4e82ff 0x17c42fb85fd07b6 0x111c0d4817f0006) (w 0x6a61e0896082ff 0x2b32223c17f1635 0x7bc34b45838726 0x2fa4239866d0352)))) (q (q (q (w 0x36446385390a9a 0xe0e239838283df 0x251c2ed81ef1349 0x17c44cd85d70be6) (w 0x5fc0a689ad0006 0x19bc239868e83df 0x24438c821717d2 0x17de3258911170a)) (q (w 0x1a3c34883ed1a81 0xe4c2fb88db0cde 0x26942cd8d010b5a 0x24442fe85e91336) (w 0x7e21f6c64b0bae 0x1a4434c8c1707f2 0xc7c2f382751336 0x166c5c289a511b6))) (q (q (w 0x69c51b85af0d7e 0x268c32583ed128e 0xc2eb891103de 0x111c0a6817f135a) (w 0x5340bf89ad153a 0x5fe35f87dc829b 0x27a20f7c74b0299 0x32920fcc6050c0e)) (q (w 0x151446b43ed8cda 0x177c51043f99422 0x17de338868e888f 0xfdc3eec2290d31) (w 0x2e121fbccbf0b5e 0x192c35b86b917fe 0xfdc2d648fb8c1e 0x56446943f78c1e)))))) (q (q (q (q (q (w 0x32fc3ee85ae9297 0x32fc11485ae8fbb 0x1bec28b870a92c3 0x28860dc85ce942b) (w 0x1afc38d8c55042d 0x18c60f786309453 0x192c5c286bf17b9 0x7bc50c4a378c1e)) (q (w 0x2b362ff8c7094cb 0x130a569c6f71a79 0x15c0894ad795ae 0x2f7600288069637) (w 0xcda5dcc6f11771 0xe8c3e9433785ea 0x1e4260bc00517ff 0x63c1554c25992e))) (q (q (w 0x32c29684a898e3 0xa8442483030197 0x16e02d81e88a5b 0x28c04f825b1a6d) (w 0x2e062848b809093 0x24da0d4c6070351 0x1bd454449378bbe 0x32963698cfa9513)) (q (w 0x315207bc6f501ed 0x181c1f64c558dfe 0xdbe1b7899887db 0x16e243ec6cf10f9) (w 0x17a467f45b98de2 0x162628385889333 0x3382664c6d31991 0xdb45e34ce18de6)))) (q (q (q (w 0x16fe37985be978f 0xa2a1c4c6db0711 0x1b6c186428b89d2 0x19963798664861b) (w 0x34621eec6db07b9 0xdb41da4cfb8dea 0x222e37a888a876b 0x212234ec6f30d39)) (q (w 0x70c439484984aa 0x7ce2ef81f290e7 0x2f120fac6f503e9 0x65405d4bc58c56) (w 0x245e27689168177 0x9222dcc5dd0b71 0x1bcc43942498dba 0x7ce36e81f290e7))) (q (q (w 0x2baa0c0c61f0301 0xb543184b9b9736 0x192c55d8b8499ff 0x6a45cd83829577) (w 0x153460584730782 0x2e6e569860b0a72 0x344e54b83ef0175 0x215415c84b90b79)) (q (w 0x7ba25cc6f10fc2 0x34de50c8d1989ca 0x2862600c56f1801 0x184453f4d3d8e96) (w 0x166c6a38acc94ff 0x16f26a0c64b0bfe 0x1dec3c84d478a9e 0xe0c12781d68ef7))))) (q (q (q (q (w 0x13226a5c6070352 0x352c00544c9876e 0x1141ff4d4d800a 0xea458381a91a96) (w 0x7ba6a6c4731a9a 0x19c410b41ef89be 0x1afc3478d011aa3 0xed42b284c29aa7)) (q (w 0x1f843f3838715aa 0x6fc2ef882f0572 0x2e6c36d8a11105f 0x284c24884ab141e) (w 0x2e6e0a683410dea 0x192c5c280911aa5 0x14e460584731736 0x34c07a83330a9a))) (q (q (w 0x1c5c582895301ba 0x186c26f83db03de 0x7bc3a5892683df 0x1a9a0f7c4df029a) (w 0x3d437a8bfb0d62 0x33fc0f78ab497f7 0x7be26f814d0c62 0x186c5cd83350e15)) (q (w 0x240a19ac3331316 0x2ad24e3c1bf138e 0x37406980f5066a 0x346458289531316) (w 0x5340f7863119fe 0x6fc53c41ef89ca 0x28dc66e8a0f1422 0x2ad44ee84910956)))) (q (q (q (w 0x254c4c5833301ea 0x145c16a8d19160a 0x13940a681ef0c62 0x7be69b84ab096e) (w 0x174a19ac0d9117d 0x33fc5a94a798cc2 0x2b0a5cdc1ef0a8a 0xaf427981bb052a)) (q (w 0x26c43f087b30572 0x17d41c08a3b1602 0x3d403388d911aa 0x124406e80d901a6) (w 0xd0415980650dea 0x28ee5698b1f029a 0x230267fc74911b9 0x151451d8d1981b2))) (q (q (w 0x235c36d882e9477 0x34c07a88d911aa 0x1bd424880dd01b2 0x3e456b8ba0905f) (w 0x20ba56bc6f50ad6 0x2e6c1a08d191476 0x20be0a681ef0a8a 0x28ee2a282d516a5)) (q (w 0x1adc35c8abb19fd 0x2e7a5cdc1830c2a 0x33fa5cfc1bf0bd6 0x2c7c5cf88d71a82) (w 0x12ac06c80f51736 0x34640a683410922 0x18c40f78a3b0a8a 0x1d2440c482f905e))))))))) (q (q (q (q (q (q (q (q (w 0x20be272882e9477 0x7ba128c25106a9 0x18c20f7c82f18f2 0x36446b463189ca) (w 0x7bc1708630905f 0x3362318ca6503df 0x1394318857f03de 0x18c6437894c83df)) (q (w 0x24c44aa85db12ad 0x138c3a2814c9263 0x17c44aa414d83de 0x35220f7c86f0c62) (w 0x2552318cbbd18b2 0x2b32437c5f10bfa 0x2842117c59b045e 0x2c1bc4955950e))) (q (q (w 0x25c2532c011002a 0x233a543c9430bea 0x2e7e4f78b9b8a8a 0x27ba5dec54b11a5) (w 0x285a62cc9fb15a6 0xfda66cc9f9157e 0xfde2cd8cdd0c96 0x316267fc2d9130d)) (q (w 0x34de37b860b157a 0x205a6a0c53d1431 0x2400788bf0a96 0x26c0a24d498026) (w 0x15044e04d538aea 0x180c55b4d598a62 0x151c43a4d5b8b36 0x151c53d4d5d8a6a)))) (q (q (q (w 0x14f45cd4d5f8a6a 0xc1c18787c29ac3 0xc3e21383a4860f 0x27026b1c4990391) (w 0xd1c6b14d6588ee 0x293464b87eb0986 0x3d415980650dea 0x359e3058abc9ac7)) (q (w 0x359a6b4cd3713b9 0xa2434b4d678dee 0x29a653488c69ad7 0xdca53bc4ef14ed) (w 0xe7420d8011002a 0xd45e34d6d8742 0x8fe3b2823e9adf 0x2c6a6b8c1490225))) (q (q (w 0xfc26040f381e6 0x293407a87eb1ac6 0x33742888bbc9637 0x35ce3c881129ac7) (w 0x130c262855b1add 0x156e07a8a9e898b 0x2a7e29a854713ed 0x34326b7c4970985)) (q (w 0x6ec5684d0d8932 0x11340084d75868e 0x3ec5f74d77884e 0x846148821097df) (w 0x32e2324ca970c91 0x192c1cb86110b82 0x35e63a18d388b83 0x2ea6bdc1bf0fd5))))) (q (q (q (q (w 0x1f941f78a5901c2 0x152c46f4d7d8522 0x360622586949aff 0x17a40df8ce71925) (w 0xdec6134ce78522 0x35fe06b8d7e9b07 0x8ba6c2c0d711bd 0x16126c3c64b0bfe)) (q (w 0x3843b24d8988d2 0x1cdc126866b10c6 0x130c22280390d56 0x2b5444c81330982) (w 0x1f9c3f481170f42 0xd2407c8a5d19de 0x3e46bd40e18522 0x11163a18d7e849b))) (q (q (w 0xd2407c8ae514b9 0x15740a780e08cd7 0x29761c18d5c81c3 0x21dc3f48a4d1929) (w 0x2b9637387051102 0x1c1264ac6cf0be6 0x2c3234ec69d1856 0x199c6304c2b81ea)) (q (w 0x1cdc3b281330cd2 0x15c03087a11132 0x1fa4355849900be 0x2cdc56b85590fce) (w 0x199e0778349037e 0x257447f89d1179e 0x27a40fc8a5c98c3 0x44c45b80670512)))) (q (q (q (w 0xd2464b8791161a 0x152c46f814f0abe 0x31845168bcf01de 0x23fc0a7855f12ba) (w 0xd5a0a7c54b11be 0x53a52ec2070416 0x1bb46bc8c6505ba 0x11143a1897b09d2)) (q (w 0x5ac1448c1a829f 0x2c3408988b700aa 0x1fac4f487910812 0x105c07a81bf0eea) (w 0x1e6c42185848813 0x11cc23c8b670226 0x36222c2c0f508ba 0x44c45b879b1086))) (q (q (w 0x7e4412806710ce 0x24f434a86970ca6 0x28843f54bcf82b6 0x29243c8868b0756) (w 0x1c6c0308b0d0e56 0x2f3c1448733116e 0x1024516866d0b0a 0x56c168899301ea)) (q (w 0xc9c6ae855d12ba 0x53c6bc8c6505ba 0x24f44bd854b11be 0x53e27484450e86) (w 0x22ea204c0d71181 0x35c46b444581ae 0x1a2e06b88cc8b0b 0x832510cc971ae5)))))) (q (q (q (q (q (w 0x7cc22388510f72 0x6fc36e85df032a 0x22ec0aa866683e7 0x1bd425b8b0f01ae) (w 0x235a106c2b300ca 0x19437a88f901c2 0x19c51040e18566 0x55406b88cd0692)) (q (w 0x12dc587844501ea 0x102410680e11ace 0x2312070c67b0a96 0x2632106c0d705b2) (w 0x384106444585b2 0x23e630d8abc81c3 0x2c02070c54b01c1 0xd0c56187c900ba))) (q (q (w 0x2a245f78d75043e 0x35f40f98ad103ce 0x6fc1248b690bbe 0xacc03282910dea) (w 0x18ec616405d832a 0x1f6c34881cf109a 0x22cc1b082ab0cde 0x288630286dd060a)) (q (w 0x29640f3805f0175 0x1f9412481950bbe 0x6fc06b82bf11aa 0x2c3e07a82910dea) (w 0x73c58685951105 0x357c433866d1896 0x1c8431d8653104a 0x23342fa88bf0c0a)))) (q (q (q (w 0x5fc6af48839ace 0x17d451088830e56 0x65406b88bf119a 0x5fe6b386050dba) (w 0x5fc441c0d711a9 0x102407a8b0f0b0a 0x152c106854b0522 0x1a44226800a82ff)) (q (w 0xcac1b081b30d32 0x16b42da86bf170a 0x14d42a3870b0966 0x836325860f11f6) (w 0x386106817f01c1 0x359c089806712d1 0x199c64b89730f22 0x3bc37689650692))) (q (q (w 0x53c2748155084a 0x96c011417f8aba 0x2a434b832d1166 0x5ac144848b0926) (w 0x186c58688a30a8e 0x1dd43f589690f22 0x2a607a8909037e 0x228c33788b310cd)) (q (w 0xcec0dc8d890b9e 0x1e6c64b87eb1086 0x292408983ab0f22 0x25a4461806702b6) (w 0x25cc3028d670a96 0x109448480f50152 0x250c2ae817f11ce 0x2a60a784e901c2))))) (q (q (q (q (w 0x38630788fb0e15 0x152c0bfc0d7118d 0x2ca4054825b8e96 0x12cc2d640a98152) (w 0x122e53383e88657 0x53c05482e304b5 0x337432585c284b7 0xb8c12d8b288ccf)) (q (w 0x351a054c14f0152 0x96e35382bf0d5e 0x2a4353c7471935 0x1582054c0a91692) (w 0x96a09cc1130272 0x174a12dcbfb0d66 0xb7c15a454f8a9e 0x1dd416f89aa8eeb))) (q (q (w 0x2a40a7874b0e8e 0x53e3a582b48153 0x152c421c0d711a5 0x2a4510c96f117f) (w 0x300a587c53d14cf 0xc6e18d88b30e66 0x2844489872d19f1 0x219a489c98b12a6)) (q (w 0x55c47b88b1104a 0x25a5e7c9270296 0x22c42398d4b0512 0x154033806113ba) (w 0x244c07a8bcf0226 0x234c4a982d11316 0x1e6c60583270a96 0x1c1443b8a971102)))) (q (q (q (w 0x1b3c3a289a109de 0x1b9c0548ae7141e 0x22c40ab8112812f 0x1a544ee847900ce) (w 0x244c07a866d07da 0x1adc35f82d11316 0x82c14086530276 0x1e6c54b8097040e)) (q (w 0x13bc382888110ee 0x249c29a85471816 0x1b9c2a588d312a6 0x268450786cf15ce) (w 0x2a450c8b0f0e8a 0x28441d7848a812f 0x1a5407a85ff08ba 0xb44338898b0d22))) (q (q (w 0x6b44938bcf042e 0x151c60580670562 0x13ac2fe86c30e32 0x355c5c285190122) (w 0x234c493867b064e 0x2a8c325859f0a96 0x2a450c8953012e 0xd245724097961e)) (q (w 0x169207cc0f90ad6 0xe162fa8197070a 0x25ba04bc53d012d 0xb74533491381ae) (w 0x2a450c8aa3012e 0x14d42a38c0a812f 0x9f4294821694cf 0x192c35f871b170e))))))) (q (q (q (q (q (q (w 0x14a4459427d8c26 0x55c64c4529850a 0x19ae2b5866a95cf 0x96a04bc53d012d) (w 0x2a6c50c425b81ea 0x96a04bc0970152 0xebc12d4b0f837e 0x1d1454e4b87837e)) (q (w 0x2f3e0618124953b 0x1b2a5f7c7411271 0x14f404b42c7858e 0x2fee06b8d62812f) (w 0x2f8a60dc2d91315 0x13025f1cc970f22 0x29641d785b90e5a 0x16e63f38ad50fca))) (q (q (w 0x32ec2dc8bfb1421 0x3d4276809712de 0x244a2dcc3410152 0x2fee05480970eea) (w 0x125c1bf80010579 0xeac4858b090d66 0x181433684f30b9e 0x294452683ef165a)) (q (w 0x6fc3c887971422 0x19c09c81130372 0x10e450989bd012e 0x2a407a84ed0dea) (w 0x254c17085b886ff 0x299c04b815906fe 0xdfe054854b11a6 0x262c06b82d512dd)))) (q (q (q (w 0x283c04b8bfb06fe 0xdfe054854b11a6 0x2a404b82df1225 0x244e054854b11a6) (w 0x244c5fdcab51341 0xdfe05489dd06fe 0x2e12106c7750419 0x299c106827d0a52)) (q (w 0x183c32589271342 0x28442e18cdc841b 0x19c07a8139037e 0xb544c584ed02b2) (w 0x254c2a588d31442 0xdfc106864b13ba 0x25ba09cc0a9012e 0x83646980d705c2))) (q (q (w 0x25c09c8a67055a 0x4e61bf80a9124e 0x268213ec6f1161d 0x4e455a80a91226) (w 0xafc6be8bbc8273 0x1bc407a8291037e 0x28444a982df12de 0x262c0a687031a6e)) (q (w 0x1ea21bfc2e305b2 0x11cc34b840304be 0x16f433083ab14ce 0x1f941f78a59174e) (w 0x144c30d83410572 0x3d455a81bf0b2e 0x1bc41bf89a112a6 0x5343818d371422))))) (q (q (q (q (w 0x2a404b8139141e 0x1bec47c8ab48a53 0xdfc4d085291316 0x2a404b8139141e) (w 0x14a61708a2086ff 0xdfe054809706fe 0x2ad42e1c2e31341 0xdfc30a8d048eeb)) (q (w 0x4e604b81390a26 0xb844c585b91341 0x285c4a982db05c6 0x25c05485ed0bea) (w 0x199c50b437f8272 0x254c2f585fb1422 0x170e50785c30b73 0x2ad449382ad14cd))) (q (q (w 0x16e42e1820d0b72 0x25c054837f141e 0x14a44a9420d8272 0x32e450742ad8bbe) (w 0x284435d82ad06ff 0x27746b48513157a 0x53409c85d7041a 0x25e04b87030152)) (q (w 0xdda054c6790d29 0xd244e341398836 0x25e29e8096841b 0x27cc156c3af04f9) (w 0x27c44a785f509ce 0x3372273c097029a 0x139c67f45298a2e 0x1d0c4fd84b70a52)))) (q (q (q (w 0x53404b89d913de 0x53404b89ef0f0e 0x53404b89ef16a2 0x27bc3a189fb05c6) (w 0x27bc5a88097029a 0x25aa273c14d012e 0x15d42c945b985a2 0x146c6ac85c388ea)) (q (w 0x139c07c88f302de 0x27ec45485f11196 0x5344ec89f1096e 0x35c6b04667812e) (w 0x16e4489c14d0f53 0x5342738667130e 0x1d144ce4667812e 0x5344fd8667138f))) (q (q (w 0x1d044fc4667812e 0x5344fd86671443 0x194c34a4667812e 0x33ec397891c957b) (w 0x2e9e16e896a8e5f 0x25aa156c4ed0559 0x25c0a6891305be 0x30b615382e4977b)) (q (w 0x17d41564c4b8566 0x53404b89f1129e 0xd042b58be298c3 0x29341d58bd49937) (w 0x6e43c885cf14a2 0x3d437a85610226 0x33be3368d5897ab 0x137c5ea81591735)))))) (q (q (q (q (q (w 0x181466e806719de 0xd044fc8c6113e6 0x27645de899d0e92 0x25c0a6894f0cce) (w 0x15ac6904b9b89ce 0x5343d484e6977b 0x34163a489f898c3 0x261c63082d512d5)) (q (w 0x199c0a680971736 0x2e7e06b8b9e9737 0x1d244ce4c618afe 0x25aa69bc2e31a43) (w 0x53404b891305c2 0x139e27386671736 0x27cc333c5eb0559 0x5344ec84b70a52))) (q (q (w 0x12dc3078a15130e 0x253c3a189fb09ce 0x1e1c0a6809713de 0x14a60a6809713de) (w 0x27bc3a182e313f5 0x14a4489c14d012e 0x25c0a689ef16a2 0x22a43738b868a53)) (q (w 0x253c4ec85fd096e 0x16e2454c097029a 0x27cc454898701ae 0x139c2a288cf19ae) (w 0x53404b89fb0a52 0x25c0a689fb1442 0x53404b89fb138e 0x356423a831a9153)))) (q (q (q (w 0xc6e48f864b146e 0xc6c4fc85fb0559 0x276427385291152 0xab604b814d129e) (w 0x19dc3e9840f0745 0x172c3fb8257000a 0x166c30086f716b6 0x123c3b48bce8fa7)) (q (w 0x114c56f8143028a 0x15146ac858708a2 0x180437b85290a62 0x22a466f84df0b36) (w 0x25c4b5829109ce 0x6bc1d14a15829a 0x196459a854118ea 0x23cc0b78a15104a))) (q (q (w 0x3d43e983ab0cd6 0x337c16f84df12d6 0xab44f986010b36 0x22a418d891f0566) (w 0x25c0a684e70a52 0x22a404b814d19fe 0x19c5de88f2835f 0x1c2c26f858f0286)) (q (w 0xebc47d833705ee 0x11544f988db042e 0x8ac336825308b2 0x356423a86990d1e) (w 0x192c3078a370a8a 0x253c27389d9123e 0x6bc4ce88a90a52 0x26746828097029a))))) (q (q (q (q (w 0x6be0a68097035e 0xa1434c84751ab1 0x2884115c64b0c26 0x6bc29484e7029a) (w 0x25c0a689c7012e 0x7b60f68b5a855b 0xb8417bc7a912d5 0x6bc156831b93f6)) (q (w 0x6be04b814d0a52 0x53404b874313dd 0x14e423989c0855b 0x18ec46786990a9a) (w 0x2da40f9805d04be 0xd644a781af13ea 0x17604b814d13f2 0x153429c8d4d1381))) (q (q (w 0x27cc66e80d7119e 0x25ac16c898700ba 0x1d1c4fc8b7505be 0xf6c4f882ad13f6) (w 0x25c0a689ef035e 0x233c06b896a855b 0x247c00f832d064e 0x1e1c0d7814d012e)) (q (w 0x27bc156814d012e 0x27bc5a88097029a 0x2d444898097029a 0xab60a6809713de) (w 0xcde67c872d0ba5 0x352c1e080a108b5 0x15d419b89f319de 0x23cc43b8a971ab2)))) (q (q (q (w 0x17cc27780f90e0a 0x6bc243894f1196 0x53437689f1055a 0x25aa050c2b3012e) (w 0x186c16f89f300ba 0x6bc05089fb18b2 0x27c433d82ad0afe 0xab202ec097029a)) (q (w 0x16e404b814d18c2 0x25c0a6805d130e 0xeec13c88b280bb 0x25c48f805d003e) (w 0x288415681af029a 0xbda02ec097029a 0xab402e89fb05be 0x271c02ec097029a))) (q (q (w 0x1a3a050c14d012e 0x16f433083ab1302 0xae43f28a590ba6 0x27e45ba848701ea) (w 0x165c0df87490682 0x316428a89f30bbe 0xf6c37a80a113f6 0xab44a7857f035e)) (q (w 0x25c4f8805d133a 0x1d245ba4337829a 0x27ec28a86fb0e16 0xf6c19b89870142) (w 0x1744ce82ad035e 0x23ea050c097029a 0x1ae43a489f91576 0x27ec30a81830d6e)))))))) (q (q (q (q (q (q (q (w 0x1744ce80a10e8a 0xab40d78097029a 0x2861a187c280bb 0x2e465d81c30eda) (w 0x1bc16b8817130e 0xeac1db820300d6 0x16842cc8a6f06f6 0x6743f48a47152e)) (q (w 0x220443c88770332 0x26d425b8c93120e 0x232c373870313ea 0x165c277863b0c3e) (w 0x320c5d389f10bb6 0xa1438786610c3e 0x1d144ce874113f2 0x25c0d782ad00ba))) (q (q (w 0xe0c6ac419d829a 0xa1430f819d13e6 0x1d143a0899d13f2 0xab40d7814d012e) (w 0x25c0a6831b00ba 0x6020cec05d055a 0x60c28a8aa50d72 0x9d43a289fb18b2)) (q (w 0x192c1dd899d0d1e 0x18642bf84870456 0x1740ce8a210303 0x25c0a681af055a) (w 0x80c69b89fa8407 0x1740ce818113f2 0x53404b81af055a 0x25e303838280bb)))) (q (q (q (w 0x8a0c0c3911815 0x85a0cec0b3046a 0x8b432d41af84f6 0x8ae3de8c3c8407) (w 0x8d633181bf0d39 0xab606d80d10edd 0xc6e30c839707fd 0x16b219bc619156d)) (q (w 0x2c621c1c42b084e 0x34ec4a3442b875e 0xc1e49d830688b3 0x139e202804707f5) (w 0x14a6239847d0015 0x13022ccc4991395 0x21da2dcc91d0e6a 0x52c089465b8e5e))) (q (q (w 0x16ca397c0ef0d3b 0x134a39ac1b10742 0x18ba3d4c49d0a06 0x19b45db462f8702) (w 0x1f4e24784dc8f7b 0x27aa319c1bb0c65 0x286c4fe8a2706e2 0x191e21186469153)) (q (w 0x10fc21e86af097d 0x18cc4d982be887b 0x10fe14880d101b6 0x17342e5805303ad) (w 0x244e3778cca897f 0x2476377856b18c5 0x27b24dac7491411 0x1e041f449c780ba))))) (q (q (q (q (w 0x21fc3cd8af50226 0x62c36543e99102 0x5344b647818312 0x18c4ec49cb92d6) (w 0x1744914a15915a 0x2aee1df84d294df 0xb4417bc53d05ed 0x13e462989e895bf)) (q (w 0xe046134b198956 0x2dd62288694966b 0x2aee2b885091575 0xf1c61b881b06ed) (w 0x142423883bf1576 0x2cc21e3c5710e02 0x2b7e2a28adf05a2 0x33f25c3c50917c1))) (q (q (w 0x35c53d4b9b80c2 0xdcc131810e974f 0x540058461132e 0x27025dbc5090022) (w 0x17525decc57029a 0x175637e84d30d8a 0x2f3e224801107a9 0x2e9a5f0c5711981)) (q (w 0x1ffa5d3c5310a8a 0x39c11a8c3785ba 0x42261ec5e10dde 0x2a042698c598ae6) (w 0x30da630c5090dfa 0x15cc4778349166e 0x23be56f88410a62 0x30f40b78c8708c1)))) (q (q (q (w 0x21a447784d50212 0x21142848531174e 0x23be56f884118c2 0x17841fd848708c1) (w 0x294443b87050bae 0x1bbc27c86d111de 0x14c429e89c11082 0x2b7c63088450a12)) (q (w 0x23be62c84d88bc3 0x178443a86f909a6 0x98c56f8373082a 0x28822f0c5090a62) (w 0x1e7c2a28b310a7a 0x1cac19385450a7a 0xea42d58ba78c22 0x2dec37c83fd0806))) (q (q (w 0x15c455d853d19aa 0x98c2f089210022 0x4222f0c5090a62 0x106c5c384db02de) (w 0x18545d34c37801e 0xff420183a90b56 0x2484008857116f6 0x1784360849d06ee)) (q (w 0x14c456f8c3704c6 0x1c122f0c5410a12 0x2c2f0492189f2 0x4225d3c531002a) (w 0x1745474c37800a 0x41c0808372987b 0x318600c811298b3 0x1bd40e283b704b5)))))) (q (q (q (q (q (w 0x66e0cd85a284b7 0x172a631c1770169 0x330637b859b0c02 0xbea638c31118e1) (w 0x134a665c5270a7e 0x134a677c6bd0d92 0x304267ec37506ee 0x1cfc40c4c1189ea)) (q (w 0x34ee3a288189a6f 0x351e4c4814d130d 0x27f26a5c6010b61 0xb644ce805d0e7e) (w 0x125c2b28bb89a9b 0x250c543828c9773 0x355e4b58b1312d2 0x35760c3818b0ba1))) (q (q (w 0x357e49186fd078a 0x1b7a6b1c05d12d9 0x14cc20d46df8c1e 0x24442f089409ad3) (w 0x1d0c3a28739124e 0x7926b9c0090026 0x1ee40c88447043e 0x35ee43c8a471102)) (q (w 0xaec01a80c11a1d 0x21cc34089990572 0x1ee43f481bf0dd2 0x3060a48c84806b) (w 0x3c00480131a6d 0x343e30a8cec8d03 0x2b3269bc05d1281 0x150c6b44d7d8c96)))) (q (q (q (w 0x61c007889c9ad3 0x2469d489d8316 0x20626bfc013001e 0x3c00480130ea2) (w 0x61432585b28ea3 0x17a43824d898316 0x6143088ab69b17 0x11241ea4d8d8316)) (q (w 0x36463a189d29b1f 0x29560c5818514a9 0x1c7a6c9c3ad0981 0x1be42c48781082e) (w 0x20626cac49d0426 0x31441dc4d978e96 0xe2a48ac933122a 0x344c3ed49338ff6))) (q (q (w 0x213a628c2910fae 0x21a406f88170a7a 0x3c004801305be 0x1c7a427c747124e) (w 0x1e041098d950ada 0x2dca109c6f9093a 0x4246c7878182de 0x2f3226bc4d709a6)) (q (w 0x213c51d486990e6 0x213e00780090026 0x39c35885730269 0x274c33d8bee826b) (w 0x3c0098009109e 0x14ec297841a909f 0x16cc2a083a290e7 0x1be428584d29477))))) (q (q (q (q (w 0x272624489c897df 0x274a689c7391069 0x3743b64d958e82 0x95c33b4d9981a6) (w 0x12d212bc5d10b96 0x1cec41a4d9b8a0e 0x1d1c6058adf1b3b 0x106420a874917d2)) (q (w 0x23ba5f4c84f0822 0xdd4477cbef0a16 0x2fa437c884f06ee 0x104420c841519c6) (w 0x36725f4cd95109e 0x10545f48c5700ba 0x338e42784190822 0x33926cac57119c9))) (q (q (w 0x1745414ce58ada 0x1745204d9d935a 0x17ee2fd8a3c9b3f 0x3926d0c0d10ec9) (w 0xacc03280f71976 0x368e302869681cb 0x29f4523868d0959 0xf2c3de468d8db6)) (q (w 0x8a411980688f7b 0x5bc5f24229840e 0x369e1cb87b49b4b 0x183c6d4c64d0b59) (w 0x369e6d38cb89b57 0x2f3a6d6c49d1b35 0x2f3e2c9852f0a76 0x1364290844f1ad9)))) (q (q (q (w 0x271637e849d138a 0x172c6d7c45509a5 0x115426a4db18dfa 0x19c2c04db388a2) (w 0x35166a287f68b03 0xade03382b70eed 0x36d62a485370015 0x223637e83cb1119)) (q (w 0x22126dbc4ff1925 0x128425a4db98b36 0x1ad635a86969b77 0x36c184c3090c65) (w 0xafc5648c7101a2 0xa4436687e90ef2 0x36fe2fe82149b7b 0x16421c7c41f071d))) (q (q (w 0x166c6a545918ada 0x2fce27d8bf29a97 0x23226e0c3c5021d 0x7c51b48c9864e) (w 0x371630d8cec9b87 0x19546924dc78a1a 0x10ae276842a9a4b 0x372620784170aa1)) (q (w 0x2a1f0c61507c1 0x258a131c263077e 0x1744be4dcb8e7e 0x135452889b69b9b) (w 0x7a44dbc3ab0f62 0x12646564dcf8222 0x27da24cc2971512 0x8344b94a898a72))))))) (q (q (q (q (q (w 0x182c4a180ed12e2 0x1c2c17184250c2a 0x371c4bc850d0df2 0x272c6e38b48841b) (w 0x182e4b4897d0956 0x27964be820d13c9 0x25bc4f28d1112c5 0x12ac4e58dc70c16)) (q (w 0x3442305c96912fa 0x25a417286fb11f2 0x272e4b1860b12d6 0x834473879d153d) (w 0x25a44be86f9093a 0x1c0c3058a7112d6 0x8364be89cb1ac6 0x8343108ae312d5))) (q (q (w 0x25f46b189690c16 0x182e3a58d0a841b 0x141c37c8cc30909 0xdec6d64621893a) (w 0x19c27d83ab07ce 0x1e5c5968ced0bae 0x14d431080e717e6 0x56c1ed8b4901c2)) (q (w 0x25ac283820d1186 0x25b430589431662 0x2ca23cec97d1b9a 0x1c002810905b2) (w 0x272c2bc8a9e9397 0x18843ce84d30106 0x12745a480e10a6a 0x25f4598896b0a0e)))) (q (q (q (w 0x25b437c820d07b6 0x13c2070c60b1b9a 0x7a2278c3db0a96 0x97c0dc85a1164a) (w 0x1a5c2e7863b0b2a 0x1886302868f039e 0x1e76336854d1511 0x2014310845d1aad)) (q (w 0x18ec59087730756 0x73c36d8595193a 0x25ac4b88a871626 0x152c3028a370f3a) (w 0x49c11584f107b6 0x1d2c4b1806701c2 0x182c4a1820d12fa 0x370c5a446219692))) (q (q (w 0x25f4070832d1212 0x2ca4070897d0a96 0x1dcc57d81e88f3b 0x272e40688050f72) (w 0x2bb422e8d6b1145 0x25ac58989431aae 0x174c33089cb07b6 0x2c4c03381bf0bd6)) (q (w 0x25c44a1896b07b6 0x355c22f86829397 0x2bd40f48c5d166a 0x216c3dc8a7d148e) (w 0x6fc4e5885d10aa 0x13c44b284250e12 0x18844b985eb01c2 0xf6c589897d1692))))) (w 0x25c4283896b0db6 0x37344b680670f3a 0x258c3058943041a 0x45f8e96)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476332793527459884),(1,66527433515093),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,76473450452703651844030626),(17,515044718053547161499015979150),(20,6936718953624775114885),(26,2654550175237601619135848983813537964417168734711540162564),(27,1026920227353051177),(29,108203214755541699262603271),(32,129659876868988179732037639),(45,89464347903039054343880711),(46,2072663),(50,1491011),(52,8892393620598848618670),(59,125357748953220),(61,126035128835749417312296977),(65,8412688192243150422148),(66,40878385809486463042676092985440387230),(71,389300641935207681905832873525591345864708),(72,1139543212245352635),(75,1085494517682479280),(80,14905446627756126617644),(84,72846488530926476014780590),(93,7261835529744121302002566739337220),(94,72846304000439192561197192),(96,9187564039927510933537),(100,5111776354931606614421562975297691),(101,117661972979867),(102,124828933210833736237334566),(112,9187289282410512654388),(114,767549121592844646420557381636),(117,307041168638452088749129302044),(121,10330573045876065042439),(123,1396163717401862163),(124,36574286156390378747912223),(126,959367336615452819),(135,72846304040972138493558980),(136,31133566412661804285370376),(138,86443915016481287933517846),(141,2150128559605231334346751075393563),(142,1080973874617393224),(145,224307217989731),(149,4888600521324470866560491344502919),(154,487321738349698167103286612220570031669271),(156,65894242622850078675615876),(157,76473782548131927001776290),(166,16979255381),(167,9335174030108285902945),(189,72846082639510304825008273),(190,9335174030108284944436),(191,105563585773621),(192,67707889638215354966122592),(193,1121531562515243209),(205,881448370804924729788666847237),(206,515044718533180521813973803150),(207,59156568563266547544185103954687098884),(208,51509734935509093791522631834990166022),(209,10773348927599370608644),(212,1085494517682479270),(215,8892168410377017901201),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(224,14905446623357811671084),(227,10846928735012546469894),(228,252559716987521837668862312452),(229,10847144912193109417990),(231,9187550532977523703905),(235,819750800968704134),(236,1035923583082487942),(238,13208332683068297371689),(246,9187519006128649609381),(247,1026930677478531177),(249,3984960646211910934569),(250,232759326963785807757710770198),(252,1085495618804056136),(253,869283245211238428),(254,138554573168781),(255,1121518367436087446),(257,72544293960501566989910176),(258,74357498236005667501957255),(262,1121495271583842356),(264,11363649245956488470569),(265,623997043918618371249631985827),(266,10920940906132697063460),(267,102266259734690),(272,107598678058756990325727277),(275,126034501461787381667758092),(276,1085495068981567653),(277,1139514613868953628),(278,1067459227310989472),(279,596758434119240263244606505128),(282,2454463750047115261842243193217046),(287,402911604467305548626650698080924291088388),(291,11437512780695877312527),(292,10957829906074121445417),(294,1022569605757963434224976732191),(296,549703412597462412191520178318),(299,74357793388417197140459718),(301,3837386686477556441095),(305,8043748802220925706402),(311,9076798001593970114583),(318,31435871735624143372476457),(319,869296994543485073),(325,1540284404713701431),(326,99135754527527676485861417),(329,11363757363134139375652),(332,1013423178742210624),(338,837769598330101906),(342,224854557499398),(346,9335174030108285902912),(347,250090486997141685455850569750),(348,1396149973036613654),(352,1121513960731312182),(353,2231322579063310946018978504687638),(355,9224480046622017249431),(376,6004316231099598000573751083728900),(377,126035017979635242799349786),(379,139103321882708),(381,981889732597473426),(383,131957435981998),(387,32038969482772916761501702),(388,170158797070203461017491916287379673071620),(389,1013428127148531847),(390,12544240883718544859209),(391,1026935627428962436),(393,309521885896220999687650746397),(394,1333122667527872517),(395,869298644079460514),(396,869298643609600157),(397,69218862422772157221511304),(400,869291495843684413),(401,963886880570155060),(405,8707908163813708079317),(410,10940022869),(411,8449626716386238996644),(412,1135011022027219100),(414,8560320698775009263749),(418,1040453574143418569),(426,549703412597448901392638066830),(429,257518126310462718574569111560),(436,80273342496835),(437,262470492295739760873408970758),(439,32039670540121858879045636),(440,8892362091552025682056),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(446,16913006713),(447,67707815851241259150377056),(449,1044961022799651021),(450,107598678045244540498288645),(451,126034796794362138660061261),(452,107598235323386772274356229),(453,11953868503918762827780),(454,9335083949869669654692),(455,11953940565911451246596),(461,8560320698774204096645),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404100),(468,1026937276964839556),(474,262474421489161483201370275844),(476,12027664488512367419398),(477,9335137994716411928752),(478,15053002578593220976646),(483,70125999540869394259697826),(489,963883583378350214),(490,1035941177416278150),(491,1035945575462789254),(492,1035945575865442438),(494,31435797944143150066507784),(496,75264081852691056560775366),(497,8892362086054467592393),(498,13208413748962578186278),(500,513186687580872898765867096604822324117512),(502,9076883578784056991945),(503,3481897),(504,999917878961037335),(507,626472924403044530714580517032),(508,1139537156407820316),(516,92369446150184),(517,108202698242201285109932073),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,986377388634980484),(525,119860593524899),(530,136902150111284),(533,99135754595085519187116073),(542,59489889687644719326815724927789424710),(543,65969227129989470451483838311808991273),(544,1139536065150615580),(545,1022574140041488761575365337126),(546,1121521664493649974),(547,107598678076772488547999780),(556,8301791526421677801502),(559,9187455928790864896052),(560,1080983771162443888),(562,8412697195593711812805),(563,12544240882069210308681),(566,105565330874422),(575,1080980465311711297),(578,68916815471344631917691080),(581,257518127491198472072242315272),(585,9335137996364538290321),(588,302093037177397444332585533459),(589,93696104915636158038614038),(596,981902380739747986),(599,138552692973652),(604,8437739917780722073242583626604582),(606,136352328122423),(607,609138438975003871658447847592),(608,12617996333166656798742),(610,3813588059175547798050338205386086438236397572),(611,15237433991633413128214),(612,846786653983331404975054176263),(618,999917878962077846),(619,2743304756585874521033133731050177625295306886),(621,1013428127551529110),(627,8560262142083443753095),(632,76471199625610304523149364),(633,89464348029149190027550728),(652,76473450452699253461885090),(655,15385147559110341443610),(660,1085487370991116421),(661,9150634525732254580777),(662,5071174397523272421231499501068471),(679,11474370266437979136041),(684,3246874675845255127048),(685,100066162040855),(688,26598655675505854201905160),(689,16107700321),(701,123160269275294),(704,89464348038160787999891492),(705,9335097462319832735945),(706,126454307012661),(708,75264118773201901591314632),(712,9076811514592278274198),(716,12618104422856315822099),(718,15436906723),(724,9335137994714801275044),(732,8377481948730882820822389154635798),(735,108202919607636518030991401),(736,9335137994715808047305),(737,8892344072205310886047),(738,125908511531209),(739,138550679707702),(743,1071984270166769830),(745,13208364209366676987945),(746,71939609662750368669941926),(748,1035941177416278159),(752,76472860093842898354847876),(763,8892393620597372477615),(765,9150665990448251215913),(773,1121495274603946036),(784,9187518979185648082996),(788,2271892347914856037619194541916176),(790,8301962686854803464244),(791,107598678072269438676803657),(792,1080973873006977129),(793,2150098843603716459575852614696964),(794,8892402629996791070865),(795,262463237744594295481530769412),(796,108203399286036679835312166),(803,13429734148748914237484),(804,1022569606016082725675769102377),(813,933438225492912351417312141334),(814,1135039063399170220),(815,1135037413527748780),(818,108203030288100962167349295),(819,463918595274367017),(821,3247018808627060711455),(826,131957436235950),(827,131957436039342),(828,131407076245678),(830,131407076245681),(831,1139534413668458560),(832,12886237309),(837,109961632350261),(838,1032473428561955796015093678116),(841,8892402627796626940069),(846,10330573015088934076424),(851,139104327835701),(858,4888650044064973364516164249895046),(867,1022421581635739802),(879,616566985794377865346520776836),(899,11437512783995016241190),(903,8892402623947866505385),(905,9297870650066969813079),(907,9187455929888497270838),(911,138555311210682),(919,10330573045875393929224),(921,1085473625552068770),(922,8707894651364685815941),(936,105564056035449),(940,138554572218465),(941,138554572218433),(943,8781695141208258961583),(944,1751936540138848260),(945,1135044007576961088),(946,1769950938648330244),(947,9076811516241478590614),(948,1108009767241474203),(949,1751958533056086060),(950,1823994134176776196),(951,1842008532686258180),(952,945855437886111891),(953,126034501659974905216278596),(954,1121528263644356704),(955,89464237222577360865640456),(956,3547445),(957,10367601624420723245078),(958,1769972931565568044),(960,8302007728900270465183),(962,136349911810133),(963,131955623206996),(964,16913399905),(965,3514641),(966,3547409),(967,299617157098853705928763686920),(970,118211795820677),(972,3514649),(973,3547417),(974,9187509971986393342004),(975,136353670201464),(976,3514655),(979,3252517),(980,9076811516241478590662),(981,812120101089538250969568321543),(983,8412679160296561352741),(986,70126147096801536703266948),(988,3547433),(989,1085497268072390852),(990,74357830281905344760963279),(991,138551351017569),(992,103366643851428),(993,1819512527466643500),(994,1842030525603495980),(995,14942340130748496445506),(996,277330607695589446404865884176),(1000,3350833),(1001,9076798001593164415059),(1002,126035018231867610875183154),(1004,257522055762161382530610438152),(1006,596758434119231254397359390888),(1007,93998336303003415255498774),(1009,3137847),(1012,3547447),(1013,124825059259460919339827222),(1014,8302007725051375820960),(1015,80273342496875),(1016,3252549),(1017,123156577525800),(1018,13872496534515737878569),(1019,609136625549358428175966994566),(1020,7261870196599025378302320429162534),(1023,981897982156013608),(1024,1135013221117165622),(1027,40878608940755437874414784485063458950),(1028,310369422497376567715888654382149180506120),(1029,2941257),(1031,72846340934460285912645768),(1032,1026900988382969956),(1033,14610298737421724516418),(1034,900800198816596040),(1035,954843394345042004),(1036,864771401797632064),(1037,8560262142083443769477),(1040,138551350796352),(1042,869299742987010207),(1044,10330573028283878998023),(1047,126454307012693),(1050,1134987379439861884),(1051,1080944183911415920),(1052,963850593599782998),(1053,574473094970082798742581878982),(1054,1080969466973855761),(1055,76171219038349435975631020),(1056,819735405523927094),(1057,123155772080181),(1058,1035908187637710950),(1060,609136323133382041685091147919),(1061,8892344072205848141984),(1062,3481957),(1063,1335409),(1065,103367511432038389325045782),(1067,76171182117838041390874820),(1068,1013431976446263329),(1071,9335137996365947699364),(1074,1008886589873487968),(1075,8892199942722308792465),(1076,32704555895081730669069113375939151433695290867716),(1077,68009604521225754697244822),(1078,657604719426961424),(1079,1026913082138239049),(1080,9187491976835109216406),(1081,123709354000547),(1082,1117012568181407864),(1085,1013428677374115935),(1086,36573806527533662142373929),(1089,125354795368501),(1090,8560329705973257527462),(1092,3416445),(1093,3247018816873397895199),(1094,8523409190731657134287),(1096,138554572800097),(1097,76171219038349435975893196),(1098,8302039248048467902494),(1102,9076843046386605293731),(1103,72846082639502610793832584),(1107,7932955736241568268438),(1108,623994622598536329341751165000),(1113,1139516821281816738),(1118,9224493560170953719986),(1119,1139533865322020917),(1124,8855504620655411175605),(1125,125358553636981),(1133,1139514621721690274),(1142,65289853509024612403519621),(1143,5050929125818604741797487737716870),(1148,1121531563320451273),(1149,76473745681695617137934504),(1153,13208377720165559099433),(1155,4464598511229095051300),(1157,12617969311018801217591),(1159,12101519022650443767849),(1161,170427993727007),(1162,403595656811166602008797437958),(1163,465525886210949823445525536671426889138180),(1164,126035128849273411341033549),(1165,12618117933655130808342),(1166,12617964806319058116639),(1168,13872496543863466164309),(1170,287233222680611878381157646344),(1172,16913399929),(1173,7121262956101197553687),(1174,4564081967968275707289125445165120),(1176,1035953269896061033),(1177,15052921508301967499268),(1178,138553766912117),(1179,13134545706772720951337),(1181,222655534047238),(1183,1035937876733272169),(1188,1135043461646909560),(1189,1008892084880941089),(1194,8486529217774857560160),(1196,981897982156128310),(1200,71335183677961894102442152),(1203,9298185943824139755625),(1211,1135026966690889852),(1216,586853704731496090487578239174),(1217,103367511445549738097262614),(1223,9298172442926567202940),(1227,1035947774888738918),(1228,89464975227449398050234376),(1236,8855162322339282550812),(1240,15385039469420347015241),(1241,1787965339640979460),(1242,131955757334593),(1243,735403486688466248008510922790),(1245,9224480048822248685746),(1247,1080969475899793462),(1248,981901280825409620),(1249,1026940575633997924),(1250,4685803660271455890614422785409156),(1251,139102583947348),(1252,68010047252095123510861969),(1254,591805464962424588981524570308),(1255,968371787091099795),(1257,1116972980930379896),(1259,968373436358566035),(1275,981897982156111924),(1283,139103321882709),(1290,954873081829687305),(1296,131955623403604),(1300,5132071149981424160061995609325730),(1305,123157382692949),(1307,76473745654667421163258044),(1309,5132034006641757431433721745277060),(1313,103367511432038939215175702),(1314,779213455983091866),(1315,3416421),(1316,28413003779752411122548744),(1317,107598678058758090038738980),(1318,3383639),(1319,8892393616748611764393),(1320,3383607),(1321,16913490106),(1322,127558718431395),(1323,292182262238213492791027351569),(1324,3481959),(1325,12617996333166656643094),(1326,105015575683230),(1327,846776247694729353),(1328,6936696435076882391180),(1329,972894631594893445),(1330,124809201172684),(1331,1139533865322922080),(1332,8301899612812734611484),(1333,9297884160865784561694),(1334,7121262956101197283358),(1335,16980295843),(1337,8006751685094735937600),(1338,9150310206077084893214),(1339,136352864346199),(1340,13208945173718607781929),(1341,981897982155915292),(1342,3416405),(1343,9335137994716479037636),(1344,8523368657784919367830),(1345,138555109081153),(1346,8191327264457543114887),(1349,139104060145843),(1350,262470492037476332793191841836),(1351,138555109081185),(1352,3416373),(1353,3514709),(1354,9335065931073784709160),(1355,3383655),(1356,9335137999664684245200),(1357,131956428709984),(1358,16107700345),(1360,131954281611304),(1361,123158188204128),(1362,131407076188334),(1363,8892402627796627202245),(1364,869299743725289634),(1365,10920927395334150496294),(1366,1040449725718405270),(1367,136904768807128),(1368,40047658884367738124248332023035863209),(1369,1396151622304153638),(1370,16107962433),(1371,8560320698775009566884),(1372,9076816018191502762162),(1373,9076811512392852299977),(1374,9335137999663073198253),(1375,1121531562716569813),(1376,10773348927599706152964),(1377,1783483730447679532),(1378,123157382897716),(1379,810716109090758708),(1380,11363716799950899028004),(1381,36573732709031619284246566),(1382,1085497268072390820),(1383,26598766355970296459288584),(1384,11437512784544503603238),(1385,136904701649097),(1386,3514711),(1387,3247018815224130355231),(1388,131954817900616),(1389,9335160511064878760114),(1390,8412616123095850721344),(1391,139103321989303),(1392,224855832674310),(1393,136904768676053),(1394,2454458795566506023752210066104342),(1395,10330573038178678259729),(1396,11437512780696078565398),(1397,100067437764742),(1398,812120101421584147895967621137),(1399,14610298722576773791788),(1400,9224480046622218576019),(1401,72844901930781155439952032),(1402,3514697),(1403,118761685950660),(1404,138548935098421),(1406,12544240882069076066377),(1407,98966516178996),(1408,1787965337157812228),(1409,72845455265533977341075596),(1410,123155772080213),(1411,8523404687681584226503),(1412,99135643847059385736527913),(1413,67102393593621030745907350),(1414,10330613578822467108881),(1415,292185285143085369019565793321),(1416,9076816018191838306482),(1417,8412616116498780954676),(1418,10920940906132697063462),(1419,138552827191382),(1420,136352864346197),(1421,1022569303526508530567683047428),(1422,10920981438529343397926),(1423,109961632456776),(1425,109964048474184),(1427,105563585945664),(1429,2793753),(1430,3481929),(1431,131953475952692),(1432,12080873557),(1433,963857187447693335),(1435,11437445230550092947487),(1436,1121506264082874432),(1437,138550545711189),(1438,1540287703248609311),(1439,1135044007442743360),(1440,170427993604127),(1441,105564391350312),(1442,138553900974177),(1443,100067638419510),(1444,131953475723316),(1445,131954281029696),(1446,136353804632183),(1447,131953610170422),(1448,116561118240852),(1449,100066027806774),(1450,138555109081201),(1451,41210733388109899868707539066578862216),(1452,136355548995704),(1453,1121523316177813670),(1454,1076465326785740958),(1455,123709488275652),(1456,9076811514592278274246),(1457,972895730301067411),(1458,9150553435095270719608),(1459,109960826789897),(1460,3800484172986658979881),(1461,8892344075504450134176),(1462,86871888273438),(1463,2109588502523850122466429564805128),(1464,138553498476640),(1465,8302007728900270194847),(1466,8892393607403165769904),(1467,131955623436372),(1468,1135024764445753439),(1469,999917878961578119),(1470,107599010100150317097787465),(1471,75564874335441879278280861),(1472,1040455223679312073),(1473,138552693170293),(1474,1139548160853319868),(1475,1013428127551529120),(1476,138552693170260),(1477,138551887863880),(1478,138553766912100),(1479,138553901129830),(1480,138550679904310),(1481,99136086640982995342229521),(1482,8892402626148500578480),(1483,8892371099301170454694),(1484,8892371100950437871782),(1485,10330573020586626433041),(1486,15237433991633413005350),(1487,1139527260400418869),(1488,1396163716931960863),(1489,136352327770232),(1490,74357830281905344559308966),(1491,76472860093845647872565441),(1492,9076816013242291151026),(1493,68010268423848631332905102),(1494,3246919721187780321288),(1495,16912769145),(1496,8892375604550803497161),(1497,138550545686580),(1498,1117016416471720056),(1499,4564081967666118052877509807964262),(1500,12618036867212637823049),(1501,136352864411737),(1502,9335034403677772824780),(1503,1130533264211607716),(1504,9298185943824139460677),(1505,125355601207437),(1506,18777556473199826381419965279472074758),(1507,30830486416546749686530052),(1508,1067478469435760772),(1509,93696104915636158038458375),(1510,421967749342159459622661963987299036446724),(1511,569520428339955512702639071392),(1512,614091105568188096418153734264),(1513,1396180759832092691),(1514,4827787959666039078896062853021704),(1515,71335183677961896250114180),(1516,262472003526792244406432153644),(1517,886400735277397602011667947561),(1518,40878608940755437874414784485063458949),(1519,7674638256168252850309),(1520,8302007728900203085969),(1521,232759326963709250412671655944),(1522,8302007724501753921695),(1523,1035950524204638342),(1524,968354193227153521),(1525,138549740380200),(1526,14905446628855839596585),(1527,9187491980683735875782),(1528,136350716665896),(1529,10330613570576129982486),(1530,11437512784544503578655),(1531,105564391579688),(1532,6862963503626974257287),(1533,131956429291616),(1534,9150553421901131186296),(1535,42041541452770861791971978035911262340),(1536,9150598493085333971064),(1537,8892393607403165581487),(1538,307042983687519092713074475052),(1539,3099395317541934088198),(1540,138549739921448),(1541,1008926177124515936),(1542,1026929028479910053),(1543,103669373997104265484214340),(1544,812125239614630480494455209992),(1545,8892375604549595537584),(1546,91884819155575961547014160),(1547,42041541452770861791971978035911262343),(1548,1396146124343336982),(1549,1121519465470361654),(1550,7121298999746992775313),(1551,108203214755541699464142895),(1552,623994323909329222978881552548),(1553,869298644079050780),(1554,10367493556174091436087),(1555,107598678076773038438522948),(1556,8377402724799867251619418779992086),(1557,84628386437738941538181137),(1558,105565331456053),(1559,99135754527527676485877801),(1560,108312969494662),(1561,76473450488747290592059524),(1562,125354795368533),(1563,819742003734659205),(1564,10920940921525859852293),(1565,123708883837075),(1566,136347495702615),(1567,116561654906933),(1568,107603142224867673168977988),(1569,138551350992993),(1570,123156577591336),(1571,72845418376549429549342860),(1572,8892371093253319286929),(1573,105564391006261),(1574,86871887847441),(1575,8892375604550803300525),(1576,93393320049403090404974596),(1577,136353669652553),(1578,8892375605650314944687),(1579,981902380337037398),(1580,7932987261437885997188),(1581,7969961829224622252167),(1582,12544308437712955416644),(1583,1139547058992291960),(1584,1261056276323024901),(1585,68009752068149049088393352),(1586,16644571233),(1587,1950107019310710792),(1588,116558702215221),(1589,1396180210076278806),(1590,257518127491198470972730687496),(1591,14228357173),(1592,93091900318791571029205033),(1593,124825944730198607066185750),(1594,1121526065091354820),(1595,9076770979996407218326),(1596,1139547060267057237),(1597,12618104422856248696854),(1598,1121527164602982497),(1599,74962182511230070920511590),(1600,1035925232349929606),(1601,8892393620598513279152),(1602,9187564039927510933664),(1603,8892344075504382976160),(1604,4503229787095005882048728666259588),(1605,3088695),(1606,9224480049372071608498),(1607,1544798997779505174),(1608,1121531562515169481),(1609,13872496543862660726837),(1610,2454421654342791547861161648398358),(1611,15237433991633413062711),(1612,10330573038178879586321),(1613,3247018805878281461768),(1615,1031443076219478163),(1616,9335079445721360408708),(1617,13503521126143398363185),(1618,13872496536165005320245),(1619,70126220906302428560302276),(1620,5111761501465225093730987721425028),(1621,74357129229057803783684231),(1623,8043649714781443809426),(1624,136352327729265),(1625,8523368657784919343254),(1626,1117016410968490069),(1627,881448370657337264749968695332),(1628,1031443076219551945),(1629,1396163717401862197),(1630,1540279456911474719),(1631,71335183677961894102401192),(1632,1121527164602982598),(1633,9076770979996205965462),(1634,92915712581717),(1635,89464348029142593159110664),(1636,113643491687314119574593577),(1637,1013427026965782674),(1638,136904701575369),(1639,131956831395942),(1640,118761551708365),(1641,10920940892388331929617),(1642,1130525566757953671),(1643,9335137995816192082120),(1644,75264709150086392659574868),(1645,238047958712351),(1646,136905372786904),(1647,136904701681880),(1648,11437445230550093045801),(1649,80273342496881),(1650,74357239927539943622721671),(1651,299617156619166284277745000470),(1652,8191327264457945768071),(1653,1121518367436087431),(1654,136904768684247),(1655,999917878962077875),(1656,136904768676041),(1657,136904768757975),(1658,9335137996365948010660),(1659,574473397570472581674774593668),(1660,36573806527536961952342057),(1661,13909241396177664458807),(1662,609133602681357510002217107588),(1663,1121512868400496694),(1664,9335097462319832539309),(1665,1112515016539152585),(1666,131955623100481),(1667,131956428742752),(1668,138554573062240),(1670,103367511432038939214929939),(1671,1121522215793909961),(1673,1134987379439861881),(1674,549705528586604144961552375943),(1675,574473699433001609407595872390),(1676,92369446412328),(1677,9187491977934352736390),(1678,4219246329085289787507094672441476),(1679,1396163717603188789),(1680,116561118371924),(1681,136354475253880),(1682,8892375591354986004653),(1683,138555109671032),(1684,109964048703560),(1685,16107700349),(1686,138554572243009),(1687,15033958525),(1688,138553498501185),(1689,138554572243041),(1690,1139547060267761784),(1691,10939760727),(1692,136355548954721),(1693,864771401797632121),(1694,136354475212865),(1695,98967321485352),(1696,1139547059461750880),(1697,1139534414608662568),(1698,609136625549358428175966994583),(1699,1139528367697477686),(1700,139099160346652),(1701,1121523316177797284),(1702,1121512867729432660),(1703,5131974576753019250232571558920232),(1704,8892407117650882560162),(1705,68009715161141307633746065),(1706,5132046384530070529386114024505440),(1707,6653194914736109980405180312191028),(1708,1139534415011627092),(1709,1040457422299799716),(1710,1108013067185733795),(1711,1044962120633180246),(1712,139103321096220),(1714,68010121088617062100770900),(1715,136904701550793),(1716,123708883886237),(1717,8892402627796627103889),(1718,1031444175731146949),(1719,103367511432040588549742614),(1720,1261096412255535112),(1721,118210990203001),(1722,11437512780696078639145),(1723,1076480171736342663),(1724,16644964449),(1725,933441852307332245141569478694),(1726,1139543212379906212),(1727,12886237305),(1728,8892402629996657107120),(1729,107601666485343975495229541),(1730,136349911810101),(1731,76473450461726243993059496),(1732,1139543212245418147),(1733,113643491687329514750935081),(1734,1085493418573504675),(1735,1035942826683719814),(1736,1116972980930379873),(1737,103366625961301253099692054),(1738,74357239914028594649227399),(1739,864771401797632097),(1740,222656809418758),(1741,1121514519011147972),(1742,136352327729239),(1743,136347764326487),(1744,1769950940997140484),(1745,9187564047074940551344),(1746,8302007724501754192031),(1747,574473397201542202149601345668),(1748,8892375604550803497156),(1749,9187564042126802657476),(1750,136903627808964),(1751,74357756422862658516672710),(1752,574474002033400409435856822470),(1753,1076479072627450006),(1754,117111814070405),(1755,13872496543862660603957),(1756,8560329707622524969126),(1757,118761551593619),(1758,589389831148963305959171850832155127349270),(1759,10921017467326362361892),(1760,72846304040972139433107652),(1762,1121528812863676617),(1763,136905372655817),(1764,138553499181212),(1765,105565196886068),(1766,98964368711732),(1767,2475676756727030871907466699316289960468070408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13542bc854d13ed 0x202c58446838a72 0x1c262cb85eb0b7a 0x1f3c0738b0d04e5) (w 0x239c60f8d990d06 0x1ee454b8b4103d2 0x203440187e90f36 0x64433d85eb12ca)) (q (w 0xeac36d8067124a 0x1bac0df87090766 0x336c473468389e2 0x194c2d0882510a2) (w 0x27da3e7c9090c76 0x14e434a86c11b5e 0xa241b387cf0e56 0x2bb422e88a302e2))) (q (q (w 0x1c241d586831aae 0x25ac0df8b130db6 0x8ac2a5854d084a 0x2d2422f874b12c6) (w 0x17ac3ce89710b2e 0x13c431089730dd6 0x182c4a180e1024e 0x25f46e6896d0df2)) (q (w 0x27da070c20d07b6 0x2b1a106c4750902 0x14f44b5422b81c2 0x25f4070896f0456) (w 0x8ae0b68b7281c3 0x18b222fc14b0ab1 0x382278c84b0a86 0x330c4fb460b9b96)))) (q (q (q (w 0x25ac6d6849d085a 0x52c076811309ee 0x1644106878111ce 0x1c26b420d8df2) (w 0x27dc1d285711b2a 0x10b466e860f0a5e 0x25ac6d6849d15c6 0xf6c37c811309ee)) (q (w 0x239c0bd88a289af 0x135c0a4814b02ae 0x13c20bdc20d01ce 0x2cc44b5420d82ea) (w 0x212c10689f70a76 0x117427b8c2e89af 0x2fbc2c9896b0756 0x135c2b684a30a5e))) (q (q (w 0x13c61a48b3689af 0x5bc4738cdd12e6 0x2cb43c88a5109ae 0x834461817b0f2e) (w 0xb64171894300ce 0x3820bdc60b084a 0x153c59b420d8e76 0x186c0bd896889af)) (q (w 0x1c2c2eb820d12f2 0x20ea0bdc50b0df2 0xeac2a7c3fb085a 0x14542438425161e) (w 0x25c44a185df0dd6 0x25a433384248c17 0x182e4a1860b0c43 0x187430d86211285))))) (q (q (q (q (w 0x25b40708973165e 0x32e44b5462182f6 0x2d043f38ad518f6 0x36aa316c0f50ad6) (w 0x5bc64288950726 0x1454212862d11ce 0x2cbc0c186bb0d72 0x25a40df80e10dd6)) (q (w 0x25cc4a184250cce 0x18b6171817b12da 0x182e4b683230c15 0x239c44a816f1909) (w 0x174c42e87e91742 0x182c29d88930cc2 0x25c439d8979090e 0x6fc33389690c5a))) (q (q (w 0x18841718943084a 0x384390817b12da 0x9e433c417b92e6 0x1cf4070460b8d1e) (w 0x18b618c83668c43 0x25a2341c2950c65 0x25b4276832311f2 0x3c40de877a8647)) (q (w 0x1a9635286b31052 0x1c2a3bdc27119a5 0x182c34c479d8c1e 0xca4337883e8c17) (w 0x18844bd43298632 0x17340298aea8c43 0x86434147cf8b96 0xcec41282bd0572)))) (q (q (q (w 0x8bc31d87229007 0x25c44018367060a 0x250c06980dd15fa 0x14544b482e3084a) (w 0x1fa453e888919ba 0x259452188311056 0x1bb4386890912ea 0x124436b84b70646)) (q (w 0x25e43028abf12d6 0x5ec37b80e10e76 0x8be310896f12f6 0x25ec11780f50849) (w 0x202e212897a845f 0x121c2cd82e31aad 0x19846d185cd08ba 0xd245a087370372))) (q (q (w 0x1fa459688971016 0x290c418882d15aa 0x1c3411788e701de 0x25ac25b83230dda) (w 0x1cec4bc8605157e 0x25ec0bd86f701c2 0x27da117c62112de 0x150c299880b8cda)) (q (w 0x48418c86c70f9e 0x2e6c4738b31069a 0x3d452188310f36 0x12dc19186ed0566) (w 0x1bdc3028abf12d6 0x2424399827902f6 0x18844b782891146 0x25e411782851286)))))) (q (q (q (q (q (w 0x10944bd80e10e76 0x5d457f422f92f6 0x181455f896b045e 0x1bdc070873b12f2) (w 0x25ec310896f02f6 0x1b1e2858cdc845f 0x25ec310896f02f6 0x20a64bd80e1165e)) (q (w 0x322106c20d12f5 0x8344bc40cb8196 0x14cc4058892841b 0xf7422e8b310a86) (w 0x1c8403389710bea 0x5bc642896901c2 0x8bc2aa856b11ce 0x2afc4b5882912da))) (q (q (w 0x5ec37b820d0c0a 0x202e310896f12f6 0x25ec40582e31285 0x5041d58d449017) (w 0x1fa452688031216 0x20ae07a8827103e 0x1fdc412810b10d5 0x1b7c0188a45000e)) (q (w 0x12b41bd836b1a96 0x181406980dd1056 0xb64171859b0922 0x32c0b785430dee) (w 0x109416c89431662 0x1b5c405859b05c6 0x321455f896912d6 0x5bc10683230c0a)))) (q (q (q (w 0x15ac2b2856911ce 0x25b4376822f0aaa 0x25bc0bd86f71052 0x25ec07087210c42) (w 0xc6484897512ca 0x1462065c47d1825 0x4b20bdc2791166 0x314365412d8242)) (q (w 0x127425a8525138a 0x1ef2062c59b0dfa 0x19343dd420d8dfa 0xc60188dca845f) (w 0x1be4283849d09a5 0xc8e32787ba84f3 0xdae20b856d0b11 0x67201dc03b1795))) (q (q (w 0x26613b816b0132 0x8320cec2891839 0xdbc256420d8bfe 0xf44659436f81ba) (w 0x1ac1e1831a895b 0x146614486348637 0xc607087030061 0x18860188ac512f5)) (q (w 0x19da0afc15f1931 0x10c41d1463584b2 0x36c6d044318056 0x10f621d843c8f7b) (w 0x25b4405c0d711a1 0x6e00d838a9053 0x60a415c8a9147d 0xf24102482d9a06))))) (q (q (q (q (w 0xfb44bb43c98dfe 0x6b4219865d0a4a 0xe5c6ad8af10b5a 0xf241cd88350dfe) (w 0x1d6c52045258b36 0x193c16882d5135e 0x180c2cd81ad0b5e 0x85c2538ab88eb7)) (q (w 0x19741f68c5512ee 0x1732435c6ff1282 0x1bfc29682c90c6a 0x1b2c25282af0c6b) (w 0x1dc244ac29b0dfe 0x19dc2e682cd859a 0x85c44a86c10602 0x31c16743018dfe))) (q (q (w 0x1d7c38f82590d96 0x16c4180820f03a2 0x103c20983930c9a 0xa6c37f894110d6) (w 0xf241cd88350a4a 0xc063ad86030b36 0x7443af8259059d 0x2ec431a42598dfe)) (q (w 0x114417a801507a6 0x166c37f8885059e 0x1284360800d0536 0xbd625380c7094a) (w 0xe8c32e83ed0029 0xabc2d885af085e 0x166c37f852d063e 0x1284360820b000e)))) (q (q (q (w 0x1732157c4a7094a 0x1bfc15782c905ea 0x2ec41e942af8b36 0x114417f8101002a) (w 0x3444285cd059e 0xabc36582fd0e3a 0x83c37f859b0536 0x1bfc1578769059a)) (q (w 0x24a44a442af8b36 0x16bc32782d105aa 0x74410b81ad1a02 0xb3615780130b36) (w 0x6b42d782370561 0x160c38c801485eb 0x14964948a40894f 0xf4c36584a714a5))) (q (q (w 0x85c12c8101018e 0x22142e6845105ea 0x3400982af059a 0x31e14d859b0dfe) (w 0xac410b84a91751 0x16bc1e9864f082e 0xabe00281b10736 0x96433b864b17ad)) (q (w 0x22142e68051079e 0xa6c37f83c903aa 0x53441c42cd8b36 0xb3606382cd102e) (w 0x6144278d7d1271 0x129e39c89d2879f 0xf3c4a0452d906a 0x19cc1e988848b07))))))) (q (q (q (q (q (q (w 0xac446d81d10ebe 0xb3400281b10736 0x85a166c29b0b36 0xbd4158865d063e) (w 0xabc2d885af073e 0x61c0ea83750362 0x1bfc2e685cb0ebe 0xabe063829b0b36)) (q (w 0xbd614d859b05e9 0xbf436585230951 0x7544428051059e 0x31c14d859b0dfe) (w 0x20d416a84a68c6b 0xb3406386350eb7 0x2a31ac2f5042e 0xbe433686cb0a46))) (q (q (w 0x16bc1cf82b10cba 0x85c31a81b10b62 0xabc14d859b0dfe 0xf4a166c2f5059a) (w 0x221402883750736 0xb340e8867304b2 0xabc063829b0b36 0xb5439c893c855f)) (q (w 0xabe15782cd8b06 0x213c49c8d8d1139 0x35b46d4801085f3 0xb3c17e86cb093e) (w 0xa6c2e483d300a2 0x166c62a8c4f042e 0x19b437f82af05f2 0x7540d8852c859f)))) (q (q (q (w 0x16c419e837285fb 0x192c16a82fc867b 0xb3c2e881d5067a 0xabc17c859b018e) (w 0xcf461885ad0dfe 0x166c16785d103aa 0x1bfc15782f9018e 0xdd40d8833c859f)) (q (w 0x166c2e685cb03aa 0x1bfc15782f9018e 0x148e671883685fb 0xbfa2c1c33d0362) (w 0x754442805104b2 0x31c14d859b0b06 0xbf437f82af05f2 0x96639e886480a3))) (q (q (w 0x1a1c18083fb0a1e 0xe5c1ba85ad0c96 0x14416783c90736 0x1bfc15782f905fa) (w 0x1d6a028c0c70b36 0x160c0d881ad1452 0x127436580c7067a 0x1bfc2cd829b00a2)) (q (w 0xf4410242af859a 0x19b432e42058dfe 0xac42d7800b063e 0x166c1b98c31073e) (w 0x20dc325875a859b 0x16c42d681b117d2 0xbd410b8b11059a 0x17442e58d5d03a2))))) (q (q (q (q (w 0x814063829b0dfe 0x1972166c59b00a2 0x1b2c0e88ba50e4e 0x2c58884a3042e) (w 0x16c42d7839f0562 0x1bfc17a83750362 0x166c10280c70536 0x31e02882cd0796)) (q (w 0x240c28a5519ed 0xabc16683c5018e 0x1462cd8051040a 0x2a72063c84f1271) (w 0x17fc3008a3d05a2 0x24a451e420580a2 0xb362518ada855f 0x18041688a9d1961))) (q (q (w 0x14610280510bfe 0x8160d683310561 0x282c27784ff13b5 0x105c33b42cf94ee) (w 0x54c45d42f58e3e 0x253c0a6895085f3 0xc060d6838c85fb 0x2c604d84770161)) (q (w 0x27a218fcd6d0b59 0xcc6318895d0bf6 0xcf64fd814d1415 0x1ffa1c6c49f0969) (w 0xe5c191439f8a76 0xf260bb8be08647 0x192c2e4c6110b5d 0x213c49c818b030a)))) (q (q (q (w 0x318401f80e48317 0x1fa407a8cfb0572 0x21d2072c8810f36 0xae22fdc52f0a76) (w 0x124407a84e50fbe 0x12c12a81d68c63 0x172c2e7845b0dfe 0x18d6090814284ab)) (q (w 0x31a393cd89018d 0x14f46ac40c79b1a 0x1d7e29e8a668eb7 0x34323b8c16d1aa5) (w 0x1b6c31747df8dea 0x20de2518ce48c5f 0xf82065c6110195 0x14246e043e18a26))) (q (q (w 0x21ae2f88c10909f 0x2482442c6e51b15 0x1b6c65b48958da2 0x22a636c8c709147) (w 0x10aa45dc3cb1b61 0x13ec0af442b8bd6 0x230e2748c2a82bf 0xe1a05dc2910175)) (q (w 0x1bcc67343878db6 0x242620d8bb691cf 0x10f2490c5df1af5 0x17ac2c0443d8de2) (w 0x1a361c0868c8b03 0x2dba24cc6f50931 0x1bcc01d493989da 0x8d62f282348077)))))) (q (q (q (q (q (w 0x28ba4a1c53d1475 0x289a4a4c9eb0bce 0x24a22edca2f0bb6 0x17e451f4963829a) (w 0x5341be45f992be 0x5345d9496585ba 0x25964b2896981be 0x2e524b4c05112d1)) (q (w 0x22e44b7c6610512 0x1e4444b8b9b0e6e 0x246c3568c9715aa 0x15ac4458349135e) (w 0x138c0a686e70e8a 0x952271c0f512c6 0x121c33685750782 0x8be1c9822e8d5b))) (q (q (w 0x246e29980d911c1 0x1ab41178977029a 0x258c2cd84e31202 0x25a44ca80030bae) (w 0x1ce40a6896512be 0x2cec16e837c89c7 0xc2f4895f0d5b 0x5342718a2f029a)) (q (w 0x1ce42ed44e38e72 0x25962718003029a 0x25a651385f312bd 0x1a624b8caa71125) (w 0xa1424385d70866 0xc271896906fa 0x25ce0a6873912c6 0x25c4b9891b12ed)))) (q (q (q (w 0x1ce41be8969050a 0x138c4b18003029a 0x11d422d44e392ca 0x258e00585229237) (w 0x25964f585fd12bd 0xc0a687390d5a 0x1ce44a4400389c6 0x2e041c989088d5b)) (q (w 0x19ec2db884f041a 0x111607a84449213 0x252608980f115c1 0x1664a4805915c1) (w 0x1f024a4c21b0b45 0x1f062978125195e 0x26b44ce8003133d 0xbb417582bc92e7))) (q (q (w 0x1b4427a870485d7 0x79c00c8c5085db 0x6540df82491592 0x13d63078cf28033) (w 0x25d60018b3913d1 0x25fa4bcc42916e5 0x1744af49c58eaa 0x279630d8cf29397)) (q (w 0x10a42c949f79a5a 0x21c643889009453 0x238251dc61d19e5 0x295606b8a458a7e) (w 0xb844be8a6793fa 0x257c1708b3b12be 0x19c2768be294e3 0x3374696433f867e))))) (q (q (q (q (w 0x2a262fa8cc6950f 0x28ba54ec54311c1 0x2a744bb4a9f950e 0x44c2b7857502b2) (w 0x325c19f87911202 0xd0407a806709da 0x238219fca710aaa 0x199c54f456f82b2)) (q (w 0x74c1aa4a9d94e2 0x1fdc6a28b5b012a 0x5240ae83ab1172 0x1e6456a81131216) (w 0x1bdc07a83590566 0x34521aac6010b36 0x28fc0898ba50292 0xf4c41887490f36))) (q (q (w 0x17341d584511216 0x1f9c15c81b916b6 0x12dc2cd860106aa 0x3d41a083590566) (w 0xd5664d89010dee 0x6443d98a471145 0x1ac414a863309e6 0x13ce2fa82bd0572)) (q (w 0x34c27989b10fc1 0x28bc1aa8a2701ba 0x3d433380670922 0x2a7426f851113fa) (w 0x76c4ea8a390682 0xcfc1ed86f514e2 0xd5629d8976867f 0x3b443844f38a5e)))) (q (q (q (w 0xdac4bb487181ce 0x337429d884b13ca 0x224a1b5c511147e 0x14bc4bb882d08aa) (w 0x27ac30d8487190a 0x14ec1b58a0d067e 0xdae2888749147e 0x16f41d5858b04f1)) (q (w 0x165c15c87e514b2 0x183c5178a27037e 0x1d242eb8a3f19ba 0x283424e887115c6) (w 0x14443778341067e 0x224a1b5ca7106d6 0x167c2e985bd8cc2 0x242e297897690e3))) (q (q (w 0x2964438882d144d 0x6fc29d82b90fca 0x186c2438a2f0682 0x3d43a48a3f19ba) (w 0x29c41b589eb0a22 0x20b44fb8a0c905b 0xd6a1b5c36b13d6 0x44a416c06102ba)) (q (w 0x290c02a85550182 0xeac3cc8ad50806 0x139415c86310fce 0x1bbc1a081bf01ea) (w 0x27942438a2f141a 0x1d2451f8cdd0c36 0xdac4fe8a710a2a 0x135407385608183)))))))) (q (q (q (q (q (q (q (w 0x24045b985730292 0x1c245d6845d0756 0x289c5e081bf051a 0x33cc27a8a2f0bae) (w 0x13dc538806719ba 0x28341a086ef0a16 0x27f406089eb067e 0x2bd43a48a3f06d6)) (q (w 0x28342858a8686d7 0x18c606089eb067e 0xae415d81351201 0x28bc0df85eb166e) (w 0xdac3f3885b0c62 0x283428586ef0682 0x29c406089eb067e 0x17c52c80ba8183))) (q (q (w 0x92415f81e70fca 0x2ea09ac5df032a 0x1f9452c83ef01b6 0xcfe16f80e08177) (w 0x299a1b5cb3b13f9 0x3044d7833f01be 0x265416a80e08183 0x1d8c4ca40e18182)) (q (w 0x38606f80e08c63 0x30606082d51329 0x27f40608a5512f9 0xf4c12b40c181c2) (w 0xe861d08b5e81c3 0x13fc4fe8a6313d5 0xbbc3ea476389f2 0x1d8414a80bf17a6)))) (q (q (q (w 0x88c0cf87a50ed6 0x165c5258c27003a 0x327c1eb40bf948e 0x2324173419f801a) (w 0x1cd419b82b10c22 0x20d44be81b10736 0x25dc47083c301ae 0x14bc29f86c90d8a)) (q (w 0x143c29d819f1972 0x304520800313fa 0x67e15985b7141a 0x24d42ed865b0e09) (w 0x1bc42db83ab033e 0x30452084ef01ea 0x16e467d419f941a 0x1c1443b8a4d01ea))) (q (q (w 0x24d427785b70bb6 0x88e0608a410de2 0x2402177c0c10a49 0x121c17743378692) (w 0xc29789fc85df 0x1f0a1ebc0c11482 0x12ec15c84430496 0x33e40df85d30322)) (q (w 0x227c1bd895f0b4a 0x1e3c49d805507fa 0x164c29f814911c2 0x143c07a89d51472) (w 0x289c2cb800313fa 0x291c44087e904b6 0x1c1443b8a9710f2 0x24d427785b70bb6))))) (q (q (q (q (w 0x88c0608a410de2 0x76c05f424b85de 0xff4201837b0c46 0x16dc3c780d700aa) (w 0x1c1444087e910f2 0x28e429f88e110b2 0x27f428780f513aa 0x1994177825b0006)) (q (w 0x289c2cb824b147e 0x13bc3828877152e 0x29042ed86f1126a 0x360a05fc5b70182) (w 0x1541da83fd0c7e 0x22043cd878f18c2 0x13bc3828879148e 0x741da424b8de2))) (q (q (w 0x165c2d285a10c7e 0x13bc3828879148e 0x55c522401d8de2 0x741bd89c91172) (w 0x27f42878a390496 0x1f7c17782230006 0x293407a84c3092e 0x16dc2ed870510ee)) (q (w 0x257c378893509de 0x290405f855519f2 0x25da00eca270182 0xfec1c8897108aa) (w 0x257c00e8a3f0c3e 0xf5c05f855519f2 0x27f42878a2705de 0x760608a410006)))) (q (q (q (w 0x18444af8235147d 0x14bc4c783fb0c32 0x143c0cf801d072e 0x290400184ef13fa) (w 0x283407a86f10182 0x1a842ae81f4803b 0xb7462140bf8d3e 0x25f405f81bf12be)) (q (w 0x286a05fca1b0da6 0x29020cfc0c10e8e 0x286a0fac0c10006 0x29040fa82238e86) (w 0x2cfc0fa8d308497 0x31ca0fac24b1676 0x1d6450d425b8d3e 0x130c34f870485df))) (q (q (w 0x9721ebca4d10fe 0x17fc0e985cf009a 0x110e4848222809b 0x27f41258525941a) (w 0x259424382228497 0x127c64645a18bf2 0x85c4bb82a10e3a 0x250437f8c5507da)) (q (w 0xa8611783230b36 0x14bc2878ca712ed 0x8bc2d087431436 0x175c0fa89fd072e) (w 0x28bc4b289690bf2 0x28bc292895f0bd2 0x17e44b489650bd2 0xa84125432392be)))))) (q (q (q (q (q (w 0x1ec40f3424b8e06 0xffc2aa80550fd6 0x11cc33682550372 0x14bc11142558352) (w 0x3d412a82a192ee 0xe5c117818d09de 0x28340fa89fd1ab6 0x257c12589950886)) (q (w 0xa82125c59b0646 0x28340fa89fd045e 0x24a412583c50782 0x1a7c34d8982845f) (w 0x9562a288d08497 0x3064053874d04e5 0x6f40f481e70436 0x2c044d987d100b2))) (q (q (w 0x2c2421d8813081a 0x246457a830d121e 0x1fa43cd87b914fa 0x1fd4440887910fe) (w 0xb7c50582d11312 0xdc4ff8545141a 0x17d42cf8a051372 0x37403384f70702)) (q (w 0x234406f896d01a6 0x952150c99f01b2 0x1cfc506825581b2 0x37c4b6803713fe) (w 0xef2150c2a10b3e 0x10dc32f430d95c2 0x3cc60342398472 0x6be14181ae877b)))) (q (q (q (w 0x1b143da8025156d 0xffe2fe8c2e8507 0x130221bc4310475 0x281c310444381de) (w 0xc44bd8bb312d6 0x149429e8bb28a4b 0xc6310803112f6 0x98a229c4530bb1)) (q (w 0x36446e45258836 0x15042988c568b43 0xc5e18b80308b73 0x176659b8c8b1109) (w 0x2344071853d13d9 0x37c4f645db8a8a 0x14f412a89ec8bf3 0x1d0c39c89ff141a))) (q (q (w 0x18862438ab084ab 0x6441348079044d 0x1e652386430442 0x27b2113c3270061) (w 0x1c4c50d42698542 0x1c12150c17702d6 0x1e64528887f18d6 0x1d8a193c6e90f22)) (q (w 0x108c1de462389be 0x260a1dec5a50b46 0x8ba31fc0f50dd2 0x12ec31f422f8c06) (w 0x1c1443b8a4d173a 0x2fe0df827d017e 0x130c25dc731064d 0x44c34f8791149a))))) (q (q (q (q (w 0x2934125463f8f1e 0x19c5f9878f0f22 0x2fa125c0f50dd2 0x2fe50d80f50dd2) (w 0x1abc15f81df0779 0x196e1a48326877b 0x16943fd84070715 0x77c357876f178e)) (q (w 0x33e426187df0982 0x19c07a86e91596 0x313a02bc05f00ae 0x88a0efc59b0bfe) (w 0x1e421c5c8e10a7e 0x13bc089878f04b6 0x154033882a84b7 0x1d0c3a0825b192a))) (q (q (w 0x3b437484ef0ad6 0x13fc11a46658692 0x2e1c51f8a2f13d6 0x14ec4bb884b111a) (w 0x127437485030a5e 0x12dc2e28036846b 0x14ec44689768d37 0x1a8624e85030a5e)) (q (w 0x8bc4f5865b17e5 0x1a8450d84fd006e 0x24040a580ed096e 0x257c40083230716) (w 0x1a843328a0c8d43 0xe2c480814b0956 0x1a864af88010646 0x199c4f5801d017d)))) (q (q (q (w 0x8d200eca0d09de 0x74111890101da 0x200419186a1145e 0x1a6c4f540bf92be) (w 0x8d627e832717e6 0x21ea34dcbe509e5 0x293445c80570912 0x21e443b8061148e)) (q (w 0x289c49a87f50f1e 0x2754255850f045e 0x3d4374832312be 0x12ec089448989de) (w 0x27ac033863e8d43 0x13bc07a86e90912 0xc8c00e8a2f141a 0x2ba244c95f1002))) (q (q (w 0x1f040858bc30086 0x200c3b881430186 0x22043f480cf01aa 0x275451c8a270fea) (w 0x1ba44af82b31282 0x13bc40080f5024e 0x26c23b8575141a 0x12240ab88b9017e)) (q (w 0x10c68e40af8716 0x1f0408581ad0362 0x103c3b881430186 0x30e04d84770aea) (w 0x6b40ef81fd0b65 0x30c1af88250166 0x164c25980af0b36 0x25042ba84770136))))))) (q (q (q (q (q (q (w 0x28bc05f81270566 0x257c4008323003a 0xe2c24481571172 0xd0c17940af89e6) (w 0xef2061c715052a 0x291c52684c50d66 0x17c06787e90f36 0x1e3c440887910ee)) (q (w 0x8bc51389350fea 0x286c0ad824b13d6 0x3d42778a2f015e 0x257c2558a0d003a) (w 0xe2c40086e90646 0x42e2e28452815f 0x4fc6658c9f179d 0x135437e810b028a))) (q (q (w 0x42e2b985030ece 0x3fc08183a11069 0x97c058410b8216 0x28bc0ab89991172) (w 0x2204446878f0f72 0x9c015846500ce 0x33444f587f50a5e 0x20d43ca862315ee)) (q (w 0x1ba407380ff0206 0x24d45138503093a 0x24a464389ea804f 0x2a5c43b870509fe) (w 0xeac51781bf07ca 0x9c3b384d50dfa 0x15cc0858a27126a 0x2fc05782230a06)))) (q (q (q (w 0x2004374832312be 0x136c27940278716 0x1843c784ff13d6 0x29ac0bb80ed1172) (w 0xd6425b80371436 0xae49a81490dd2 0x293445c82a100ad 0x21e443b8061148e)) (q (w 0x3d427787f50f1e 0x289c0a486e913aa 0x13c45174057926a 0x2be3f4858b068a) (w 0x111c10c8197011d 0x1f9c31d865f0f42 0x2d0439684870d2a 0x174c33089290692))) (q (q (w 0x289c4ea8a39037e 0x2e044bb40b1926a 0x21740588a2f111a 0x27ac29d80af10a2) (w 0x22e4030878f09fe 0x29ac073850302ee 0xdc24e802b1436 0x12ac49a8057141a)) (q (w 0xae0a486e906b2 0x27ac27f865b15cd 0xd642bf8a6b0b8a 0x9c1b2802b0446) (w 0x257c40083230716 0x24041a4823480af 0x22e40bb816b1436 0xc8c013814900ae))))) (q (q (q (q (w 0x29aa02bc95f1002 0xd6402b80ed0e86 0x29aa02bc801004e 0x8bc4f5824b0cca) (w 0x283400e84ef145e 0x5241b2802b00ae 0x12ac191838b004e 0x764af880106b2)) (q (w 0x7600e82df1481 0x276a013c73f1345 0x1e34406402b80ba 0x18c2358b93015a) (w 0x18e14b868280af 0x2b60a6873d03e9 0x2be50681f513f9 0x2372058c2df0061))) (q (q (w 0x42e05880bf81ae 0x49e2a1853308c1 0x139444588fd17ca 0x14fc4fc413f8522) (w 0x42c16c8991027e 0x42e4f385150162 0x2e1c06b812711b9 0x279c058810b1412)) (q (w 0x49e03087c88217 0x1c1c11281e71aea 0x641248b690176 0xb644c881bf03e6) (w 0x28c41ac85df0dd6 0x4fe4ad81950dba 0x4fc0b5cccd1455 0x1be46488a2305c6)))) (q (q (q (w 0x31ec65c89f8827f 0x288c64886bb0aba 0xafc3f380bb15aa 0x1bd4148895b037e) (w 0xb644c8816b01ea 0x4fe171813f1412 0x144c50480ad13f1 0x42c50b813f0a1a)) (q (w 0x4d2056c0b113ce 0x174057410b837e 0x4d606f89ed0e7a 0x4fe39e805d144d) (w 0x2d120b5c5131971 0x2ec0fec8d70a96 0x359c0b5813f01ae 0x7f209fc8f90d76))) (q (q (w 0x4fc24d41fd81ae 0x28742228291027f 0x5ac3708d67131a 0x4fa111c8f90d76) (w 0x23e4370829101ea 0x89602e8994827f 0xb6409a813f0e7a 0x359c0fe80b1015a)) (q (w 0x272a09fc0b1026a 0xb8c09f822f8e7a 0x97c1908018827f 0x2da42ef80bb15a2) (w 0xb0450186dd037e 0x5ac09f8a0112a2 0x359c47c86bb0dc2 0x2b41718359026a)))))) (q (q (q (q (q (w 0x1c1c093413f8162 0x79c315821f1aea 0x2da412480bb0032 0x1bac0ca85df03e6) (w 0x2ec6704019837e 0x2b46e3813e824f 0xd4c3278068827f 0xca2034c35f104a)) (q (w 0x2b8c4ed423586c2 0x1a244b0424b93b2 0x276c5718c3e852f 0x2c439e89eb00ba) (w 0x1b7400c42a1827e 0x183c4f089df05e7 0x253415083218c0a 0x4fc16c898505c6))) (q (q (w 0x4fe05680b106b2 0xa864a78ae312a1 0x203a191c6f90f39 0x121c3f68be7008e) (w 0x150c59889868653 0x224a1c5c2a70a76 0x37c4c382f707c2 0xe2c4ac8455089e)) (q (w 0x262c2438c850a42 0x4fc16c861b054e 0x265a17bc0b1015a 0x11543ff89c30032) (w 0xfec1f086d912e2 0x359c29e83290182 0x145424385210c36 0x454181438b990a)))) (q (q (q (w 0x1adc35e87a102a2 0x1ccc0c187e7115a 0x244c1af828906c2 0x23cc34b88930692) (w 0x247c4e08be508aa 0x14842aa861b01be 0x3d46428515090e 0xca447d883a822b)) (q (w 0xe2c08a8ad30e16 0xb8c30d82a706b2 0x45664284870a2a 0x45429d854318dd) (w 0x10cc66e860a822b 0x1454243861b081e 0xc0c1c585f88607 0x4561718359022a))) (q (q (w 0x153c30584330a49 0x2e1c27a8ad315c6 0x121c6428521022a 0x27ba08ac61b0a2a) (w 0x1aec0b5830381be 0xafc05d8a0f0f3a 0x3d44a98291037e 0x2ec66e8a108177)) (q (w 0x2ee3778dc513fe 0x45405d85130605 0x2b409f82e305ee 0x14fc46641158162) (w 0x27744ba89d901ae 0xd64058813f022a 0xbdc67989da85ef 0xd64171894d0642))))) (q (q (q (q (w 0x4544ee80b1015a 0xb644c240ad827e 0xc82056c115015a 0x2614171894d06b2) (w 0x5d4345411585b2 0xbde5288912827f 0x92e06f88c30495 0x92c17bc2f70f21)) (q (w 0x35c46681711156 0x23c40b3868a8497 0x45409f89dd0496 0xb8c4a682d9130a) (w 0x7cc2c24115815a 0x4fc02e82c0827f 0x280209fcdc706b2 0x359c09f8a0f0446))) (q (q (w 0x4fe2a582d91b8e 0x4fc4a9822f0541 0x1adc395863b0a7a 0x37c4e388f906c6) (w 0x7a09fcdc70c36 0x4fe09f818b06c6 0xc0a111c0df129d 0x60c47c822f8e7a)) (q (w 0x23e4385850d015e 0x5d4634424b8c36 0x1cf4190c0df13de 0x1aec37c816b015e) (w 0x4d4190416b8496 0x1cf44ff4135815a 0x45409f816a8497 0x37c4c3416b815a)))) (q (q (q (w 0x186c67881348643 0x2ec4c54135822a 0x231400c88d68177 0x2ea194c8d51182) (w 0x2ee19481750e7a 0x289c51782f31329 0xd6405d432992be 0xb6436c8d670a26)) (q (w 0x359c16c832901ae 0xd6409f816b026a 0x2c41718115015a 0x4560ba80be8177) (w 0x28aa09ac0d70061 0x1e444fc824d1ace 0x22d42af88c301be 0x23744d4817111fa))) (q (q (w 0x45450b84e9026a 0x2644171895b06b2 0x279c16f803105b2 0x343a056c0bb015a) (w 0x1bcc08541158a1a 0x1434666410b8522 0x4fc00c8a2a827f 0x282408a8a230dba)) (q (w 0x2644171895b015a 0x279c16f803105b2 0x24a2056c3590176 0x150423041158a7a) (w 0x36f209fc531170e 0x35e20b5c6e9032a 0x1744944171815a 0x24a2126c0ad147a))))))))) (q (q (q (q (q (q (q (q (w 0x279c1268a09027e 0xfea09fc0ad147a 0x16844fc424d8786 0x28f409f8175022a) (w 0x5c450b4115815a 0xb440184115822a 0x14c02283fc827f 0x5c6219865e80a7)) (q (w 0xca630383c51035 0x121c1e386790d2d 0x15c43d485528717 0x2a9420784170743) (w 0x15c422d43bd8cf2 0x10cc34a43c3877e 0x136c2c886790016 0x1c04165834f06be))) (q (q (w 0xb2e24385090652 0x2c25182c70b21 0x294c0bb80a50786 0x5c4219820b045a) (w 0x1e04380800515be 0x13e44fe40a58a12 0x1a14052422d8e72 0xca4308859d0596)) (q (w 0x212a052c4870a12 0x1a541de867902ea 0x2456f838b014a 0x121c28483290e02) (w 0xb1e2a1800a814b 0xe2e0ba85331096 0x1354073822d0f1d 0x320c017805507ea)))) (q (q (q (w 0x10cc21a8931036a 0x1b4c06583950a76 0x142419486e30062 0x1ce41b541b5890e) (w 0x6d4005852f15be 0x52416b8adf0b16 0xe2c19c8367040e 0xb4456f80a50a12)) (q (w 0xefc1d040a58596 0x27f20dac40f082e 0x14ec39c822d81be 0xd942c9856d0016) (w 0x6d41688031014a 0x1c0424385090716 0x2cc463440a595be 0xa0469241b58062))) (q (q (w 0xb4639c80ae8597 0xb42194cadf014a 0x14ec194433995be 0xdae297800a8653) (w 0x2402087c3c1021d 0x8cc017438b8e72 0x2e541fa82390cbe 0x164c1b286970d2a)) (q (w 0x142438be708a2 0xe641b5810f15be 0x313444d402f8a1e 0xe2c077872f0226) (w 0x13bc38288810f36 0x24d412a86e300aa 0x175c3088da515be 0xbc40d88ed07fa))))) (q (q (q (q (w 0x143c29f839906d6 0x14842c9402f890e 0xca40178338821f 0x248a017c115014a) (w 0x233a052c91f09c6 0x25da194c8d10006 0x200409a436b8e72 0x2b7c159873911c2)) (q (w 0xfea09ac3390a7e 0x41c0808c5906ea 0x541b983fa8717 0xe2c2c882630022) (w 0xe2e3808509078e 0x100c20d83c900e5 0xe56007850916c2 0xefc20d85330669))) (q (q (w 0xb5c1c5891f072a 0x106a19ac701090e 0xe2e0bb83c9021e 0xefc07385910835) (w 0x1cc4368b571736 0x2214440879b0716 0x247c471892f09f2 0x1c04009800f120a)) (q (w 0x2b7c49a85090f02 0x1644131438b8752 0x1c04284810116c6 0x20dc26d8010872b) (w 0xe663808509020e 0xe6456f83951a25 0x127455d88728733 0x187c303838a8743)))) (q (q (q (w 0xe641d083350c22 0x121c05681350e02 0x357a09ac02f022a 0x2b7c5d743358c0e) (w 0x229c21680528717 0x316c3648107090e 0x195405440538a12 0xd2c554834f0e66)) (q (w 0x103c24380530153 0x2a620780a880a7 0x83c065871f1375 0x104c56f81d91902) (w 0x121c25280a9114e 0x14c20882a30202 0xb5c380838b0b6e 0x2b7c3038b8e80a7))) (q (q (w 0x32e56f8b8e8153 0x1b241b98045114d 0x2a0442780bd16c6 0xb2c55480cb078a) (w 0xe2c28484870152 0x41c0808410808b 0x1161c58053008a 0xce2029c28918c5)) (q (w 0xbc09a80450a76 0x2b7c5c5402f822a 0x4ec018402f805e 0x192c0bd8698808b) (w 0x1d0c5b840a98bfe 0x32e02e8254817b 0x27fa080c2a71465 0x3514256410780ba)))))) (q (q (q (q (q (w 0x19dc25f413587a2 0x26220ecc2070277 0xa8e66f850700ba 0x83c165c2a50599) (w 0x1fdc58382ff12b2 0x166c5ff8007000a 0x81c65f42cd9a8e 0xb3420786570cee)) (q (w 0xb8c16f8cd70b36 0x166c0e7857f0dee 0x73e66f82a30c02 0xa8c0e78cd7137d) (w 0x144c2868d46839f 0x14442858d468547 0x337c15181cf1316 0xa8e3e78696839f))) (q (q (w 0x2654166c73f12fd 0x14cc4624339839e 0x10cc33680e312b2 0x166c2c687dd0546) (w 0x1bdc19c82df084a 0x262c28889870c02 0x6c465f40e399be 0x215c32e83a30b5e)) (q (w 0x81c0e983d3081e 0x166c25f85cd0b96 0xce616f89c483a7 0x265419c8b47130d) (w 0x262c28880e31322 0xb32071c1cf19be 0x73c4ca80e305c6 0x109c34c867681c7)))) (q (q (q (w 0xb410383a3081e 0xce62d68961197e 0x38e07181cf0b8d 0x14342838cd71695) (w 0x1cf44d7805d0582 0x1d2c66f80e305b2 0xd2e32e8cbe839f 0x14416d8d87146d)) (q (w 0x103c00280e0869f 0x352c42b82330366 0x18042cd86f718ea 0x142c283830281c3) (w 0x73c028803119be 0xb14365438b81c6 0x1c10584a90e3e 0x103c20b83a30696))) (q (q (w 0x144428a8d1b01c2 0x17340ea85cb00a2 0x34242cd86f70c02 0x30450d41d599be) (w 0x12a416288bc8733 0x32a4105800705ea 0x74420784170696 0x166c37b85d104ae)) (q (w 0x145428880510c02 0x32fc217834a8417 0x38410582ff040e 0x144300859b0a2a) (w 0xe2c66f81d51a12 0x27fa070c0e3039e 0x176c4ff41d5829a 0xc41c580e100ba))))) (q (q (q (q (w 0x38607181cf00a2 0x33741fb832b069d 0x144300859b0c96 0xb1639f89a08417) (w 0x82c1cc82d90a22 0xcae06f899c85eb 0xd3e018834b8e7e 0x82c1cc82d900a2)) (q (w 0x38c0708cdf05ea 0x14607182db039e 0xb6c4c582e3137d 0x26242f68cc481c3) (w 0x14442858717130e 0x1444c680e10afe 0x2312070c2db1322 0x2652071c0d70a96))) (q (q (w 0x38455741cf8eaa 0x14f44c540e18c1a 0x38c018420b806e 0x3844a2805d0416) (w 0x82e5a7899500a2 0x262c0e7854516a5 0x10944bf8031006e 0x2644070894501be)) (q (w 0x146105898700a2 0x3860a6875503e9 0x14406f842512fe 0x1464c8820b130e) (w 0x34820e7c7551345 0xb54018820b81be 0x1cec060805115be 0xbd639d80c10a7a)))) (q (q (q (w 0xc406f853d13f1 0xb6439f89aa8717 0xbd416a838b0182 0xb642b142f580a2) (w 0xe2e17a8051142e 0xdc01843a18e8e 0x24040aa8bf2877b 0x152c41443c393d6)) (q (w 0xf8602e8a1a878f 0xe8416c87491341 0x14602882f50716 0x17417ac73f0731) (w 0x27fc57183028717 0x181416c89a10716 0xc21d0c98b00a2 0x262c1d083f585aa))) (q (q (w 0xb1e29982c68743 0xc21fbcd4d13d9 0xb34212c2df01be 0x2afc6a380c1130e) (w 0xe8437b80510c0a 0xe84028860519e6 0xb6416a834e884f 0x1bdc0288605157e)) (q (w 0x10b602e85f8869f 0xd3c06044338062 0x1bdc55f8cf30866 0x109c028860505aa) (w 0x1cfc060434f8742 0x1aa41ae87228743 0x20742378b7d0c82 0x243c3d583ad15c2))))))) (q (q (q (q (q (q (w 0x2cb4426888f1612 0x13dc36d88231526 0xd3a1aec15d0bea 0x1d2c1a744278e7a) (w 0x89621382248867 0x261c1a7842508d9 0x337411289890a0e 0x10cc195422580a2)) (q (w 0xc416c8cdd0a0e 0x146028822505aa 0xb5629c854d1381 0xb02015c02b13d5) (w 0x1efc1a7805d0e96 0xd3c11282d900a2 0xf2c2e74051884e 0x1b7c65442258cda))) (q (q (w 0xb2a1a7c0050746 0x103c60b42cb800e 0x166c17f86770fee 0x8de11b865e85ff) (w 0x20fa213c5571add 0x1814103866f18fa 0x10d66c989168867 0x3ee07d83b10981)) (q (w 0x10042e78d770805 0x166c14b87ce8803 0x1bdc2c682a2852f 0x18042cd80510566) (w 0x7544f742a399be 0xaf403182b883ab 0x303a222c2b300ca 0x266c56e885309c2)))) (q (q (q (w 0xc44184444f9346 0x9e2184c2b300ca 0xbfa188c3cb0af2 0x14415986f70ce6) (w 0xd0402842ff8c02 0xb1c61d837488a7 0x119607a8b3288c3 0x100209cc00b0271)) (q (w 0x2542027c043009e 0x1d541cc4401806e 0x11b644889a1142e 0x34aa237c38b13fd) (w 0x14f42bf839919ba 0x1226008896288ef 0x27fa23bc2df08ed 0xdc5fd44018802))) (q (q (w 0x11b402e80379542 0x337c17082df08ee 0xc2236c03119ba 0xb8430084b7006e) (w 0x1d4c0fa40378062 0x254c4a7895b05fa 0x2bf4595811285fb 0x1d4c4d58a2302c2)) (q (w 0x3d40a681f50922 0x267223bc06709d2 0x47608e847708fe 0x285c4d08755015d) (w 0x100417e811d03aa 0xc41708051006e 0xde300846d199a 0x1e4c2aa8d710b25))))) (q (q (q (q (w 0xf743b9844f08ba 0x1bd41c0863d0eaa 0x73c276806701ea 0x7d401b85d7199a) (w 0x476300814d00a2 0x2bf4413835d18cd 0x4744d58a230702 0x1940a681f50922)) (q (w 0xdc2bf86010566 0x13b4033805101ea 0x1d5402e8398823b 0x11b408e899d13f2) (w 0x276208ec0370afe 0x4744cd89e701c2 0x2802070c46d199a 0x54244411d84d2))) (q (q (w 0x23742a283a0839f 0x9a6682874901b2 0x1e0c03e84070125 0x3b44d980d90efe) (w 0x19408980570156 0x1e343cd846b0566 0x15e27b8b93101a 0x1514060863d0ee5)) (q (w 0x64402b8157118e 0x85461c81bd0376 0x203440287b9163a 0x144452883d1726) (w 0x19c27b89a31356 0x231c5f0829880af 0x5cc593407d81b2 0x2b744cf805700fa)))) (q (q (q (w 0x384134899d1336 0x18042eb846d199a 0xc41708aa1006e 0x74c5ee8ca8806f) (w 0xdc55740578b36 0xde66e803105be 0x6e4362826f0ac1 0x1d6a03ec5cf0b96)) (q (w 0xe2c4f640938cda 0xdc4ce89ef0a16 0x58c231840c81c3 0x44c521891d0aca) (w 0x1e8c3cd8a4d07ba 0x1d945708827103e 0x34c1d683b108ce 0x17d440480d901ba))) (q (q (w 0x1bd415980651346 0x58e03389a701ea 0x19b406c8299118d 0x14544cd81630546) (w 0x14439f89a1128e 0xc4170803709be 0x142c4cf416381c2 0x4744ed41739342)) (q (w 0x58c39f817283a7 0x335c0e94163806e 0x74e4ff89510a2a 0x15e4458815d00f9) (w 0x6e45d688f71892 0x302c583866d044a 0x364469854d0a72 0x14344a989dd00ce)))))) (q (q (q (q (q (w 0xad422981d30a16 0xb840b1839900ba 0xc402886f70c0a 0x1f6070803709be) (w 0x1f401b850b1569 0x57601b817313fe 0x5cc0ae850b1369 0xe620aec07d006e)) (q (w 0x3840ae814d1a56 0x141c237407d80fa 0xdc03e85111342 0x208201bc03105be) (w 0x53c01b80b10e96 0x158c05880370062 0x4e201bc0b1006e 0x14344f5407d8022))) (q (q (w 0x144c4f540e1815e 0x14544ff40e181c2 0xae02e87210056 0x277433d80bb1645) (w 0xa9209cc50b0a1a 0xb2c5ff414f800e 0x277409c8ad882bb 0x2b209cc50b0a1a)) (q (w 0xac3a5899f0e8e 0xf1a015c05d0272 0x145c01b82a700ba 0x4e601583db0afe) (w 0x4e44ff85110bf1 0x158a09cc03700ba 0x53c45e416385c6 0x32fc32b872517fe)))) (q (q (q (w 0x19dc12b82070996 0xa9c02882b30dee 0x141c01583db006e 0x58c300859b0272) (w 0xf6c66b414f98fa 0x58e09c85070056 0x142c0b1814f0ee9 0x5740e7414f8272)) (q (w 0x195c0ec8cbe82bb 0xacc37b814f02ba 0xf6c01b82a700a2 0x166c09c85070056) (w 0x4ea0a7c1630c02 0x166c02882b30dee 0x2fea09dc20f0c02 0x83c285867718fa))) (q (q (w 0x58c0a7813b05c6 0x158c181413b8272 0x2c1c2e582ff05c6 0x18042cd86f70a16) (w 0x141c0b1802b07b6 0x4e409d8037054e 0x142c3c389ee8277 0x1f3a0a7c1390a0e)) (q (w 0xd9c4e085950cda 0x1534110853902ce 0x1c1c07588f30676 0x2b4406b81b5060a) (w 0x29441088d751226 0x1ecc3d88a91148e 0x17d4172877706b2 0xa9c15981db00ce))))) (q (q (q (q (w 0x1b744fa86ef0e42 0xa841718b5081d7 0x17402886f701d6 0x142c4f7802b006e) (w 0x4e4283813b13e2 0x6d2015c14f0c0a 0xac0dc822505aa 0xdc153814f0c0a)) (q (w 0xdc06f81390a0e 0x3ae06f80368057 0x4e60158cdd0f0d 0x1ec4528810d057d) (w 0x4ee03382910eee 0x73a09cc54b0271 0xda0a7c5350a8e 0xac66e8747017e))) (q (q (w 0xf243ad402b8272 0xac5cf8036817f 0x152c29e88428273 0xac09c803702bb) (w 0x1d2c1cc402b81d6 0x73a0b1c9af0273 0x145411741d388f6 0xac66680e10a26)) (q (w 0x266a070c03707b6 0x35c01b41d9815a 0x89666e8b76841f 0x36d466183110211) (w 0xacc37b8007000a 0x8be24e850700a2 0x127428380e10105 0x95e2838cdf045e)))) (q (q (q (w 0x95c01580eb13f9 0x95e39e802b11c2 0x31606285490029 0xdc15383390b5d) (w 0x9a6300859b01c2 0x337a12bc20f04ad 0x314432426f8a16 0x8bc17181351176)) (q (w 0x27bc4698507093a 0x166c300826f124e 0x3ac02882b30dee 0x12741178082818b) (w 0x3844f788d30a0e 0x892062c0c501d6 0x237209ac53f0a16 0x4d466e82258e76))) (q (q (w 0xe6407580c50a16 0x1b1c69540c58056 0x4d6062802b0732 0x4d40158d2f0731) (w 0x3161078257018a 0x83c062853f11a1 0x4741718950826b 0x38406289db026a)) (q (w 0xacc2a18056845f 0x2344070802b00a2 0x180409a820f018a 0x15e37b822f05c6) (w 0x9a4403864d069d 0xb8c02b820f8546 0x4d4117859b0c02 0xa9c02882b30dee)))))))) (q (q (q (q (q (q (w 0x314070802b006e 0xac39f8a0c80af 0x15e0628057133e 0x15c4ff802b162d) (w 0x14fc4634057818a 0x19421f8ac2818b 0x294415f81bb0566 0x4d614880f50dea)) (q (w 0x67a117c13b056d 0xf0a0cfc02b0e76 0x25da12bc90105ee 0x10742e785370cda) (w 0xa2c0dc84350756 0x1945268b9d084e 0x28e407a86f50566 0x157427d84b7015e))) (q (q (w 0x204623897684d3 0x219c29b88250a92 0x22e414484330632 0x59c1348791161a) (w 0x36c06b88e104ae 0x1d2c4d782e312be 0x2bc51f84fb0c0a 0xdc1cc894113d6)) (q (w 0x3d425b80e10056 0x2060cf805100ae 0x37c4fa42578e7a 0x28c45098605157e) (w 0x9a601b819f0dee 0x2541e981ed1a95 0x2d433684310472 0x123434b8699016e)))) (q (q (q (w 0xac4a78a15050e 0x2afc02b84b701c2 0x37c03380550dee 0xdc15381b502d2) (w 0xd9a04ac6f7157e 0x1f5c12f8a511006 0x8d42fa82110fb2 0x7b6159806513e2)) (q (w 0x144159859b041d 0x3840158037054e 0x1bdc55f8057096e 0x7b4184813a841f) (w 0xb8c4a7820f13e2 0x254089873f133a 0x34406d81b502d2 0xac01b82a701be))) (q (q (w 0x13b402880f50dea 0x2274040825704d2 0x2afc02b84b701c2 0x22a409a40958dee) (w 0xb8c4a741358522 0xd0c09a80df133a 0x2a445288cbb1a3e 0x2afc04a87930f22)) (q (w 0x95c1348051006e 0x25602b86f70102 0xd9c0a188490631 0x193c25888250192) (w 0x352c2cd8297159a 0xaac108818d141e 0x14414882a70566 0xdc04086d90056))))) (q (q (q (q (w 0x1bdc0708cdd113a 0xb8c4a98057096e 0x19b425f413584ae 0xd9c2a483531816) (w 0x78c507825f0b36 0xaa418485370276 0x254c03382b3060a 0x4f209dc0db01a2)) (q (w 0x2d6c6a287f70096 0x193c1d580c9104a 0x2b342cd84c10962 0x63450785551a96) (w 0x4ec1558211026a 0xfbc3cc8ad50226 0x1f843f287e71522 0x1bd401582a70566))) (q (q (w 0x38437b889d0db2 0x3ac4f78cdd096e 0x19c06b81fb11a6 0xa4407a82e312a6) (w 0x13b413480951a5e 0x14401b80570102 0x18b2025c257025e 0x3262cd8297174a)) (q (w 0x344184825f0fb1 0x8d42fa80db06ce 0xcec0dc80c9141e 0x7ec0258cbb057e) (w 0x254c03380d711a6 0xacc04a8d2f05c6 0xac01b8291054e 0x4bc02880f50dea)))) (q (q (q (w 0x2274040825704d2 0x15c25b80e10dee 0x37c55f89f88057 0x67c50b80370dee) (w 0x2372015c2570056 0x27e406b804b8a7e 0xac3028a1701be 0xae12b819f006e)) (q (w 0xac04ac0ad1a51 0xae040819f01c2 0x23c44ec84e51115 0xb8c117894e8193) (w 0xa8c2e789f10372 0xeac44c87370cc2 0xd242b5866b0fd2 0x3d437a88f31226))) (q (q (w 0x324386834b09da 0x1bdc55f829101c2 0xdc02b80810056 0x32601b80df00a2) (w 0x33046518a89141d 0x1cdc3de866110c6 0x254c1f7889900ce 0x1fa41d583b1075a)) (q (w 0x15ac33582e30fca 0x23dc69789130692 0x1942db84ed0e7a 0x15c37a80370566) (w 0x204386819f00a2 0x38404a80c90056 0x3362064c081033e 0x23f4276873d1116)))))) (q (w 0xa4437b80c913ce 0x15c0708051006e 0xae0158081033e 0x35c4fc804b142d) (w 0xac30280df0e7a 0xae040819f006e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262470492037476332793527459884),(1,123703179010133),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,287235942837641611328084156457),(13,11953868503918762827785),(14,9298118385985264091260),(15,76473450452703651844030626),(17,515044718053547161499015979150),(19,125357211492452),(20,6936718953624775114885),(21,2040039),(23,8301904128510815764552),(24,1474612),(26,2654550175237601619135848983813537964417168734711540162564),(29,886458763716739102561779728391),(32,129659876868988179732037639),(34,76473782548131926531915828),(38,596759038545247553771170816135),(39,574474001738252496559116836999),(41,72846082603469412171366536),(44,1012719580189823891987524673568),(45,89464347903039054343880711),(46,2072663),(49,262463237633895815541051154436),(50,1491011),(52,596757225119624645330263621791),(59,125357748953220),(60,69288544868722721246115820953237954577),(61,126035128835749417312296977),(62,981900731069595794),(65,8412688192243150422148),(66,40878385809486463042676092985440387230),(71,389300641935207681905832873525591345864708),(72,1139543212245352635),(73,9335138000214372917332),(74,1121506266767556680),(75,1085494517682479280),(76,515044718680813029445344657553),(80,14905446627756126617644),(82,8301998720051278274681),(84,76473450461726245268234402),(86,136902150586440),(87,138552828133500),(88,16711688244),(93,1121528811319328840),(94,16913268857),(95,76472860098354194563604564),(96,138555177050236),(97,1878034033922203674),(98,1013427027032145948),(99,125908377215139),(101,16980295801),(102,124828933210833736237334566),(113,1139527815927349301),(114,933433389199320054398496014364),(121,10330573045876065042439),(123,1396163717401862163),(124,36574286156390378747912223),(125,103366625961301252696891399),(126,959367336615452819),(128,123151745458229),(131,139103255052384),(133,3800484172986658922518),(135,1013430327178821792),(136,31133566412661804285370376),(138,131954348261448),(141,2150128559605231334346751075393563),(142,8412679184485817327657),(145,224307217989731),(147,3800484176835083935785),(149,4888600521324470866560491344502919),(150,6936818032816711508108),(156,138555176222785),(159,12953509940),(166,16979255381),(167,139104328786126),(174,139102515888181),(175,1261061226876813329),(177,138555176779900),(181,71947000872672557847542935447664926742),(184,138554371768492),(185,9187455935386055524416),(189,9335137994714264248482),(190,9335174030108284944436),(191,105563585773621),(192,67707889638215354966122592),(193,1121531562515243209),(197,139103590490275),(205,881448370804924729788666847237),(206,8892199942722308776081),(208,51509734935509093791522631834990166022),(209,10773348927599370608644),(212,1085494517682479270),(215,1085469776657268881),(217,810742502202318980),(219,1026915284316102788),(224,14905446623357811671084),(227,10846928735012546469894),(228,252559716987521837668862312452),(229,10847144912193109417990),(231,131956026753228),(233,8855450585157538005193),(234,1139533865390080096),(235,819750800968704134),(236,1121506265894813760),(238,13208332683068297371689),(239,1085494519158710445),(247,1026930677478531177),(249,3984960646211910934569),(250,138546787311701),(252,1085495618804056136),(253,869283245211238428),(254,1035945019129471029),(255,1121518367436087446),(257,72544293960501566989910176),(258,1139536611954278573),(261,116561118371893),(262,1085494519158989007),(265,623997043918618371249631985827),(266,10920940906132697063460),(267,102266259734690),(272,107598678058756990325727277),(273,116559507267624),(274,131951865339932),(275,139101174472756),(276,1085495068981567653),(277,8302007728900270186641),(278,138552693194805),(283,1135037413527748797),(284,138554371768461),(287,402911604467305548626650698080924291088388),(291,11437512780695877312527),(292,10957829906074121445417),(293,123159664631894),(294,70125667467950870096281735),(296,549703412597462412191520178318),(298,14362288214),(300,1008886589873487997),(301,299617156656086811613704929288),(305,8043748802220925706402),(316,1121518367436087494),(318,31435871735624143372476457),(319,869296994543485073),(321,4706086068968265568331064403099785),(326,99135754527527676485861417),(329,11363757363134139375652),(342,224854557499398),(343,138555110064240),(348,1396149973036613654),(352,1121513960731312182),(353,2231322579063310946018978504687638),(354,123158188236896),(355,123708883837061),(358,105565331103798),(359,136353804779609),(360,138552828133497),(373,11437512783995016241174),(374,13872496543862660702281),(375,1135039062526099577),(376,6004316231099598000573751083728900),(377,33853723433387551487336489),(378,138555175993409),(380,711654507393851420),(381,981889732597473426),(384,9335083949869669720237),(385,123159530176565),(387,32038969482772916761501702),(389,1013428127148531847),(390,30830781623002576043130886),(391,1026935627428962436),(393,309521885896220999687650746397),(394,1333122667527872517),(395,869298643609600052),(396,869298643609600157),(397,69218862422775455957721223),(399,71335183677961896652873934),(400,116560446799925),(401,1121528813736100055),(403,84931503408416281153953814),(404,8301998720048258031644),(405,116561117970485),(408,1117024662406365289),(410,1085494517279514710),(411,1134993975837974583),(414,1139547059529613432),(415,136902150684724),(418,1040453574143418569),(426,9298172442926835679356),(429,257518126310462718574569111560),(436,80273342496835),(437,1135026966690889849),(439,6896306499370463381959342425669638),(440,8892362091552025682056),(441,887298196832829572),(442,896305396087570564),(443,950348591616016516),(444,124804368744580),(446,16913006713),(447,67707815851241259150377056),(449,1044961022799651021),(450,107598678045244540498288645),(451,15385039469420347015245),(452,107598235323386772274356229),(454,120411020501188),(455,11953940565911451246596),(458,68010010372119423368839315),(460,138555176222816),(461,8560320698774204096645),(463,8302016734999879155752),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404100),(468,1026937276964839556),(474,262474421489161483201370275844),(476,12027664488512367419398),(477,9335137994716411928752),(478,1026874047126208553),(484,8302007728900203356305),(487,139103724937379),(490,1035941177416278150),(491,8681893885409724608926462415396886),(492,1035945575865442438),(496,123153624596567),(497,8892362086054467592393),(498,13208413748962578186278),(500,513186687580872898765867096604822324117512),(502,9076883578784056991945),(503,3481897),(504,999917878961037335),(506,16711606324),(507,1121513969188003924),(508,1139537156407820316),(511,99136381716826182610632745),(516,92369446150184),(517,108202698242201285109932073),(518,15053020595190753755202),(520,923326993851793540),(522,932334193106534532),(524,986377388634980484),(525,119860593524899),(530,16711688277),(533,12101528030948740333609),(534,139102583947317),(536,116561655931021),(539,584371778990724007074964283556),(542,886468435123296014099766976591),(544,1139536065150615580),(545,12617996333166656798751),(546,6287839163020111044943508718927876),(547,107598678076772488547999780),(556,8301791526421677801502),(559,3246874675845188001800),(560,8301962684104816435334),(562,117658347823127),(567,1121519466879647809),(578,68916815471344631917691080),(581,257518127491198472072242315272),(585,9335137996364538290321),(588,36876517584271886373928979),(595,1116972980930379901),(599,138552692973652),(604,8437739917780722073242583626604582),(605,84931503408420131189481494),(606,136352328122423),(608,12617996333166656798742),(611,15237433991633413128214),(612,846786653983331404975054176263),(618,999917878962077846),(619,33249260523579137388257311),(621,1013428127551529110),(627,8560262142083443753095),(632,1396172513025007647),(634,1121528813736173783),(652,8892402629996791210129),(655,15385147559110341443610),(657,131951194325124),(660,1085487370991116421),(661,9150634525732254580777),(662,1135043455338201220),(679,70126110225840185393356998),(684,3246874675845255127048),(685,100066162040855),(688,26598655675505854201905160),(689,16107700321),(695,1134992876326363169),(701,123160269275294),(704,10920936402533539455012),(705,4868352778273971378819967776604294),(708,75264118773201901591314632),(712,9076811514592278274198),(716,12618104422856315822099),(720,131951865233493),(724,9335137994714801275044),(732,1139534415145844822),(734,76171219011325637846204527),(735,108202919607636518030991401),(736,9335137994715808047305),(737,8892344072205310886047),(738,125908511531209),(740,8892393618949312946340),(745,13208364209366676987945),(746,71939609662750368669941926),(748,299616552156256480811582562335),(752,76472860093842898354847876),(763,8892393620597372477615),(764,117661971955765),(765,1117016416941883512),(784,4888630234908171157741309091389609),(788,2271892347914856037619194541916176),(790,58337681351883070110957725),(791,13134563722822712729673),(792,1135044003617046582),(793,2150098843603716459575852614696964),(794,67102393593621030745907342),(795,262463237744594295481530769412),(796,108203399286036679835312166),(803,13429734148748914237484),(804,1022569606016082725675769102377),(815,1135037413527748780),(819,463918595274367017),(821,3247018808627060711455),(826,131957436235950),(828,131407076245678),(830,131407076245681),(831,1139534413668458560),(832,12886237309),(838,126034354072504369630748708),(841,8892402627796626940069),(845,623989789847137798515049357436),(846,10330573015088934076424),(848,299612925083649727894871261192),(850,3247000785981274324999),(851,139104327835701),(854,1135033563357323369),(858,4888650044064973364516164249895046),(900,2393579379407613799390024682512422),(903,8892402623947866505385),(915,139103590449315),(919,10330573045875393929224),(921,1085473625552068770),(922,8707894651364685815941),(936,105564056035449),(943,139102516789344),(944,1751936540138848260),(946,1769950938648330244),(948,1108009767241474203),(950,1823994134176776196),(951,1842008532686258180),(952,8301967182756440096913),(953,126034501659974905216278596),(956,3547445),(957,10920981455571303841809),(958,1769972931565568044),(960,8302007728900270465183),(962,136349911810133),(964,16913399905),(965,3514641),(967,299617157098853705928763686920),(970,118211795820677),(972,3514649),(973,3547417),(974,1121531563320582360),(975,136353670201464),(976,3514655),(979,3252517),(980,9076811516241478590662),(983,8412679160296561352741),(986,70126147096801536703266948),(988,3547433),(989,1085497268072390852),(991,138551351017569),(993,1819512527466643500),(994,1842030525603495980),(995,14942340130748496445506),(996,277330607695589446404865884176),(1001,9076798001593164415059),(1002,126035018231867610875183154),(1009,3137847),(1012,3547447),(1015,80273342496875),(1016,3252549),(1017,123156577525800),(1018,13872496534515737878569),(1019,609136625549358428175966994566),(1020,7261870196599025378302320429162534),(1023,981897982156013608),(1029,117658213859381),(1031,72846340934460285912645768),(1032,1026900988382969956),(1033,14610298737421724516418),(1034,900800198816596040),(1035,954843394345042004),(1036,864771401797632064),(1040,138551350796352),(1042,869299742987010207),(1046,257518126937683543927755554833),(1047,126454307012693),(1050,1134987379439861884),(1051,9076811514592278274183),(1052,963850593599782998),(1053,574473094970082798742581878982),(1056,819735405523927094),(1058,1035908187637710950),(1061,8892344072205848141984),(1067,76171182117838041390874820),(1071,9335137996365947699364),(1074,1008886589873487968),(1075,8892199942722308792465),(1076,32704555895081730669069113375939151433695290867716),(1077,99136381775375726545518600),(1079,1026913082138239049),(1081,123709354000547),(1082,1117012568181407864),(1086,36573806527533662142373929),(1089,125354795368501),(1092,3416445),(1094,8523409190731657134287),(1097,76171219038349435975893196),(1098,1693419988264484949),(1103,72846082639502610793832584),(1105,107598235323386772274618404),(1108,11363757328498919055401),(1113,1139516821281816738),(1119,1139533865322020917),(1125,125358553636981),(1133,1139514621721690274),(1139,36573806468968724037967894),(1143,5050929125818604741797487737716870),(1148,1121531563320451273),(1153,13208377720165559099433),(1155,4464598511229095051300),(1156,8892371100951109099721),(1157,9298172440177586831484),(1159,12101519022650443767849),(1161,170427993727007),(1162,403595656811166602008797437958),(1164,126035128849273411341033549),(1165,72846562295392469364818062),(1168,113945538607230190308630566),(1170,287233222680611878381157646344),(1172,16913399929),(1173,7121262956101197553687),(1174,4564081967968275707289125445165120),(1177,15052921508301967499268),(1178,138553766912117),(1179,13134545706772720951337),(1180,257517825333530544712203034632),(1181,222655534047238),(1183,1035937876733272169),(1185,626468994951386405203506135172),(1188,881448370804924729788666880045),(1189,1008892084880941089),(1194,8486529217774857560160),(1203,9298185943824139755625),(1207,72846230253987596780839023),(1208,76171219038349435975893189),(1209,9150598488138068787264),(1211,1135026966690889852),(1212,8302007728900068868255),(1216,586853704731496090487578239174),(1228,89464975227449398050234376),(1241,1787965339640979460),(1242,131955757334593),(1243,735403486688466248008510922790),(1248,981901280825409620),(1251,139102583947348),(1253,92367298945064),(1254,591805464962424588981524570308),(1255,968371787091099795),(1257,1116972980930379896),(1259,968373436358566035),(1266,1121528813467656393),(1296,131955623403604),(1300,1013431976446238880),(1307,76473745654667421163258044),(1309,1121528813467656361),(1315,3416421),(1316,28413003779752411122548744),(1317,107598678058758090038738980),(1318,3383639),(1319,8892393616748611764393),(1320,3383607),(1323,292182262238213492791027351569),(1324,3481959),(1325,12617996333166656643094),(1326,105015575683230),(1327,846776247694729353),(1328,6936696435076882391180),(1329,972894631594893445),(1330,124809201172684),(1332,8301899612812734611484),(1333,9297884160865784561694),(1334,7121262956101197283358),(1335,16980295843),(1337,8006751685094735937600),(1338,9150310206077084893214),(1339,136352864346199),(1340,13208945173718607781929),(1341,981897982155915292),(1342,3416405),(1343,9335137994716479037636),(1345,138555109081153),(1346,8191327264457543114887),(1348,89464237222577361335427080),(1349,139104060145843),(1350,262470492037476332793191841836),(1351,138555109081185),(1354,9335065931073784709160),(1355,3383655),(1356,9335137999664684245200),(1357,131956428709984),(1361,123158188204128),(1362,131407076188334),(1365,10920927395334150496294),(1366,1040449725718405270),(1369,1396151622304153638),(1370,16107962433),(1373,9076811512392852299977),(1374,9335137999663073198253),(1375,1121531562716569813),(1376,10773348927599706152964),(1377,1783483730447679532),(1382,1085497268072390820),(1383,26598766355970296459288584),(1384,11437512784544503603238),(1386,3514711),(1387,3247018815224130355231),(1391,139103321989303),(1393,136904768676053),(1394,2454458795566506023752210066104342),(1395,10330573038178678259729),(1396,11437512780696078565398),(1399,14610298722576773791788),(1401,72844901930781155439952032),(1402,3514697),(1403,118761685950660),(1404,138548935098421),(1406,12544240882069076066377),(1408,1787965337157812228),(1409,72845455265533977341075596),(1410,123155772080213),(1413,67102393593621030745907350),(1418,10920940906132697063462),(1420,136352864346197),(1421,1022569303526508530567683047428),(1423,109961632456776),(1430,3481929),(1435,11437445230550092947487),(1438,1540287703248609311),(1440,170427993604127),(1441,105564391350312),(1446,136353804632183),(1449,100066027806774),(1450,138555109081201),(1452,136355548995704),(1454,1076465326785740958),(1456,9076811514592278274246),(1458,9150553435095270719608),(1459,109960826789897),(1461,8892344075504450134176),(1462,86871888273438),(1464,138553498476640),(1466,8892393607403165769904),(1468,1135024764445753439),(1469,999917878961578119),(1471,75564874335441879278280861),(1473,138552693170293),(1474,1139548160853319868),(1475,1013428127551529120),(1476,138552693170260),(1477,138551887863880),(1478,138553766912100),(1480,138550679904310),(1483,8892371099301170454694),(1484,8892371100950437871782),(1485,10330573020586626433041),(1486,15237433991633413005350),(1489,136352327770232),(1491,76472860093845647872565441),(1493,68010268423848631332905102),(1495,16912769145),(1498,1117016416471720056),(1500,12618036867212637823049),(1501,136352864411737),(1502,9335034403677772824780),(1503,1130533264211607716),(1504,9298185943824139460677),(1506,18777556473199826381419965279472074758),(1508,1067478469435760772),(1510,421967749342159459622661963987299036446724),(1512,614091105568188096418153734264),(1513,1396180759832092691),(1514,4827787959666039078896062853021704),(1516,262472003526792244406432153644),(1517,886400735277397602011667947561),(1519,7674638256168252850309),(1525,138549740380200),(1526,14905446628855839596585),(1528,136350716665896),(1530,11437512784544503578655),(1531,105564391579688),(1532,6862963503626974257287),(1533,131956429291616),(1534,9150553421901131186296),(1536,9150598493085333971064),(1537,8892393607403165581487),(1538,307042983687519092713074475052),(1539,3099395317541934088198),(1540,138549739921448),(1541,1008926177124515936),(1542,1026929028479910053),(1546,91884819155575961547014160),(1549,1121519465470361654),(1552,623994323909329222978881552548),(1553,869298644079050780),(1554,10367493556174091436087),(1555,107598678076773038438522948),(1556,8377402724799867251619418779992086),(1558,105565331456053),(1559,99135754527527676485877801),(1560,108312969494662),(1561,76473450488747290592059524),(1562,125354795368533),(1563,819742003734659205),(1564,10920940921525859852293),(1566,136347495702615),(1568,107603142224867673168977988),(1570,123156577591336),(1571,72845418376549429549342860),(1573,105564391006261),(1574,86871887847441),(1577,136353669652553),(1578,8892375605650314944687),(1582,12544308437712955416644),(1583,1139547058992291960),(1584,1261056276323024901),(1586,16644571233),(1590,257518127491198470972730687496),(1591,14228357173),(1595,9076770979996407218326),(1596,1139547060267057237),(1597,12618104422856248696854),(1599,74962182511230070920511590),(1601,8892393620598513279152),(1603,8892344075504382976160),(1604,4503229787095005882048728666259588),(1607,1544798997779505174),(1608,1121531562515169481),(1609,13872496543862660726837),(1611,15237433991633413062711),(1616,9335079445721360408708),(1618,13872496536165005320245),(1621,74357129229057803783684231),(1626,1117016410968490069),(1628,1031443076219551945),(1629,1396163717401862197),(1630,1540279456911474719),(1633,9076770979996205965462),(1636,113643491687314119574593577),(1639,131956831395942),(1640,118761551708365),(1642,1130525566757953671),(1643,9335137995816192082120),(1648,11437445230550093045801),(1649,80273342496881),(1652,8191327264457945768071),(1653,1121518367436087431),(1654,136904768684247),(1655,999917878962077875),(1657,136904768757975),(1658,9335137996365948010660),(1662,609133602681357510002217107588),(1663,1121512868400496694),(1665,1112515016539152585),(1667,131956428742752),(1668,138554573062240),(1675,574473699433001609407595872390),(1676,92369446412328),(1681,136354475253880),(1683,138555109671032),(1685,16107700349),(1687,15033958525),(1689,138554572243041),(1690,1139547060267761784),(1691,10939760727),(1692,136355548954721),(1693,864771401797632121),(1694,136354475212865),(1695,98967321485352),(1696,1139547059461750880),(1697,1139534414608662568),(1699,1139528367697477686),(1700,139099160346652),(1703,5131974576753019250232571558920232),(1704,8892407117650882560162),(1706,5132046384530070529386114024505440),(1709,1040457422299799716),(1712,139103321096220),(1714,68010121088617062100770900),(1716,123708883886237),(1717,8892402627796627103889),(1718,1031444175731146949),(1721,118210990203001),(1722,11437512780696078639145),(1724,16644964449),(1727,12886237305),(1728,8892402629996657107120),(1730,136349911810101),(1735,1035942826683719814),(1736,1116972980930379873),(1739,864771401797632097),(1740,222656809418758),(1741,1121514519011147972),(1742,136352327729239),(1743,136347764326487),(1747,574473397201542202149601345668),(1750,136903627808964),(1753,1076479072627450006),(1755,13872496543862660603957),(1756,8560329707622524969126),(1757,118761551593619),(1759,10921017467326362361892),(1763,136905372655817),(1764,138553499181212),(1767,2475676756727030871907466699316289960468070408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320a01bc2e10061 0x2a9412982070cbe 0x12e243883b1126 0x15fc39f853d0731) (w 0x15e69580c080a3 0x2d82040cd2f135d 0x6bc5ef40c98df2 0x3ae192803081c3)) (q (w 0x152c46080d7067d 0x10944a7413592be 0x4d64a9873d026a 0x1ffa09dc2df1a7d) (w 0x1164297853b0b86 0xe7a09ec35911ca 0x25440ba85331096 0x2b5406b8b3d1182))) (q (q (w 0x144409e89130fce 0x2514018813b129e 0xac4ab82d905be 0x2ee09a867b0176) (w 0xc4111853f0811 0x127455d413585be 0x4d43f9413b8df2 0x2dfa05dc0bb12b6)) (q (w 0x4d6192829d069a 0x25744a887391395 0x350c5f5413d8176 0x2faa0b4c0bb12ba) (w 0x257468c894f0a7a 0x5a442581750176 0x7ba09ec13d0a12 0x1d20b4c93f041a)))) (q (q (q (w 0x2fda03ac0b517be 0x14f44af40b58176 0x2a5205ac94f016a 0x151468c419f9096) (w 0x251c60480b5035f 0x6d65f880b58176 0x78e3258d6d0f75 0x21bc49f81691a9e)) (q (w 0xd2457383270be2 0x13fc46088a101da 0x25340ba817708b2 0x14c409e8945033e) (w 0x1d044af895b15be 0x25740da89470e72 0x6bc4a7413d816a 0x1744a8813d0a06))) (q (q (w 0x2d44ae873912be 0x2d0a09ecc45016b 0x254c09e895d0176 0xa7c01840b5816a) (w 0x4f62418d648177 0xc20b4c32f0061 0xac4018419f8356 0x6be16e80308357)) (q (w 0xc20daca5f0061 0xa6c01841ed85a6 0x83e14e8030840f 0xc2108c31d0061) (w 0x6b401841a7834e 0x6c60d88030835b 0xc20d9c2a70365 0x236c01842238666))))) (q (q (q (q (w 0x8d64eb8030845f 0x1ed2129cc230061 0xe6c0184257854e 0x9be39a803084d3) (w 0xc2143c5830061 0xc040184205840a 0xa0e15382828517 0xc214bc2a71b4d)) (q (w 0x77c018401d803a 0xc609a803083bf 0x27ca09ac2551415 0x6aa14cc9fb0056) (w 0xbec05982310176 0x26c5d5835f104a 0x152c4f640b38ee2 0x8c605880df1016))) (q (q (w 0x2f320d0c3430341 0x9ac132805f0686 0x2b42f281e503ce 0xfbc4dc8a050b02) (w 0xafc0748ad10fb6 0x2c414887d714a2 0xb8c4a881bf0de6 0xd64160802b1406)) (q (w 0xafc07480f10342 0x28143eb8a5115a2 0x1bcc05882911372 0x25441ac82c1037e) (w 0x17e0158a0305c6 0x22a4502824115dd 0x283402f82e312a2 0xb0405882910462)))) (q (q (q (w 0xc14391424186b2 0x2094354836704cb 0x198431d864f0b76 0x248c22e86970d32) (w 0x17ac36c81bf0de6 0x280c1718951015a 0x35c46881670056 0xb040588231141a)) (q (w 0x2224504860f06b2 0xa6e3f28a590fc2 0x2b0c18287110e45 0x16ec412824306ce) (w 0x16c42da85950c9e 0xa6c1f5837b0c8e 0x1f944448b2d14b2 0x21841208ce10fc2))) (q (q (w 0x28140c681931366 0x6fc37989b91246 0x280c2f588a90db2 0x254405680670056) (w 0x2344232816705c6 0x8c4506805f01ae 0xd6416080b10522 0x1e7426f860f0b3e)) (q (w 0x21a2120c25f1412 0x1ec406d8a51152e 0x281412082930b02 0x17c45486d91372) (w 0x2c41188a0d0522 0xb8c4a880ad0bd6 0xb04074802b1406 0x11a4055424186b2)))))) (q (q (q (q (q (w 0x2f344ff88af048e 0x36c0868abf10ce 0x37c15589ed060a 0x1b644dc8a050526) (w 0x2834148805f1152 0x3a42328a090462 0x2b4419d87b70f16 0x19c0f487b114a2)) (q (w 0x6fc37980ad0bd6 0xb8c4a883590582 0x684058802b1406 0x7a43d88a5115a2) (w 0x1bcc4dc8a050482 0x280c2f580b1037e 0x254405680670056 0xb0407880e905c6))) (q (q (w 0x2ae504860f06b2 0x35d41a180db1799 0x6fc379829115a2 0x18ec13241a181d2) (w 0x63412f85af06ce 0x22241f7858103d2 0x1c340d087e10fca 0x183c05586b900d2)) (q (w 0x6fc4dc8923140a 0x17ac50488a90db2 0x2b4033802b1406 0x11940b382e312a2) (w 0x283402f80d711a2 0xb0405882910462 0x19243d840ab86b2 0x28043d78aab0526)))) (q (q (q (w 0xa4445486d9037e 0x1a41b3416792a2 0x1f2447a823d0632 0x44c0af814902aa) (w 0x1e7455f84df13fe 0x23444548923140a 0x97c504860f01ae 0x19c3f283ef03d2)) (q (w 0x1e6406f89ed0bd6 0x1bcc14882bf0fce 0x17c0b380ab037e 0xd641608231141a) (w 0x2b4058802b1406 0x1c8a0d0c2e312a2 0x1c3431d82a90db2 0x282430786b90b5e))) (q (q (w 0x16040c687e11112 0xa4415f87e507de 0x59c05581bf0de6 0xb041188a0d00be) (w 0x2c40158a0306b2 0x8f61718951015a 0xa6c3b283b3185d 0x55413988f50f96)) (q (w 0x804089815f01a2 0x2afc0d084df13fe 0x97c4f6823d0f3a 0x16040f480df0326) (w 0x1f9c1f78b2d0f32 0x183c05582bf0fca 0x2b42f5806702ce 0x6fc37989b91412))))) (q (q (q (q (w 0x17c454802b1406 0x28341ac82c10522 0x2c417189510462 0x8c439d8a0c80bf) (w 0x53450140ab80be 0x11c40e940d18532 0x63418281aa82ab 0x8440d5415f8e46)) (q (w 0x2e1c5da4167841e 0xa1c3628cb88343 0x36ec1fd8405008e 0x26604c8316808f) (w 0x1db20e9c6a30c71 0x17ea100c63300b6 0x10a443a42118ae2 0x24a45aa423d8a42))) (q (q (w 0x1ce457c4241855e 0xee420542439b0a 0x1b540af85a6848f 0x25720afc889148e) (w 0x23c39685d3035e 0x1cfc4d683c9116e 0x1f9c52c87a101aa 0x142426d80e70fca)) (q (w 0x9963218349146a 0x46c54685670a3d 0x2d0435982950386 0x190c3208265057a) (w 0x33bc21c806502be 0x1b8425a837b0486 0x15c424e80e71576 0x237c51a850904c6)))) (q (q (q (w 0x171451285970a7e 0xd2429e8a410e1a 0x264c26d80ff11fe 0xe5429780150276) (w 0x20ca08dc0130a76 0x44c28080d50eca 0x7144ae889f00aa 0x1f843c98b41166e)) (q (w 0xf6c25b857f0236 0x98c05c84ab0a12 0x237c0a580e700ca 0x3fc47f83490a7e) (w 0x5409d899309b6 0x4c29d83950a5e 0x46e1428a4e8173 0x8dc08d81790b25))) (q (q (w 0x33bc44f8071036a 0x11c42b880ff0486 0x142429f82630276 0x14bc00a84db0b8a) (w 0x1c629e853b0026 0x1c417387390039 0x4c1ca813b0486 0x14bc00a80b90a7e)) (q (w 0x164a038c53d0a76 0x1ce451640b986c6 0x14f4038811b945e 0x54284888d0276) (w 0x90424e853b0a5e 0x14bc29e80150276 0x4544d540718a76 0x73c09d8240822b))))))) (q (q (q (q (q (q (w 0x4ee29d852f0a7a 0x4ec4f2853d0235 0x46e24e8509111a 0x257c085801d06f9) (w 0x765c88b8d0e72 0x23fc4ae834909ad 0x227c00e8993144a 0x1c429e81090086)) (q (w 0x39c09d83e313ca 0x1c0428483bf09b6 0x7608d849d1576 0x10e24e8a630829) (w 0xc2c021853d175d 0x24f42848071003a 0x142400e830b0086 0x7609d89e500e2))) (q (q (w 0x1240218d731279 0x1c400e86611236 0x14242b884db13ca 0x17ea00ec13b077e) (w 0x4ec4f2801d06d6 0x7629e852f0a76 0x10e298854104c5 0x1c628484870f01)) (q (w 0x2a5c15d86b10815 0x46e44088770fd2 0x6aa09dc21f1291 0x57e1138b850d86) (w 0x26844ee8d551435 0x5340fa41b5924e 0x6fc379811a8387 0x71619488de8237)))) (q (q (q (w 0x34d20facbbf0e55 0x18442d6421f9096 0x12d211bc3930c9a 0x14a420242418d76) (w 0x2ac4cf42438c22 0x9ce3a589fe84cb 0x282a055c0ab0269 0x2862143c0cb00ba)) (q (w 0x2a3c50c42939af2 0x2994325831e8537 0x127c65c429d8aa2 0x121c239829d053f) (w 0x18441cb83fb0852 0x151c29a829c8543 0x41a151c3e30c22 0x1d0c5b882a58a7a))) (q (q (w 0xa0e1418cb8854f 0xdc430883970c42 0x9400a83748553 0x31c2cd8d5b07da) (w 0x94154837c804b 0x14ec3a182a51a06 0xa8415383710a5e 0xe5c0378282804b)) (q (w 0x741518b7080df 0xa6a012c743004a 0xa8c00e861115c6 0x1c3a141c025003a) (w 0x114434981b303e2 0xf641f9806f1b92 0xa8430883971a2e 0x17ec69141f18506))))) (q (q (q (q (w 0xa8452081f10782 0x94505805d004a 0xaa45d141f18506 0x16a41ec8a411b92) (w 0xa841cb81f11ab6 0x23e2012c283004a 0x9601283970482 0x1ac11b83710aa1)) (q (w 0x32e42e082970d8a 0xe5c0128005071a 0x11cc18d40058c22 0x128403e825706ee) (w 0x963088397018e 0x1ae00884730499 0x152429b80251971 0x1bc1214025800a))) (q (q (w 0xe5c0028537004a 0x9a420a40058c22 0x14dc362807d00d6 0x184406385491972) (w 0x961cb80051b76 0x10541fd84870539 0x184406383750822 0x9601283971b76)) (q (w 0x1ae035847d09cd 0x1be13486c514c5 0x1bc1cb806b0049 0x2622002c611000a) (w 0x12012c55b08ca 0x143c05e4005853e 0x1428280cb000a 0x1be32580bc80d7)))) (q (q (q (w 0x282c2878c3d1431 0x14289850500d6 0x6e40df8c7e800b 0x1f62fb822e80d7) (w 0x2d620f8c53f11bd 0x9066a08a41000a 0x90612080051a71 0x6aa079c0f30559)) (q (w 0x6b40d5419f833e 0x32441b83d48487 0x16ba064c6f90a16 0x1cfc0e1424d9862) (w 0xac20b80c884af 0xfac21d886a8193 0x16e2fe805a8507 0x209432c81ad03e9))) (q (q (w 0x5ec1b382270e4e 0x53412a41f5844e 0x1b042c584d2852f 0x1ca14ec72b0d6e) (w 0xea400683fd03ee 0xefc4c083c90bc2 0x742848ba708e2 0x1e0038c3683ef)) (q (w 0x100a14fcc6f035d 0xa7c03983fd0b56 0x1c2f081f7001a 0x2e1c1e4878102ea) (w 0x2e9c1df847109b6 0x142400e82b30a82 0x2e1c1b1829c801b 0x360068509077e)))))) (q (q (q (q (q (w 0x360068541174d 0x36006805d0155 0x1ce37e83cb09b9 0x27c2055c0df13f5) (w 0xb8c05a41f781be 0x31ba14fc10b053b 0x1c9a150c53d0a8a 0xcf2151c0090746)) (q (w 0x18bc50f42a58a7a 0x6bc05a42a793c6 0xab64ec85fd0553 0x44c479814b1ac1) (w 0xabe4ec80b500ce 0x19d4395859b0405 0x9dc0a1871b0ed2 0x116c1af828904fe))) (q (q (w 0x133c26684d100ea 0x4f404d80b30206 0x358457388ad017e 0x14c42a089c10a8a) (w 0x44c0a482af0ae6 0x314c48f80b500ce 0x6bc11380b113b2 0xd9c0bd89f880eb)) (q (w 0x23cc465816f0e82 0x21fc19d83490e0a 0x247c03a8799064e 0xab437489d918a6) (w 0x89c4e380b113f6 0xe8a03ac00d0542 0x2ce0af81f50362 0x1c143a088cb13f2)))) (q (q (q (w 0x209205fc2ad123e 0x27cc1b38093157a 0x247c10a858104be 0x1ee40d780b5055a) (w 0x314c37480bf1102 0x270423a800d13b2 0x14c4113816f0a82 0x27ec03a80ed11e6)) (q (w 0x189a09ec2a10162 0x194c34c86950126 0x24e0d7882506be 0x97c174863303d1) (w 0x644049836715e6 0x2cc4f8813d032e 0x27d4159806508ea 0x270407482ad123e))) (q (q (w 0x6bc05a80670a62 0x150405f88810f72 0x3b4479816f044e 0x276462986e900ea) (w 0x3415080b113f6 0xa8405889fb1442 0x24e15081ae80eb 0x168203ac53d00e9)) (q (w 0x36453d40bf8e82 0x14c403a8571027b 0x32220a1c5410a8a 0x2c00a841b0212) (w 0x6140d5415f8022 0x1caa0c2c4150312 0x134a0facb851866 0x7d435b872516ea))))) (q (q (q (q (w 0x89c0d581af06ca 0x11d415080bb094a 0x15040a1815f1096 0x80e159800d0a62) (w 0x33bc0d581af03e9 0x80c0c28cd5079a 0x50c0af82a1044e 0xacc00685310a82)) (q (w 0x192c0d7862683eb 0xf2c1b286970d2a 0x7d400384d51b66 0x50c0af84751096) (w 0xa84058800d0566 0x4f20a1c5410a62 0x1d40a1816f1096 0x50e2a085450a62))) (q (q (w 0x6ac48781b111a9 0x21fc57a8b1f01b2 0x2c6437486d10e0a 0x6fc2ea8a2c82bf) (w 0x55c138835b0372 0x57c46f8a3d116e 0x2d9c07380ff0a46 0x2d41988cef09aa)) (q (w 0x6bc22e844d0892 0x2c64113878119d2 0x3403a82a10162 0x73c1e485710a8a) (w 0x57e2a085310286 0x1e3c62680d91135 0x39c3c286e90da2 0x2d9c58c844909aa)))) (q (q (q (w 0x1e3c0768b6c83eb 0x2d9c58c86e90da2 0x7d42c981490f0a 0x1d400680b50662) (w 0x15c42a282a10162 0x14c40a181cf0792 0xa840d7815f0a82 0x1d40588c788287)) (q (w 0x27410b415f8542 0xa2a011c40f0046 0x9fc01181ad086e 0x89c39586bf0e36) (w 0x240078184813b 0x2f1460241858026 0xfac2108495007a 0x2bf4435868d18ba))) (q (q (w 0x29f436883810ee6 0x73e06e8444835f 0x20ba0facafd1869 0xaec07381bf00e6) (w 0x7d4359848f057a 0x2d419d8b1f00e7 0x1fa40a185870a8a 0x1c1443c8a7d1102)) (q (w 0x2c458c86d10dd2 0x57c04981ef0542 0x1f0a101c00d00ea 0x80615980650402) (w 0x80461a81910d19 0x125418a83470686 0x97c58f81f500e6 0x291c153820306ce)))))))) (q (q (q (q (q (q (q (w 0x21e43f487b914fa 0x89c0f787051102 0x3415080b11632 0x1b443748093016a) (w 0x163c2a2807502be 0x2fa039c1430b0e 0x614039815f02f6 0xa8411380750a8a)) (q (w 0x2445ae8694817f 0x1d040f7c5a10c96 0xacc05f8367104a 0x50c2c6858f02be) (w 0x1d42a2818500e6 0x2fe10c82a1044e 0x7ba02dc1bd00b5 0x97c1358367104a))) (q (q (w 0x163c04980b50566 0x61403981430b1a 0xa8411380750a8a 0x9fc01141ef8432) (w 0x18cc04e82e90cb2 0x1940f581e516ce 0x8e11381850566 0x68c3d2805b0ec1)) (q (w 0xacc03280bf0046 0x50c2c6858f0956 0x22043dc80730b3e 0x2d42fe82ed01a6) (w 0x57c2a286e90126 0x8e03a800d0542 0x22c02a80b716cd 0x8140c681b103ce)))) (q (q (q (w 0x16e15d828f0356 0x1bf409187d30fa9 0x20bc3b787150796 0x6fc0de863300c6) (w 0x167c159806500b6 0xd9c19d844501ce 0x1504011825f03de 0x50c2c685870b1e)) (q (w 0x1ee43f4822700e6 0xbb443c80d31102 0x1ba404980b50bfa 0xa840af86d10a8a) (w 0x1d406e8075001a 0x8c06c88d88047 0x2c7a011c0750a8a 0x1d400680230a8a))) (q (q (w 0x15142a08531027a 0x2c419e400d80ea 0x1d4255800d052e 0xdc143400d8542) (w 0x8c29e842c8047 0xac33380d08047 0x2d429e833d023a 0x18e065805b8046)) (q (w 0x2d2039c76f1265 0xc4c4407583da 0x1caa045c98b130e 0x192c30785af0d7e) (w 0x76c1ac8c4a8127 0x16e423a807c813b 0x248c32580930c1e 0x1ca403e85b88127))))) (q (q (q (q (w 0x1c2c35e81ab1246 0x276c30d8515090e 0x1c0c04e809300b6 0x124c606880e8127) (w 0x186c28a83bb090e 0x9b402a89db115e 0x7940f3858104be 0x6340ed802b1406)) (q (w 0x186c02d89da816f 0x1ec205fc7030c1e 0x24c05b854f019a 0x344cf80bf0de6) (w 0x28042ef8597037e 0x121c28a802b1406 0x14f4381805b13b6 0x2a640488d5080b7))) (q (q (w 0x24c23a807d0452 0x16c32585b9013a 0x344cf80bf1246 0x8c05a405b8056) (w 0x2afc2fc402380b6 0x8c4c486fb07ea 0x276c29e811c80b7 0x2d402d860f0c36)) (q (w 0x9cc011898905b6 0x8c02f899e8047 0x2b7c4c440238cf6 0x8c4da405b801a) (w 0x4d4011c231133e 0x1ba408d82ec80bf 0x69c05a40938bce 0x2de01b80b4813b)))) (q (q (q (w 0x1a64395871b0e65 0x165c0ee8246817f 0x3363f084f08197 0x3462bc85771815) (w 0x1b3c4f785c5141d 0x98a069c1070da2 0x8ea08dc5470a6a 0x9d433c411d8502)) (q (w 0x280a091c68f0d32 0xacc3798b4d0056 0x4f60ac82f8826b 0x50e0b0815311ed) (w 0x28620acc1611295 0x123434b415f8e8a 0x6163a1886482c3 0x3c421180df180d))) (q (q (w 0x7cc473887d01d2 0x12f2074c3bd09fa 0x274c0748865001a 0x12dc1ed85231b8e) (w 0x3a605a8811108a 0x181c37e83c50fed 0x148c1bc82b301d2 0x18441268a7e81d3)) (q (w 0xde429180e90c96 0x15b42b8841a81d3 0x148c27a84a68347 0x1f1414a803a834f) (w 0xe242068035122a 0x165c49081dd07ca 0x31742e488111232 0x1fa453e8a47152e)))))) (q (q (q (q (q (w 0x13e4440887910ee 0xde43f785e9112a 0xf6c618837b06d2 0xcd442286f3037e) (w 0x1b5c1b984b70a46 0x24f201ac01d102e 0x2d4291803513ca 0x84c1d3403586e6)) (q (w 0xe9201dc02b09ea 0xb9a0eec3a70a76 0x68c26a81090f02 0x68e1598503073a) (w 0x103431480a700b1 0x205c1d18c5d083a 0x2e6442289990346 0x117421d83ab03ba))) (q (q (w 0x29f457a828d07ce 0x21e443f879b0f72 0x13fc2fe87051102 0xec4e986e90d9a) (w 0x148c01a881500ce 0x2d41b487ef19c6 0x15fc1b9818706f6 0xac25340358e42)) (q (w 0x2d440a8667125e 0x1154439405986e6 0xb9c1b080b90d2a 0x121c15981890356) (w 0x22040b5850f0e06 0xe44408865f0fea 0x148c27780a5018e 0x30c405a83690fde)))) (q (q (q (w 0x3d439083730412 0x1a02052c83900b2 0xf6c052893d015a 0xdcc671883900b2) (w 0x10bc0d3865e80b3 0x8240748835006a 0x1d441b940a586e6 0x25040c58ca08173)) (q (w 0x2e61b9801d0172 0x187c063c40f0245 0x741d4842f090e 0xdcc25b8523066a) (w 0x21f409f890c81d3 0x3a405a80b9014a 0xcd4422837b09f2 0x205c1b984b70a46))) (q (q (w 0x24f2052c811003a 0x148c1b980a51b8e 0x62c27a852c814b 0x2961b98523014a) (w 0x148c67a81a71069 0x4fa05ccc3106f2 0x16ac01a890d01ae 0x148c05c83730c26)) (q (w 0xd44a18940806b 0x30c41bc853f002e 0xdcc05c85ab014a 0x13d44e983731afe) (w 0x3442040358a46 0xecc1b740e995be 0x2bd414683e70876 0x107443c887f14fa))))) (q (q (q (q (w 0x205c1d186d1112a 0x19c27f86e5006a 0x184c2ff80b5108a 0x13d44e980b90bae) (w 0x20541bd87ef0a46 0xec2534035814a 0x148c05283730e42 0x2e63a289d28077)) (q (w 0xe9c01d853d1281 0xd61b980a5006a 0x243439c82d91279 0x3a441a837300b2) (w 0xb8c253403b806a 0x1a0407488350076 0xd441c8d3706e6 0xee0c2803586e6))) (q (q (w 0x24f42918dc700ed 0x16641c83730076 0x1de02e874f1069 0x219467180ad13a6) (w 0x2961ed8059006a 0x294091c74b1221 0x29601a886506e6 0x2434523893707e9)) (q (w 0x21142158667100a 0x20441b9837b0056 0x1d3c4e9416b80b2 0x205402e883502d6) (w 0x16401a8865014a 0xd403b8864814b 0x2f24063405980b2 0x148c30e83a5061e)))) (q (q (q (w 0x24f401580a5016a 0x48a03bc37300b2 0x338c03b83db015a 0x16449e803510ca) (w 0xd412c405986e6 0x30c402c8cf5106a 0x148c307852306f2 0xec4e9403580b2)) (q (w 0x35c6a44035806a 0x14f443283bd0956 0x2d401a8727096e 0x16602e88388077) (w 0x151400b403b8076 0x37c1de886501b2 0x205c0e180350e4e 0xee41a80b50076))) (q (q (w 0x24f451d812310c9 0x29bc01d85231afe 0xb8c6c8403b906a 0x20d401d80e910ca) (w 0x17406b83bc80ef 0x219405a80350e4e 0x20d403b8d4901d2 0x109449e40778076)) (q (w 0x3a443280770e86 0x61201dc8350076 0x16203bc83501d2 0x1dc43a80351b5a) (w 0xec20884150832 0x1d744e94059906a 0x29602e883480ef 0xec1bb8d9b00ed))))))) (q (q (q (q (q (q (w 0x16440c853d10ca 0x29441c8835006a 0x1de30f80b480b3 0x164052c0df102d) (w 0xef44778864818f 0x1be401b80b507ea 0x10645de837706ea 0xec20a8411106a)) (q (w 0x31c02c88170386 0x48e37a8134806f 0x8a09ac48702a9 0x4c01d415580ba) (w 0x5ae3a18c3c8077 0xa8a0c2c44b0479 0x15cc06841878316 0x626015858881a3))) (q (q (w 0x14a00fc18b003d 0xf3c0544053891a 0x62e6b484608153 0x2ba20d1c6d718b9) (w 0x13fc1ff41a78dd2 0x136337804c83bb 0xc32070c00901c1 0x3ac04c41e586da)) (q (w 0x7ae373825a8133 0x1f203cc6d500f1 0x17c4141407d8e52 0x39627780e483db) (w 0x2d20f7c61d0169 0x185c05a41f3850a 0x80630980b483eb 0x2d2101c6190169)))) (q (q (q (w 0xb5c05a42058c12 0x7360e680b48413 0x75a05ac1a50169 0x76c0db41a583b6) (w 0x6ce0ed81b2836f 0x18920ebc1db05cd 0x76c616421383b6 0x2ce0c380b283b7)) (q (w 0x34ea0c3c0371b21 0x20d40c38865001a 0x2e20c3c03713a6 0x4fc40c4037806e) (w 0x31c0c38841006e 0x42409b80b2806f 0x1adc26c8cfd027e 0x89c0748b850a3a))) (q (q (w 0x10645de837706ea 0xec2088059082a 0x192c2d6860f14fe 0x31c41a8379006a) (w 0x183c4e98d3b0a46 0xd4291864b0b5a 0xde01b883506f2 0x6340d540598e72)) (q (w 0x183c02c89d28167 0x1cf401b40b98a46 0xa743ab8818818f 0x148c27a8c0b006e) (w 0x274c20884150832 0x2c46cb40e980b2 0x302c11980e90366 0x274c27a85ad0b62))))) (q (q (q (q (w 0x148c01a837900b2 0x2e420a84190822 0x206439f8036806b 0x14fc06b8016806f) (w 0x97c54481f2802f 0x5c06388648173 0x2c401b4017814a 0x16401bc01713a6)) (q (w 0x29611c869480b3 0x2b9c34b82891171 0x25dc47084750cda 0x26bc29d852f0a7e) (w 0x323a063c53f0ade 0x1a7c07a8cbd0692 0xa240528c4681d3 0x25dc2ff88b90cda))) (q (q (w 0x14ec29780c715ce 0x31e0a4853f11c2 0x31c23a84811215 0x28bc48089af1436) (w 0x25da063c4ff1712 0x14ec087859308ae 0x18445c817700a6 0x14e243850f00aa)) (q (w 0x1cbc4808a6b0d35 0x1fd4440879b00a6 0x143c29f8a2711c2 0xd6425b80af000a) (w 0x286c1cc8a4109de 0x5bc5bc81ea80a7 0x17f450d80f50292 0x265402989eb00ce)))) (q (q (q (w 0x29041548a0d027e 0x52c48040558732 0x15542ba88e103d6 0x11d402a85930a7e) (w 0x17f450d80f5015e 0x265402989eb00ce 0x29041548a0d027e 0xd5450d40538732)) (q (w 0x2bc029852f015e 0x1a840f540539436 0x31a02ac0f509de 0x13bc0e1856b0976) (w 0x283407a83991482 0x1e443cc83d68213 0x1d0c06341378dce 0x70c38280e90e8a))) (q (q (w 0x28fc33384ef0dce 0x31a074ca0d0e82 0xd040b58a0d0386 0x3a443b8c970692) (w 0x1c0c3338741147e 0x31e50684ef026e 0x36dc06d8b1b10ed 0x131a074c4ef0dce)) (q (w 0x36dc0748877075e 0x1b9c063837d0552 0x722063ca0d09de 0xfe01f83af01b6) (w 0x36c3b68a390141 0x80c61040a193aa 0x27ac002841d072e 0x72401f8a27076a)))))) (q (q (q (q (q (w 0x275410c818f0332 0x6340578a0d1472 0xfc0508ae4807f 0x130c24b86d301b6) (w 0x21dc52684c10b32 0x283427786e71926 0x28629f82ee807f 0xebc51389eb000a)) (q (w 0xfc0e381cb032a 0x1d943d684c1015e 0x293406d859913aa 0x13bc3738c9310ee) (w 0xfe06b88e1141a 0x289c52584230b45 0xed44f580a1000a 0x2bc5068a39075e))) (q (q (w 0xe5c2a488568143 0x166c4f58603000a 0x88410e8a27042a 0x7240e582eb1586) (w 0x35c47080a1145e 0x1fa40578a390556 0x130443c8a470f72 0x2c0426184970d5e)) (q (w 0x16644ea87650f5a 0x21dc5268a5b01b6 0x324c44087790da6 0xfc50684ef0dce) (w 0x28d405689a6807f 0x3a61ac8c648143 0x54008800b006d 0x28a44258c870192)))) (q (q (q (w 0x2e2209bc50b0e06 0x22fc05e40038006 0x49a0c3c0df13de 0x1ca093c0190682) (w 0x1ce2f98dbf1872 0x63e3ca8dbb10c9 0x28620ccc4731815 0x6ce4d084f9084a)) (q (w 0x1da0e3c0b11341 0x72634c869514f2 0x2a1426a80ff10c9 0x1d9409d8c388397) (w 0x45c06587fd0efa 0x4cc09880390232 0xfbc52c87a10816 0x1f943f38a470cd2))) (q (q (w 0x52c5a080cd0586 0x34447b834901da 0x27fc50989bd0aaa 0xe60df86cf0b2e) (w 0xdec0c78b7b07f9 0x18ec5238473184e 0x23dc39580cd0ebe 0x46c26981cb0d6e)) (q (w 0x89c2a388d30072 0x1b3c15480bd0a96 0x144c58a0f12aa 0x137c4938a17027e) (w 0x1e5424e85b71342 0x13bc4ff84ff13ba 0x6cc4f781c71432 0x273c29381808073))))) (q (q (q (q (w 0x21940c783bf0176 0x32e3ca8a850396 0x71c50c87410071 0x3363a08a188073) (w 0x93c0d241178056 0x105c0d48097009e 0xf1426f857b0552 0x45c50b8607068a)) (q (w 0x27fc4d08aad027e 0x27740d989ef09de 0x28440158a1909fe 0x27fc1a280d10072) (w 0x27740d989ef09de 0x28440158a1909fe 0x13c0c7411b8072 0x181c08d84130722))) (q (q (w 0x2ab41e28117142e 0x13bc27f89ff13ba 0xe4508802b1432 0xe60d989ef09be) (w 0x2862027c0d10af5 0xf6c33d80ad030e 0x286a08bc0391342 0x14d450d411b917e)) (q (w 0x285c0d989ef0e76 0x42c5074133822e 0x330c648898b01ce 0x1be416c829d1422) (w 0x302c06689a10056 0x4cc6838a1b0a8e 0x137c24e8117142e 0x33601c81b313de)))) (q (q (q (w 0xdfc08bc0f5053d 0x137c35d86fb1316 0x28440d989ef0072 0x27fc2778a190056) (w 0x3242099c9a1019a 0x4ee2778a1909be 0x4ec50781171835 0x28640158a110266)) (q (w 0x268406689ff09de 0x9242c040cd8072 0x28440ca82d91316 0x277427f8a190056) (w 0x13fc50c829d141e 0xd2447b411793ba 0x9e42aa85790e6e 0x22642df81d30756))) (q (q (w 0xafc3f287e914b2 0x6fc1488cc301ce 0xb640fa898b029e 0x178c3318d090e16) (w 0x1bac08b879d142e 0xac37c849d1422 0x13fc2768a1913fe 0x27bc01c80cd13ba)) (q (w 0xe64d084df0366 0x34ba066c4551b01 0xe208bc03906b2 0x65c31b4133956a) (w 0x2acc15c8581052a 0x99c42e87e90f72 0x165c088840b04c2 0x6fc2f580670682))))))))) (q (q (q (q (q (q (q (q (w 0x1be43ce8a0e8277 0x286427689ff09be 0x344003414f89fe 0x20c1d58c7709a6) (w 0x33440a7859f0276 0x26f41fa898b016e 0x1be401c84df1426 0x27bc27689ff093a)) (q (w 0x28640158a1109ee 0x4ce09989dd09fe 0x2ad209dc46f0071 0x4ec0a7c0391b8e) (w 0x4ce01c815f0266 0xe43a2814f1431 0x13bc09d8a188073 0x286a01cc03913fe))) (q (q (w 0x45c08d413b9a5e 0x277427b89ef0266 0x19ec55a40398072 0x4845fc8036822f) (w 0xde0a08145023e 0x2f208dc73f07c1 0x404154411f80ba 0x13c1a2410193de)) (q (w 0x1bc4aa80970202 0x10bc4d0811f04aa 0x7cc3a285d70d32 0x2f2027c7451342) (w 0x17cc5088a0f0152 0x1be3a289a10bd2 0xf141fd85050201 0x2f4083864b12aa)))) (q (q (q (w 0x1bc0f98699009e 0x13e2eb87451342 0x1a1c33788b30e55 0x1d7c58289ee80df) (w 0x11f460580bd0a72 0x1ba027c04f08e6 0xe0c3488c0b0e32 0x41c054864b041a)) (q (w 0x2844507859b017a 0x17f42f385f103e6 0x175c493804f13ba 0x13e54d87451342) (w 0x22043f48b370551 0x272037c6e90e0a 0x52c0d5811300ce 0x152c5c288d30d86))) (q (q (w 0x1b3c4f78a0f036a 0x25e39080390da2 0x17fc1068535063d 0x192c2cd801f19ae) (w 0x191403940a9844e 0x11140f085a50b46 0xcc0d582a9031a 0x234c0a58c610f1e)) (q (w 0x284c4de84ab0a96 0x291c3dc8327044e 0x1ac41478bd310f2 0x1c1444087e9057a) (w 0xce07686e90072 0x302a039c0b31145 0x1cac3288b050a72 0x27740d48b970d7e))))) (q (q (q (q (w 0x283c01989ef00e6 0x6e414786b10152 0x1fa45238b41057a 0x1bc44088791422) (w 0x3b419380970e0a 0x41c1ac80390692 0x2842019c2270dd2 0x1c6c30387330392)) (q (w 0x6d4493872b017e 0x89c390835907b6 0x165437e83ec80df 0x18ec48385a31422) (w 0x634605847300de 0x2c140d5854d0a72 0xd641ed81b5020e 0x21e452382270e42))) (q (q (w 0x1ba43828877152e 0x11f40cc40738072 0x89c395806f0e32 0x1ce069807280df) (w 0x83c57980d903f5 0x1bc329882500e6 0x34c3828877152e 0x23dc49380390dd2)) (q (w 0x32a039c2270066 0x34403989ef0a0a 0x21dc54b806f0ca2 0x41c01c80d30e0a) (w 0x1be01988f70dd2 0x1d7c09280a3028d 0x83c05d80450a6a 0x1b2a022c54b0d86)))) (q (q (q (w 0x28442ca87250dfa 0xaa40c685810b46 0x2b9c07380450356 0x283c41288671162) (w 0x249c31d864b0ca6 0x234c083849d044e 0x22043dc879b0a96 0x1ba43828879148e)) (q (w 0x2dd426e40458072 0x2b9c1f480e708ba 0xaa4458814900ce 0x127401c886715e6) (w 0x22043cd854b11a6 0x1c6c399875f0d6e 0x1ce49382270e56 0x219204bc44916e9))) (q (q (w 0x137408180ff033e 0x1ccc0398825012e 0x1adc361871b0ebe 0x249c38280450e56) (w 0x127411386e90072 0x3fc01a4045820e 0x1afc26e826f0206 0x2e143af80970d6e)) (q (w 0x1b3c507864b02f6 0x23dc1138927008a 0x127403789dd0066 0x151c0684035820e) (w 0xcc47b8107006a 0x1162a68b04806b 0x134c6058733012d 0x1adc36087190e36)))))) (q (q (q (q (q (w 0x1dca039c9270e56 0x18ec3258a0f0702 0x21e402280d100e6 0xd44f7851d05da) (w 0xcc47b806f13ba 0x41c01c8703044e 0xd606f80338dd2 0xcc01a88bf13dd)) (q (w 0xc0a019ca9b009e 0xcc4c5813f117e 0xea019caa3017a 0x1caa01ac009001e) (w 0x1d0c019403b844e 0x1fa40df87f88067 0x11643b8a971102 0x2c008801500b1))) (q (q (w 0x462a085310017 0x26740068adf130d 0xcc3a2867f002b 0x3456f8b52809f) (w 0x1d1400a8545009e 0x13e019853d0066 0x13c116406f86fa 0x26542ec890080e7)) (q (w 0x199c4ca40a9945e 0x199c4c840b3945e 0x293407d803e8177 0x69c65d824510ee) (w 0x329444087e901ea 0x13c494403f89d6 0x2fe0ba862c817b 0x4c004800f002d)))) (q (q (q (w 0x34e39c80728197 0xb4207dc04f0d59 0x13c5c440ff809e 0x41e0278b8a8203) (w 0x14fc39c804f15f1 0x2a08fc0d30066 0x212c00541258a76 0x140c0b789790a5e)) (q (w 0x5060278b908267 0x94a0a2c2a900dd 0x97c535836701b2 0x28bc0df89991682) (w 0x4041ac80330afe 0x1c1444087b90fd2 0x1b8c27f804f1706 0x3ec0a0814500ce))) (q (q (w 0x1ce4037811f020e 0x53e08f8144828f 0x86c14a8d990f85 0xaec15c803d0cd2) (w 0x160404980451332 0x1ee451c8a2f037e 0x13fc38288810fd2 0x53c39c80670dc6)) (q (w 0x40403281470676 0x3ec083804f1706 0xcdc054403d8282 0x2b9a022cb830e72) (w 0x24e1a480ed064e 0x4cc470845f1201 0x2cc0df82550a7e 0x2f40278033145e))))) (q (q (q (q (w 0x19c01e814109fe 0x51439c806f020e 0x14bc092403d823e 0x2be2054c5031096) (w 0x13c019812582ea 0x64c1c7414780de 0x1fc40538dbf1512 0x1034409862901e6)) (q (w 0x10ac0ee841f087a 0x2a412a83af1772 0x2bd41048067028e 0x1e6c3dc8a4d152e) (w 0x324c440887710fe 0x275451c8a2f09fe 0x1bc02780330afe 0x1b8c08380bd0cf6))) (q (q (w 0x34c255803d01f6 0x4fc01e40d38e72 0x2a01ec06f01a6 0x2a069c52f0aea) (w 0x8244ca40f38a86 0x42406b80e481f7 0x15fc01f8ca50e62 0x2f403783590066)) (q (w 0x41c27f803d0b6e 0x95403984ab009e 0x73402686b4807f 0x1362cd82050cde) (w 0xf402680bf15f1 0xfc4b381f30196 0x2f402780730152 0x22e2026c06f0066)))) (q (q (q (w 0x1cdc0a8866102c2 0x32f41ef86ab0226 0x1e6407a866b0ad6 0x1fa444c87e715aa) (w 0x193c56640e59976 0x3944808825016a 0xfc4b3804d0676 0x32c01980a904aa)) (q (w 0x13c371810709fe 0x7cc01e820500e6 0xcc092806f017a 0x1bc07d804f00de) (w 0xb2405f404d809e 0x17fc2cd8db918aa 0xa2411f8195144e 0x166445c83ab0762))) (q (q (w 0x2e6c22188e101b6 0x1bc06b80ef0ad6 0x2754065803d0b6e 0x1ee43cd825500ce) (w 0x332443b8a4d1102 0x2a401f899509fe 0x2f403986e3028e 0x41c02685fd0066)) (q (w 0xb1c00b40b5809e 0x74412e80a3013e 0x32c07e80bf0cde 0x5e4ca8af906a2) (w 0x166c56686890b99 0x289c0c681b90bfe 0x97c05c8dbf03d2 0x1bfc05a8901002e))))))) (q (q (q (q (q (q (w 0x220401f87b9132a 0x19c0a38cc90152 0x1b8c039804d0bfa 0x2f4037804f0066) (w 0x1ce408384ff007a 0x111201fc145002f 0x40445183850322 0x9545fa80a90d62)) (q (w 0x28e407c80ed0692 0x289c05e813f0282 0x21e452388810fd2 0x13c37189350e0a) (w 0x13fc019803f0bfa 0x136083806f002e 0x2f040f681af039d 0x19c05e81330202))) (q (q (w 0x1fa45138a3913aa 0x21fc57a88791102 0x17f437189350e0a 0x41c27f8033007e) (w 0x240441282190676 0x1ce01a806f009e 0x95402a8109192d 0xd642bf833b00e6)) (q (w 0x19c01e85b7017a 0x1b8c49a870510ee 0xcc01f85fd009e 0x1ce083806f09fe) (w 0x3d402a8109018d 0x2f41ac857f04aa 0x17f4019803d0b6e 0x1bc083803f00ce)))) (q (q (q (w 0x94c1b34055809e 0x40402680d900e6 0x4fc0a080550152 0x1bc00b8033017a) (w 0x2e641e8818a809b 0x20944808b410372 0xd4470825306ce 0x13406c820d03be)) (q (w 0x22043f48101007a 0x1540548b830e0a 0x1b8c05e813f0282 0xcc01f85fd009e) (w 0x41c037801709fe 0x3640b388e0807b 0x97c3998dbf031a 0x1c1444087b9007a))) (q (q (w 0x1540548b830202 0x13fc05e813f0282 0x41c01f85fd0066 0x1b8c01a806f002e) (w 0x5c09f4035809e 0x24c0a0401780de 0x29ac47088b9002e 0x15fc01a817502ee)) (q (w 0x1bc27f8359009e 0x41c01f85fd0066 0x14bc09a40178e72 0xf62878593006b) (w 0x11201fc7e9166d 0x13e449480ff00e2 0x1d0401781410202 0x5c1ed8033009e))))) (q (q (q (q (w 0x153a017c14f00de 0x181c4848045878a 0x3fc2438509005e 0x5c02780331252) (w 0x34c22a857c805f 0x14ec2c9810f1126 0x24a439c8052809b 0x47c017801d0a1e)) (q (w 0x15fc027806f002e 0x3c02c40178066 0x90a004c0130012 0x40c655400f82d2) (w 0xbe29a800a8027 0x1a72003c0070105 0x7bc676403381da 0x14e3078ae2809f))) (q (q (w 0x141c37c81f50e15 0x1be2a5899c80ab 0x1c60068adf1325 0x27ea039c9ad16aa) (w 0x24e6c280df0a96 0x334269409f8536 0x317c35b86c1012e 0xcb4325817b170a)) (q (w 0xf242fd40a38012 0x1cc04f40b58a06 0x16440054073947a 0x85a05cc50909b6) (w 0x2441240bd8012 0x31e0048316817f 0x1cca065c009045d 0x2413140cd8012)))) (q (q (q (w 0x396004817a81b7 0x10a034c00900d1 0x2402340438012 0x1f6004807c808f) (w 0xda04cc0090131 0x2a405540098012 0x1cc06b88df02ea 0x68201bc09f135a)) (q (w 0x24c541407382ea 0x10c2a74037806e 0x24e06f89f88087 0x2fea04fc6a70f11) (w 0x57468440ef8a7a 0x14fc06b822481f3 0x27c0ae839901f2 0x37c00a40f9806e))) (q (q (w 0xc0c049820b06b2 0x24a07dc09f01f2 0x27c07d83990e76 0xcaa049c0f9006e) (w 0x24c14e804f0a0e 0xac0fe404f806e 0x289c2a58882813f 0x1b7433d801881f3)) (q (w 0x1cf4027809301f2 0x24c01b860f013e 0xac06f89f28033 0x7dc36e8126813f) (w 0x13c00c809f813e 0x24c01b860f0cf6 0xdc16c80e28033 0x38c39e863081c7)))))) (q (q (q (q (q (w 0x33fa071c019006e 0x6407180f981be 0xcb451b4019806e 0x2b8c06f8c6f095e) (w 0x3e4571867b013e 0x24c027801915c6 0xbcc5074019806e 0x162c00381fe81c7)) (q (w 0x141c24e81330152 0x2844071898a800f 0x19ec01582d9000e 0x3e433d809e800f) (w 0x1e3078007013f 0x2b8c04f84f50605 0x24c01b8019000e 0x1bc4104007809e))) (q (q (w 0xcac255800702fe 0x35c0624019800e 0x644d0832b009f 0x663a58007800e) (w 0x1c01b815d05e9 0xa84181406f8032 0xdc00c806f05ea 0xdc0498dc7000e)) (q (w 0x666cf8a0a800f 0x5ac50c80d703e1 0xde05580071416 0x121c002850f0099) (w 0x2605f8008809b 0x1be066835f1615 0x24e52080711359 0x55204fc2a51a4d)))) (q (q (q (w 0x3422055c037000e 0xe62062c0ab0f12 0x15fc00380e382aa 0x3ee01b80c501f3) (w 0x1cec07cc0f9006d 0x15fc07140c5818a 0x3f60118a0c81c7 0xa72080c155135d)) (q (w 0x28ac4d582d90176 0x282439f89e70056 0x3ec01b80c5000e 0xf6c39f81148177) (w 0x2ee07d80c50176 0x992062c73f01f9 0xdc0628037000e 0x1c08040c5800e))) (q (q (w 0x3ee01b829d006e 0x34bc080c29d006d 0x1f8c39b40fb81f6 0x404027899c820f) (w 0xbd207dc0df01f6 0xdc3a589ef117e 0x1cfc07d410181f6 0x42407c81008213)) (q (w 0x40605582f481f3 0x3e4062825701f5 0x1c0aa80b281f3 0x31407c80370056) (w 0x144d140fb8e7a 0x3d406f810b133a 0x2b44cd89a512fe 0x19ec01b802b01f6))))) (q (q (q (q (w 0x3ee07c80c50176 0x35c4f9853f11ad 0xac07d8a1101be 0x29b42c940d7806e) (w 0x15542b5845d0a22 0x37c524848b130e 0xebc2f5806709da 0x2a084c6671316)) (q (w 0x14ec29780d316d6 0x94190810b8a22 0x262c00381091256 0x2ec06280f90cce) (w 0x14fc4624025806e 0x52408588e90296 0x25fc4c580250642 0x3e405d80d70cce))) (q (q (w 0x9607d8037018a 0xdc01280ad03b5 0x9607c80bb0cf6 0x3e4012835903b5) (w 0x9416c8036804b 0x2ae05588210177 0x2ac05d804f1341 0x1d2c0808036809f)) (q (w 0x540ea404f809e 0x37c1fb40ab829a 0x13c0038025006e 0x960a588c6800f) (w 0xde1fd84e707b1 0x27f2027c05b133d 0x13c5064015802a 0x1e00b8006809f)))) (q (q (q (w 0x7a202dc20110bd 0x8340f140a7814e 0xbe2a3802e8177 0x3165078adf144d) (w 0x27ba06bc3f9145d 0x744fc4015802a 0x70c4ec40df93ce 0x14ec06940f993b6)) (q (w 0x1c0405c403d807a 0x1c15440b9820a 0x1d6003807481a7 0x290205dc5350175) (w 0x3ee4d780170272 0x1c00b833f1481 0x15463240fb81f6 0x5c02a8d4101a6))) (q (q (w 0x31946a0405581f6 0x158a080c0fb002e 0xc8c07785070646 0x3be07d81010a0e) (w 0x156426e8bfd11fd 0x264c34a81bf030a 0x6b405e813f0ce2 0x25c0ad826f0356)) (q (w 0xbc46f86b70d7e 0x24401d8a8b145a 0x192c05d80e50a96 0x27a40338227093a) (w 0x9040388a191776 0x1c4149403b800e 0x3ec07780550076 0x1c07780b1002e)))))))) (q (q (q (q (q (w 0xec00b80188077 0x4e406989ae8033 0x58c00c40558032 0xb6405980ac8123) (w 0x244699802b0cf6 0x6407e839900aa 0xec0aa40558076 0x2da00cc0550032)) (q (w 0x1cfc00c403b800e 0x24639e801880ab 0xae415e81bb0381 0x2ce06f8a08812f) (w 0x26b205dc0911431 0x5c02a80bd81a6 0x2ee29f80ba81bf 0x102072c01711be))) (q (q (w 0x1e943b0808d0766 0xfbc06780d505e2 0x3b45a087e50fce 0x4cc05a88ff116e) (w 0x6fc03382b300ca 0x26b45ac80070bd6 0x642cf89e90e7e 0x2864072824101be)) (q (w 0x10600b8a0b0122 0x104516888d0bf5 0x12740488a190a06 0x2ea020c0171416) (w 0x264433408d802e 0xca04cc8b7091a 0xce1a4856b184a 0x29245ce83ab00d5)))) (q (q (q (w 0x1ae07a8bd50e62 0x1e4205ac66d0bf5 0x19c0ab8ae700d6 0x2643338a2d01ea) (w 0x2fc39e8a19016a 0x26b40ef803311fe 0x23446f85ff0e7e 0x10453b8667145a)) (q (w 0x37c12089e900ce 0x14ec00380170032 0x5c00c873d1432 0x1f1c00080968083) (w 0x2d62035c2b300ca 0x10600b80190082 0x26b4046c007027d 0x5c4c98055012f))) (q (q (w 0x14e02980418082 0x10402980b1133d 0x34aa029c00700aa 0x1c02080190162) (w 0xd4023405380a6 0x1c02083970c2a 0x11e5288c28806b 0x26600380b70081)) (q (w 0x26433380b11349 0xac33d800503b2 0x2682002c0070082 0x12ac4cd8a73006a) (w 0x199c05880410e06 0x26402980050082 0x333c00380550122 0x1040158019000a))))) (q (q (q (q (w 0x25fa002c05500a6 0x10402a80050162 0xfd40204005800e 0x28a002c005000e) (w 0x1419e801f0a3a 0x26b4547800701d6 0x5c51e857f01d2 0x5c00289fb0f0a)) (q (w 0x6433d8d788033 0x1d2c0be89ae8033 0x1cf400c80070162 0xd600380b0803f) (w 0x1c3a580b11355 0x663a38019003e 0x81a00fc0070355 0x1c1074041800e))) (q (q (w 0x15600381b080a7 0xfd2048c0070445 0x1c0634099800e 0x2c600380ca8147) (w 0xef205ac0070469 0x1c56040b7800e 0x31e003817c8177 0x77a065c00704d1)) (q (w 0x1c01840df800e 0x39600380ea8063 0x1f2074c00702cd 0x1c04e407d800e) (w 0x1e003800e813b 0x2862007c0171479 0x24458240eb802e 0x144f78dc7146e)))) (q (q (q (w 0x5c50c80350276 0x2b3a077c019142e 0x3ee01c88f70286 0x2682080c0190235) (w 0x27fc0808105806a 0x6400b8a1901de 0x4423a807c81df 0x16e100809d00b6)) (q (w 0x13d402d80171481 0x75a02dc73f01de 0x3bc02d835909ea 0x17e02e805e80b7) (w 0x1f602d800501fd 0x1405781550679 0x16e02d807d0e7e 0x13d402d80170179))) (q (q (w 0x34475407d81de 0x1cc3c2409d9202 0x13d4002807393f6 0xd5c3e68c1481ff) (w 0x86c0ce80e90f4e 0x374072818d0176 0x237c45b858103d2 0x1f940a5815107de)) (q (w 0x167c0978b410ab2 0x19c00289fb1632 0x3fc4f485eb037e 0x13d400b805b135a) (w 0x2fa05dc07d01de 0xa3c0378367000e 0x39415c82bb01ce 0x78ae6))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,262470492037476332793527459884),(1,1135030815383560279),(2,1876181),(3,28319281774818703978441989982479251879858788556838),(4,4503172828855548908593704898429048),(5,14631420108),(6,139103321989175),(7,16644964464),(8,16980385998),(9,74357129229057803783757959),(10,954831297166606400),(11,121),(12,1876065),(13,11953868503918762827785),(14,123709488275657),(15,12617924772),(17,139104932773974),(18,864776894657339423),(19,125357211492452),(20,6936718953624775114885),(21,2040039),(23,16980287694),(24,1126006022265364637),(25,3247018800379112693768),(26,2040001),(27,574473699433001613256558190788),(28,15033172057),(29,2039848),(30,1013427027636912287),(31,15975344272682642645023),(32,1499315),(33,5132024102819174759468971266277577),(34,574474002107187385730829254857),(35,1022574139820154865833218457622),(37,41875570502413029924815108706328477897),(38,623994626140766117736364974240),(39,1013427572224737344),(40,136904298897473),(41,1532083),(42,15369281669),(43,1135044011402993856),(44,9798992004),(45,1085493416492400705),(46,2072663),(47,2072790),(49,9335079445721493610551),(50,1491011),(52,72846340956985430338166943),(53,51509978423469213009608876106453426198),(55,596754201439782341978107388054),(56,1139547060267655288),(57,74961702819330659737673848),(58,1499176),(59,132506789158952),(60,8458074321168365905515481684746257),(61,126035128835749417312296977),(62,8892362086052386439208),(64,138553499058240),(65,8412688192243150422148),(66,40878385809486463042676092985440387230),(69,7896161326732369723446),(70,1581239),(71,389300641935207681905832873525591345864708),(72,16980091037),(73,1117016410968490048),(74,1121506266767556680),(75,136351723749440),(76,2039991),(78,8301746470084439105566),(79,1117016417008877688),(80,540493535116853312),(81,12953559214),(82,76171219038347235610198157),(83,732891938316812311517429112840),(84,1085491219684565152),(85,9335016388171966111808),(86,136902150586440),(87,138552828133500),(88,16980091054),(89,8855450526875166343240),(90,118208171581587),(91,125350835830825),(92,8302003219252859297951),(93,596756317871645898428482248735),(94,136347495432232),(95,106115691282591),(96,138555177050236),(97,1878034033922203674),(98,8412584592953274302560),(99,1139547611097202752),(100,1121520016971981000),(101,1044961022799585413),(102,132504104681649),(104,1004420928095117408),(105,1581096),(107,1035896090862026780),(109,981902929958609095),(111,132506655170733),(112,72845455315073572302602373),(113,136904298905724),(114,12953559197),(116,12550701213),(117,16644833376),(119,15369764976),(121,123709689544861),(123,1396163717401862163),(124,963886881912619080),(125,67705675501927828048625672),(126,136903559970902),(127,72846230253995293899497592),(130,136904230830144),(131,11474424317880449089598),(136,31133566412661804285370376),(139,15033311297),(142,72846488364282292471103628),(145,14362271799),(149,4888600521324470866560491344502919),(150,6936818032816711508108),(153,8892344071655957995679),(154,123709689569481),(155,9187564039927511048352),(158,86871888109601),(170,16980582614),(172,123155771826209),(181,16643792983),(184,138554371768492),(185,9187455935386055524416),(193,1121531562515243209),(196,9187478466036428816584),(205,881448370804924729788666847237),(206,8892199942722308776081),(209,12544348970109601751108),(212,1085494517682479270),(219,1026915284114505769),(226,9150598488138068492316),(235,136352328237097),(236,1121506265894813760),(242,3763523147339181645830),(252,1085495618804056136),(262,1085494519158989007),(264,9150598493086072610936),(265,8855486620552901754921),(271,626472622171562598313636397176),(277,8302007728900270186641),(283,1085493419445952713),(293,123159664631894),(296,549703412597462412191520178318),(298,14362288214),(306,136903559659584),(318,31435871735624143372476457),(332,116556286443604),(348,1396149973036613654),(353,2231322579063310946018978504687638),(354,123158188236896),(358,105565331103798),(359,136353804779609),(378,138555175993409),(387,32038969482772916761501702),(393,309521885896220999687650746397),(439,6896306499370463381959342425669638),(451,15385039469420347015245),(460,138555176222816),(474,262474421489161483201370275844),(496,123153624596567),(503,3481897),(504,999917878961037335),(518,15053020595190753755202),(536,116561655931021),(544,1139536065150615580),(546,6287839163020111044943508718927876),(547,107598678076772488547999780),(578,68916815471344631917691080),(588,36876517584271886373928979),(604,8437739917780722073242583626604582),(612,846786653983331404975054176263),(621,1013428127551529110),(634,1121528813736173783),(652,8892402629996791210129),(661,9150634525732254580777),(684,3246874675845255127048),(688,26598655675505854201905160),(704,10920936402533539455012),(720,131951865233493),(734,76171219011325637846204527),(745,13208364209366676987945),(765,1117016416941883512),(788,2271892347914856037619194541916176),(794,67102393593621030745907342),(819,463918595274367017),(830,131407076245681),(831,1139534413668458560),(850,3247000785981274324999),(900,2393579379407613799390024682512422),(950,1823994134176776196),(951,1842008532686258180),(957,10920981455571303841809),(962,136349911810133),(975,136353670201464),(976,3514655),(980,9076811516241478590662),(988,3547433),(991,138551351017569),(993,1819512527466643500),(994,1842030525603495980),(1012,3547447),(1046,257518126937683543927755554833),(1047,126454307012693),(1061,8892344072205848141984),(1075,8892199942722308792465),(1082,1117012568181407864),(1094,8523409190731657134287),(1097,76171219038349435975893196),(1153,13208377720165559099433),(1159,12101519022650443767849),(1164,126035128849273411341033549),(1170,287233222680611878381157646344),(1174,4564081967968275707289125445165120),(1180,257517825333530544712203034632),(1181,222655534047238),(1207,72846230253987596780839023),(1208,76171219038349435975893189),(1209,9150598488138068787264),(1243,735403486688466248008510922790),(1254,591805464962424588981524570308),(1266,1121528813467656393),(1315,3416421),(1316,28413003779752411122548744),(1317,107598678058758090038738980),(1320,3383607),(1323,292182262238213492791027351569),(1324,3481959),(1326,105015575683230),(1328,6936696435076882391180),(1332,8301899612812734611484),(1338,9150310206077084893214),(1339,136352864346199),(1342,3416405),(1386,3514711),(1387,3247018815224130355231),(1395,10330573038178678259729),(1403,118761685950660),(1406,12544240882069076066377),(1409,72845455265533977341075596),(1410,123155772080213),(1418,10920940906132697063462),(1420,136352864346197),(1423,109961632456776),(1430,3481929),(1435,11437445230550092947487),(1440,170427993604127),(1449,100066027806774),(1458,9150553435095270719608),(1459,109960826789897),(1462,86871888273438),(1485,10330573020586626433041),(1489,136352327770232),(1498,1117016416471720056),(1512,614091105568188096418153734264),(1516,262472003526792244406432153644),(1517,886400735277397602011667947561),(1526,14905446628855839596585),(1534,9150553421901131186296),(1536,9150598493085333971064),(1537,8892393607403165581487),(1555,107598678076773038438522948),(1568,107603142224867673168977988),(1571,72845418376549429549342860),(1577,136353669652553),(1586,16644571233),(1590,257518127491198470972730687496),(1597,12618104422856248696854),(1601,8892393620598513279152),(1611,15237433991633413062711),(1626,1117016410968490069),(1630,1540279456911474719),(1633,9076770979996205965462),(1653,1121518367436087431),(1657,136904768757975),(1687,15033958525),(1694,136354475212865),(1699,1139528367697477686),(1717,8892402627796627103889),(1735,1035942826683719814),(1742,136352327729239),(1750,136903627808964),(1763,136905372655817),(1767,2475676756727030871907466699316289960468070408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695509 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b14299801310e9 0x21c2d980590d72 0x2fc327811d0862 0x7a40c6825f06ce) (w 0x6fc03380050b02 0x39427a89e90bd6 0x4e2b98543016a 0x14c5fe8055003d)) (q (w 0xcec1b380cd00de 0x4c3d88a51000e 0x13d407f86ef01ca 0x29d43c28573037e) (w 0x26b400c80bb11fe 0x5c4fd807d00b6 0x1e07784f5000a 0x13d4516820d1769))) (q (q (w 0x5c4fd80070f0a 0x1e07784f5000a 0x1402f800304a9 0x29a4299892c8007) (w 0x8dc06c88eb118e 0x76428a81830d72 0xec0df866715ae 0x25cc4cf849109ca)) (q (w 0x162009c005133a 0x298400486350092 0x32c11b80891802 0x33414080310d7e) (w 0x1844072836710ce 0x2406c81c48013 0x23fc53a80690013 0x27ec24884e515ae)))) (q (q (q (w 0xf6c30880ad1416 0xb3a018c0050006 0x27a2024c4f7015a 0xd402aca0b0cce) (w 0x4c06981bf0062 0x1c00180190b6e 0x25ca009c0ef00b6 0x22da018c9a50056)) (q (w 0x225c5cd873712de 0x32f464b8ad50f22 0x17e07a83490ad6 0x23fc53a80bf0011) (w 0x139406f80d300be 0x2b45058a2d0922 0x2bc386812307b6 0x1414c8031001a))) (q (q (w 0x12346b540098006 0x2e6c39b88b70cc2 0x325c56a8791112e 0x3d41a4856b197a) (w 0x17c5e888fe80bf 0x3642ff81c502ea 0x282c28d8a2d0922 0x34057870d0246)) (q (w 0x34c01a80050532 0xa6401880090092 0xc00c80050026 0xe077805b000e) (w 0x16842a2873f147d 0x1400189f901de 0x26ac01a800e800f 0x26aa001c003000e))))) (q (q (q (q (w 0x5c4c94007806a 0x262c4c884f50013 0x25fa009c0190006 0x264c39f8031806a) (w 0x4c6a3808b132a 0xe00c8003000a 0xd450c40138e92 0x6400989a1002e)) (q (w 0x16e1cc8a408093 0x5402d800d0cfd 0x6400280170026 0x46406140158092) (w 0x267401a89fa8033 0x269401a8a2c8093 0xc39d801480d3 0x25fc01a80088007))) (q (q (w 0x27ea001c0030026 0xc00280170132 0x2600b8d3c800b 0x2400280171969) (w 0x1600180990e7e 0x140018017012d 0x3aa001c0030132 0x19b4295400598ca)) (q (w 0x286405b80d28013 0x160018005002e 0x92c07e40138076 0x1fc09680e0802b) (w 0x20202cc16500b2 0x143a589ab018e 0xbd203ec005006a 0x1fe002807d0a96)))) (q (q (q (w 0x7a040c07d0589 0x20b407384dd0d92 0x21e01c88b104da 0x16408182510255) (w 0x21c0b284790136 0x63405a80d10756 0xe0449280fb0e12 0x15344ee800b00ce)) (q (w 0x286c0488dc70a72 0x2644c581bf0102 0x177c50b80390df2 0x140158a110dd6) (w 0x283c03f89ef0db6 0xc009807d1342 0x141c661802e8017 0x2c144f786f9093a))) (q (q (w 0x2774033856101ce 0x6fc39f8a1b1b8e 0x284450b80390682 0x2c0ac80050056) (w 0x2e009807d1342 0x1f400580991315 0x6fc2ac400b800a 0x1401a800a8027)) (q (w 0x2a017c7470017 0x140178105022e 0x5ac002c005002a 0x1425b81548017) (w 0x5639e800b0f7e 0x2e00a80350015 0x1200ac029036d 0x16697800b07c2)))))) (q (q (q (q (q (w 0x1401a800b01d5 0x121c03b8042800b 0x2e001853d0a12 0x27c406c80030881) (w 0x289c00180050a7a 0xd4013402f8006 0xc0178017144a 0x1ca423a8c02804f)) (q (w 0x2c413d80b10022 0xe64db8110805f 0x212021c26d1b9d 0x2e202cc003093a) (w 0x14bc24240778a82 0xc281849d111a 0x14f465a89fa80fb 0x1fe2bf805b0076))) (q (q (w 0x3415989e503ad 0x14040c57f00b6 0xc1c00c8bec810b 0x9841d980cf0eda) (w 0x160458a8bdb032e 0x1f843f283ef14b2 0x27644678b37037e 0x194377829913ea)) (q (w 0x2c7a00cc3410566 0x4c06b408789ee 0x237c466802b00ce 0x21c06c80050afe) (w 0x54c042853d0032 0x15fc02d807f0a8a 0x2db44794019800a 0x2162bf805b0a7a)))) (q (q (q (w 0x22b413680391629 0x4dc0df806702da 0x27ec14c89d90a16 0x10c45540398ae6) (w 0x27840b681bf16ce 0x2c6427b802b026e 0x1c22021c57309be 0x20bc0df856107e2)) (q (w 0x5b45b38b1f0702 0xac28581370292 0x14f401c80430f0a 0x6404080850ae6) (w 0x9c1a0807f0a8a 0x15fc00b805b0dde 0x31c4d64019800a 0x16c00680190073))) (q (q (w 0x66002857f002e 0x7a008c4db0021 0x150406d83fd005a 0xbc2848531090e) (w 0x5e40088b6500da 0x2794284821f0a8a 0x1dc020857f00b6 0x15fc02d89e51326)) (q (w 0x2645a989868023 0x16c2a2853d0f3e 0x42017c0050afe 0x15fc02d89e500e2) (w 0x5c00c802e8023 0x8e0118a0a8033 0x15fc02d80810015 0x1f42a2879e8017))))) (q (q (q (q (w 0x2c4f485dd145a 0x175c679857f00b6 0x17d403a400b800a 0x2c008899313d2) (w 0x8c00c85d719e6 0x9c002857f00b6 0x74039400b802e 0x46002873f135a)) (q (w 0x7a00cc73f0015 0xb402c86bd06c6 0x2a457b80830422 0x14159849d0a06) (w 0x10ec0f240238006 0x6f43cb8b2d07ce 0x1564089801318da 0x4e1c080ed00ce))) (q (q (w 0x5c428c80090d31 0x3940ce8a5d176a 0xc1448005091a 0x4c0a888b70f0a) (w 0x23fc01189fb18a6 0x26b406982b30e42 0x2c00889e90032 0xdba004c017004e)) (q (w 0x8e36a8a7d1232 0x16dc2e9852b0b79 0x201442a83e703ca 0x2ed421c84750046) (w 0x19c51a872101e2 0xc2a189e90702 0x2bf43528022805b 0x29f459683e70876)))) (q (q (q (w 0x44c63687930f2e 0x27a4016838100ce 0x2ff2016c785146a 0x1bc09080e90052) (w 0xa60728367019a 0x6f448780a70c51 0x8c1f78b2d0346 0x1f843f28a7d1232)) (q (w 0xcec05f8219088a 0x10e406e810d0052 0xacc032857f176a 0xe040b78067146a) (w 0x27ec4f48c53005a 0x27ec3c285730266 0x26b406980090266 0x9c00280110032))) (q (q (w 0x26377800b002e 0x23aa008c73f0091 0x4427b80130e7e 0xd400b8027012a) (w 0x52442580f28023 0xec005853f0022 0x244f280c90a16 0x15c42424013800a)) (q (w 0x2c008849d00b2 0x142c01d86f90566 0x2400289e50192 0x9447540118006) (w 0xd40098011027a 0x310434a40118012 0x44442a825f148e 0xdec39f806917b6))))))) (q (q (q (q (q (q (w 0xeac2288d8f1b5a 0x1b543d48ceb0312 0x279437c802b0dde 0x122009c0050076) (w 0x4c39f8a6901b2 0x15cc09b816d16ce 0x279401d8011025e 0x9c0028009006a)) (q (w 0x2e8a004c00b002e 0x244c9800b011a 0x2641664011802e 0x240058011006a) (w 0x4639f80bc8013 0x7428484870089 0x17d42ef89e900d2 0x175c002873f0022))) (q (q (w 0x9c00580170006 0x242eb8cf30012 0x641324009800a 0x2600480171416) (w 0x2400b803b1479 0xd42a280568017 0x240028017147a 0xf6c06c80b28023)) (q (w 0x142c37c870b0426 0x2374001802b1412 0x28f4002800b0022 0x27a004c009002e) (w 0x2425b800501a6 0x17402d400b802e 0x1cfc008c0050afe 0x292a009c009002e)))) (q (q (q (w 0x1db40cb81e70036 0x663e287c30ff6 0x6e005835903ad 0xedc08c893b0f85) (w 0x29643d08bdb0262 0xb0c3f287e70cd2 0x165c0df8b370626 0x1342eb8607145a)) (q (w 0x28d437684b7004e 0x290438680f513a2 0xd24004856b00e2 0x14fc46f814b1326) (w 0x5c005801b135a 0x84047401d800a 0x1e43d08c27088e 0x2cdc25c87e7148e))) (q (q (w 0x18ec5168597037e 0x1a5c34a85d70c0e 0x1b5407a89d1146a 0x2262010ca4106ca) (w 0x19b439b8a2d007e 0x9c2fd80210cc2 0x1c4520870d0dda 0x264c1a480090ad6)) (q (w 0x121c005853f11be 0x23fc00e8177116e 0x5c00d89ad000a 0x5dc45b80610066) (w 0x23fc4c98009003a 0x6c4d6853f11be 0x7600b80050016 0x29dc4f480670065))))) (q (q (q (q (w 0x1429f88df003a 0x23fc4c9800b0012 0x2bf40fc401d802e 0x325c0df881f145a) (w 0x1244272805f15ae 0x15ac1a4801d13f6 0x24376802711fe 0x290438689930016)) (q (w 0x1400d89ad00e2 0x1984083401d802e 0x18ec3218519088a 0x22dc06a81290e46) (w 0x221c3c88ae70226 0x3d451a86ed192e 0x290436a870d1326 0x2453b802700e2))) (q (q (w 0x27a4033853f11be 0x26b400e816f007a 0x2c00b80050036 0x1ac4321819a8043) (w 0x3dc15e806b0ede 0x291c03d8a51081a 0x15843c98791037a 0x1b5407a815715ce)) (q (w 0x292012c0670bea 0xa242fd8c470cda 0x159401288b7091a 0x1bb401380210ad2) (w 0x1c452089d1146a 0x14fc46f89e914ee 0x5bc01e8055145a 0x1400d89ad003a)))) (q (q (q (w 0x2425b800b1326 0x2010c003002e 0x125c1d6807b00f2 0x295c52487930d5e) (w 0x3d4376815715ce 0x19c01385f50012 0x19bc0528b028003 0x123414488670146)) (q (w 0x2012c00302de 0xcec01288b70e62 0x15446f8a2d0042 0xf429f8a7713d2) (w 0x274451a800b096e 0x1c452080091326 0x6c4d6801d02de 0x2ed2000c005002e))) (q (q (w 0x6e40df8a2d0352 0x31ec41887e90572 0x8600280f50dda 0x1f841c380dd0769) (w 0x9f40df84990572 0x124407a85970bbe 0x19b4449402589ca 0x2ed40128a2d0c0e)) (q (w 0x2401085650a86 0x1c344c98a350016 0x26b40388a410daa 0x44fd80270036) (w 0xc0028487002e 0xc00a801e8043 0x33414080530242 0x56072816f06ce)))))) (q (q (q (q (q (w 0xeb41d880230fc1 0xe0406e8939088a 0x8644f485f500ce 0x5419d80bf0042) (w 0x28d400586ed004e 0x1c4520899301ea 0x1400d89ad003a 0x44fd84e50922)) (q (w 0x27ec3c28009002e 0x3672000c0170002 0x5c0048001011a 0x2005c03b0003) (w 0x351a00ac00500a2 0x38a00dc00300c6 0x40028009096e 0x25c433e8c82803b))) (q (q (w 0x12c2078037085e 0x186c00e8721003f 0x2425b8515090e 0x5400280010056) (w 0x6c07c401d8006 0x5400e873f0182 0x400484b7000a 0x2f642648018802b)) (q (w 0x19041a383430d66 0x309c15c82bf0322 0x211c3f48ad51496 0xdec42e885b0f62) (w 0x19844e685d3008e 0x224c38686d50932 0x165c2ef81bf01ea 0x26944bf853b0182)))) (q (q (q (w 0x186c05680a10072 0x12dc01383db090e 0x1c0c01580090dda 0x12ac00a80650016) (w 0xc00280010a22 0x199c01a89a48033 0x764018801b8056 0x2c00080090032)) (q (w 0x186c00f4019802a 0x140158515090e 0x6c005401d8006 0x15fc055801d03b2) (w 0x5425b8019000a 0x5401880090002 0x600080990002 0x4c0034009801e))) (q (q (w 0x1d24000c0010012 0x314006898c800f 0xc2bf8a271346 0x1400b80928013) (w 0x2292005c03b000e 0x2d043bd809d0456 0x4d442e87e90f72 0x1a41098903037e)) (q (w 0x1be4298870b12fe 0x24c01a802b02e6 0x19ec2bf801700b6 0x400585ef009e) (w 0xc00280070012 0x5c04c80928007 0x1cec00380050006 0x1cec00b80110002))))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h10 h12 h63 h64 h92 h110 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1050 21),Z4125,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1868,Z2675⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,Z1223,Z2051,(R u64 Z2868 64)⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,(R u85 Z1493 85),Z2244,(R u121 Z3041 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4051,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1726,(R u64 Z2443 64),Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1081 21),Z4143,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1908 37),Z2693⟩,⟨⟨Z344,Z3900,Z344,Z344⟩,(R u121 Z1274 121),(R u121 Z2100 121),(R u57 Z2918 57)⟩,⟨⟨Z647,Z3997,Z647,Z647⟩,Z1536,(R u110 (R u101 Z2304 101) 110),Z3158⟩,⟨⟨Z906,Z4070,Z906,Z906⟩,Z1758,Z2562,Z3465⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,⟨(R u21 Z1131 21),Z4165,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1969 37),Z2770⟩,⟨⟨(R u1 Z420 1),Z3943,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1366 u28 28),Z2192,(R u121 Z2940 121)⟩,⟨⟨Z773,Z4014,Z773,Z773⟩,(R u63 Z1560 63),(R u110 Z2369 110),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z946,Z4087,Z946,Z946⟩,Z1797,Z2620,Z3522⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3813,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1187,Z2022,Z2806⟩,⟨⟨(R u10 Z476 10),Z3959,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1435 92),Z2225,Z2999⟩,⟨⟨(R u12 Z796 12),Z4034,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u92 Z1643 92),(R u63 Z2390 63),Z3317⟩,⟨⟨Z995,Z4107,Z995,Z995⟩,Z1839,Z2652,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1061 85),Z4129,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1875 37),Z2680⟩,⟨⟨(R Z296 u69 69),Z3874,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1228,Z2055,Z2889⟩,⟨⟨(R Z559 u76 76),Z3984,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1507,Z2254,(R u92 Z3098 92)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4055,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1732,(R u110 Z2463 110),Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1103 85),Z4149,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u110 (R u101 Z1933 101) 110),Z2700⟩,⟨⟨Z374,Z3905,Z374,Z374⟩,(R u10 Z1305 10),Z2112,(R u57 Z2923 57)⟩,⟨⟨(R u10 Z683 10),Z4001,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1540,(R u101 Z2313 101),(R u110 Z3204 110)⟩,⟨⟨Z925,Z4074,Z925,Z925⟩,Z1763,Z2567,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3776,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R u101 Z1985 101),Z2777⟩,⟨⟨(R u65 Z449 65),Z3947,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1372 92),Z2196,(R u121 Z2944 121)⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,(R u63 Z1572 63),(R u110 Z2373 110),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z959,Z4092,Z959,Z959⟩,Z1801,Z2639,Z3545⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,Z1194,Z2029,(R u63 Z2824 63)⟩,⟨⟨(R u12 Z515 12),Z3965,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1447,(R u12 Z2230 12),(R u57 Z3003 57)⟩,⟨⟨Z807,Z4038,Z807,Z807⟩,Z1659,(R u63 Z2399 63),Z3322⟩,⟨⟨(R Z1014 u28 28),Z4111,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1843,Z2656,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1068 85),Z4134,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1890 101),Z2685⟩,⟨⟨(R Z323 u5 5),Z3880,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R Z2907 u128 128)⟩,⟨⟨(R u12 Z574 12),Z3988,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1518,Z2261,(R u57 Z3112 57)⟩,⟨⟨Z896,Z4061,Z896,Z896⟩,Z1749,(R u110 Z2476 110),Z3432⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R u85 Z1108 85),Z4154,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1938 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z3909,Z402,Z402⟩,(R (R Z1339 u74 74) u122 122),Z2145,(R u57 Z2927 57)⟩,⟨⟨Z747,Z4006,Z747,Z747⟩,Z1544,(R u110 Z2358 110),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z929,Z4079,Z929,Z929⟩,Z1774,(R Z2591 u122 122),Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3783,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2793⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z3951,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u92 Z1421 92),Z2206,(R u57 Z2949 57)⟩,⟨⟨(R u12 Z782 12),Z4024,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1585,(R u110 Z2379 110),(R u64 Z3277 64)⟩,⟨⟨Z980,Z4097,Z980,Z980⟩,Z1811,Z2644,Z3551⟩⟩,⟨⟨⟨Z186,Z3840,Z186,Z186⟩,Z1201,Z2042,Z2842⟩,⟨⟨(R u12 Z520 12),Z3969,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1464 21),Z2234,(R u57 Z3013 57)⟩,⟨⟨Z817,Z4042,Z817,Z817⟩,(R u37 (R u1 Z1678 1) 37),Z2413,Z3328⟩,⟨⟨Z1027,Z4116,Z1027,Z1027⟩,Z1849,Z2661,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3672,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1076,Z4138,Z1076,Z1076⟩,(R u101 Z1898 101),Z2689⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1256,(R u57 Z2080 57),(R Z2911 u128 128)⟩,⟨⟨Z621,Z3993,Z621,Z621⟩,Z1529,(R Z2272 u76 76),(R u121 Z3137 121)⟩,⟨⟨Z901,Z4066,Z901,Z901⟩,Z1753,Z2511,Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1112 85),Z4158,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z3916,Z406,Z406⟩,(R Z1362 u28 28),Z2179,(R u121 Z2936 121)⟩,⟨⟨Z761,Z4010,Z761,Z761⟩,Z1551,(R u110 Z2365 110),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z936,Z4083,Z936,Z936⟩,Z1787,Z2615,Z3515⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3789,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1170 85),(R u101 Z2000 101),Z2797⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z3955,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1427 92),Z2220,(R u57 Z2953 57)⟩,⟨⟨(R u12 Z789 12),Z4029,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1606,(R u63 Z2385 63),(R u64 Z3281 64)⟩,⟨⟨Z985,Z4103,Z985,Z985⟩,Z1817,Z2648,Z3564⟩⟩,⟨⟨⟨Z261,Z3859,Z261,Z261⟩,Z1217,Z2047,(R Z2858 u127 127)⟩,⟨⟨Z531,Z3974,Z531,Z531⟩,(R u85 Z1482 85),(R u12 Z2239 12),(R u121 Z3028 121)⟩,⟨⟨(R Z824 u76 76),Z4046,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u101 (R u65 Z1704 65) 101),Z2426,Z3339⟩,⟨⟨Z1038,Z4120,Z1038,Z1038⟩,Z1857,Z2665,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3652,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1057 21),Z4126,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1869,Z2676⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,Z1224,Z2052,Z2875⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,Z1496,Z2250,Z3052⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4052,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1727,Z2444,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1083 21),Z4144,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1911 37),Z2695⟩,⟨⟨Z346,Z3901,Z346,Z346⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨Z648,Z3998,Z648,Z648⟩,Z1537,(R u110 (R u101 Z2307 101) 110),(R Z3183 u46 46)⟩,⟨⟨Z908,Z4071,Z908,Z908⟩,Z1760,Z2563,Z3470⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u37 Z1970 37),Z2771⟩,⟨⟨(R u65 Z443 65),Z3944,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1367,Z2193,(R u121 Z2941 121)⟩,⟨⟨Z774,Z4017,Z774,Z774⟩,(R u63 Z1566 63),(R u110 Z2370 110),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z954,Z4088,Z954,Z954⟩,Z1798,Z2626,Z3524⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3820,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1188,Z2024,(R u63 Z2811 63)⟩,⟨⟨(R u10 Z478 10),Z3962,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 Z1438 92),Z2226,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z801,Z4035,Z801,Z801⟩,(R u92 Z1644 92),(R u63 Z2392 63),Z3318⟩,⟨⟨(R Z1010 u28 28),Z4108,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1840,Z2653,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1062 85),Z4130,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1879 37),Z2681⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1229,Z2056,Z2898⟩,⟨⟨(R Z562 u76 76),Z3985,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1512,Z2255,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4056,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1734,(R u110 Z2465 110),Z3397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1104 85),Z4150,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z378,Z3906,Z378,Z378⟩,(R Z1310 u28 28),Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u110 Z706 110),Z4002,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1541,(R u101 Z2316 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z926,Z4075,Z926,Z926⟩,Z1765,Z2579,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3778,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2790⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1373 92),Z2198,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z778 12),Z4021,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1580,(R u110 Z2374 110),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z962,Z4093,Z962,Z962⟩,Z1808,Z2641,Z3546⟩⟩,⟨⟨⟨Z177,Z3833,Z177,Z177⟩,Z1195,Z2030,Z2829⟩,⟨⟨(R u12 Z516 12),Z3966,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1449 21),Z2231,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z811,Z4039,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2401 63),Z3323⟩,⟨⟨(R Z1015 u28 28),Z4112,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1844,Z2657,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1069 85),Z4135,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1891 101),Z2686⟩,⟨⟨(R Z326 u5 5),Z3881,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z2908⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z3990,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,Z1520,Z2263,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z897,Z4062,Z897,Z897⟩,Z1750,(R Z2486 u128 128),Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1109 85),Z4155,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u110 (R u101 Z1939 101) 110),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z3913,Z403,Z403⟩,Z1341,(R u110 Z2154 110),(R u57 Z2928 57)⟩,⟨⟨Z749,Z4007,Z749,Z749⟩,Z1545,(R u110 Z2359 110),(R u63 Z3227 63)⟩,⟨⟨Z930,Z4080,Z930,Z930⟩,Z1775,(R Z2592 u122 122),Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2794⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z3952,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u92 Z1422 92),Z2217,(R u57 Z2950 57)⟩,⟨⟨(R u12 Z783 12),Z4025,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1587,(R u110 Z2380 110),(R u64 Z3278 64)⟩,⟨⟨Z981,Z4098,Z981,Z981⟩,Z1813,Z2645,Z3559⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3841,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1206,Z2043,Z2851⟩,⟨⟨(R u12 Z521 12),Z3970,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1470,(R u12 Z2236 12),(R u57 Z3014 57)⟩,⟨⟨Z818,Z4043,Z818,Z818⟩,(R u101 (R u65 Z1692 65) 101),Z2415,Z3331⟩,⟨⟨(R u92 Z1029 92),Z4117,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1851,Z2662,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1077 21),Z4139,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2690⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,(R u121 Z1265 121),(R u57 Z2083 57),(R u57 Z2914 57)⟩,⟨⟨Z622,Z3994,Z622,Z622⟩,Z1530,(R Z2273 u76 76),(R u121 Z3138 121)⟩,⟨⟨Z902,Z4067,Z902,Z902⟩,Z1754,(R u121 Z2516 121),Z3439⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1128,Z4159,Z1128,Z1128⟩,(R u37 Z1959 37),Z2753⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3940,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R Z1363 u28 28),Z2181,(R u121 Z2937 121)⟩,⟨⟨Z765,Z4011,Z765,Z765⟩,Z1553,(R u110 Z2366 110),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z941,Z4084,Z941,Z941⟩,Z1788,Z2616,Z3517⟩⟩,⟨⟨⟨Z151,Z3791,Z151,Z151⟩,(R u85 Z1171 85),Z2009,Z2802⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z3956,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1429 92),Z2221,(R u57 Z2954 57)⟩,⟨⟨(R u12 Z790 12),Z4030,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u64 Z1615 64),Z2387,(R u64 Z3282 64)⟩,⟨⟨Z989,Z4104,Z989,Z989⟩,Z1818,Z2649,Z3568⟩⟩,⟨⟨⟨Z262,Z3861,Z262,Z262⟩,Z1218,Z2048,Z2859⟩,⟨⟨Z532,Z3976,Z532,Z532⟩,(R u85 Z1487 85),(R u12 Z2241 12),(R u121 Z3029 121)⟩,⟨⟨Z830,Z4047,Z830,Z830⟩,Z1712,(R Z2432 u127 127),Z3341⟩,⟨⟨(R u21 Z1044 21),Z4121,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1865,Z2666,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4127,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1870,Z2678⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,Z1226,Z2053,Z2886⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,Z1500,Z2251,(R Z3076 u28 28)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4053,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1728,(R Z2457 u46 46),Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1085 21),Z4145,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R Z1931 u46 46),Z2696⟩,⟨⟨(R Z347 u69 69),Z3903,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1282,(R u121 Z2106 121),(R u57 Z2921 57)⟩,⟨⟨(R Z669 u69 69),Z3999,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1538,(R u110 (R u101 Z2310 101) 110),(R u110 Z3192 110)⟩,⟨⟨Z922,Z4072,Z922,Z922⟩,Z1761,Z2565,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R u37 Z1971 37),Z2772⟩,⟨⟨(R u65 Z446 65),Z3945,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1369 92),Z2194,(R u121 Z2942 121)⟩,⟨⟨Z775,Z4018,Z775,Z775⟩,Z1570,(R u110 Z2371 110),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z956,Z4089,Z956,Z956⟩,Z1799,Z2630,Z3525⟩⟩,⟨⟨⟨Z160,Z3823,Z160,Z160⟩,Z1189,Z2026,Z2813⟩,⟨⟨(R u10 Z484 10),Z3963,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 (R Z1441 u76 76) 92),(R u12 Z2227 12),(R u57 Z3001 57)⟩,⟨⟨Z805,Z4036,Z805,Z805⟩,(R u92 Z1649 92),(R u63 Z2394 63),Z3319⟩,⟨⟨(R Z1011 u28 28),Z4109,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1841,Z2654,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1064 85),Z4131,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2682⟩,⟨⟨Z305,Z3876,Z305,Z305⟩,Z1230,Z2057,Z2904⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z3986,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,Z1513,Z2257,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z883,Z4057,Z883,Z883⟩,Z1735,(R u110 Z2472 110),Z3399⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1106 85),Z4151,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u110 (R u101 Z1936 101) 110),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z379,Z3907,Z379,Z379⟩,(R u92 Z1316 92),(R Z2138 u46 46),(R u57 Z2925 57)⟩,⟨⟨(R Z718 u74 74),Z4003,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1542,(R u101 Z2320 101),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z927,Z4076,Z927,Z927⟩,Z1770,(R Z2588 u122 122),Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3780,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),(R u101 Z1987 101),Z2791⟩,⟨⟨(R Z455 u74 74),Z3949,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u92 Z1375 92),Z2200,(R u57 Z2947 57)⟩,⟨⟨Z779,Z4022,Z779,Z779⟩,Z1582,(R u110 Z2375 110),(R u64 Z3275 64)⟩,⟨⟨Z969,Z4095,Z969,Z969⟩,Z1809,Z2642,Z3547⟩⟩,⟨⟨⟨Z180,Z3835,Z180,Z180⟩,Z1199,Z2034,Z2838⟩,⟨⟨(R u12 Z518 12),Z3967,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1452 21),(R u12 Z2232 12),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z812,Z4040,Z812,Z812⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3325⟩,⟨⟨(R u92 Z1017 92),Z4114,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1845,Z2659,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1073 85),Z4136,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1894 101),Z2687⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R Z2909 u128 128)⟩,⟨⟨Z618,Z3991,Z618,Z618⟩,Z1524,Z2266,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,Z1751,Z2488,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1110 85),Z4156,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u110 (R u101 Z1940 101) 110),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z3914,Z404,Z404⟩,Z1352,(R (R Z2167 u74 74) u122 122),(R u57 Z2929 57)⟩,⟨⟨Z755,Z4008,Z755,Z755⟩,Z1546,(R u110 Z2361 110),(R u63 Z3231 63)⟩,⟨⟨Z931,Z4081,Z931,Z931⟩,Z1782,(R Z2593 u122 122),Z3512⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z2795⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z3953,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u92 Z1424 92),Z2218,(R u57 Z2951 57)⟩,⟨⟨(R u12 Z784 12),Z4026,(R u12 Z784 12),(R u12 Z784 12)⟩,(R Z1601 u127 127),Z2382,(R u64 Z3279 64)⟩,⟨⟨Z982,Z4099,Z982,Z982⟩,Z1814,Z2646,Z3560⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3854,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1215,Z2045,(R Z2854 u127 127)⟩,⟨⟨(R u12 Z522 12),Z3971,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1475 85),Z2237,(R u57 Z3015 57)⟩,⟨⟨Z819,Z4044,Z819,Z819⟩,(R u101 (R u65 Z1698 65) 101),Z2417,Z3335⟩,⟨⟨(R u92 Z1032 92),Z4118,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1854,Z2663,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3696,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u21 Z1078 21),Z4141,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1905,Z2691⟩,⟨⟨Z336,Z3898,Z336,Z336⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u57 Z2916 57)⟩,⟨⟨(R Z639 u5 5),Z3995,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1532,(R Z2275 u76 76),(R u121 Z3150 121)⟩,⟨⟨Z903,Z4068,Z903,Z903⟩,Z1755,Z2537,Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1129,Z4162,Z1129,Z1129⟩,(R u37 Z1960 37),Z2764⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3941,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R Z1364 u28 28),Z2188,(R u121 Z2938 121)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,Z1558,(R u110 Z2367 110),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z944,Z4085,Z944,Z944⟩,Z1791,Z2618,Z3519⟩⟩,⟨⟨⟨Z153,Z3792,Z153,Z153⟩,Z1180,Z2011,Z2803⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z3957,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u92 Z1431 92),Z2222,(R u57 Z2955 57)⟩,⟨⟨(R u12 Z794 12),Z4031,(R u12 Z794 12),(R u12 Z794 12)⟩,(R u64 Z1622 64),(R u63 Z2388 63),(R u64 Z3283 64)⟩,⟨⟨Z990,Z4105,Z990,Z990⟩,Z1822,Z2650,Z3570⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3862,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1221,Z2049,(R u64 Z2861 64)⟩,⟨⟨Z550,Z3977,Z550,Z550⟩,(R u85 Z1488 85),(R u12 Z2242 12),(R u121 Z3039 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4048,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1723,(R Z2434 u127 127),Z3347⟩,⟨⟨(R u21 Z1045 21),Z4122,(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z1866,Z2667,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1060 85),Z4128,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1873 37),Z2679⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,Z1227,Z2054,Z2888⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,Z1503,Z2252,(R u92 Z3088 92)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4054,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1729,(R u110 Z2462 110),Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,Z4146,Z1102,Z1102⟩,(R u101 Z1932 101),Z2697⟩,⟨⟨Z373,Z3904,Z373,Z373⟩,Z1288,(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨Z671,Z4000,Z671,Z671⟩,Z1539,(R u110 (R u101 Z2311 101) 110),Z3193⟩,⟨⟨Z924,Z4073,Z924,Z924⟩,Z1762,Z2566,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3775,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u37 Z1972 37),Z2776⟩,⟨⟨(R u65 Z447 65),Z3946,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1370 92),Z2195,(R u121 Z2943 121)⟩,⟨⟨Z776,Z4019,Z776,Z776⟩,(R u63 Z1571 63),(R u110 Z2372 110),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z957,Z4090,Z957,Z957⟩,Z1800,Z2636,Z3528⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3824,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1193,Z2028,(R u63 Z2823 63)⟩,⟨⟨Z512,Z3964,Z512,Z512⟩,(R u92 (R Z1445 u76 76) 92),Z2228,(R u57 Z3002 57)⟩,⟨⟨Z806,Z4037,Z806,Z806⟩,(R Z1656 u128 128),(R u63 Z2398 63),Z3321⟩,⟨⟨(R Z1013 u28 28),Z4110,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1842,Z2655,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1066 85),Z4133,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1889 101),Z2684⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,Z1235,Z2064,(R Z2906 u128 128)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z3987,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1514,Z2260,(R u57 Z3111 57)⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1737,(R u110 Z2474 110),Z3417⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3722,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1107 85),Z4152,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z3908,Z401,Z401⟩,(R u92 Z1325 92),(R u110 Z2144 110),(R u57 Z2926 57)⟩,⟨⟨Z724,Z4004,Z724,Z724⟩,Z1543,(R u110 Z2356 110),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z928,Z4077,Z928,Z928⟩,Z1773,(R Z2589 u122 122),Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3782,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),Z2792⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z3950,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1393,Z2205,(R u57 Z2948 57)⟩,⟨⟨Z781,Z4023,Z781,Z781⟩,Z1584,(R u110 Z2376 110),(R u64 Z3276 64)⟩,⟨⟨Z971,Z4096,Z971,Z971⟩,Z1810,Z2643,Z3550⟩⟩,⟨⟨⟨Z183,Z3839,Z183,Z183⟩,Z1200,Z2035,Z2839⟩,⟨⟨(R u12 Z519 12),Z3968,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1462 21),(R u12 Z2233 12),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z813,Z4041,Z813,Z813⟩,(R u37 (R u1 Z1677 1) 37),Z2412,Z3327⟩,⟨⟨(R u92 Z1020 92),Z4115,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1846,Z2660,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4137,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1895 101),Z2688⟩,⟨⟨Z333,Z3885,Z333,Z333⟩,(R u57 Z1251 57),(R u57 Z2076 57),(R Z2910 u128 128)⟩,⟨⟨Z619,Z3992,Z619,Z619⟩,Z1527,(R Z2271 u76 76),(R u57 Z3124 57)⟩,⟨⟨Z899,Z4065,Z899,Z899⟩,Z1752,(R u57 Z2490 57),Z3436⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1111 85),Z4157,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z3915,Z405,Z405⟩,Z1358,Z2170,(R u121 Z2935 121)⟩,⟨⟨Z757,Z4009,Z757,Z757⟩,Z1547,(R u110 Z2362 110),(R u63 Z3237 63)⟩,⟨⟨Z932,Z4082,Z932,Z932⟩,Z1785,Z2594,Z3514⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3787,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z2796⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z3954,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u92 Z1425 92),Z2219,(R u57 Z2952 57)⟩,⟨⟨(R u12 Z788 12),Z4027,(R u12 Z788 12),(R u12 Z788 12)⟩,(R Z1605 u127 127),Z2383,(R u64 Z3280 64)⟩,⟨⟨Z983,Z4100,Z983,Z983⟩,Z1815,Z2647,Z3563⟩⟩,⟨⟨⟨Z259,Z3858,Z259,Z259⟩,Z1216,Z2046,(R Z2856 u127 127)⟩,⟨⟨Z528,Z3972,Z528,Z528⟩,(R u85 Z1481 85),(R u12 Z2238 12),(R u121 Z3027 121)⟩,⟨⟨Z823,Z4045,Z823,Z823⟩,(R u101 (R u65 Z1703 65) 101),Z2421,Z3337⟩,⟨⟨(R u92 Z1035 92),Z4119,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1855,Z2664,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3707,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u21 Z1080 21),Z4142,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1906 37),Z2692⟩,⟨⟨Z343,Z3899,Z343,Z343⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u57 Z2917 57)⟩,⟨⟨Z645,Z3996,Z645,Z645⟩,Z1533,(R Z2299 u46 46),(R Z3155 u127 127)⟩,⟨⟨Z904,Z4069,Z904,Z904⟩,Z1757,Z2541,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1130 21),Z4163,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1961 37),Z2765⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3942,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R Z1365 u28 28),Z2191,(R u121 Z2939 121)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,Z1559,(R u110 Z2368 110),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z945,Z4086,Z945,Z945⟩,Z1796,Z2619,Z3521⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3810,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1182,Z2016,Z2804⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z3958,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1433 92),Z2223,(R u57 Z2956 57)⟩,⟨⟨(R u12 Z795 12),Z4032,(R u12 Z795 12),(R u12 Z795 12)⟩,(R u92 Z1637 92),Z2389,(R u64 Z3284 64)⟩,⟨⟨Z992,Z4106,Z992,Z992⟩,Z1828,Z2651,Z3572⟩⟩,⟨⟨⟨Z284,Z3863,Z284,Z284⟩,Z1222,Z2050,Z2863⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,(R u85 Z1490 85),(R u12 Z2243 12),(R u121 Z3040 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4050,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1724,Z2435,Z3375⟩,⟨⟨(R u21 Z1049 21),Z4124,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1867,Z2674,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
