import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2697164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002337) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 15435915366) (lf 100617059360903) (lf 100617059360903)) (lf 35738356146207) (lf 17114587355)) (node (node (lf 756683911430455428) (lf 3211631) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 1728707) (lf 7584161895)) (node (node (lf 3691175943) (lf 12885426211) (lf 3691175943) (lf 3691175943)) (lf 12282405043) (lf 7315628109) (lf 132507192058063)) (node (node (lf 35736342749201) (lf 131953610063926) (lf 35736342749201) (lf 35736342749201)) (lf 106115288703145) (lf 134704470204565) (lf 958517))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 106115691307167) (lf 1153045214564942032)) (node (node (lf 87420906365063) (lf 126453501706256) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 8412634141899923931268) (lf 132506789159081)) (node (node (lf 1269787) (lf 1925155) (lf 1269787) (lf 1269787)) (lf 6936804533563976614036) (lf 7449747535) (lf 508967238281003088)) (node (node (lf 1335331) (lf 1638595) (lf 1335331) (lf 1335331)) (lf 16845856923) (lf 1794139) (lf 7986798647))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 292768064666533936) (lf 4280131071041755185188)) (node (node (lf 7674638256168252850312) (lf 15033663516) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 128106595147973) (lf 62129722662989)) (node (node (lf 103914654638235) (lf 15033761832) (lf 103914654638235) (lf 103914654638235)) (lf 101717107859607) (lf 1513254010252525584) (lf 9445818464107210014928)) (node (node (lf 88253503491431971867082756) (lf 17046683715) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570745373) (lf 123709890978005) (lf 563017031416119388))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 141300197695665) (lf 4353927054535982366758)) (node (node (lf 3557007381) (lf 13423067166) (lf 3557007381) (lf 3557007381)) (lf 132503030833297) (lf 1695949) (lf 130307497500845)) (node (node (lf 122606352326811) (lf 126455917625396) (lf 122606352326811) (lf 122606352326811)) (lf 3825655849) (lf 132506252353681) (lf 811059)) (node (node (lf 1368103) (lf 16107864176) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 8265136760400524181660) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 141304358772929) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 139653412798566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705567) (lf 14966972575)) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (lf 4228243495) (lf 117111747322053) (lf 62129454227497)) (node (node (lf 10671546515) (lf 1335363) (lf 10671546515) (lf 10671546515)) (lf 12282388627) (lf 15906513101) (lf 132507191861423)) (node (node (lf 4362346513) (lf 13087801408) (lf 4362346513) (lf 4362346513)) (lf 105565532881064) (lf 1098995421161226388) (lf 16980549861))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (lf 101716168335497) (lf 140200551866551) (lf 1153045214564843680)) (node (node (lf 113811198713999) (lf 139647641436176) (lf 113811198713999) (lf 113811198713999)) (lf 8781505959783715618958) (lf 1468216364241534982) (lf 1080992018976014504)) (node (node (lf 102814874558611) (lf 16107462768) (lf 102814874558611) (lf 102814874558611)) (lf 9002857884217955877012) (lf 7449862223) (lf 132507192107241)) (node (node (lf 811043) (lf 1835203) (lf 811043) (lf 811043)) (lf 68723839311931) (lf 14967087323) (lf 8389615675))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 106115691421873) (lf 9003074085041039229092)) (node (node (lf 10134659219) (lf 15771861020) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 121506840682637) (lf 15771959336) (lf 121506840682637) (lf 121506840682637)) (lf 855785096552530070) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 125905692598437) (lf 15302459492) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 121510733455517) (lf 563013732344234044))) (node (node (node (lf 1140924423) (lf 3244363) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 9445602264933595545776) (lf 128108608413863)) (node (node (lf 117110136283283) (lf 126454441230366) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607889) (lf 1695939) (lf 9298240007368015970476)) (node (node (lf 105014032031895) (lf 138550545711156) (lf 105014032031895) (lf 105014032031895)) (lf 4362543157) (lf 6107586579) (lf 2007251)) (node (node (lf 56628540153895) (lf 15436873830) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697964) (lf 69825364451359) (lf 572024230805094462)))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 16913358972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96111964126363120197550110) (lf 123710025212113)) (node (node (lf 112709673787525) (lf 9663963152) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 117111478853765) (lf 128108608659657)) (node (node (lf 12282224791) (lf 1736739) (lf 12282224791) (lf 12282224791)) (lf 33538661720085) (lf 13758931085) (lf 140203773255855)) (node (node (lf 106113677910161) (lf 125357211287616) (lf 106113677910161) (lf 106113677910161)) (lf 8254906427) (lf 14967005335) (lf 16443547829))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (lf 101716705222793) (lf 140200551833759) (lf 15504023779)) (node (node (lf 927837190414786694) (lf 92369446043676) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 15503794375) (lf 876643)) (node (node (lf 837756402579759250) (lf 17046986878) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 14966972615) (lf 141303419363505)) (node (node (lf 1859747) (lf 15436636262) (lf 1859747) (lf 1859747)) (lf 35738221977645) (lf 14967070875) (lf 16980599003))) (node (node (node (lf 9597689991) (lf 3326271) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 106115691389089) (lf 9003074085041038983332)) (node (node (lf 10403111059) (lf 10603487262) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1515577) (lf 132505178579145) (lf 958515)) (node (node (lf 99517413499013) (lf 16107765872) (lf 99517413499013) (lf 99517413499013)) (lf 139100906021021) (lf 123709890928797) (lf 141304224522429))) (node (node (node (lf 2751602697) (lf 3227987) (lf 2751602697) (lf 2751602697)) (lf 15906250925) (lf 9445602263833815416992) (lf 1071984270166999206)) (node (node (lf 117110136283269) (lf 138549069316126) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320592) (lf 1925339) (lf 62129856897103)) (node (node (lf 8191210140627843104910) (lf 13087719478) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 466997) (lf 14295916691) (lf 2056371)) (node (node (lf 88858040197222780681601030) (lf 16913268860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808193998979228) (lf 140202833862875) (lf 140204578824415)))) (node (node (node (node (lf 1597575) (lf 1157564758318907584) (lf 1597575) (lf 1597575)) (node (lf 3837174995301750325284) (lf 139654083887216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117051) (lf 141302345490593)) (node (node (lf 112710479093893) (lf 13422952464) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 125907840311429) (lf 128108608430249)) (node (node (lf 188437) (lf 15301640227) (lf 188437) (lf 188437)) (lf 4279896855820162596884) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 123708011454621) (lf 131954281152576) (lf 123708011454621) (lf 123708011454621)) (lf 16845873339) (lf 14899888278) (lf 974951))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 9371806279240076607646) (lf 4280131071041755430980)) (node (node (lf 6493974569610265067656) (lf 10469531676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 13893165191) (lf 1925347)) (node (node (lf 981886983952621714) (lf 11274838056) (lf 981886983952621714) (lf 981886983952621714)) (lf 4353683833214512447510) (lf 16040714383) (lf 141303419347153)) (node (node (lf 55528894308389) (lf 16107044931) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311901) (lf 1810525) (lf 16846119099))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 106115557171361) (lf 61029808136231)) (node (node (lf 7748434236364146507923) (lf 100066161770526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 647245) (lf 139104396091565)) (node (node (lf 1302559) (lf 13423247412) (lf 1302559) (lf 1302559)) (lf 3825655861) (lf 132505178579089) (lf 1007715)) (node (node (lf 8412526040113757855906) (lf 15302557796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115557073053) (lf 139103053717709) (lf 9445872513900345000124))) (node (node (node (lf 92918464454789) (lf 3293535) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 680003) (lf 1908841)) (node (node (lf 954862087519248516) (lf 12080021539) (lf 954862087519248516) (lf 954862087519248516)) (lf 3557187603) (lf 6241787981) (lf 69826438291535)) (node (node (lf 2214846493) (lf 125356540198966) (lf 2214846493) (lf 2214846493)) (lf 466985) (lf 117112149942421) (lf 1126034062429536434)) (node (node (lf 127005338443943) (lf 15772450916) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956091) (lf 15101321375) (lf 1153061709118423230))))) (node (node (node (node (node (lf 155653) (lf 141304359002305) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 15772467302) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956079) (lf 14967070879)) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288719399) (lf 1859779) (lf 62129454243881)) (node (node (lf 30238650327059) (lf 12886237248) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 3984911095072614285324) (lf 132507192058031)) (node (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (lf 105565532897460) (lf 1098999269653364932) (lf 8389566565))) (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (lf 92919941079177) (lf 140200686117039) (lf 1013431976714698912)) (node (node (lf 113809185431687) (lf 15771762704) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 8412670172895966150788) (lf 1080992019110461608)) (node (node (lf 87421711769747) (lf 1335403) (lf 87421711769747) (lf 87421711769747)) (lf 9002857885867424759972) (lf 6375989319) (lf 508967238281003056)) (node (node (lf 303139) (lf 1736771) (lf 303139) (lf 303139)) (lf 9224227824150620029082) (lf 6376104027) (lf 2056315))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (lf 368675) (lf 292768064666533920) (lf 130307766132933)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 110514274869385) (lf 62129722662957)) (node (node (lf 121506840682651) (lf 125355600674856) (lf 121506840682651) (lf 121506840682651)) (lf 105015642841239) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 88255274378863047984037892) (lf 17047249022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95507501207548606221221916) (lf 139103322218715) (lf 563017031416119356))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 141300197695649) (lf 128108608643271)) (node (node (lf 3556941829) (lf 14228373534) (lf 3556941829) (lf 3556941829)) (lf 106114751733905) (lf 1679555) (lf 139104127393965)) (node (node (lf 88521357582479) (lf 12080472116) (lf 88521357582479) (lf 88521357582479)) (lf 3825655849) (lf 8855378520966094717072) (lf 4501537042519412064306)) (node (node (lf 30239724216359) (lf 16913170556) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 9298167940976811278492) (lf 69827243663423)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224686305) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707362447522) (lf 16107044971) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 69823216672815) (lf 17114587295)) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (lf 3154436111) (lf 125907840344261) (lf 7047258153)) (node (node (lf 12282159251) (lf 1597603) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 14027432077) (lf 140203773452495)) (node (node (lf 88521357631633) (lf 13423345728) (lf 88521357631633) (lf 88521357631633)) (lf 4228358203) (lf 9003002017000365523092) (lf 16980549845))) (node (node (node (lf 4630814725) (lf 3293463) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 140200551866527) (lf 1153045214430625952)) (node (node (lf 113811198828687) (lf 86871887822876) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 13893181639) (lf 1925227)) (node (node (lf 120407060603027) (lf 16912449571) (lf 120407060603027) (lf 120407060603027)) (lf 9002857885867424645268) (lf 14027448519) (lf 132507192107217)) (node (node (lf 1351843) (lf 15301640259) (lf 1351843) (lf 1351843)) (lf 33539064504349) (lf 16846135515) (lf 8523833435))) (node (node (node (lf 2617434119) (lf 3277117) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 106115691421857) (lf 8707908163813707907236)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 114912455598217) (lf 68726792429613)) (node (node (lf 103914386137229) (lf 131952670539816) (lf 103914386137229) (lf 103914386137229)) (lf 828762948696850582) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 99517145063557) (lf 15436677222) (lf 99517145063557) (lf 99517145063557)) (lf 139101174472891) (lf 139103053766813) (lf 141304224768189))) (node (node (node (lf 2751537159) (lf 3293515) (lf 2751537159) (lf 2751537159)) (lf 7315365933) (lf 9445602264933595545760) (lf 131407143526599)) (node (node (lf 99516339626117) (lf 10604077086) (lf 99516339626117) (lf 99516339626117)) (lf 7084346957107568115856) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 122606218076311) (lf 139650057355316) (lf 122606218076311) (lf 122606218076311)) (lf 4362543157) (lf 1522266157645053970) (lf 2007219)) (node (node (lf 56627600613383) (lf 1835115) (lf 56627600613383) (lf 56627600613383)) (lf 9298023808194401697948) (lf 69825364353055) (lf 572024230804963390)))) (node (node (node (node (lf 1597573) (lf 1157564759124345056) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 17046683755) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 141302345490653)) (node (node (lf 95118293082253) (lf 10939924496) (lf 95118293082253) (lf 95118293082253)) (lf 4058562945784431820814) (lf 125907571875973) (lf 128108608659625)) (node (node (lf 12282159239) (lf 1736867) (lf 12282159239) (lf 12282159239)) (lf 2213861519564692815892) (lf 15906611405) (lf 9372026984762366017742)) (node (node (lf 123705863954577) (lf 126456722931776) (lf 123705863954577) (lf 123705863954577)) (lf 12819341499) (lf 14161600663) (lf 16443416757))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (lf 128105521225897) (lf 140200551768223) (lf 8634112179769926238370)) (node (node (lf 927837191354310790) (lf 98966515908636) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 13490512007) (lf 1007723)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 2287648496959042666518) (lf 16040714439) (lf 132507191877809)) (node (node (lf 1351717) (lf 1925187) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 14698569883) (lf 16980598971))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 106115691323553) (lf 1892455)) (node (node (lf 12013723795) (lf 10940039198) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 1044945627757707400) (lf 132507057823949)) (node (node (lf 8117414157133615939724) (lf 105565196386356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953558581) (lf 114912724066449) (lf 1007735)) (node (node (lf 125906229502117) (lf 16913072252) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 139103322218701) (lf 139104127525053))) (node (node (node (lf 92918464454791) (lf 3178845) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 1597507) (lf 1044962122311188646)) (node (node (lf 810733704834072708) (lf 139648580960286) (lf 810733704834072708) (lf 810733704834072708)) (lf 1466419) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 8191210140627843072142) (lf 13423263798) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362543145) (lf 1794259) (lf 1859795)) (node (node (lf 88859811084653856798556166) (lf 17047486590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 123710025195679) (lf 140204578824383)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 3837174991453258285064) (lf 139654889193596) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691372719) (lf 141302345474257)) (node (node (lf 918820095555379332) (lf 14228258832) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 125908377182341) (lf 132506789388489)) (node (node (lf 270359) (lf 15302156388) (lf 270359) (lf 270359)) (lf 4279914871868140847124) (lf 1695823) (lf 1974385)) (node (node (lf 123708011454609) (lf 138551351017536) (lf 123708011454609) (lf 123708011454609)) (lf 12819325083) (lf 14094483606) (lf 974903))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 1581121) (lf 4280131071041755430948)) (node (node (lf 7674566190327676371080) (lf 13087506460) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 127007486173319) (lf 2056427)) (node (node (lf 1286173) (lf 13087604776) (lf 1286173) (lf 1286173)) (lf 4353710855362368028694) (lf 8781650092566125265038) (lf 132507057660081)) (node (node (lf 55528088969221) (lf 16107724912) (lf 55528088969221) (lf 55528088969221)) (lf 33538661785629) (lf 68725718605853) (lf 9372081034554964132026))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 106115557105825) (lf 4353927054535982596166)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 630851) (lf 132507057627309)) (node (node (lf 52229017165847) (lf 14228553780) (lf 52229017165847) (lf 52229017165847)) (lf 35737953558569) (lf 132506252353737) (lf 1007699)) (node (node (lf 8412490009117514285188) (lf 15436775526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139101174472877) (lf 121510330736797) (lf 9445872513899808129212))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 811075) (lf 62129454243941)) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 7315529805) (lf 69826438291503)) (node (node (lf 35736342749213) (lf 126456051843126) (lf 35736342749213) (lf 35736342749213)) (lf 106115288719541) (lf 134705007206597) (lf 2007157)) (node (node (lf 100616656707719) (lf 131956697071716) (lf 100616656707719) (lf 100616656707719)) (lf 35738356211759) (lf 140202833862863) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286725) (lf 141304358904033) (lf 286725) (lf 286725)) (node (lf 127005338427527) (lf 131956831289446) (lf 127005338427527) (lf 127005338427527)) (lf 69823350956063) (lf 140202699612319)) (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (lf 4228259887) (lf 1613893) (lf 7047274537)) (node (node (lf 10256632915856606773254) (lf 548899) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12148170899) (lf 14027432133) (lf 140203907735759)) (node (node (lf 4362346525) (lf 139650191573046) (lf 4362346525) (lf 4362346525)) (lf 101717040857256) (lf 990909030104334484) (lf 8389566517))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 140200686117023) (lf 1153045214564941984)) (node (node (lf 96217938927759) (lf 131951059927056) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 1630279) (lf 1049465172316979368)) (node (node (lf 102815008792731) (lf 1925283) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759956) (lf 7449731143) (lf 508967238012370992)) (node (node (lf 319523) (lf 1736899) (lf 319523) (lf 319523)) (lf 1548349) (lf 6376087635) (lf 8523849851))) (node (node (node (lf 1543577607) (lf 3326257) (lf 1543577607) (lf 1543577607)) (lf 385059) (lf 292768064398032928) (lf 128108474179749)) (node (node (lf 5570207763) (lf 126454307012636) (lf 5570207763) (lf 5570207763)) (lf 62126769446929) (lf 128107132035271) (lf 68727060930637)) (node (node (lf 103914654638229) (lf 126455112319016) (lf 103914654638229) (lf 103914654638229)) (lf 105015642742935) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 99517413531813) (lf 1736904) (lf 99517413531813) (lf 99517413531813)) (lf 95509714830349899919622172) (lf 123709890977949) (lf 563017031415988284))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 141300197630113) (lf 131407277777095)) (node (node (lf 99516339626131) (lf 15033679902) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 1794253) (lf 9298240007368016167084)) (node (node (lf 105014166282391) (lf 15772057652) (lf 105014166282391) (lf 105014166282391)) (lf 466999) (lf 8855446076609906966672) (lf 2056437)) (node (node (lf 56628003282983) (lf 17047388286) (lf 56628003282983) (lf 56628003282983)) (lf 139100905906333) (lf 9298154428528259072156) (lf 69826438225983)))) (node (node (node (node (lf 1106053) (lf 141304224686273) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 16108052592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 140202699514015)) (node (node (lf 86321394720901) (lf 85771570872336) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 112713432342661) (lf 7584161833)) (node (node (lf 100615985488007) (lf 1638435) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 14832738501) (lf 140203773452463)) (node (node (lf 106113677910173) (lf 14228652096) (lf 106113677910173) (lf 106113677910173)) (lf 4094124083) (lf 1098999269653250196) (lf 16980549813))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (lf 128104984289445) (lf 105015642808479) (lf 1859683)) (node (node (lf 783713206245908614) (lf 10469269532) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416622121) (lf 127007486189767) (lf 893035)) (node (node (lf 120409073885339) (lf 16912769148) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 14966989007) (lf 132507192107185)) (node (node (lf 1368227) (lf 15302418532) (lf 1368227) (lf 1368227)) (lf 68723570860085) (lf 14832853147) (lf 8523833403))) (node (node (node (lf 4764917767) (lf 3211583) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 141300197744829) (lf 9003056068993060733092)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 1044949476249747652) (lf 110016824881924623630434348)) (node (node (lf 6936696433977169445004) (lf 138549740404776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 855785096552431766) (lf 132505178595473) (lf 974965)) (node (node (lf 125906229469349) (lf 1638507) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665309) (lf 123709890928845) (lf 139105067180253))) (node (node (node (lf 1140924421) (lf 3342667) (lf 1140924421) (lf 1140924421)) (lf 11879686309) (lf 9445602264933595480224) (lf 131407143297191)) (node (node (lf 117108525670533) (lf 15771877406) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497320616) (lf 1925327) (lf 1957999)) (node (node (lf 8191075032088930599054) (lf 105565330604086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 3825639465) (lf 1745107) (lf 2056419)) (node (node (lf 56628540203047) (lf 1925344) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 1576312102422429726) (lf 572024230268092478)))) (node (node (node (node (lf 1204359) (lf 1157564759124345024) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 17047576702) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 123710025212065)) (node (node (lf 112710479126669) (lf 105562780467216) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 125908377247941) (lf 132506789404873)) (node (node (lf 819742003734659206) (lf 1835043) (lf 819742003734659206) (lf 819742003734659206)) (lf 4279914871868140961828) (lf 14832738445) (lf 8855513644349823500462)) (node (node (lf 123708011454623) (lf 12885778496) (lf 123708011454623) (lf 123708011454623)) (lf 12685107379) (lf 14966907031) (lf 1135041811574325428))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (lf 128105521160329) (lf 7084410014100092207262) (lf 1876069)) (node (node (lf 1187857) (lf 100066027552796) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 127007083520135) (lf 1941739)) (node (node (lf 981886983952629915) (lf 100066832859176) (lf 981886983952629915) (lf 981886983952629915)) (lf 4353710855362368127014) (lf 13893165199) (lf 141303419347177)) (node (node (lf 29140078370853) (lf 1597547) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311925) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 141300197744817) (lf 61029942616103)) (node (node (lf 12013756563) (lf 92369580261406) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 1044949476249747592) (lf 132507057823917)) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 31339772813353) (lf 132506252353741) (lf 974931)) (node (node (lf 125906229436549) (lf 17047289982) (lf 125906229436549) (lf 125906229436549)) (lf 106115557138589) (lf 123709890863261) (lf 9445872513900345131228))) (node (node (node (lf 110510650499207) (lf 3211615) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 565315) (lf 1071984270166769830)) (node (node (lf 954848892909928580) (lf 11274616867) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691421747) (lf 1679437) (lf 69826572574799)) (node (node (lf 8191210140077751713934) (lf 14228570166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362543145) (lf 1728659) (lf 1859763)) (node (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 15101321423) (lf 1153061709118554334)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 3837174995301750325256) (lf 106115691372703) (lf 123709890896033)) (node (node (lf 918828892453732493) (lf 15033565200) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 8412670172896167502018) (lf 132506789388457)) (node (node (lf 270357) (lf 15435874339) (lf 270357) (lf 270357)) (lf 101716973625493) (lf 5436465223) (lf 62129856946257)) (node (node (lf 864779649745649808) (lf 139650862661696) (lf 864779649745649808) (lf 864779649745649808)) (lf 16845889723) (lf 14899789974) (lf 8523800679))) (node (node (node (lf 13221666949) (lf 3260715) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 35738356260913) (lf 4280113054993776934948)) (node (node (lf 7674638247921714299016) (lf 13423050780) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446957) (lf 15503777927) (lf 1941613)) (node (node (lf 3394471143134332141588) (lf 13423149096) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101717107957911) (lf 1712209) (lf 141303419314353)) (node (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 68725718491165) (lf 2072701))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 141300197728433) (lf 4353927054535982596134)) (node (node (lf 1946329107) (lf 10603749406) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 745549) (lf 139104127590605)) (node (node (lf 3468267126628559273998) (lf 15033860148) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 4362543159) (lf 123709085524113) (lf 1007667)) (node (node (lf 8412526037914533249156) (lf 1736811) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472861) (lf 139103053717661) (lf 9335178535360133824700))) (node (node (node (lf 110512261111941) (lf 3342687) (lf 110512261111941) (lf 110512261111941)) (lf 15906218125) (lf 1614019) (lf 7047274597)) (node (node (lf 3691175955) (lf 12214255651) (lf 3691175955) (lf 3691175955)) (lf 3691405331) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 2214846481) (lf 12214689846) (lf 2214846481) (lf 2214846481)) (lf 101717107974313) (lf 121510330671253) (lf 1024117)) (node (node (lf 127005875314855) (lf 138553766936676) (lf 127005875314855) (lf 127005875314855)) (lf 35738356211743) (lf 123710025097375) (lf 1148555359906676926))))) (node (node (node (node (node (lf 286727) (lf 141304358904001) (lf 286727) (lf 286727)) (node (lf 127005875298439) (lf 138553901154406) (lf 127005875298439) (lf 127005875298439)) (lf 69823216705591) (lf 17114587343)) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 1459208065340948484) (lf 7584161893)) (node (node (lf 100615985488019) (lf 1597475) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 14832771277) (lf 140203907735727)) (node (node (lf 35736342732817) (lf 12885450816) (lf 35736342732817) (lf 35736342732817)) (lf 105565532897448) (lf 1098999269653364884) (lf 7852564533))) (node (node (node (lf 2483200005) (lf 3326211) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 105015911309471) (lf 9445746397716005126304)) (node (node (lf 113810124972175) (lf 138548129792016) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 56630151012359) (lf 1080992019110232232)) (node (node (lf 120407194837147) (lf 16107044899) (lf 120407194837147) (lf 120407194837147)) (lf 9002839869819446395028) (lf 5302181903) (lf 508966138500743216)) (node (node (lf 417827) (lf 1835075) (lf 417827) (lf 417827)) (lf 35738222026805) (lf 6376087579) (lf 8389615707))) (node (node (node (lf 2617319431) (lf 3227955) (lf 2617319431) (lf 2617319431)) (lf 483363) (lf 292766964886405152) (lf 9003074085041039229124)) (node (node (lf 3025491222364862709779) (lf 10469859356) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91880723694654925561987088) (lf 114912455614601) (lf 68727060930605)) (node (node (lf 121506840682645) (lf 11275165736) (lf 121506840682645) (lf 121506840682645)) (lf 855785096552530086) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 95119098552453) (lf 1835208) (lf 95119098552453) (lf 95119098552453)) (lf 106115557187765) (lf 139103053766869) (lf 563017030879117372))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 7121298999747529801888) (lf 131407277777063)) (node (node (lf 117108525670547) (lf 125354929586206) (lf 117108525670547) (lf 117108525670547)) (lf 132503030800529) (lf 1925325) (lf 8855504637150434525356)) (node (node (lf 122606352326807) (lf 131953475846196) (lf 122606352326807) (lf 122606352326807)) (lf 35737953542185) (lf 1728595) (lf 2007267)) (node (node (lf 30239321546759) (lf 15302656100) (lf 30239321546759) (lf 30239321546759)) (lf 7084401006900703232156) (lf 1826911) (lf 572024230805094494)))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 16912449643) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216607263) (lf 9371954918371161129118)) (node (node (lf 95117487743109) (lf 86871082516496) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 125908377215173) (lf 132506789404901)) (node (node (lf 10671546503) (lf 1638563) (lf 10671546503) (lf 10671546503)) (lf 33538661834773) (lf 15906480325) (lf 131407143362735)) (node (node (lf 123705863954589) (lf 15033958464) (lf 123705863954589) (lf 123705863954589)) (lf 8254890043) (lf 14967005383) (lf 16443547861))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 140200551833775) (lf 6913040483)) (node (node (lf 927828394321764486) (lf 10940022812) (lf 927828394321764486) (lf 927828394321764486)) (lf 62125695688745) (lf 113812943986823) (lf 909419)) (node (node (lf 120407194820755) (lf 17046683683) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 16040730831) (lf 141303419363561)) (node (node (lf 1466531) (lf 15435874371) (lf 1466531) (lf 1466531)) (lf 68723570860061) (lf 16846151899) (lf 17114833147))) (node (node (node (lf 4765048839) (lf 3277119) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 106115691389105) (lf 9003074083391570215076)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 936859236700815496) (lf 110016824868412175078228012)) (node (node (lf 8117288054694580748428) (lf 139649252048936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855784546461073558) (lf 123709085556937) (lf 1007733)) (node (node (lf 125905424130181) (lf 1925320) (lf 125905424130181) (lf 125905424130181)) (lf 139100906021045) (lf 139103322218709) (lf 139105067180221))) (node (node (node (lf 2751537157) (lf 3211601) (lf 2751537157) (lf 2751537157)) (lf 12685025453) (lf 9445602264933327044768) (lf 1071984270166999238)) (node (node (lf 117110136348821) (lf 131951999451166) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 1794243) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 12214362166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825639465) (lf 14698586323) (lf 2056403)) (node (node (lf 56628540137479) (lf 16107962480) (lf 56628540137479) (lf 56628540137479)) (lf 9298010295745849426076) (lf 15101321435) (lf 572022031244836926)))) (node (node (node (node (lf 1335431) (lf 1157564759124213952) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 138554572243056) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 141302345490641)) (node (node (lf 95118293049477) (lf 13087408144) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 117111747289221) (lf 132506789404841)) (node (node (lf 2214780949) (lf 1835171) (lf 2214780949) (lf 2214780949)) (lf 4279914871868140961812) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 123705863938193) (lf 15772155968) (lf 123705863938193) (lf 123705863938193)) (lf 12685107355) (lf 14899888326) (lf 1040503))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 9371810785588751483038) (lf 59930162274341)) (node (node (lf 114910844559501) (lf 105563585773596) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605737) (lf 15503843527) (lf 1958123)) (node (node (lf 981886983818403986) (lf 105564391079976) (lf 981886983818403986) (lf 981886983818403986)) (lf 4353710855362368126998) (lf 16040845519) (lf 132507057856721)) (node (node (lf 29139809902597) (lf 1925315) (lf 29139809902597) (lf 29139809902597)) (lf 68723839311917) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 141300197744801) (lf 61029808365607)) (node (node (lf 14161240211) (lf 98966650126366) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 1044949476249731208) (lf 139104396091597)) (node (node (lf 8117414157133615890572) (lf 13087703092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3825655861) (lf 123709085556881) (lf 974899)) (node (node (lf 6641602578041397330052) (lf 1835220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472885) (lf 139103322218653) (lf 9445872513900345131196))) (node (node (node (lf 110512261111943) (lf 3244383) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 581699) (lf 1071983720075411622)) (node (node (lf 954862087519248530) (lf 11275624488) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 5436448837) (lf 69826572574767)) (node (node (lf 1318945) (lf 15033876534) (lf 1318945) (lf 1318945)) (lf 532537) (lf 14698569875) (lf 1728691)) (node (node (lf 96218610196615) (lf 15301697636) (lf 96218610196615) (lf 96218610196615)) (lf 35738356244511) (lf 17114603743) (lf 1153061709118554302)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (lf 3837174995301750308872) (lf 140200686117047) (lf 141302345474209)) (node (node (lf 918828892453707908) (lf 125353990062096) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 7822338331541218279556) (lf 128108474212521)) (node (node (lf 252219172795351048) (lf 15436374118) (lf 252219172795351048) (lf 252219172795351048)) (lf 103915996881045) (lf 6376005711) (lf 62129856946225)) (node (node (lf 1008894837821505680) (lf 1638467) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12550824091) (lf 122059885166742) (lf 8523800631))) (node (node (node (lf 13221798021) (lf 3309867) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 35738356260897) (lf 4280131069392286416932)) (node (node (lf 7674638256168252850316) (lf 14228357148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 8486430125394151096454) (lf 68727060930661)) (node (node (lf 3394471143134332092428) (lf 14228455464) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 105015777091735) (lf 62127843434513) (lf 132506789224625)) (node (node (lf 55528894275589) (lf 16913031292) (lf 55528894275589) (lf 55528894275589)) (lf 68723570810909) (lf 1567303803656044572) (lf 68726792364093))) (node (node (node (lf 11208417415) (lf 3227975) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 106115288670369) (lf 4353900032388126785574)) (node (node (lf 3556941843) (lf 13087522846) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 88521357615255) (lf 125356405981236) (lf 88521357615255) (lf 88521357615255)) (lf 4362543159) (lf 132505178546321) (lf 811091)) (node (node (lf 8412526040113556504708) (lf 1925332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103915996946589) (lf 139103053652125) (lf 9445872510601273245884))) (node (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 1630403) (lf 57731273498665)) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (lf 92484965266054652776169490) (lf 7315497029) (lf 140203907735783)) (node (node (lf 4362346527) (lf 15772074038) (lf 4362346527) (lf 4362346527)) (lf 106115288719529) (lf 134705007206549) (lf 958565)) (node (node (lf 127004935774343) (lf 139653278580836) (lf 127004935774343) (lf 127004935774343)) (lf 69823350956087) (lf 140202833862815) (lf 141304359002353))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28760bd83fd0885 0xc86190876b0655 0x287e07581d107be 0xc82510c3010691) (w 0x1faa511c0eb0396 0x1e7c2068a258f4a 0x9cc13a814c944f 0x1064211825c9453)) (q (w 0x28ae404862a8833 0x1f6e3ef87650fb5 0xce23efc6070b2d 0x552516c65f0ec2) (w 0x1942517c5110a1a 0x1fa2325c64b0ece 0x28c05e46518dde 0x1fd204fc4f3013e))) (q (q (w 0xf425040a38ede 0x1f542c185870da2 0x28c62b7878b0f62 0x53c0ab83970271) (w 0x28d63ae83369467 0x1da42c24a378fd6 0x1dbc2c345858b1a 0x28e617a83368b1b)) (q (w 0x28ee3c587af0fa9 0x53251ec7a50f89 0x167251fc12301ca 0x1622520c5f50956) (w 0x29160788a438922 0xecc523c0e1062d 0x278c36889d89493 0x108412e4a4b93c2)))) (q (q (q (w 0x18bc32d4417882e 0x1ebc40187d88843 0x219e4458866949b 0x1f62527c55b0c41) (w 0x1a043924a518f5e 0x2956218834c94a7 0xc6252bc4310691 0x12c43394a5986b2)) (q (w 0x2976258859a94b7 0x160a52fc7a50fcd 0x1ebc3eb4a618912 0x7344fc825c94c7) (w 0x1672532c1ab038a 0xffc3f54a678966 0x29ae2fb8a6694d3 0x2942032c1ff00c9))) (q (q (w 0x19f44f34a519002 0x29be3cb87e894db 0x2962538c2d704b9 0xcd252cc78105ea) (w 0x1612145c28f0516 0x156c315428f8912 0x29d61f9844494e7 0xc4a53bc6bd0fb9)) (q (w 0x1f6a189c31b0ea2 0x2094415431b8da2 0x20960f083348ea3 0x1f643ed878b1495) (w 0x1e343c5895a9057 0x29ee3cb87ea94f3 0x137c41f887b10d5 0x7ec1a5486b8492))))) (q (q (q (q (w 0x29fe182832494fb 0xb942344a8181d2 0x2a16259801e9507 0x1f62543c1c50641) (w 0x2a2e3c68a8987ae 0x210612488291081 0x161a546c7690b35 0xc241a44a8f8ada)) (q (w 0x2a4e3b0863c9523 0x2a561f1878d0fb1 0x161a54bc7b304b9 0x2a6e2ee8a998f16) (w 0x2a76269850509a9 0x1f6a54fc26d04b9 0x2a8e2ef8aa18dae 0x1612552c4b30b35))) (q (q (w 0x2a9e24485db01ce 0xd32554c3ff0889 0x10a412e4aab83ea 0x2a1623f8a84955b) (w 0x1f62557c62f0c79 0x6b411d46198c32 0x1af43ed4ab18356 0x2ad62f78a669567)) (q (w 0x1faa55bc5f90b39 0x1b443a04ab98f56 0x2af63bb834a9577 0x188255fc7b10b6d) (w 0x20fc1244ac18ba6 0x2b0e37787ee907f 0x2b1634c81ff0479 0x1c62563c5d71529)))) (q (q (q (w 0x20443a44ac98a66 0x15dc09585b69597 0x2b3e377865a959b 0x237c00f4ad18c5e) (w 0xd2c47f48df91a6 0xc4a569c1ad035e 0x16ac3bc4ad58372 0x2b662ed828e95af)) (q (w 0x1e7c56dc3ff0669 0x2b7e162844695bb 0x1de2570c48f0c99 0xefc18a4ae38f72) (w 0x137c433888095cb 0x1112573c6fd1103 0x1ebc3fa4ae9880a 0x20ec443881e95d7))) (q (q (w 0x9dc3744aed8016 0x8fa577c6470c9a 0x2bc6374827104ee 0x162a579c3e104b9) (w 0xf3c5794af58b72 0x2bde17a831495e7 0x16da57cc7590c75 0xcd257dc1270b96)) (q (w 0x1e7c1a98afd85ea 0xf441f2825c95ff 0xf96414882687a3 0x972413c30501b1) (w 0xc9c192842704e6 0x135a414c3011442 0x39453f4b0180f6 0x2c0e0dc821894ff)))))) (q (q (q (q (q (w 0x1f02582c30704b9 0xffc57f4b078f4a 0x2c263d8877895ff 0x13ca585c41508d5) (w 0x1d243a1852b0db6 0x9c43a04b0d88fe 0x1d043758b0f8e92 0x2c4e3db825c9623)) (q (w 0x30258ac71f0f85 0x1af43e04b178166 0x208440f800a9633 0xa7414a8468903f) (w 0x1d2428486ea9043 0x4940b74b1b8e86 0x272435f89d0963b 0x2b8e2b98ae2963f))) (q (q (w 0xd22590c4ff0f81 0x2c160d68203160a 0x2b6a591c3010645 0x2bb41244adb86ba) (w 0x2c960e98b2295db 0xcd241dc83b0491 0xfcc3fe4b278ec2 0x24f40fe89729653)) (q (w 0x2cb63ac86389657 0x972434c86909bd 0xf3412e4b2f878e 0x49c2db43cd87be) (w 0x2cce3da86051663 0x2b6a59ac2730649 0x3541854adb8f3e 0x2ce636f8648966f)))) (q (q (q (w 0x2cee3cf80ff0675 0x2a59ec75d0fd5 0x2cea40dc81d1036 0x1aec589481d881a) (w 0x2cee30287fc9627 0xc1c1d14b3f8f6a 0x2d0e3d787f69683 0xcce19d87570665)) (q (w 0xce219dc75d0fcd 0x126c3264b4585ea 0x2d2635f87c0968f 0x1e8c5944b4b8f06) (w 0x2d3609181509653 0x1f125a7c093017d 0x2d4e18b8b518eba 0x16125aac2e1017d))) (q (q (w 0x36c2c54b578936 0xc243bc4b59862e 0x48c06c4b5b8ae2 0x1e7c5344b5d81ce) (w 0x2d7e093815094d3 0x1de25b0c56d0b31 0x1f0a5b1c3a1073e 0x21d25b2c6c7077a)) (q (w 0x2c2433c4df10ce 0xafc2234875853e 0x2cbe1e98b2e96cf 0xfae1f5824f07e1) (w 0x19221f8c5f90c45 0x16125b4c64d0a1e 0x15b42c44b6b890a 0xee40c2844696db))))) (q (q (q (q (w 0x2dc60bb844296df 0x2dce18c87610c75 0x2dd63a485090e85 0x1f5c3b8826d0645) (w 0x1bbc3f34b7784e2 0x134c2ad86a296f3 0x1ca413f4b7b899e 0x18c43394b7d85be)) (q (w 0x2e06386825c96ff 0x11ac14d826f05dd 0x17d42cb4b8388de 0x15cc2f78596970b) (w 0x2e262ba859a970f 0x17dc3fc4b8b8216 0x1c444c4b8d883e 0xf5c5088b2e971f))) (q (q (w 0xf241ec825c9723 0x2e562ff87f89727 0x215a5cbc62f0cb9 0x76c19148579116) (w 0xd2a5ccc24f0606 0x18825cdc06100c6 0x14cc38b4b9d8bca 0x1be437d886a973f)) (q (w 0x2e8e31886709743 0x2af41a4829d0419 0x1bbc5cb4ba58eee 0x2ea6377865c974f) (w 0x2e4a5d5c2d508dd 0x2eb623784710836 0xb5412e8b931615 0x196a585cbad05be)))) (q (q (q (w 0x153c3154baf8eb2 0x105a5d9c5d31763 0x2ed6235847105be 0x18a25dbc5f90c51) (w 0x18aa5dcc5490bea 0x17143124bbb8baa 0x1afc3e14bbd8bde 0x2f0635f8640977f)) (q (w 0x2f0e2cd86690695 0x11ba5e2c5b90b09 0x1dc41924bc7852a 0x106c16f825c9793) (w 0x2f2e2358471082a 0x196a5e6c203068d 0x1df451e4bcf8dda 0x9725e9c5b917a3))) (q (q (w 0x4941d14bd5882a 0x2f663cb8a2497af 0xc825edc41f068d 0x2e325eec02f0062) (w 0x4940a84b8d9012 0x2f8634289ca97bf 0x8225f1c77d13c5 0x2f9614e834500be)) (q (w 0x276a5f3c6d10fad 0x2b0a5f4c9e10dde 0xa5c54f4ac38f2e 0x2fae02b8672953f) (w 0xc941958303153d 0x179c5ec432b88e2 0x2fb63778a5e953f 0x2fbe3b387750645))))))) (q (q (q (q (q (q (w 0x2fc63b38775064d 0x2a5f9c5090c55 0x17dc2ce43e587ca 0x18c4347867297eb) (w 0x2fe616a8b2e97ef 0x2f1e20d8bc7068d 0x2fee346868b13f5 0x2cba5fec2070695)) (q (w 0x2ffe238846f0836 0x5ca600c55d0181 0xe4c21b4c03814a 0x2ab62178aac980b) (w 0x301e3c881d5064d 0xd2a604c2a1068d 0xa761808a21053a 0x1d1a605c7b304ba))) (q (q (w 0xa746024c0d8d7a 0x12d426a4c059442 0x179c1f98bd8981f 0x2cd659a83269823) (w 0x1c8a609c5f70b31 0xee451e4c158dde 0x30661f98346982f 0x197a60dcaad1441)) (q (w 0x20a46024c1d8c5e 0x20a61808325053a 0x1fda602c41f1441 0xb0c4f04c1f9626) (w 0x1a5426a4c219136 0x16c05c4c238ab6 0x105c2374c2580aa 0x173c2c34c27832a)))) (q (q (q (w 0x30ae14d8b129853 0x30b61ed83cb04b9 0x30be125825507dd 0x308a618c6310cdd) (w 0x1c1c5894c33896a 0x22f261ac7fb0ff2 0x1fe261bc9d30772 0x1d743d1833707e6)) (q (w 0x30ee34689d09873 0x2fe65ff8bf91795 0x2ffe1e982df08e1 0x30f63ea876d0c9d) (w 0x2c4c12e842b0ff1 0x1dc435a87d6987f 0xf5c23583250656 0xdc13a81da8657))) (q (q (w 0x21d602d88749883 0x31025f2c1ad17c9 0x6b41074c418356 0x82e0d6820a841f) (w 0x1eea185c1af0615 0x1adc38c47bb8d76 0x1c4e35b87128e33 0x12fa38ac6b70e29)) (q (w 0x120c31944bf88fe 0x127623e849c8c67 0x127a251c47d0945 0x11f4250449f88fa) (w 0x8260d682088943 0x832108c1ad0421 0x1adc38b420d835a 0x1b9e35a86e68e2f))))) (q (q (q (q (w 0x1b92374c6b50dd1 0x1ad437546e58d6a 0x76e0d581da8dd7 0x7720ebc1ab03ad) (w 0x6ac0ef41dd8356 0x7660d581d883bf 0x2cda564c6b71591 0xdec602439f873e)) (q (w 0x2e7e35b8b9e966f 0x1b32367c6ad0d9d 0x6940f846cd8d5a 0x7ce0d281f283e3) (w 0x15aa17fc1a705fd 0x11dc254456b88f2 0x7060d181c08953 0x1bf2243c475090d))) (q (q (w 0x68c0e146fd8d5e 0x2b1603b8ac48387 0x2ce2570c78f15c1 0x1e3c5a34b398f12) (w 0x30163ce8650968f 0x2dda61ec7891879 0x1ef44154b7787c2 0x2c361288b0c9057)) (q (w 0x2e62578c6b515e1 0x19ec5d34b9984b2 0x28c62778a30974f 0x1faa621c36715a9) (w 0x1abc5d04c458f3e 0x30e63a98c389743 0x2a04fc019013d 0x20dc124400b9046)))) (q (q (q (w 0x20de41c82489047 0xbfa124c83d0491 0x219426f42ff908e 0x137e43684de9073) (w 0x208a2b5c8710ad5 0x222441c48239112 0x20de44588369073 0x20d2417c887105d)) (q (w 0x221c42f4835910e 0xbfe44382fe907b 0x9222b5c8870ad5 0x21ec42c42499106) (w 0x216643d8860908f 0x2a42fc87b10f1 0x214c428400b90f6 0x2116429884490a3))) (q (q (w 0x7a429c9b7003d 0x120400f44e989d2 0x11f623e801e8903 0x7a430c907003d) (w 0x11cc00f4865936a 0x11fe23f801e88e7 0x7a241c483003d 0x13bc00f44e389c6)) (q (w 0x21b649d801e89df 0x7a438c9ad003d 0x269400f48799342 0x220e4c4801e90f7) (w 0x7a443c9bf003d 0x26ec00f48899386 0x241e4b8801e9117 0x7a49dc9b1003d)))))) (q (q (q (q (q (w 0x255c00f49719352 0x225e44b801e92af 0x13ca00fc8bb003d 0x242c279401d803a) (w 0x4e00984f29177 0x22ea00cc01909e5 0x249442944f3924a 0x18ce0d8863290a7)) (q (w 0x21821cfc1af073d 0x248c43248618342 0x11ce484847290cb 0x21b2241c1b10905) (w 0x246c438486d91ee 0x21e6487887890e3 0x220a43dc91310f5 0x24b444348839206))) (q (q (w 0x22264988888910f 0x241a445c9291115 0x247c49d48bb91fe 0x242e48b8970920f) (w 0x225a49dc8fb12ad 0x22bc00f48939126 0x225e3c68b76803f 0x2e9a4abcb050699)) (q (w 0x139451849718f3a 0x27e006809e9313 0x19024d0c1b916e5 0x2a4c18a49a58372) (w 0xed446649a98372 0xbdc57649ad8766 0xc5c0db89b185f2 0x123c26b49b58626)))) (q (q (q (w 0x26a24dbc55b0d36 0x124c26b49a98f0e 0x111a4ddc69b0ab6 0x1e145df49bf8766) (w 0x28c63c18bbe9387 0x62549c1fd0ce5 0x1f62582c5f10bf6 0xc925b9c6e704f6)) (q (w 0x1dc43db8b3507da 0x2dde17a831687db 0xc141934ba786b2 0x2ab41a44bbf839a) (w 0x31262028442988f 0x13524dfc36b137d 0x2542625c55b0d42 0x1d0a626c35f06d6))) (q (q (w 0x10d2627c6970dfe 0x1ebc57587f9054a 0x259c377896098a3 0x10141fe898498a7) (w 0x315e162844498ab 0xc9a50ec35f1439 0x1e341808c598396 0x259c343895e98b7)) (q (w 0x27fc3438a1898bb 0x318634389c898bf 0x27821f6c76507d9 0x2812631c9d90d0e) (w 0x22ca632c67d0d0e 0x1202633c3b50772 0x1f52634cabd03f6 0x1dfc4fe4b7396e6))))) (q (q (q (q (w 0x15243104c6b8efa 0x25ca637c5fb18db 0x257a638c8e107fa 0x2dca639c77f0f02) (w 0x28ec3d785830a1e 0x19c251dc5cf0f16 0x1c410f4c7583fa 0x1fec1378c2a98ef)) (q (w 0x1094237846b0ff2 0xb0c63b4c2b8c16 0x6e43c3831498ef 0xb4c16e8bd498f3) (w 0x11ba16ec47108d6 0x30b41698bd58836 0x1d7463c4c7b85ba 0x30941a549c39386))) (q (q (w 0xec1914c258226 0x2e665cc830318fb 0x11ac44b829704ba 0x121a195c32b08e2) (w 0x31040ab4c7f90aa 0x1d643e04c818642 0x1b9a641c7830c76 0x179c2cf4c8584ee)) (q (w 0x1f641388a96990f 0x7ac5764a978fb6 0x1ebc3fc4aed83ca 0xf5c3c6832a9913) (w 0xec13b81da8657 0x1f643b88323064a 0x2e641924c8b8fb6 0x3f440f4b998606)))) (q (q (q (w 0x1bbc0f4865c991b 0x39443d4c8f8c5e 0x324e3b7859a9923 0x28da5ebc30317ad) (w 0x111a51bc40d01fe 0x68c10c4c958582 0x15cc57d4c97834a 0x36257dc7b10c06)) (q (w 0xc1464cc5750212 0xcda64dc0e50246 0xd2264ec0fd05fa 0xdec64fc111083a) (w 0xdec5914ca18602 0x32963d987d89947 0x225644a818b116d 0x197a653c1110b31))) (q (q (w 0x3c42394ca983d2 0x1e7c6474cab81d2 0x32b60778586991f 0x1f62657c78d0bba) (w 0x12ac3ef4cb18a26 0x32d62ec8a609967 0x220a65bc0f10b0d 0x32e60098019003a)) (q (w 0xcd265dc08d0185 0x644444cbd8eba 0x30a65fca150026 0x11b2660c08d00f6) (w 0xdec1a44cc3884a 0x331e20487ea998b 0x332635686af0e41 0x68c0d4863b1231)))))))) (q (q (q (q (q (q (q (w 0x32360808c8c9997 0x231257ac0db15e9 0x1c82666c8bd0962 0x3fc19b4ccf8dde) (w 0x299e0878a6699a3 0x26f4669c6bf0c71 0x335623a847b1356 0x1ab435987c3141d)) (q (w 0x33663d28a3099af 0x213a1e1c8490785 0x21261c584130492 0x213e28880390941) (w 0x1e4c07781570b16 0x33760878aa499b7 0x1f1266fc2fb0ec5 0x338e1d78ce18f52))) (q (q (w 0x1fa2522c7931489 0x1d1a672c285050e 0xe1a673c7e90dda 0x33a619083290602) (w 0xa141418cbd19c9 0x330e4038cc2997b 0x33ae16588231085 0x1b32676c4b10b2d)) (q (w 0xf9442d4cef84ca 0xa623a8029090e 0x216e180837b0649 0x3222678c7ff15d5) (w 0x1ac431d4cf38862 0x11a41e98c3499eb 0x33de403837b083e 0x86a67cc7610cbd)))) (q (q (q (w 0x338267dc1a50346 0x2cb43e04cfd8752 0x197a67fc6c909ee 0xa0c5cb404d809a) (w 0x18bc31d4d01850e 0x1e341eb885a9a07 0x136025804c9a0b 0xcd2683c4f7090d)) (q (w 0x1bfc3a44d0987e6 0x343631786389a17 0xdec3c683d71645 0x13f428086409a1f) (w 0xca43b887d88c83 0x21fa688c78d07ae 0x33be3568cef1082 0x344e35986af0fcd))) (q (q (w 0x29ea68ac7590fcd 0x1fea68bc3f90f5a 0x1e4c4f14d198dfe 0x3476258866e9a37) (w 0x162a68fc6ff0d2a 0x1e6460e4d218ada 0x348e35e87d4983b 0x110a67ac6ad19e9)) (q (w 0x15b46564d2587f2 0x2cb43e14cad8f26 0x33161808cc49a4f 0x110a694c03f08f9) (w 0x21c2695c3a907ee 0x34b6009801d0032 0x6ee0dd806f043d 0x2e5a697c56d14b9))))) (q (q (q (q (w 0x1e3468d4d318f32 0x34ce07888869a37 0x2e461eb892d1721 0x162a69ac6ff0ce9) (w 0x1faa69bc56d01de 0x6ac6944d3987e6 0x34ee088834e9a53 0x32e269ec5e70b39)) (q (w 0x129469e4cb9932e 0x18e269fc0fb1a7b 0x1fa26a0c6ad0d62 0x3fc19c4d438f5a) (w 0x162428685e29a8b 0x35263828aea9a8f 0x1e341f086d914c5 0x29c2a680be9a97))) (q (q (w 0x353600e847e8a9b 0x1fda442c8850df9 0xea46924d4f8832 0x354620184449a4b) (w 0x354e38182030ce1 0x107c67b82df1869 0x106c2344cf7900e 0x10742344d5586f6)) (q (w 0x1ddc2c34d5786f6 0x356e05980bc9ab3 0x1bfc2cf87730cdd 0x1ff26aec6950962) (w 0x19bc5f28d5f8eda 0x12c437f8d351aba 0x12cc089859a9a6b 0x358624484ce9abb)))) (q (q (q (w 0x1fb63f787530fd9 0x1fbe19b875d14d1 0x358e40384191869 0xb7c16a8419183d) (w 0x1a5469a4c1f900e 0x1e0c36487c09a6b 0x359e20383369acb 0x307c34a86ff16e9)) (q (w 0x33b26b4c8070dfe 0x12942ce4d6b8ada 0x12c426a4d6d81f6 0x12826b8c6951adf) (w 0x35ce2c385890a1a 0x1f5a6bac00f01d2 0xa9461f4d778f66 0x352e6a58c8915d6))) (q (q (w 0x1f5a6bcc7030ce9 0x18408a4d7b8db2 0x34a26bec5990b2e 0x4c2504d7f8032) (w 0x161c2c4850d1b03 0x36162198c349b07 0x32fe50a801d197d 0x238a6c3c79f0fd1)) (q (w 0x1fb26c4c9e50c16 0x182c46e4d8b8dda 0x1e846544d8d9382 0x36460888a569b1f) (w 0x364e16f82d504b9 0x365635d87f51429 0x365e0d781ab0645 0xc9a6cac6b71b29)))))) (q (q (q (q (q (w 0x1dcc3394d998ee2 0x3c400f4d9b8b3e 0x12cc6a64d9d81de 0x644454d4d8956) (w 0x1fba6cfca0d003a 0x3a423f47ef8f3e 0x368e2b68a449b43 0x111a6d2c48d09ad)) (q (w 0x12c42ce4da7876e 0x12ac30485969b53 0x2a7425184d29b57 0x36760748d9c9b5b) (w 0x11fc0d78b0909e5 0xffc3f74daf8906 0x157c03d84d48fdf 0x19bc15082089b63))) (q (q (w 0x157c26a4db38ce6 0x1ae43194db580ea 0x135401984cc8c67 0x36e625184cc9b6f) (w 0x16226ddc3fd0889 0x31f41924dbd81d2 0x13046de847e98fb 0x36fe6d1856d0966)) (q (w 0x2bac6e0c2a50e29 0x14c2674dc39912 0x167407d83329b8b 0x37262d587ba9b8f) (w 0x372e25981130b39 0x36426e6c5750901 0x1c145884dcf8602 0x374e04a81569ba3)))) (q (q (q (w 0xca205cc0a10171 0xca2620cc410eee 0x14bc38b4dd58afa 0x15b46df85969baf) (w 0x6940d383389bb3 0x340668084449bb7 0x3fc6eec3fd066d 0x378628784a09bbf)) (q (w 0xcd26f1c04f0951 0x37963d083fb03da 0x32346f3c1ef0671 0x37a641f883b0016) (w 0x37ae290851d0cb5 0x165a6f6c1f5068d 0x9a40e04def8c02 0x3fc1fe83329be3))) (q (q (w 0x37a63d08de89be7 0x12fa6fac3b50f85 0x4c23f4df78a66 0x16242e685c10192) (w 0x4e26fcc0610b06 0xffc2214dfb81a2 0x37fe2a186289bfb 0xa8c0584e018bfa)) (q (w 0x13ac2f9816f02da 0xa8e3ce8bec82db 0x29ea5f6c6bf0e45 0x185430c4e038bce) (w 0x381640587d48c33 0x1f52703c5cf0b09 0x364c5ea4e098da2 0x382e5e583cb185a))))) (q (q (q (q (w 0x349a706c6bf1a4d 0x383e35f8d278f06 0x12fa60fc6ff183d 0x1545f54e1180ae) (w 0x384e369874a97d7 0x38363c383b51c19 0x18bc70ac6bd0c71 0x83270cc7d51c2f)) (q (w 0x386e03182a10cda 0x299a705c80d1c15 0x10642354e1d8bce 0x19140ed4e1f97fe) (w 0x1a0460a4645807e 0x388e3d687ea9c43 0x389636a81d30c91 0x166a604c2a51811))) (q (q (w 0x3a44364e278ada 0xdc44994e2981e2 0x38b61b289349c57 0x2932717c05f0419) (w 0x21b2718c3dd0bba 0xd241a380c900be 0x2de63ce8b789c67 0x160a669c78319a5)) (q (w 0xddc49b4e358ada 0x1fe46048b12926f 0x216a71bcaad0ff6 0x38ce1808c7d1c66) (w 0x160a71cc793127d 0x44c4364e3b891e 0x24fc662810b1b46 0xd9449a841b127a)))) (q (q (q (w 0x38f647b8949165e 0xd44716841f1c65 0x83271fce3d1c72 0x390e1a68e41852a) (w 0x1d2a722c5cf0fb5 0x2e6c2cb4e478ab6 0x39261a885e70ada 0x9dc722894d17b2)) (q (w 0x106c20a8e2904ba 0x38b41808b2310b6 0xd4447b894907e6 0x38fc4a78e3d1c72) (w 0x24d2716c941127e 0x38b471c83651c66 0x2892716ce3d06a2 0x38a471983f31c92))) (q (q (w 0x1e5c49a830110b6 0x38b4407894d06ca 0x38f471f894f127e 0x216e4a083511c72) (w 0x38aa63dc19b18f5 0xf7c592485b90b6 0x38a60898e26964b 0x18ea42dc85b126d)) (q (w 0x29ba49bc62f0cf6 0x37145204a6f8f4a 0x15f42e680190a86 0x188a715c4b30b82) (w 0x17d42a1862108c6 0x38b62ad862888c7 0x38ce0d281a70669 0x38e617a879b066d))))))) (q (q (q (q (q (q (w 0x160a71ec6310ef1 0xed44e14e3f8922 0x392e3d287629c93 0x39362c1803d0b0d) (w 0xc8419283051a51 0x2c5658a87e89c9f 0x268c65587930b0d 0x3ca728c5ad0b66)) (q (w 0x161c2c180cb007a 0x2e9a729c5ad0b66 0x3843c589bd077e 0x268c3c088b91ca6) (w 0x12442c24e5392aa 0x4ac2398e5581da 0x39444d1899f1ca6 0x2372095c96f0b5a))) (q (q (w 0x1fe461c842501fe 0x18e2728c7a51382 0x11ec23a877f0d0e 0x395e2b086269ca7) (w 0x1afc7294e599016 0x201472589c09cb7 0xbd423d84790c42 0x397e1dc8a1c9cbb)) (q (w 0x1c2c730c4ad0cdd 0x2ae05581729cc7 0x337a732c6ff0fe9 0x337e23d8479071e) (w 0x188a04cc0991465 0x19c2733c5f50a86 0x17ec3fd42218442 0x11ca735c7051cd3)))) (q (q (q (w 0xc5a736c01d0026 0x124c2674e6f8766 0x39ce2e789a29ce3 0x75a73ac77d137a) (w 0xf743ed4e7784ee 0x11ec23b8ca89cf3 0xc140e584729953 0x162273dc3250642)) (q (w 0x268c4cf8e7d891e 0x2ae2fe80aa9cff 0x3a064d18da3133d 0x173400e4e8388e6) (w 0x267c52087930b0e 0x3444d38e859346 0x3a1e4d98e8301ae 0x39fe73f856d1345))) (q (q (w 0x3a1a744c5ff0ff5 0x32c7414e878256 0x269a743ce871d07 0x268c3ec8e8b8b9e) (w 0x3a3e40789a69d1b 0x5ac08a4e8d9d1a 0x26bc6b58a5d01a2 0x5ae2b6867d133e)) (q (w 0xefc4de878b1d19 0x268c0708ba7074a 0x11e417a87630f46 0x3a3623d87810f36) (w 0x3a463c585dd0fb9 0x201c72885f7134d 0x33543d289b91382 0x1af43d18e91137a))))) (q (q (q (q (w 0x1d8c4d584750c72 0x11e43cd847b06ca 0x1c1c4038d4e9ca3 0x33543d289b91382) (w 0xf741ec8b93137a 0x1e8c74688b91ca2 0x24244d1816b0ec6 0x1e6c23d84791366)) (q (w 0x25543c0896f05ea 0x36e26a7c9ab1d0e 0x156c36b8db99b6e 0xf6c3eb4e519c8e) (w 0x3a3636f87890f5e 0xe5c09b80cb1cfd 0x4de4d1878f0fb2 0x11e4749c7a30ec5))) (q (q (w 0x3a2c09b4e9588f6 0xbd43c089a31d2a 0x11ca09bce8f0f36 0x161c745c0cb01da) (w 0x15b43c781370bba 0x1e3c73f41379346 0xefc18b4e8b9d16 0x3a2c45c8e8f81c2)) (q (w 0x353c4d18137137a 0x3a1c4aa82f50f02 0x4de4b783650256 0x353e1b282f5148d) (w 0x3a1e45c83b90efa 0x32c6558e8101e9 0x3a1c4aa87911cfe 0x3a1c74589a29d0f)))) (q (q (q (w 0x1cbc11c4e87930e 0x30e43fe81e10e62 0x166407d81690672 0x23740d989c11b1a) (w 0xc543d187a51272 0x5ac3b189a91bbe 0xbd41da89a30ada 0x11d423c89550706)) (q (w 0x396c4dc877d08f6 0x4dc4c38e871356 0x5ae4b7879b06ca 0x3a12397c9bd1d02) (w 0x269c06880d71366 0x5ac095872f08e6 0x26f40b58e83137a 0x98c3438cee82d7))) (q (q (w 0x110c31e863f19be 0x11ec23a8905088a 0xa043bf879b09b6 0x5fc0e6825d1356) (w 0xe1c0d981c507fa 0x4a4192832911ba 0x26cc48483e30246 0x1ef44c3896f06ca)) (q (w 0x136e3c680d50196 0x34406b85f90b31 0x18fe73987d881af 0x202c4dc86870c79) (w 0x7344d5877f0c7e 0xc9419483870366 0x35c09a83970742 0x354065847b08ea)))))) (q (q (q (q (q (w 0x4dc0b584db0f1a 0x237206ac9a70256 0x35e17a81231bbe 0xbd406b8a491171) (w 0x4ae3c58c2881af 0x3544aa878101ad 0x261c4b783650f36 0x173c71f40d5826e)) (q (w 0x268c4cf856d0f16 0x269c06a847302d6 0x1d8c3cf89c081ab 0x11ec23c87a30f5e) (w 0x4de2a5862881af 0x5ae2cc85310b35 0xbd407f8357066d 0x161c28685888743))) (q (q (w 0x18fe6a3858689b7 0x29a2397c2bf0889 0x1e0c66a47318f4a 0x10341d049059356) (w 0x1e7c2fc88dd1493 0x33560c986289873 0x337e2cb80610b31 0x1672677c50f0dcd)) (q (w 0x377a25cc10f0972 0x43c2cf4d4786ba 0x377e36886489b1b 0x166a71fc49f0c99) (w 0x63c3124e7380be 0x14f42f386209d03 0x1b4436b84a09d07 0x1fd46e087f89d0b)))) (q (q (q (w 0x3a1e24786469b83 0xbd43c28353062d 0x39f63c78e7c9d17 0x15b465ac78b1969) (w 0x28d63cd8a349d2b 0x161a74bc54509ad 0x382274cc5b30b5a 0x17e40994e098f12)) (q (w 0x337a74dccdf0b62 0x2fcc3ed4e9d8ede 0x3a7e06d8e7c97e7 0xee4750c1850885) (w 0x16cc2d88cde9d47 0x32b41d089548b67 0x237409983fd0ba2 0x3a9e2fc8a669d4b))) (q (q (w 0x544d1899f1d4a 0x3544d385b30f36 0x153c5824ea592de 0x28ae4048a2b0c4a) (w 0x268c00a856d1d35 0x188a74dc0d5134e 0x270461c8ea98a9e 0x399c51589550032)) (q (w 0x6644d985d1195a 0x1bbc5374a2b9346 0x3a6c2d98a2a9873 0x25bc4d38ea5130e) (w 0x110a06ac99f01aa 0x28ae1fe85b382fe 0x267c74dc56d1c75 0x123c2c24ea59346))))) (q (q (q (q (w 0x26bc65489389d57 0x3abe3cd8ca89d5b 0x2ad65208ab50031 0x3ab2758c5f70c41) (w 0x13546118c4b0cf2 0x12242598ab500a6 0x15b42c385831956 0x267c4d1855b0f26)) (q (w 0x2ad64b7879b1366 0x39b2756c5710b0d 0x3abc49c4e6d8032 0x61c2234eaf935e) (w 0x35de3688d76830f 0x268a736c9b31cd9 0x2ee47364eb38b9a 0x3ad42e089a29d6b))) (q (q (w 0x32a665489ae9d6b 0x204455a8eb31d69 0x268c6b58ca89d6f 0x3adc654c615133e) (w 0x1a2c4b78ab50f36 0x3ae614b87469d6f 0x24e4345879b1951 0x17444d14ca99356)) (q (w 0x1e943e283b91172 0x202c40289bd1382 0x39d42dc8ca91d6a 0x24e475b89871d66) (w 0x24e64d58ab512de 0x20444e08c17130d 0x22e42b68bb91966 0x17442e689bd1cda)))) (q (q (q (w 0x16e44d185cf0b82 0x270260bc99f1cea 0x22e438283b9147a 0x17344de8b111cda) (w 0x26cc2e785c10ba2 0x15f473d4ca98b72 0x2cbc62584cd00ee 0x261c38485330702)) (q (w 0x17346548b111cda 0x268c2e787930b82 0x39d44d989090d42 0x24e460b861f0c3a) (w 0x39fa30ec99f156a 0x123c26680571956 0x1a6c2ad8791136e 0x187630e899f1346))) (q (q (w 0x19e4348869f1d5d 0x24e613e86e88c3f 0x160a55ac5711cf9 0x26cc655856d1c56) (w 0x1dcc30f8aee9623 0x161473e8e070b9a 0x1e444d1848f1622 0x187e30e896f1366)) (q (w 0x26f260bc5fd0c45 0x26e42b68c291cb6 0x2afa654c7931356 0x2b444d74e078bde) (w 0x17d46598d6b1382 0x396c4de8e070032 0x2c44244857d0af2 0x11dc3c98ca91956))))))))) (q (q (q (q (q (q (q (q (w 0x25bc3cd80d51366 0x26e430f89ab0d0e 0x15e64cf89a30c3a 0x2f9a30ec80f1511) (w 0xffc220461f8f12 0x2c463c58e309513 0x353a5f3ccdf08fd 0x32ae1df8ca98f02)) (q (w 0x173c4de85d11172 0x11ec23c8e4a9a9f 0x353e6a789a29c57 0x15b4718c4ab0b2d) (w 0x1f72725c5f5133e 0xbd45d383a501ae 0x160c06d850f0f02 0x26f43c580d79852))) (q (q (w 0x23744e08e6d144e 0x15b42fc85f70bde 0x392c4aa8d4f0bce 0x1f5246ec96f0af2) (w 0x14242c189c18ede 0x2afa73ac78b0a0a 0x16da55fce6d0ade 0x11ec23c856f1d26)) (q (w 0x155472e44798f02 0x1e043cd8e5b1372 0x26ac3c78ea49cb7 0x237423c8e6d1cb6) (w 0x255417a8d4f1c96 0x3544b7879b0af2 0x353c2b680d688f3 0x11e44de8abf0f16)))) (q (q (q (w 0x353c06a8e4b11ba 0x268c4b7857912aa 0x17540c7862281ab 0x11e61ff833681af) (w 0x1ba22bcc5ff19a9 0x15cc66f48dd84f6 0x241648289bc92df 0xc524dec2c10e49)) (q (w 0xf8c30f4abf876a 0x15143a44cd58f5e 0x352e3ff8d4a9a9f 0x269a725c5dd0b05) (w 0x123c26640d581aa 0x396e25585450d36 0x133a72ec2130d49 0x1c143a44e6d8a5a))) (q (q (w 0x39fe25f85969cf7 0xce2749c56d1965 0x1e2c5474ea581f6 0x3ace2b985989d5f) (w 0x2e3275ac7730c8d 0x39dc3234eb78f5e 0x39de3b487730c9a 0x8ea75dc55b09ad)) (q (w 0x11dc5674ebd83fa 0x202c18d447b88f6 0x3afe0f0865e959f 0x3122760c7770691) (w 0x1e2c2c14ec38766 0x7f41a54ec58b9e 0x3b2617983169d8f 0xc9a765c4e50c1d))))) (q (q (q (q (w 0x1fd2766c3010f22 0x17ec6a44ecf8bee 0x3b46218834e9a93 0x133a769c3b50885) (w 0x143c2514ed580f6 0x374276bc4cd1b6e 0x374640284e10a92 0x64009801d10f5)) (q (w 0x10ac5eb4ed993be 0x166425e8dcc97af 0x2840324dcd8b3a 0xa6c38b4065897a) (w 0x73418183229db7 0x29c61668a709dbb 0x3b7e01e857d0945 0x3b86203840b10d5))) (q (q (w 0x7c2771c03f03ad 0x3b9632d865f051a 0x330a549c6311525 0x6546154cc3832a) (w 0x3a44134c2b9012 0x15cc7034ee78ae2 0x153c00c4e078b86 0xe4c12e4ee98a86)) (q (w 0x3bae3ec87d504f6 0x367e50680131b3d 0x3bb601d802f046d 0x3a6a4d8c9b1062d) (w 0x15cc6f74e9b8f1e 0x28142588b7e9bdf 0x19e461d8bfb0d0a 0x2a4e3498a9297f7)))) (q (q (q (w 0x1d9c3b683dd0fad 0x29862e68a609ddf 0x1c52778c2690f91 0xc52779c2a70a72) (w 0x2f1a778c3bd1de2 0xc144304bc78ee2 0x68c0d38abe9deb 0x3be647c8ef78f0a)) (q (w 0x3bee19280c910c1 0x332a6f6c41b1bd9 0x1be42544efd8d7e 0x1e4c0788c589dff) (w 0x29f60898a7c98b3 0xee4780c17b0885 0x1e4c6df8b8a9e07 0x36fc6ae88609b7f))) (q (q (w 0x24440d0856d121a 0x36fc6d189109b7f 0x7ec4304dbf921a 0x3bee63e8efa9e0b) (w 0x86a783c2c3192d 0x68c0d28f0980e2 0x3c361dc84429e17 0x2442787c3771d45)) (q (w 0x31644884f1181d2 0x7ec7888f1390c2 0x3c561be83010696 0x3c5e0e5802f0475) (w 0xd1478b811310c1 0x3c5e064837d1b7e 0x3c4a78cc6bf1905 0x32478b834700be)))))) (q (q (q (q (q (w 0x3c561be83011e2a 0xa5c43081cb0471 0x7d414e83470216 0xc041be8a7d1b7e) (w 0x29f40858f129e2f 0x22b2789c30106fa 0xc844958f0f079a 0x6840e58c5b1e37)) (q (w 0xfcc78b8f151242 0x316e1be8f131442 0x2cd40e2878d1e35 0x15d406c839b04ba) (w 0x28841f98c5b10c2 0x68453e8f171e26 0x3c541be83011242 0xd1c0688f048737))) (q (q (w 0x97420a83a31442 0xc843b281cb038a 0x24840d08b2f064a 0x240478a837d0602) (w 0x21821cdcf170736 0x2444089810b1b46 0x80c5d14c5b921a 0x24642588bf69747)) (q (w 0x1a343458bfb121a 0x2fee2b68e7c97ef 0x81c5c58db710c1 0x36fc2ad8bf70962) (w 0x2474486868d124e 0x24541cd88f50d0a 0x3c163188d1e97ef 0x12942588c1d1239)))) (q (q (q (w 0x3c5626a8f13834a 0x36fc78a855d1229 0x3c4c5c54f1597ee 0x3c5403a807b10c2) (w 0x35740404f1397ee 0xe6c4888da30ada 0x22441bc8f0a9e2b 0xe6c47a89191e26)) (q (w 0x184426b439b97ee 0x15b45b0848f1c76 0x36fc62d89151222 0x24425fbc39b0f22) (w 0x15d45c584c31b7a 0x3c5403a807b10c2 0x24341cd879117ee 0x69c0d28ada8737))) (q (q (w 0x2fde0338cfa95b7 0x4c00c801d10c1 0x218403b8c3298b7 0x3a447a891d124e) (w 0x30a4345867d0d0e 0x3a6c2b68da31232 0x2472614c5cf0f1a 0x167425284b10cbe)) (q (w 0x3ec07f88d10bf2 0x1e6c0d481a51bb6 0x24341cd88fd06ca 0x30cc614890c9867) (w 0x74c59c4c299222 0x30a661489149673 0x30ce2068a351889 0x167a032c07300c9))))) (q (q (q (q (w 0x3472335c7790cd6 0xffc6024c458c62 0x127e287849e9b7f 0x376e3fe876f0b3d) (w 0x2ea2785c5e716f1 0x24425d4c1a9034a 0x234430585990ada 0xd7c19c80fb1be6)) (q (w 0x24bc0d381a50f36 0x2b6e1cd88fd15b6 0x2cbc1918bdd1de9 0x8e411f81ff03f2) (w 0x24041c089210342 0x7e46bc4ef595b6 0x23f43cd8e329af3 0x65448a4f138736))) (q (q (w 0xfcc206846711a2 0x240437f892f1e26 0xe6c47e836515b6 0x1dcc77d8a5c9e27) (w 0x3c4c33787670eea 0xb945628d79165e 0xe0425889210342 0x243434c8adb1202)) (q (w 0x24643438efc958b 0x30a44958d798efa 0x122c16b86e89df7 0x734324864d1dea) (w 0x249c77d87910c62 0x24046148699158a 0x375a562c90d15b6 0x64406081730c16)))) (q (q (q (w 0x23441f982ab1122 0x35147198c971e0e 0xa8402f8beb00b6 0x1a44339866f1b66) (w 0x249c3468efb0c62 0x24043cd81a7034a 0xe6c47e836515b6 0x2b1447a890d0962)) (q (w 0x159c64387e69123 0x24bc02f87a50ec6 0x19bc68f8db30dda 0x1e6c0d481a70ce6) (w 0x23f4614892b0efa 0x1a5456284b10736 0x308a468c90d1122 0x2464345891517ee))) (q (q (w 0x23d444888d10c62 0xd9448684b1158a 0x3b72448c39b11fa 0x23461c08791078e) (w 0x1f44308f11177d 0x1e4434f823f00ee 0x234453881cd0702 0x24840d08adb1202)) (q (w 0x2ea416541a1921a 0x218c42888450826 0x197c03885250952 0x38cc64b8cfb0cba) (w 0x1c0d381a51a8a 0x91c12282430352 0x23f41b18adb0f36 0x68447a86850736))))))) (q (q (q (q (q (q (w 0x121a0d0c891123a 0x1494254885d10ae 0x18f432e865f0d92 0x1c00281a51996) (w 0x1df43cd81a90346 0xe6c47e8c291256 0x24740d089190cfa 0x10645d540059122)) (q (w 0x1e70f8bff165e 0x1447c836b1ded 0x6963828d4e8343 0x191a0d4c1c7047d) (w 0xe9455942438a12 0x145c13e86e6848b 0x68c0d38318848f 0xe6e00288f90597))) (q (q (w 0x162a209c5d70fb1 0x36c5b548458ede 0x2186296862a90a3 0x316a448c0051df1) (w 0x19f460e48f59242 0xb2e3c082ca91fb 0x1d2a486c5dd1221 0xb2a48cc6d70aaa)) (q (w 0xb2e00288f906e2 0x3aba48ec0e10631 0x22b448889218bba 0x23e416580db01c2) (w 0x174c5f94ab3800a 0x2b6e2b6812a958b 0x24aa5b5c3dd1545 0x1e8c3fc4ab39566)))) (q (q (q (w 0x2eae0d08ab29753 0x213a5dfc5110941 0x161c0ab85850f1e 0x66457288ac909f) (w 0x17342e088f495cb 0x17bc2aa88f497e7 0x23d65dc86250c56 0x2ee447a8bf31221)) (q (w 0x69c48a8ae5122a 0x1447c87810346 0xdc45d589011566 0x35e247ac00511f2) (w 0x68c0d383191d3e 0x2acc00288f90f02 0x23d62b688f5124e 0x213a572c1a11201))) (q (q (w 0x23d418a8bab874a 0x24440cc85d10ada 0xe6c06d80e1115a 0x24543c081a3034e) (w 0x2b9400288f906e2 0x684495439b9566 0x204448a41a19202 0x1e3c2c348f58736)) (q (w 0x204c6bc85d11567 0x1f8449588f5124e 0x38445689110ada 0x23e41cd82cb01b6) (w 0x243454c4813800a 0x36c07088ad1026 0x23e4488856d0596 0x36c52c42cb800a))))) (q (q (q (q (w 0x224454d892a9027 0x38448888ad0ada 0xb2c480836b01b6 0xdac18c800511f2) (w 0x68c0d382cb1202 0x1600288f90f02 0x245440088090341 0x16002892f0736)) (q (w 0x6860cb855d1981 0x3b7a0d1c5171271 0x200c74641a78a1a 0xe6e4068b6a8597) (w 0x34da448c80518dd 0x19f469848ad8f26 0x23e61ae8df291eb 0x38ea480c7911649))) (q (q (w 0x141c73a490d8f1e 0x24563c48d769223 0x32da30ec78d0c39 0x1ffc66a49278f26) (w 0x19608780649257 0x262223dc79d08f5 0x1a0c647492f8b8e 0x262633d8ad09273)) (q (w 0xfb24d2c7871349 0x1e4c6ba43ed8f5e 0x28ae1ae8a2a9533 0x2fe2568c4ed1ba1) (w 0x200451d4ae586f6 0x2c9627c8d649477 0x322a5b5c79f1979 0x201c0034bf38f1a)))) (q (q (q (w 0x2fde3c98dd8800f 0x31ea5fcc7971c55 0xd7c71c4c1d901e 0x30a63438cd29847) (w 0x2aba4d0c7871341 0x1e0c67f4c5b8cfe 0x31ee15e8da698df 0x3e2643c80b1ca1)) (q (w 0x216a07bc0f7001e 0x1e744c440f986ea 0x2a662b88a989313 0x35a25d3c781174d) (w 0x1df45fc4c8b89ce 0x31be27c8c6e97f3 0x323e269803d1b59 0x325e342868b13e9))) (q (q (w 0x29625c4c0c91711 0x2b4c6344cb78372 0x343a634cb8b0b36 0x1e1c31e4cbd838a) (w 0x35fa660c62f0372 0x163454a4ccb803a 0x2a563c585dd01de 0x3302669cbe11279)) (q (w 0x91c0ab4cc18cfa 0x1e041b88316848f 0x33ee0df831899ab 0x7ae0f5806b0435) (w 0x395a67fc80115d5 0xb843a54d31900a 0x7a419c4d378db2 0x353e31987789a8b)))))) (q (q (q (q (q (w 0x18aa6b2c50f0fb5 0xe3419a4d698aba 0x2c9c32e4d758716 0x35de1438285164f) (w 0x1de2696c9f91a59 0x6643154d798f5e 0x35fe408855b0ba2 0x161c6d0c0f11b41)) (q (w 0x36b62b9859e9b4f 0x24da630cc6113a1 0x2be45184db38d7e 0x333e35f8cce95f3) (w 0x2e0633b86b71701 0x64009801d1125 0x21843124dd19146 0x375e2eb87dc90c3))) (q (q (w 0x189a6ecc5f70b3d 0x2e526f9c5550baa 0x7f45ed4b95884a 0x18c2ce4e1f86fe) (w 0x15c2ce4e2b80be 0x4246e64e3380a6 0x38e600d800f0bf2 0x18ec27f86c310d5)) (q (w 0x2e1a71dc0050c7a 0x124476a4e518962 0x39d651a87e89caf 0x3a362ab854b0025) (w 0x162a679c80119e5 0x2e8274fc7670ee6 0x144da4ba1800a 0x2bb60028aec936b)))) (q (q (q (w 0xf9240dc0051035 0x1440f43e5800a 0x2e002800a903f 0x210241fc005107d) (w 0x1441d4841800a 0x208e00288229077 0x92241bc005106d 0x144354249800a)) (q (w 0x33ae0028cea90d7 0x2122014c0050051 0x146464849800a 0x37a60028de8991b) (w 0x26c276ac0051dc1 0x10142d94005800a 0x15b42478ec48b67 0x1d5e3ab8b3c9363))) (q (q (w 0x183a59ec49109a5 0x1a446224edd8b52 0x3b7e005883e988b 0x18c40fe86930ce1) (w 0x9dc13687449dc3 0x20ec41a81f09deb 0x4c00c890a9def 0x1d0277cc9ed003a)) (q (w 0x197277dc6d70aa2 0x2bf277ec3390ec2 0x1662783c1ed0816 0x3592788c5750216) (w 0x1ec42f04d658a1a 0xc62789c7d70fb6 0xc411c4f158372 0x1e645044f17847a))))) (q (q (q (q (w 0x38445f4f1b8f2e 0x20e443985be9e3b 0x373425f859c9e3f 0x9ec138846c9e43) (w 0x1f9c28f87209e47 0x9541f34f258dea 0xdf459143e78496 0x1bf614386fc9e4f)) (q (w 0x272794caad0ff9 0xbc267409d84fa 0x3cb624885851e57 0x252262cc37d18b1) (w 0x1d02797ca0d05ca 0x3cc635a86b70ab6 0x1ad43c786911d0d 0x13b477c4e878d72))) (q (q (w 0x1f5a799c4f109ce 0x3cd635a86bb0f16 0x166460985f90871 0xbd43cd833701f6) (w 0x96c12b897f06b2 0x273a79bc76907e6 0x179c5124f399ad6 0x107c50a87971e72)) (q (w 0x10e279bc3f31e6e 0xc2c71c80d31826 0x1662185c25b04ae 0x107c1a18a15153e) (w 0x3cdc2b687790616 0xc341f986b90d76 0x277c79a8a111e66 0x882185c4550892)))) (q (q (q (w 0x88635c86b7045a 0x191433880630cdd 0xc142c48d290442 0x94419083250eee) (w 0x8863c986b90d6e 0x19dc3cd83f31049 0x1ae435b82f3097a 0x1aec2b687788c8b)) (q (w 0xd9432288258d72 0x3a407888530f26 0x259422784490442 0x2e6c33b46458616) (w 0x19144bf8301040e 0x88407880e910a6 0x112422786b90d6e 0x8864ef830b12ca))) (q (q (w 0x1f5a185c4bd1b19 0x191635a86bb0f1a 0x8726c6c1e90669 0xbd46c64f3383d2) (w 0x28e61ac8a389b1b 0x3cbe34086851e5d 0x3cd60f480ff0665 0x277a328c7a50ca1)) (q (w 0x252411683230f26 0x334479a896505e6 0x112422783f30742 0xd941108a030f32) (w 0x1094476841f12fe 0x1cfc3148ef8845b 0x19445128a0d0bce 0x13c422a845307e6)))))))) (q (q (q (q (q (q (q (w 0x280c3cc84e709da 0x8b61168a150442 0x1f5c79bc78b13bd 0x1aec1168a111e77) (w 0x8b622484550d6a 0x115435a86bb1e75 0x1e3c3234f3b8892 0x3cf635c86b5091e)) (q (w 0x36525f6c6ef17d9 0x34b45f68a150bee 0x273c7988a0d1e7a 0x284479789df13da) (w 0x1154155822d1e76 0x13b427882211406 0x17a45d0422189ce 0x273c7988ef8845b))) (q (q (w 0x115627384f109da 0x28444b283d70fad 0x1ad435d877d0f02 0x115434d89ce97db) (w 0x11544088ef888ab 0x115627384f109da 0x7840f4834712fd 0x27e43c789de9b2b)) (q (w 0x1a9c24789de9e63 0x192432786531e77 0x1ad410c8f3f8366 0x252450686830d72) (w 0x3d0e1808d949e83 0x94479d86491dc6 0x25fc32986b90d6a 0x75a79dc94903d2)))) (q (q (q (w 0x7a44bf82511e86 0x24744644f459292 0x37ec6ca814d05e6 0xdc4b287810222) (w 0x96c7a2803b03aa 0x7a44bf834d09e2 0x3cec32781e11292 0x252435c86b5042e)) (q (w 0x85c79f821e842f 0x1ad41558f311e82 0x283434182210d72 0x11744a489f908aa) (w 0x25241bc846508c2 0x14f42f38628842f 0x1a9a22ec7250fce 0x1ad4324864f091e))) (q (q (w 0x1fda230c78f0d72 0x3be2232c6b70d76 0x139c35d87d50b9e 0x1e3c35a84f109da) (w 0x28340cd845c8d4f 0x1a9c77c8a110f4a 0x277c2328a150dde 0x13b427382ab0f32)) (q (w 0x944177822109e2 0x1154506868304ae 0x85e10b894913f2 0x23f222ac6c710d5) (w 0x8843fb445d894a 0x3be2232c6bb0d6e 0x13c427384ed1012 0x1034199446588ca))))) (q (q (q (q (w 0x3cca363c1e90d4f 0x37c014491d86c6 0x135425289889b2b 0xba42ae8a0d0d46) (w 0x19c03888a3139e 0x85c31a89490ca6 0x25fa798c465142a 0x6e44b28f43123a)) (q (w 0x3cc433f821f043a 0x88415589ed06f2 0x2592110c2171292 0x87c4bf81b906f6) (w 0x19fc1558f31123a 0x3be41a882171292 0x88427384ed09e2 0x8860f48b02842f))) (q (q (w 0x38be1a38e2f0691 0x3cc60f48f4312fd 0xc5a799c69f1e79 0x23241b880e10676) (w 0xe945c883dd12ca 0x95c35d8bed0fae 0x21aa19dca110d6a 0xa2436086c30a7e)) (q (w 0x305452987ad0f56 0x34b45cb87e70fda 0x13c427684e70f12 0x1bbc3ce89b30d56) (w 0x3cee4078ef88d83 0x374415586c10676 0x139c27884ed05c6 0x3cbc50886ef0f3a)))) (q (q (q (w 0x285410b82e5141a 0x13b479d433b88ca 0x2fb2360c4e709e2 0x13c40f4bed8ef6) (w 0x14fc32e865b10d2 0xbe404480870b4e 0x4fc09e8a530ec2 0xdc40708183062e)) (q (w 0xf742dc89651192 0x1f5c3ea83a51722 0x1ad435582570d76 0x3cdc5f68a111366) (w 0x3744155833b0d82 0x139c27884ed05c6 0x3cbc50886ef0f3a 0x285410b82e5141a))) (q (q (w 0xc04412408788ca 0x3ccc4fc40898f26 0x273c4ef8c150d7e 0x1a0450a8a0d0556) (w 0xb945068465010e 0x42c4294087842e 0x1a6402f8f2d0412 0x347433b86130c2e)) (q (w 0x277c69784b11ad6 0x95c35b89cf13da 0x395c429413d8d72 0xbbc104855d0216) (w 0x19dc34c869500be 0x277c69784b11a3a 0x1adc12889cf13da 0x280c09fc6b904ae)))))) (q (q (q (q (q (w 0x66c3154087810e 0x173c5838a10842f 0x78440e433b8b72 0x1adc2fc867711da) (w 0x3a4446444658d72 0x2e4432244f19422 0x191a29fca1104ae 0x216a2d3c6491dc6)) (q (w 0x17c104461386f2 0xf4065847e8c2f 0x19160bf8ae88197 0x17dc2fc8a1511da) (w 0x209604389970556 0x1f52434c35d0889 0x2fb635a86bb0f16 0x95c4fc8a650c91))) (q (q (w 0x299635c86b504b6 0x31d635c86b718e9 0x23226e8c7570669 0xed41d98a111bae) (w 0x15b47624e5792ca 0x1e2c2b68e4c9dc7 0x37944354f2f8b9e 0x1eac27d826b1bd6)) (q (w 0x1c946a1875d0eb2 0x1a043778c05182a 0x1e6415589b30d56 0xffc1af813f1406) (w 0x228a6f2c087132e 0x379450682e70312 0xffc6f2ca89088a 0x21c4cb82ab06be)))) (q (q (q (w 0xecc1da84f09e6f 0x13c635a86bb074a 0x3cee50a860b0ff9 0x1adc35d85f70ff9) (w 0x2a261af8a889e7f 0x29927a0c301068d 0x1112532c9f90f22 0x3cec4764f4382fe)) (q (w 0x1aec1f983fd07fe 0x9ac31d4f3b8d6e 0x3cec4cb4f4584ce 0x1fc4514f47810e) (w 0xc8a7a4c189139e 0x1e4c1d28853060a 0x277c223807700fa 0x8ac7a48377139e))) (q (q (w 0x21c4cb82ab0462 0x16242598da08457 0x3d263c9856d09a6 0xe947938f3b12fd) (w 0x265c1558447088a 0x17446564f4b810e 0x3d2c0c288c91e9b 0x3d24242863d0366)) (q (w 0x273c4ef89ed0f26 0x21c4cb892506ee 0x280c33e822b0c5e 0x8ae532877f027e) (w 0x329a532cb3d10a5 0x5fc4f688ed104a 0x111c2208f4712fe 0xdac155856d09e2))))) (q (q (q (q (w 0x21c4cb822b12ca 0x1aec767422b93be 0x4441a644f18d6e 0x2cf63b58346904b) (w 0x882653c56d13bd 0xbe457642218cfe 0x337c73f4ecf85ee 0x7a467c8adc9e8f)) (q (w 0xf944314cf98f3a 0xbf429283e58952 0xccc3f480450046 0x247456e8cf90432) (w 0x1a143d281e907fe 0x36d423e40458f3a 0x218e2668db11716 0xc242fc8437069d))) (q (q (w 0x96c12b810b1e22 0x214c24889de9b63 0x36c44298b010966 0x1f8449288630966) (w 0x28444e7804512fe 0xbac2b087411016 0x94417686b70d6a 0x252407c89ed04ae)) (q (w 0x265c09f8a030456 0x1164d982ab010e 0xd3407cc3010711 0x1584402874090c7) (w 0x28544f686b50d6e 0x8ac17582ed008a 0x116043825704a2 0x8ae0e0882f1075)))) (q (q (q (w 0x150443788571a0d 0x1c9c01584f71bd6 0x18bc155863b0c72 0x27e435f813f1406) (w 0x280c3cc86790d3e 0x28443be80b5027e 0x13de2ff87fc85d7 0xbc417682eb139d)) (q (w 0x94439e8801141a 0x27b4022808704ae 0x1aec1f987f685d7 0xbac27842f18d6e) (w 0x20944bf42eb93da 0xfcc20283ff11da 0xbac79b8a148a83 0x19e42528cf8904b))) (q (q (w 0x285409f8a03008a 0x25244cb835f05d6 0x1da41914857810e 0x25940d9859f05e6) (w 0x2b746c68219074a 0x19e415588571512 0x28541ff879d008a 0x21c4cb835f05d6)) (q (w 0x280c412894903d2 0x179c6e84857827e 0x25240f4885710df 0x4fc501879d104a) (w 0xd7c1758a1507fe 0xcca412c087132e 0x252242bc35f03d2 0x209407d88571bca))))))) (q (q (q (q (q (q (w 0xffc09f8a030556 0x265c1af82eb142a 0x8cc1c34825810e 0x21c022832d104a) (w 0x1cf45db89ec904b 0x95c12882ed0e7e 0xaac2228177008a 0x23b239fc087132e)) (q (w 0xaac222873f02fe 0xd3a39fc087132e 0x1504476811101f2 0x265c39f83f3080a) (w 0x25fc1758a15010e 0x395c4f640f9904a 0x1ad435d876b0602 0x1cfe1d28087132e))) (q (q (w 0xd2c1a38111086d 0x8cc2a084410e7e 0xaac12d825701f2 0x28540438997008a) (w 0xddc412897f05d6 0x832022c087132e 0x38a2043c055044a 0x3e6106820b00c6)) (q (w 0x2992105c0631ce5 0x82c108845d1716 0x3e41138f3d13f2 0x21c0f08a030ada) (w 0x277c12b813f008a 0x18c25f4045939e 0x4fe379886a810f 0x1fb2113c7a50f85)))) (q (q (q (w 0xffc328423387fe 0x11766fd815485d7 0x2f1239fc3a50881 0x269464180db090a) (w 0x1e140dc86bf0632 0xbae3ce82ea904b 0x273a02ec05d097d 0x29963a389ed0ab6)) (q (w 0x3ec07f8ab711d9 0x2c06646883a956f 0x193c2c4803b03ad 0x1ad4128878f0ada) (w 0x1adc53242518d72 0x2f1650680450d6a 0x28344cb881113d9 0x18f46f886389a0f))) (q (q (w 0x36c607184869b1b 0x25fa5e2cd071789 0x17441f84d078112 0x1d142ad89ec9b6b) (w 0x11435a86b70d42 0x15042214de5939e 0x2244b28389076a 0xddc21d825701f2)) (q (w 0xc240838b5c9be3 0x36d44ef4b5d8ae2 0x614464817f11da 0x129455b4e5782ee) (w 0x7a41ff8cf90666 0x277c72b8df112fe 0x285433c86951406 0x27b42ad88050e8a))))) (q (q (q (q (w 0x1adc4e78de51292 0xddc50680450d6a 0x1ad435b8a65178a 0x27b255bca0d008a) (w 0x2adc5088a0d1016 0x11435a86b714ca 0xfe46a14a0d941a 0x1e341f18dd694cb)) (q (w 0x29ba55bc6b50d76 0xc3c412471d8e3a 0x1574311430f9342 0x232455b8964904b) (w 0xb0422381851352 0x203c4fc83a5132e 0x2fb474d87dd090a 0x1aec2e7878b1dc6))) (q (q (w 0x28341bc868d0d6a 0x194418e8540956f 0x280c23080f904a2 0x95c743848f1cfa) (w 0x3e62b687970e36 0xcec1dc8cad1191 0x392435f8a3112ca 0x1df43d280f913f2)) (q (w 0x3cc410c40f99292 0x19440d9831d07e6 0x39f4501846104a2 0x1a3438d8e87091e) (w 0x15064a487970ada 0x35ac044846512fd 0xc3c50189650962 0x27e435f8a31182a)))) (q (q (q (w 0x28443d2868d0a82 0x27b44ef89cf156e 0xc3e4a48379141a 0x94418e831f08cd) (w 0x123c73e83f308c2 0x1c7c4fc87e91d0e 0x1e5c38d80450d7e 0x228c0cd87a50ada)) (q (w 0x280a230c9490586 0x18ac2f3813d16f2 0x1574230833b0c46 0xc3c16188a30336) (w 0x1df43d280f9132e 0x277c4e78ab71422 0x28344a4837913da 0x20ec0f3881e81f3))) (q (q (w 0x79e1608440827b 0x2854187c80109e1 0x10c427b433b81f2 0x17dc5fb825088c3) (w 0x24944e78f3d091e 0x215c683896484a3 0xfcc4cb8a031c92 0x1ff44048d6b01f6)) (q (w 0x17dc2b6859913f2 0x277c4e7825109e2 0x25241bc86b70d76 0xcec50880f9142a) (w 0x168c3e040f9941a 0x3e44f642518f4e 0x25943c9877881f3 0x1be037881e8677)))))) (q (q (q (q (q (w 0x11963d483ad0f85 0x13de501869918e9 0x2fb2178c80105e1 0x329c2cc45418b9e) (w 0x101447681110bf2 0x25fc79f8857942a 0x277a492c3f31e76 0x25264cb880f0a82)) (q (w 0x1f72492ca11124a 0x277c2e7878b0e7e 0x252435a86bb06ee 0x1cfe50889ed124a) (w 0x25fa492c37d1441 0xbc679d82f110ae 0x280c63a8699139d 0x283407c87ed0dde))) (q (q (w 0x28d402581f290af 0x20cc42b897f1ba2 0x1fb468b86ef106e 0x3e410986ab0fd6) (w 0xacc15e83770f2e 0xc3c50a82f1141a 0x215e131886a85e3 0x27b439f82f11291)) (q (w 0x1aec23042f19422 0x2de427b44618d6e 0x3cfc50a87a5139e 0xbc44f680f907e6) (w 0x3c4442944f7941a 0xdf41808a2314fa 0xed41dc89651192 0xddc0bf8443074a)))) (q (q (q (w 0x2e34230899711da 0x1aec5ec8a150bee 0x13dc17889ed01f2 0x1cfe076884e89ef) (w 0x273c6b582a31405 0x103447685f913be 0x27b41f98f3f142a 0x13dc4bf8a0d05e2)) (q (w 0xbcc17a833a9293 0x15b45b080fb066e 0xcee3cd86b90d76 0x19e43408d1d1405) (w 0xcea35bc6b90d6e 0x277c5ec8a150bee 0x13dc4bf83651292 0x2e2178c9ed05e2))) (q (q (w 0x52c073885300e6 0x62447688c91146 0x1140bb817f030a 0x337c429407381f2) (w 0x37f44bf40b99e22 0xe944cb80730172 0x1f744078f2f0b0e 0x173c3c585410ada)) (q (w 0x1aec1878a1513be 0x284417885e70d6a 0x1b0429f407393da 0xddc1b8899712ca) (w 0x20ca039c0731422 0xfcc22140b9906e 0x1f0427c87208297 0xfcc61c430f8d8a))))) (q (q (q (q (w 0x3b1c4928a151406 0xdf4180811108c2 0x13de03980f9141a 0x280a29fc33b13bd) (w 0x10141a3865103fa 0xc0427b88ed086e 0x3e412d825706fa 0x1e5c3f08a0d00e6)) (q (w 0x3cec29f42578876 0xbc42f3825712fe 0x22604489de84af 0x28c44fc8f33139d) (w 0x23b40ca8467074a 0x283402283f3081a 0x3e41c080730f4a 0x2244bf89df0676))) (q (q (w 0xbc42f38257132e 0x14fc4bf404593da 0x285479f83f30112 0x27b417885e7008a) (w 0x7ce05c81f2808b 0x27e42dc80db1565 0x1df451887c5062e 0x21aa12bca0d00e6)) (q (w 0x1f942078409061e 0x28343be89b30d56 0x17a42f580730f4a 0x3ce4501425b85e2) (w 0x444476825b0ca2 0x283417885e716c2 0x96e4ef80730f2e 0x27e405a8f330ac5)))) (q (q (q (w 0x1c9442186bf058e 0x102c3f288230e42 0x1c6c35584ed09ce 0x1cc17880f90426) (w 0x188c19d853d141a 0x265c46485d10332 0x95c1da83ad077e 0x2d9412d897f05ea)) (q (w 0x179c3d289df0ada 0x2834039877d05e2 0x2d6022896513da 0x25fc07cc11d174d) (w 0x110c0bf88ed08c2 0x20241f98997076a 0x2d450a84f11e7e 0x1cc4f6804512ca))) (q (q (w 0x100c1fc883e808b 0x11435b89ce80e7 0x2244b24045941a 0x1141b2897f06e2) (w 0x1bbc5d78c04808b 0x203c2eb8e788113 0x95e0768b56816b 0x55a12dc1e10cc1)) (q (w 0x1d6432e42c78072 0xcee3778b7905e3 0xfe614482910cb9 0x110457e82150629) (w 0x139e3cd8a3888c3 0x2d12276c1b314b1 0xff461144f186b2 0x14a428f872489ef)))))))))) (q (q (q (q (q (w 0x14fe0c48c568a3f 0x32222a0c5ff19e5 0xa7c10646519002 0x3b44218817300b6) (w 0xf8c20946ab831e 0x3b4445544139016 0x1aaa35ac8b5119e 0x20143fd46ab8bfe)) (q (w 0x1b2c3e146b78862 0x343c01d80f48d73 0x203c5f946bb9a0a 0x1e8c3f346c187ae) (w 0x1ea43e148538fba 0x228e3908a0a8f53 0x23260c6819911c9 0x212a476c2c50e4d))) (q (q (w 0xc4a124c3c50492 0x1ae21e2c3b1037a 0x156c26646b9876e 0x1a54266484b8d2a) (w 0x1b4434d874a9293 0x25fe6c5867492cb 0x302a3d4c3a90f51 0x81c3394997808a)) (q (w 0x106c0d6825c9367 0x1141a4834b082a 0x14742928720939f 0x1ab45838a0e8a3b) (w 0x1eb63d68cc68e43 0x1fac29287ab09bd 0x99410f49df8fda 0x27e637b87ec93db)))) (q (q (q (w 0x30c2501c4071c45 0x20ea506c68f0dfe 0x22f2157c2bb055e 0x192a508c9c70bae) (w 0x22aa50ac6d10d36 0x1d8a511c8f10bae 0x16c10643918722 0x5cc29c87fc946b)) (q (w 0x202c406898e9567 0x6bc0d68346956f 0x200c400898e968b 0x6d41dd8312978b) (w 0x2fb65d086608777 0x19825fbc41f0ff1 0x202c4b34c0b83d2 0x9a410f4c2392ba))) (q (q (w 0x329e160872698eb 0x97220cc0450831 0x11404f425d808a 0x105e0228416813f) (w 0x2c6a4abc04512ad 0x1141e84b1b808a 0xf3602283cc87a3 0x2cba577c04515dd)) (q (w 0x1145c94b2f808a 0x2eb60228bac9727 0x2b925dac0451769 0x1145564ae5808a) (w 0x2f2e0228bca955b 0x30b2613c045184d 0x1145794c2d808a 0x30fe0228c3e95e7))))) (q (q (q (q (w 0x306a414c0451051 0x1146234c1b808a 0x4e0228012988f 0xb72195c0450655) (w 0x11454b42dd808a 0x660228018952f 0x2c1200ec0450039 0x1146a54b05808a)) (q (w 0x331e0228d82995b 0x3602679c0451ac5 0x1146c94d07808a 0x358e0228df89a97) (w 0x307a003c045000d 0x1147054c1f808a 0x2c2e0228b0a9b03 0x38da6a6c0451a99))) (q (q (w 0x11460e4d83808a 0x362e0228eea983b 0x3ba2538c04514e1 0x1147464d93808a) (w 0x332e0228cca9ba3 0x2b92022c0451e51 0x4c49d4dd79022 0x37c61fd883e9bcb)) (q (w 0x1f0a1e1c8230785 0x7445d4df98eba 0x744434e0b8026 0x7400c89069c47) (w 0x1fc2674e378026 0x6440c6888c9c93 0x1a642664191912a 0x202440389ee912b)))) (q (q (q (w 0xb945ff8c269caf 0x6544554e739022 0x3792464c8c91182 0x10626f2c01d0032) (w 0x39e6235847105ae 0x1a740e486d50c91 0x4c00e886c9d0f 0x1064538846e9d1b)) (q (w 0x11ac20a8a709dd3 0x29c45ea4eeb88e2 0x2f5677583cb185a 0x3142794c43304b9) (w 0x1347724c518606 0x3cce04680409e63 0xc5279bc3b50f91 0x647114f398eba))) (w 0xe238026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,157908631861047200754963323571790759903236),(3,77077913200372033191690400),(5,1823994134176776196),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,342311506240749574),(34,77078245444448234050519202),(38,4353900032388126400519),(46,1035941177416278159),(50,1040424433326628999),(55,14647012054641986838534),(57,14905541226988472623148),(67,1035941177416278183),(68,38387748713329811161399358),(76,4462669916623847844076646281920645),(78,1067465272343003277),(79,4422080338314117699579800034803847),(81,1153061708313116883),(85,68009715161149554038136982),(90,1139540463197888669),(92,1328620168083259436),(101,7342691439533838475398),(106,1491011),(107,8302034746649542385821),(123,116560313417877),(124,32989040255009),(149,1139534415078768788),(155,9445746397715132317841),(158,17613609726801645310645872814238875652),(159,18777597050402363529304283675741339692),(165,860223266982658080),(181,14094557334),(182,557139212270719285252192338054),(195,2398346976349430980625),(200,725166955476254736),(208,8301940153461960220805),(209,138554573168781),(210,77380661380308926490812592),(211,125359158239381),(212,70124486732196270763475077),(221,3837377661683498295301),(224,10773132750418941878276),(225,10773348923201055662084),(235,810742502202318980),(236,1026919682631073957),(237,1026915284316102788),(238,1026919682362613892),(239,1026919682631049348),(243,4169256928723025199145),(245,3837386668882283233287),(248,10846928735012546469894),(249,262474118076930293647676858374),(260,819750800968704134),(261,14094229639),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(267,9445746396615688069265),(272,31133566349611409837785129),(275,572025879938302012),(277,262460819671553603842240454660),(278,2576140873485828577022894038941727),(281,572017632124346423),(289,73753035317191154398240964),(290,1153060607592603709),(291,594282856124500891624589729940),(292,307041168638452088749129302044),(296,563013732344258651),(299,1031445275242373253),(301,6161744005855139651654),(302,102266259734690),(325,4353683833214512521231),(327,990909029768831124),(334,828762948898250902),(337,572025879736934494),(343,14610330271413866733609),(355,66498188942734347585355909),(357,1148557008569901229),(366,633883637721715641268445642897),(373,4686036006804967137335),(376,4538430527368699109414),(383,14646976032994075500562),(389,1040453573807431815),(391,37783433390990833404936269),(393,270246767524872212),(397,9445872508951536042172),(400,846777897163456660),(405,5192923325110599020957758645354656),(409,279253966913847318),(413,38387748713329811161595942),(456,35667591764654508957196338),(461,1139543210634780829),(463,100067639189659),(464,531458844581601311),(477,2066274051777483743252),(481,262462633392378466706752110620),(482,3726535067654991224852),(486,851279847053607069),(488,1139514621251829917),(498,2878011867357325082628),(499,864795044384989340),(501,1135012671898681500),(502,77078282130749907755303060),(504,1013430876397371551),(508,4353900032388126728239),(521,76473782561672965406498973),(523,869299742987010207),(524,1148524020670759074),(528,4353927054535982620742),(554,20771479616327491572077834781940203566),(558,4462669911486872341406305387446412),(560,19608465858292478390265315173784240169),(561,8302025738900263674041),(562,563013732343963701),(569,80273342496835),(572,38387748497130637547159574),(573,572019282063188035),(574,887298196832829572),(575,896305396087570564),(576,950348591616016516),(577,124804368744580),(579,178125984538628),(590,1026937276964864197),(591,1067469673342738564),(592,1026932878649892996),(593,1026937276964839556),(596,179225630400518),(604,122059683520647),(607,1035941177416278150),(621,1098995421161300116),(623,15053020595190753755202),(625,923326993851793540),(627,34088551882774),(628,932334193106534532),(630,90713400713236),(631,986377388634980484),(632,531454996156563478),(633,119860593524899),(635,292764215905869846),(654,508966138500735047),(655,508963938873499696),(671,508942496181977105),(672,1148557008301383839),(678,72845418376549429549342860),(693,218259098591250),(700,9445881507353287975057),(706,120960574849172),(710,1130537661654278292),(723,604186074354943536044875022504),(729,571992890830946335),(777,1376313),(779,819750800968704151),(780,76473782561664169179316385),(782,9335178524913699397813),(783,9445872513900143747260),(793,15436906723),(799,623995532539951397781544075412),(800,4280113054993441464356),(802,571992890562445343),(805,1062977070777794724),(808,1148557008301703358),(821,619043772936270750636192448662),(851,4685725226540479012886),(853,5172583969358076896419974768468118),(858,440756830163169145189180882972),(859,77077913403056559163367583),(860,4612235521360380043309),(861,76472380379407893694480530),(864,626466576952146184164456439976),(867,38387195054275478918782998),(870,13429788193594314162220),(871,13429788191944442740780),(882,1135039063399366828),(883,1080994217999302828),(884,1135039063399170220),(885,1135037413527748780),(894,13503521126143398363185),(905,1144046262788341966),(906,1080995317645164718),(907,1144046262788145326),(908,1144045712428351662),(910,4686036006805369921598),(912,1134976932871233628),(919,2398355983548215984145),(920,572025878461554743),(927,544758000333995134207485255813),(936,3318039),(939,69825297104947),(980,563013732344012859),(982,572022030170808351),(989,1144052860663316666),(1005,1153060608667254972),(1007,140201827098822),(1014,69826371108926),(1015,4685896368825085386774),(1033,81917307691044),(1037,1751936540138848260),(1038,571987942692929567),(1039,1787965337157812228),(1040,9445602263833815408807),(1041,1751958533056086060),(1042,8302034753246343725201),(1043,7748447747163028619411),(1044,5152336212101924120836326584139924),(1045,77380587633858429953376356),(1047,3252517),(1050,3252519),(1051,1769972931565568044),(1052,14352044320389790793794),(1053,1783483730447679532),(1054,3252551),(1055,1819512527466643500),(1056,1842030525603495980),(1058,9261364524271848161428),(1059,3318085),(1060,311992928795602618697247981598),(1061,8892371098750475092164),(1063,544758000333995134207485255828),(1064,120960573808661),(1065,5132053815797784654234915712122974),(1067,2150158270771006118243477641109550),(1068,3318087),(1069,11274756136),(1071,3318111),(1072,1153045214430617760),(1073,58035449928507359390646422),(1074,80273342496875),(1075,12950091770787864870978),(1076,292768064330924064),(1077,262470492037476332793191841836),(1078,756685010740740136),(1079,67402300447969143364706342),(1080,1026900988382969956),(1082,113260906021007),(1084,109960961769604),(1085,116558031536260),(1088,13540387581146570522690),(1089,864771401797632064),(1090,15053047628335000698926),(1091,1134987379439861884),(1092,1143994578694602878),(1093,1080944183911415920),(1096,1148550411231920335),(1097,657604719426961424),(1098,8523332621290513662121),(1099,9445872477612233072813),(1105,8854932610720404930640),(1110,990909029164687517),(1117,819735405523927094),(1124,106113676853276),(1128,1031430430090764457),(1134,1135039063399170237),(1135,711649014467035166),(1142,4169450606598088564753),(1146,60480052568102),(1148,35737819201567),(1150,56631627399206),(1152,8449437548707872874653),(1154,1135032458007085123),(1155,1035908187637710950),(1157,123155101302916),(1158,1031445275242807497),(1160,1153060607123661005),(1162,9445872508951535780027),(1164,77380587593332632860598448),(1166,3837386668332997222408),(1168,139102516387988),(1170,855784546662424726),(1171,990909030104211589),(1173,9408979020804116619421),(1175,9445872508950864896200),(1179,4280153591239049781284),(1180,4685981958111746252841),(1181,810728206269186100),(1188,8892371089404626256068),(1195,8523251547150365327510),(1202,77380587593330982452273328),(1207,14899961991),(1208,572019281996062758),(1215,70126220825214540153864254),(1220,572019281996062790),(1227,626473526762809314453939830934),(1232,32644834507256671550906388),(1234,3984965149812410720297),(1236,31435797858561011640344617),(1238,1134992872366907445),(1240,1139536614907355337),(1241,8560329705973257527431),(1242,157908631861047200754963323571792169304070),(1243,8892362091552025682056),(1245,8892362091551219843205),(1246,4169459613797343305769),(1247,292763116058705949),(1248,9445872510601273245907),(1249,37783101282014371540017193),(1255,7121271975400583823510),(1263,8275537590727082831315641160974398),(1270,32947065759492297493610504),(1276,572019281391763503),(1281,572022030170808375),(1286,1148550411634647238),(1288,139103053611036),(1290,9335137994714801275044),(1294,292766964819157021),(1295,828761848849604741),(1296,855785096552554646),(1297,8302030215556687446044),(1298,572025880072405054),(1299,572025878461472799),(1300,6383316631413488566420),(1301,35738154885151),(1302,292185285143004287182836121622),(1303,7564052382712138514580),(1304,563017031214735420),(1305,544759509646406076895413289100),(1306,1035923583082487951),(1307,4686004471159060881439),(1308,531458844581601302),(1309,77078356133923176916361426),(1310,572025879938170940),(1311,56826191963905616159858828),(1312,123708951306390),(1313,9002970490153102114949),(1314,959382182841196677),(1315,4279914871868140961821),(1316,572022027553513503),(1317,1067469668241768548),(1318,9408979022452780179644),(1319,9445818456959444811977),(1320,9408979022453115945148),(1321,508967237945262128),(1322,9408668240539762811030),(1323,9408668240540568117398),(1324,30240126828564),(1325,1044962122311213222),(1326,127007687516310),(1327,572025880072536158),(1328,9003024534998502449353),(1329,9445881522748867313852),(1330,572022031244599355),(1331,122059280867463),(1332,572024229194113079),(1333,1148541613527711879),(1334,125359358812263),(1335,69827377872958),(1336,869296994543542434),(1337,9445818456959310438560),(1338,860223266714157088),(1339,9335178535359059820653),(1340,16980549684),(1341,69827176415294),(1342,828762948696875143),(1343,9002857885867424587923),(1344,9002970478057333629075),(1345,77380144655278989490192553),(1346,905332937381265540),(1347,6936804533563641110676),(1348,571992890830938160),(1349,9445872513898734166197),(1350,16443293846),(1351,134155184283796),(1352,855785096552300691),(1353,1040457421293019305),(1354,1153060607123431581),(1355,633901773675207329297907171490),(1356,1026937826452086931),(1357,1139527817807241364),(1358,1044947826982305928),(1359,122604070346814),(1360,9445872508950931939516),(1361,9445872508949925167261),(1362,115462211027079),(1363,959379434061930643),(1364,4685765759488022151200),(1365,7010591510958125162646),(1366,1148522920622260386),(1367,4280113056093489889316),(1368,1044936279962443912),(1369,631424986090556572836222460054),(1370,1031441426146295955),(1371,141304224686144),(1372,572022030171070526),(1373,77380587593335931865440464),(1374,950360688727212182),(1375,37783211800347027987382308),(1376,9445872500154973159629),(1377,572019281996005438),(1378,9445872500153832145056),(1379,9445872513899069612189),(1380,1144045712428294318),(1381,72846562326919316090921136),(1382,9224371956933029240979),(1383,9335137994716412084412),(1384,77078319244940828349309135),(1385,101166009729078),(1386,3726512549656854339604),(1387,9003029042996780351666),(1388,959379434061930644),(1389,139103322153108),(1390,4685765759488022167590),(1391,4169256927623244939281),(1392,8560320698775009566884),(1393,1099002568590713010),(1394,77380144655275140729553056),(1395,2271904730338006202848682145497134),(1396,4685765759487552258079),(1397,1153061709319880926),(1398,2150190453584585897409895756611588),(1399,623995533130310267332200071364),(1400,623994324093810174514053849224),(1401,1139514621721690274),(1402,9002970490152766119957),(1403,4279914871868275204132),(1404,309520072839564499570345345060),(1405,139102919057565),(1406,4353710855362368151590),(1407,571992890495377446),(1408,262463237744594295481530769412),(1409,31435797804513967284232230),(1410,1148541615004549255),(1411,572025879938302044),(1412,9335151503865624019122),(1413,633898145016018457555637633181),(1414,633898146676441616215547707565),(1415,9445818464106941382829),(1416,1148557007496159389),(1417,1148555905367113890),(1418,2576175541550174941237294320287793),(1419,4219251282054889275498432847478918),(1420,1067421839351775324),(1421,633901471333153050184327233708),(1422,67102393593621030745907350),(1423,1080989268317282413),(1424,4612235521359776161861),(1425,9002857885867559002276),(1426,563017030409265229),(1427,292187098568775819360322641958),(1428,1148548761762357311),(1429,1040441476292984872),(1430,4538421519069932724292),(1431,869298644079460514),(1432,75566055071195379098968221),(1433,9408830389920510238877),(1434,9002839869819446468756),(1435,1148524020133961878),(1436,9335097462319832539309),(1437,9408965508355296051359),(1438,1103486374659940518),(1439,1148548761561579679),(1440,9224227824150620070042),(1441,1153061709319880894),(1442,104465954168995),(1443,8560320698775009263749),(1444,4612235521361185644636),(1445,563017031214735452),(1446,66497856775239681491239059),(1447,62870636653085369849487502),(1448,563013731270230067),(1449,37783211921946417150992404),(1450,72845455256526777146785932),(1451,1031445275242299525),(1452,40545916528978670063807276312559001650),(1453,9224471039422963835027),(1454,959367336615452819),(1455,66499000599473590939918484),(1456,14899912854),(1457,1099002567986733211),(1458,4612235521361185251373),(1459,2398346976348961243153),(1460,9003056068993060806820),(1461,571987942693019695),(1462,134154714382484),(1463,562985691307704349),(1464,725115278295793720),(1465,633901773896676373164203933900),(1466,9445818464106941358256),(1467,4279914871868275204116),(1468,572024230469492830),(1469,569521335144933125875760955528),(1470,596759340850327303037004316812),(1471,1044962122512515238),(1472,631419243840446821342454792354),(1473,5192891141994123632034088530215056),(1474,123709152682182),(1475,15101288646),(1476,13288775827),(1477,13289054355),(1478,1148555359034024119),(1479,109960826789897),(1480,869298644079460476),(1481,869298643609600157),(1482,9445881521098324451487),(1483,4353927054535982620710),(1484,73752887558569537844977832),(1485,896317493198864519),(1486,5192920848324896149781944565596316),(1487,1144046262788087982),(1488,314470321470415540720478142508),(1489,8781695141208258961583),(1490,569516195697485668369336287366),(1491,32989040254996),(1492,1153061707239112827),(1493,544758000333995118814121066557),(1494,633883637574137181230851162269),(1495,4538430527368699109446),(1496,9445746396615486808224),(1497,9445872500153832251552),(1498,633898145016036472503902929055),(1499,1153045213624926367),(1500,1153054010859184288),(1501,9445746390018416705693),(1502,1153045214363123869),(1503,1026930679424852100),(1504,37783212016546201601605668),(1505,70428452334171292339421334),(1506,141304359002176),(1507,77380513590157164810723488),(1508,9261364506677715837076),(1509,633898145016036472505312231584),(1510,8523251547150365376687),(1511,8818075149170713051206),(1512,69827377725500),(1513,121504558719036),(1514,633901771793477301443631530144),(1515,77078245219249011094184093),(1516,69827377741886),(1517,9408708773487305965734),(1518,846777897163235461),(1519,66497856896837421320347796),(1520,126457259827241),(1521,16913170549),(1522,105014636109975),(1523,8191300234061068517508),(1524,1080990368634232943),(1525,1044962122310688903),(1526,172883050618400208580021305873242714898470),(1527,1022420481855627428),(1528,1022418282630906004),(1529,633901773084911518939671339176),(1530,140202833658006),(1531,9445881521098123124919),(1532,69827377520690),(1533,125908377215124),(1534,8523224525002509566087),(1535,77380144655275690485457056),(1536,68009493737162027396350088),(1537,67102393539577835217404049),(1538,572024230469492798),(1539,8449437547608159715461),(1540,1076461478293684399),(1541,35667370430758767548620841),(1542,9445818464105330507885),(1543,8560329696077853819015),(1544,122608365330557),(1545,140202833756310),(1546,4685981960860727042096),(1547,8302025739450421870751),(1548,828762948696850495),(1549,77075810226509984157679766),(1550,76472859994754360032903313),(1551,9408924972108614082722),(1552,1080980468465541161),(1553,1157564204535644212),(1554,455617249381100922193300258951),(1555,633893309312739995191319216287),(1556,563012082607079492),(1557,9408852893623251124383),(1558,1139516821281816738),(1559,1135011022027219100),(1560,1071984270167023814),(1561,4685896363877215756310),(1562,77380661380303427791585442),(1563,1135017067729657917),(1564,572025879736934462),(1565,131954817966121),(1566,77380587570812985120686244),(1567,77380661294708645384437919),(1568,604183655728356383366185123981),(1569,3726535069854014447636),(1570,130857387729097),(1571,77075810226508334890238102),(1572,4685765761687112384543),(1573,8892344063958369771656),(1574,100067638255673),(1575,77380661380311127124476073),(1576,5192928284427612482255913385091230),(1577,8855473082259450224692),(1578,1144014365272825887),(1579,4169256928722756567057),(1580,7859137233649826865285),(1581,4280108551392136077348),(1582,1080989266974941236),(1583,1144046262049292393),(1584,131956697792617),(1585,131956697890921),(1586,131956831232101),(1587,810733703222796349),(1588,59848617296994919871709238),(1589,16913301621),(1590,9445818456959444811983),(1591,563007134804615245),(1592,900819991635959871),(1593,15302295669),(1594,32947065759493947029528584),(1595,4169432565808682532881),(1596,3726512549656854413353),(1597,4612194960923167137824),(1598,9002857885867424759941),(1599,213310356627460),(1600,4624934140076169162931527503552660),(1601,4612172464368527310884),(1602,1080994217999302821),(1603,5132046386948918436923737523142832),(1604,1153061709319749822),(1605,77077913371520365246292130),(1606,1787965339640979460),(1607,70126110207819738898407560),(1608,7822234725107067043972),(1609,16845947030),(1610,4169256927623245013024),(1611,126459138875433),(1612,801728155182334099),(1613,99516473909395),(1614,531458844648726547),(1615,869295895434641567),(1616,106115154485407),(1617,9002880406064719110308),(1618,9445872510600199241915),(1619,4169450606598088564777),(1620,32989040255005),(1621,68723168157725),(1622,77078356138423475055640735),(1623,1139527817807437981),(1624,77380587633871627382005948),(1625,140201827098825),(1626,1139527817807634633),(1627,454893802491289620),(1628,981897982156210240),(1629,62870636594536924620849285),(1630,9334921796642577686697),(1631,1144034165945630846),(1632,463926291520200745),(1633,77077913344492169539747999),(1634,869299193969549462),(1635,604183655986723406334272274580),(1636,62129588469840),(1637,981897982156251301),(1638,109411876782108),(1639,38388006967746843095375952),(1640,4353710855362368127007),(1641,126457260343401),(1642,32988906012692),(1643,138546250604604),(1644,572025879736918076),(1645,4624934147632914851794182187778205),(1646,115462211100807),(1647,14899888263),(1648,563013731270230075),(1649,563013731270221853),(1650,572024230804594735),(1651,5192893616968061177324143782051902),(1652,73751559392992931148497044),(1653,277330607695589446404865884176),(1654,127008492896457),(1655,1080994217999245484),(1656,1148557009375576286),(1657,9408924967160811716770),(1658,522476387627212836),(1659,77077913330981370322133154),(1660,314468205850141137078889930793),(1661,35062575263357854942396421),(1662,563013731270271035),(1663,1148557009174143198),(1664,2393581855892634859270609645723680),(1665,4280131071041889673252),(1666,1139516820879220884),(1667,8412697195593711812805),(1668,7047187691703095410726),(1669,77380661380308928101482672),(1670,4280131071041889673284),(1671,1139516820879220900),(1672,77380587498735597255950484),(1673,69826908086366),(1674,572022031244877918),(1675,69825297129531),(1676,9445881516150925017278),(1677,16443154556),(1678,1071984270166999241),(1679,1148550411634622665),(1680,1098999269653250196),(1681,9445872513900345000045),(1682,4686035980413735206944),(1683,4612172464368527114300),(1684,108312969494662),(1685,4611978784842518364191),(1686,1026940575633997924),(1687,127007888842902),(1688,77077913344508114605703313),(1689,76170185763930494244798588),(1690,9408924972110560436392),(1691,77380587593332631719485585),(1692,860257356004376670),(1693,855784546461073567),(1694,10067107911),(1695,6375923735),(1696,522476387627212868),(1697,572022031244574779),(1698,35667111960142563879755798),(1699,531460493849018399),(1700,9445881522748665897167),(1701,1085473625552068770),(1702,8043699260975622668420),(1703,9224471041622993944754),(1704,4685765759487552380960),(1705,8892375605650314944687),(1706,77378373745326066475860143),(1707,77378373745326066475860127),(1708,1098999269653110932),(1709,4219251282054889266484086431613062),(1710,115462211297415),(1711,1148548762098712766),(1712,7859249836836194402440),(1713,4949465080691734459407733284421783),(1714,1153060606586691772),(1715,38387748470109039782936598),(1716,9445746396615218036881),(1717,127008492921033),(1718,14898749463),(1719,1044962121103253640),(1720,1085494517749588104),(1721,73752887671172173986431108),(1722,4353706353412075348006),(1723,292185285142941236237894541350),(1724,9408979022453182972082),(1725,77380587633871627650302125),(1726,999914578212274322),(1727,8892344070555641061533),(1728,76473450290564718738555040),(1729,633902377326298265033976938658),(1730,633902378027445672222330732703),(1731,572024230267830327),(1732,122609774608414),(1733,633901773896676362166604251298),(1734,5922750837791199965689772211765252),(1735,3837386691973973729321),(1736,1148519072331612319),(1737,1013429776953188487),(1738,342311508388257798),(1739,1098981675520925859),(1740,9261364504478491115668),(1741,8560329703774234132630),(1742,959366236432547868),(1743,1080983771162443888),(1744,7859209291242790887558),(1745,117111478722693),(1746,8560226111637156855941),(1747,604181237950603219490953248902),(1748,127008492822678),(1749,115462614098079),(1750,122060489146518),(1751,5132053807939250390002940544860292),(1752,1459208065340842005),(1753,4612208498113482891300),(1754,8301994214249876152477),(1755,1044949476249747589),(1756,70126110207823587592184006),(1757,2398328961401165709343),(1758,9002970490152766840979),(1759,4686022496006085025847),(1760,77380661420845722727334094),(1761,77380661434356521609445582),(1762,7674750867053080666247),(1763,8191246115541879283750),(1764,1144052860663341242),(1765,122059281064071),(1766,1040453570586132612),(1767,1148519072331636895),(1768,1013429776952729733),(1769,66498484090639526938181777),(1770,604181540181999570305777287332),(1771,72846082535909922618753184),(1772,1148541614132084886),(1773,9408911456362265297046),(1774,35665710007592961953751062),(1775,76473561187228334476247204),(1776,1067478469435760772),(1777,179225630400551),(1778,981897982156111924),(1779,35667111960142563879600135),(1780,144296838723706291112892663817567299846148),(1781,4353900032388126875727),(1782,7121271975400583848105),(1783,17114554566),(1784,122105418783589787358388268),(1785,77380144799411770892746909),(1786,4612235521360849805365),(1787,1076486768202145926),(1788,563013732343971891),(1789,981886983952621719),(1790,4685765761687112572960),(1791,9445746397715132653728),(1792,9445746389468392456351),(1793,122604070322238),(1794,76473782561672966145056988),(1795,139103322202266),(1796,9445872513900143747292),(1797,8043708269823003770934),(1798,37783101295547711215902773),(1799,4612194982366663966780),(1800,1035941177416278153),(1801,77380144830940816776732848),(1802,8744279165676485886020),(1803,8744279165676620128324),(1804,42540427933790804040315581583260950596),(1805,131404995559591),(1806,110511590006879),(1807,9408879915220948369577),(1808,572019282331623472),(1809,1135026966690889852),(1810,73753367372096930460377261),(1811,14295810198),(1812,117111277412487),(1813,14899536007),(1814,9445818456959444656288),(1815,69520245219352135872135336),(1816,122059885240521),(1817,14899290247),(1818,134155184283844),(1819,1035947774888738918),(1820,127008693805203),(1821,1293597046759004971236982133828322460260745252),(1822,9224471042172816867506),(1823,4949482416688578056024804088381572),(1824,1035925232349929606),(1825,569509848836932696514374058118),(1826,9445872506202488479932),(1827,77380144848956865694474416),(1828,7674750867053080813713),(1829,9335151496718194344093),(1830,1098999269653364869),(1831,73751743860435318383739014),(1832,127008694296777),(1833,62129655554115),(1834,990909029500035205),(1835,141304358510704),(1836,76473450434700800018350225),(1837,1085493418573553865),(1838,1049465172316979241),(1839,562985691240456221),(1840,8781695141208057831625),(1841,9408884439714182586569),(1842,9445881521099398504670),(1843,1013430876330598560),(1844,9445881514501254799550),(1845,9445881516150522241214),(1846,8228180212511533465736),(1847,35061247097784547854753812),(1848,8449545644995674964101),(1849,4888617845835191006764427119952031),(1850,38387748699795919380865046),(1851,70126147096801536703266948),(1852,633902376256405123706484179104),(1853,77380661380308926557970608),(1854,1031441426750709908),(1855,8486502188486216974470),(1856,9445746397716004724893),(1857,1153045214429700177),(1858,9335137999112780685444),(1859,9003096601389706879145),(1860,9445881514501254660255),(1861,4611978785392207241236),(1862,8043708269822064246824),(1863,4612208466774045638685),(1864,9335178530960543547549),(1865,140202028425417),(1866,139102516781257),(1867,8892375592454497796232),(1868,1098998719897100436),(1869,125908847075529),(1870,16846143623),(1871,1022438075987951764),(1872,292768064666533917),(1873,562985691710423069),(1874,5571448165806331281446),(1875,123708548309127),(1876,8302034753246612496544),(1877,1031445275242733716),(1878,1098999269652856979),(1879,139102986608788),(1880,1153061707440685264),(1881,14899962006),(1882,9003074085041039106244),(1883,1148557008301465783),(1884,77380144857966262831538351),(1885,8892375602350102446216),(1886,70126220762173494038659208),(1887,6161744002556537618502),(1888,950363987329343638),(1889,38385793101724776877252637),(1890,1139534415078768836),(1891,8523224525002509721750),(1892,6604456828933901819924),(1893,9371954918370355814558),(1894,8449437548707872800916),(1895,2150190453584401461496005454520324),(1896,9408663734191356371094),(1897,4611978786491785977888),(1898,2576128490155799620174094440783916),(1899,71637415128354257066598598),(1900,119860996194508),(1901,1144046262788145329),(1902,9371954918371362455710),(1903,262463237744553761983627837444),(1904,1071983720276615337),(1905,139103322153156),(1906,5963320608758734235036160794886150),(1907,959366236768223379),(1908,5192928266292396986428873294233760),(1909,633883637721715641268915421344),(1910,6789194545579406041221),(1911,9445872506202622533789),(1912,37783211921944217926385709),(1913,131957436235919),(1914,8892402627796626940069),(1915,262460819745340580137078677510),(1916,123159933731020),(1917,77380587593335931865243849),(1918,292187098568775816061720510486),(1919,12027849154241111842822),(1920,2398355985748245864477),(1921,4611978786491785797661),(1922,1148550411634647241),(1923,38387748668267423387263023),(1924,3837174991453258285073),(1925,1004372544080191591),(1926,4611978786491785805853),(1927,68723839320093),(1928,14899667091),(1929,5192923329947888899567644306800796),(1930,35062575263357854942568468),(1931,8560118009301034123397),(1932,4612194982366664163364),(1933,17047535735),(1934,116558701961237),(1935,32039965719552235623956508),(1936,67102983947979283514835076),(1937,9445800424966601416864),(1938,38387896309805347112812623),(1939,9002857885317668872356),(1940,9408699767386824523935),(1941,7674750867053080649861),(1942,8117526773515532419205),(1943,139103322153093),(1944,5963320608758734235036160794886167),(1945,59243416400319521383055493),(1946,3800308533151081504799),(1947,4612208495363965329461),(1948,4538421492678432038948),(1952,855785096552554662),(1953,292768064398032927),(1954,4280113054993776877613),(1955,1035949974180446408),(1958,123709353795741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2697164,get4 s2697164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2697164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cee1d383b1107d 0x223279ecf390f89 0x6ac193488d8312 0x1bb43fd4f3f835e) (w 0xb9c350823c9e93 0x3d3e1d484429e97 0x10bc55683cd150d 0xf241ec8ee8950f)) (q (w 0x9721e4c8091cf2 0x55c0a88093024a 0x73479343d987a2 0x109c12e4e798f22) (w 0x14cc3fa4427885a 0x3d4637684209dd3 0x1f5c3a5829b15e5 0x1e3436b85511df6))) (q (q (w 0x7400c801e9ea7 0x20147324f558026 0x3a3600c8e8c9eaf 0x972705c0191c15) (w 0xc047634f59882a 0xf445ef825c9d8f 0x3d6e0fe834697bf 0x3d760d58d0f1259)) (q (w 0x2a2a7afc3f302e5 0x2f263c683d71792 0x234434f8a71047d 0x106c7ac48d1839a) (w 0x8f434e81de9eb3 0x9842234f61846e 0x3d9637b87e89ec7 0x2a4e5498b9f1dc1)))) (q (q (q (w 0x1bf63f486fd0881 0x2e7e40585490c4d 0x972585c8111615 0x1c8a58ec427163a) (w 0x77c11c4f678dee 0x151438c4f699e2e 0x3db66a5846c9ed7 0x3bac5d682cd1725)) (q (w 0x192c0d180409dd7 0x153c24684ce8347 0xc046f68b2e9edf 0x3d2e03f8f4a9ee3) (w 0x2f5a7b9c7030ce1 0x18aa5ebc25d1626 0x2e7a7bac80b0ac2 0x4bc0b64f778bfa))) (q (q (w 0x5b63778bae825f 0x323a5d7c6df04b9 0x2d22647c699096a 0x127c3244b2d965a) (w 0x8447764b498c9a 0x3de66728f669ddb 0x1934324803d093d 0x3dee3ae87e8893f)) (q (w 0x1bce37981ed0cb9 0x7222ac6c508a9 0x38ea7bec5c50baa 0xa343f44e3b8eb2) (w 0x3e0638887fc9eff 0x30fa740c5d71d01 0x6647754c3f9b0a 0x3bae3858cfe9b0b))))) (q (q (q (q (w 0x3e0e369848b0c95 0x3d9a7c2c5a90bc1 0x3bcc3fe4f678566 0x124c3254f8782e6) (w 0x11fa7c4c69f039e 0xa541084f8b9736 0x3e3e11f823b1f1b 0x2b7a424c2891091)) (q (w 0x10b41a74adf8312 0x3e462aa862a885b 0x36127c9c5510e95 0x49c0a74d8586fe) (w 0xf260cc83c89f2b 0x70a76fc1ef1dbd 0x3e5e18b83190762 0xb3e16c82cf04b9))) (q (q (w 0x11e2158c2b10889 0x3af223cc2f506a6 0xfd46f84ebd8d32 0x175c1e88a509be3) (w 0x3e662028ac294a3 0x11a2124c2670491 0xdfc17286d91eb2 0x3e7614b8a969f37)) (q (w 0x3e7e31781b90c75 0x1fe4165c2cb0831 0x1fdc29b8c889f43 0xdb442d4c898f5e) (w 0xd1c4108e2e90b7 0xeee1dd89b49f47 0x26d618982451341 0x13427d2c7010ce9)))) (q (q (q (w 0x1ec43ec4fa78946 0x3eae38087489f53 0x1fac37b86f51c75 0x193271dc7ad0fda) (w 0x1d2a7d6c49303aa 0x352c2458ccb0a8a 0x3ebe32486470f62 0xd1a6efc7891bbd)) (q (w 0x29c411e4fb1860e 0x1db47d74ab19562 0x1b443c4861f122a 0x27bc34389e69f5f) (w 0x3ed614d87149f67 0x3d627d7c69b1f5d 0x156c4b24fb7997a 0x4c00c887892cb))) (q (q (w 0x10745a24fb9803a 0xdfc0fa8f68968b 0x27ec34089f49ed3 0x3ef648a8d4a9f77) (w 0x3eaa256c4ad1f49 0x1dc6474fa58a8a 0x1bfc3808cbe991f 0x3efe36c825c9f57)) (q (w 0x1d0a730c7011cc1 0x19fc6814fc1852a 0x3f0e38487409a07 0x3ca27e0c2a11f81) (w 0x354c12e442b8856 0x52a794c76d0f66 0x1c545a1414b82ee 0x2ec14c82ec9687)))))) (q (q (q (q (q (w 0x2c79d42998186 0x2ebe3d98bae9f8b 0x3f1e36e85df0fa9 0x2dca62acc5511b1) (w 0x65c0604fc98a12 0x1f645d787da9f97 0x32245a14baf87a2 0x3f267e487d49687)) (q (w 0x3cea216c2030859 0x175c5d74fcd8566 0x4fe378813e975f 0x27218ac1b50629) (w 0x18046d6409d8a2e 0x31661808c589b5b 0x3e0a763c37d1d8d 0x1a542564f838d36))) (q (q (w 0x35264008d48895b 0x24625cac8091729 0x1e5c52f49199016 0x2c1e3be8b069f9f) (w 0x36d2209c78d0825 0x1e7c23c4db5831e 0x3eb63c88fac88f3 0x39824b2c80b12c9)) (q (w 0x1e247e34e618d2a 0x32b63058cac9f8f 0x247267dc78719f5 0xd8479a491d8d0a) (w 0x8861aa82209e6b 0x2d92605c7a11815 0xe047b84b658f0a 0x23461c088d09ee3)))) (q (q (q (w 0x2f5a5e0c7831781 0x6645854bd7879a 0x37d63c28df49617 0x4ba79bc7851e6d) (w 0x1e84379412f802a 0x2f561bf8bd48de7 0x3bc25d7c789175d 0x1e4c6d34ef18f0a)) (q (w 0x31a61968c689b4f 0x33e2783c79f1e0d 0xc046284cf986b6 0x39ce1c08e7298a3) (w 0x1152543c37d150d 0x20347cd44558d5a 0xcee3ce833a9f37 0x20a209fc6af027d))) (q (q (w 0x259464348299e7e 0x3f463be87c4990f 0x14fa6bbc1ed1aed 0x19fc7cf453f86ee) (w 0x2dde1a98b769f3f 0x2aa273ac7971ce9 0x11dc4ef4aa986b6 0x1e341f18a7e88ef)) (q (w 0x17746ac832493bf 0x29fe1f180ef0f1a 0x35da6acc1951ce5 0x1e1c7cf4d778f42) (w 0x11de68984769ce7 0x3e7e1f185d717e5 0x1f643ed87b31f7d 0x1d227e9c3d11f7f))))) (q (q (q (q (w 0xd3a7eac5450e12 0x9ac3914fd78ee2 0x109c6018b1c84d7 0x153c2a180129807) (w 0x32c66588a629fb3 0xc627edc12702dd 0x69c2674fdd836e 0x18342198f809fbf)) (q (w 0xa5c2d487fa8867 0x1a6c7a987430bc2 0x1c1c4958e090da2 0x1ffc3d7861f15e6) (w 0x3d4e0c786269257 0xf9c5a183930869 0x250c33e894487cf 0x1a344f74435992e))) (q (q (w 0x1c1c3a04b439282 0x24ac30f855b15e6 0x24ae36887af0ffe 0x305a64bc5f30c49) (w 0x1dd41a44c178a86 0x27fc33e8a089f03 0x257c33e89609fc3 0x29b653689e89fc7)) (q (w 0x1e345798ca504b9 0x3f9600e88de994b 0x6400e80130905 0x31966328fba9fcf) (w 0x3eee3b687670fb1 0x3fa646186871195 0x3fae49486871235 0x2582549c2a51525)))) (q (q (q (w 0x367a7f6c9670d02 0x1a044e54fef8be2 0x6e44da4ff193a2 0x39c2b88a9a936b) (w 0x238c5a28c1c9fe7 0x2d160c181791136 0x2d1c7fac03b0b09 0xb542364ff78936)) (q (w 0xd2a7e9c3dd1fa6 0x230a7fcc1af035a 0x26844ff4ffb9342 0xab61568d509ffb) (w 0x35462218fcd0889 0x1a2c4d04fcd80e6 0x400605381729fff 0x174c76c50038bfa))) (q (q (w 0x121c31e50058b86 0x18c43488ae0a00f 0x11ac7ce8470a013 0x3c5c13b81de9f3b) (w 0xa5c12e500b8472 0xb947cd874aa01b 0x404615e8072a01f 0x404e2e785d7117d)) (q (w 0x111a549ca931dc1 0x1282770c4432022 0x1dbc70250118a0a 0x3cea65ac6d7196a) (w 0x9067e68ee10482 0xc5a702c307069d 0x39c49d4ee185ee 0x2d360738b4c9f9b))))))) (q (q (q (q (q (q (w 0xc4a80ac54b1db1 0x3c527b1c3b11ec6 0x65c72c4f158f0e 0x6400e847c9cb3) (w 0x405e24d849509e6 0x341c00e84810b15 0x341e27980190026 0xf7440781991f39)) (q (w 0x4066566801c9f3b 0x2ea80dc2f51a8d 0x128480ec0390066 0xf660c583d8a03f) (w 0x408620581e315f9 0x408e282852f0031 0x6e44d488510625 0x2216420888490a3))) (q (q (w 0x3d62812c4a11d89 0x409e234874b0db2 0x123c34d8eb51cf9 0x160a75ac78b0da2) (w 0x40a63c585c70ade 0xd646a2c2f51a89 0x40b61a082a8a057 0x40be172838108d1)) (q (w 0x40c61c081c50645 0x10e26eacdd50c9d 0x162a21cc24b049e 0x4c00c848101e6) (w 0x1b7480b84f3003a 0x1db430f50338f16 0x279c73989e8a06b 0x7407950379282)))) (q (q (q (w 0x269624289a4a073 0x155468380132071 0x29cc3158861125e 0x173c3c583dd08b2) (w 0x40e63b785829a0f 0x399281dc5370e8d 0x30b47df503d8be2 0x1a842a290269f7f)) (q (w 0x151426a502785ca 0x171c2ec8ef8a07f 0x410e2118e68a083 0x6bc1eb83810645) (w 0xddc4a950458356 0x3934812504786e2 0x410a812c5cf0f16 0x12ec33b47118e22))) (q (q (w 0x1882102c70f040a 0x1c543fd44bb8a86 0x410e06480f28e1f 0xf5c81886e71c89) (w 0x1e2c2e78b730ee2 0x40c62a7862096e7 0x1f6436b876f2049 0x173c3c58d071c8a)) (q (w 0x412622c862a9a0f 0x3592825c7d91f92 0x40942c189112092 0x1e2c683904b0ede) (w 0x1dbc76249118b9e 0x412638c87469a0f 0x39143ec86431a0d 0x3b12683c5cf0f16))))) (q (q (q (q (w 0x1e2c80b90331382 0x13cc24049c18b9e 0x1dbc7e380192067 0x27047628ff304ae) (w 0x3baa4e0c5cf202e 0x13fc2434eeb8bf6 0x340c10a88f49f8f 0x1a547d2504b8efe)) (q (w 0x41362448ef89f4b 0x1db41ed83d70b4d 0x413e3688e090636 0x414671086ef2095) (w 0x1f62691c7a31a45 0x23ea81cc78b2072 0x78419d4d979b2e 0x414e0c288c08677))) (q (q (w 0x348e5bc8d231c41 0x111c22182bd1be1 0x336c62081569be3 0x17741238e909883) (w 0x1ab435788a2a0ab 0x1a7c24784d09147 0x3edc406902e89a3 0x7346874fb787ae)) (q (w 0x2ac420a8fb0a0af 0x173c3c58cb49563 0x75e01b81d6996b 0x1c92599c56f1665) (w 0x348e3778d231d06 0x3a0e26b80570999 0x3c027d8c10d069d 0x15440094f018766)))) (q (q (q (w 0x65c41250598a8a 0x416e23d89b8904b 0x3c027f7c5fb1fdd 0xe94624505d880a) (w 0x151e2a384cea0bf 0xca25a0c4151681 0x61464a4c85990a 0x3ec61038fb0a0c3)) (q (w 0x3d025b8c3a516e1 0x193a7a0c1fd06fa 0x210a831c1d50936 0x38ea164c2c91046) (w 0x359437348439572 0x38ee2fb85969573 0x2772832cb8d0ede 0x6e467a50679e5e))) (q (q (w 0x1a643394cf593ee 0x17dc6b550698962 0x27744f589cd20d7 0x196a836ca131402) (w 0x19f4210506f8d0a 0x12446b1878f13ee 0x372c25584a510ca 0x27342b68b611c76)) (q (w 0x17dc788879913ba 0x25f4357892313d6 0x301a4fbd06d1426 0x15b42cb4c0781e2) (w 0x3b067608598a0db 0x344e3cb85e71a25 0x30c2838d06d13b9 0x1da42cb4c318e02)))))) (q (q (q (q (q (w 0x280425889cca0e7 0x26541bf894720de 0x1e5c35886af080a 0x1abc53746b1894a) (w 0x41b408888eb0d62 0x1ac650789dd16c2 0x3b40cc82c70b09 0x249c4b183bf118e)) (q (w 0x10144ca89dd074a 0x44c2c988eb10ca 0xfcc76085b90222 0x1ab43e187210fd2) (w 0x1df43cb86af0d66 0x41c43588f11141e 0x2192163c97d13ee 0x164e089810b20ce))) (q (q (w 0x25f42c98b6113b9 0x101476942c7858e 0xb1a358c17f0b27 0xd22163c9f71a26) (w 0xb1c4f547218222 0x231e2968f2a858f 0x4fa09ec1e30279 0x1a2439141e3837a)) (q (w 0x323419c46898d7e 0xbd406f80e3027a 0x1e7c524494786ae 0x309c1e38d4a93ef) (w 0x370a1e3cbff176a 0x5040984a0f9002 0x29260af80d1072e 0x1394275892f0ac5)))) (q (q (q (w 0x156c4868fc8925f 0x15bc2e187b1125e 0x57c759492f8f16 0x2ed670385c30c4a) (w 0x9725ffccdf097d 0x12fc3388d53035a 0x3acc2cb8cdf022a 0x1f6c36c87370e56)) (q (w 0x381c09681411f76 0x188431284eb0ae6 0x170c3d88acd176a 0x11a41a08670825b) (w 0x105439d87370e56 0x4540988fbb0fb6 0x3acc66f80d11492 0x13ac2b98e071e8e))) (q (q (w 0x18940cc8bb50c42 0x1b9c2b0819d0b86 0x1f643ed824f0f12 0x3acc0688a490262) (w 0x188431287b109ca 0x1cde7038bb50b86 0x1cdc0cb812d0ac5 0x188431284e509d6)) (q (w 0x3c444ba412d8b86 0x2a2c4ad80e1174e 0x50445f8131033a 0x2ed431285b7072e) (w 0x1884096855d125e 0x1ec42e187d9074a 0x292475941418ae6 0x1ec43b485b70c4a))))) (q (q (q (q (w 0x3aca1cbc5c30282 0x263239bc13101a2 0x93c39b819911da 0xe5c3ed86bd0dce) (w 0x1da43c485b718c6 0x24bc44d89e10282 0x2ed4096855b0aba 0x139431286210a7a)) (q (w 0x1de2096c5c30f62 0x25b20a0c1af0362 0x223a1cbc37706ca 0xd3a39bc18902fe) (w 0xf6c3ed47d980c6 0x4b2497c6d911db 0x2ed64078a498bde 0x112c229900b0fb5))) (q (q (w 0x1dac34c81fd068e 0x3ec08f4c278f12 0x3b062f88bf69a27 0xcae5ea837b0655) (w 0x3ef41778821068d 0x203c0e98f5908d2 0x3074687830107ae 0x3d1e3de8f5d06f6)) (q (w 0x173c30a8f110d75 0x3d1c1958f9f0d82 0x203c3de8f5d06f6 0x6e4345821a8657) (w 0x24fc4ec895b00e2 0x34bc6f04f479136 0x8347a38ee31c8a 0xd2c12583db03c2)))) (q (q (q (w 0x184c407810b139e 0xc2400a800f0656 0x38c48024f47983a 0x1b643ed89c50c2a) (w 0x360459e844b1eb2 0x31dc10d89e103c2 0x276434580710372 0x1e2c53c889b127e)) (q (w 0x3074309880f0ed2 0x22fc070811e9f3f 0x1c463b89e11616 0x1a2c0dc8c1d1136) (w 0x3ec08888e302fa 0x3d627e4cc1d1136 0xd343b8844b1af6 0x27840f08d810696))) (q (q (w 0x1a2c7e48c770436 0x27644ad80710372 0x184c407889b127e 0x35ee7cf8c1d0656) (w 0x15b479780f30255 0x35ec2e78f9d1f93 0x35ee1958f471f3e 0x6646b2886109e5)) (q (w 0x3b8c7e485cf07ba 0x3d1e407801b1226 0x35746a68b8b08f9 0x3b8c79789111d2a) (w 0x24465da880f0ada 0x145c76c85f5173d 0x2d40cc8157048e 0x36c07088bf07ba)))))))) (q (q (q (q (q (q (q (w 0x2764345880f136a 0x226c038811e848f 0x18a407d81770336 0x27144dac5431482) (w 0x404c80280e10bea 0x244449f895b048e 0x3d1c309880f1af6 0x26d2123cbb50656)) (q (w 0x404c80280e10bea 0x11643ed4911901e 0x118c76c8bb30dba 0x24465da880f1222) (w 0x1f6c61e83db03ad 0x153c24586dd0a32 0x17d425d41d7901e 0x203c0eb8ed90977))) (q (q (w 0x2d146898a4083af 0x75c809900501c2 0x244460e889b00e2 0x256c49f8613176a) (w 0x2ed41958f47138a 0x3c445f341d7848e 0x3cbc4e085f520da 0x91c0eb89118ada)) (q (w 0x2ed4407832b1e8e 0x415c7a3891083af 0x91e0eb8bb5101e 0xf5c7db8d6516e5) (w 0xcae40787bd1eba 0x17d42258d650039 0xc240858f110692 0x3d1c6c28bd51f92)))) (q (q (q (w 0x203c1238ee30656 0x91e0eb837f176a 0x1dbc3b48e170fad 0x318c75e859713b6) (w 0x409c03e84ab007e 0x3b6424e84a30bea 0x2ed440784851aca 0xcae4ec837f1226)) (q (w 0x133c6e5807d09d1 0x17d478885430956 0x309c71089da893b 0x11a415582cd152e) (w 0x3e6c37189e11eb2 0x3b6480287db0d7a 0x2ed419589c5093a 0x2794489880f17aa))) (q (q (w 0xdfc4ad87811d6e 0x401436e87da8657 0x3c4443d49119db2 0x271424e84931b96) (w 0x2ed419589110bea 0xd1a195c80f1226 0x112c61681f51d92 0x1e04070832b074a)) (q (w 0x361445f895b06e2 0xdfc407891317aa 0x1aec08589ce8657 0x36141958301197a) (w 0x75c1bf82471226 0x198c31941d7901e 0x8f2123c5970ef2 0x1fa2195cf170106))))) (q (q (q (q (w 0x17d4718444b85e2 0x198e576821c893b 0x372c7888db70901 0x17d42a184ab093a) (w 0x24462078f648d77 0x212a4dac5f51bfd 0x367c71b847d1a9a 0x2a5e00c801d0026)) (q (w 0x2bb62cb87730ced 0x12fa5a2c7730b2d 0x3b8a5b9c52b0032 0x6400e84f308fa) (w 0x2e7e2ab8dd11db2 0x4525dac5f5026d 0x29742cb8be78bf2 0x29247628ed8983b))) (q (q (w 0x11f42748c27901e 0x256c6549012987b 0x173c0eb89750b9e 0x190c3eb83d7074a) (w 0x38cc26784d50946 0x173c8398e9d1953 0x364c00c84bb0bea 0x203c5248d4d187a)) (q (w 0x32f60ca8114987b 0x5c27989b51482 0x12ec2fa8ca89af7 0x15b42408d930032) (w 0x353461e876f0ed2 0x203c52481d71af6 0x25d44fb88e2987b 0xf5c4f28ca992b6)))) (q (q (q (w 0x75c02984cf1aca 0x2ecc0ca854f1d2a 0x1f526bdc4b3101e 0x32a2546cc93151a) (w 0x18745d9819503ae 0x203c2e98e951926 0x3a546bd89e50966 0x34444fb893a9af7)) (q (w 0x22ec44488df0356 0x66407a8d7b09c6 0x174c74a8bb3032a 0x30f60eb880f187a) (w 0x4526bdc01d0026 0x3ade61e8e31801a 0x1f22654c5cf1951 0x2cca3e3c7c70e9e))) (q (q (w 0x12dc33747c98b92 0x42c23e4b338e16 0x29c421b4ebd8226 0xd341a58297060e) (w 0x10de1bb8644852f 0x2062328c5f70ca1 0x3b263ed87dd0f5e 0x160a78bc19b0181)) (q (w 0x3ee47aed0170b9a 0xef418a4f9b8f1e 0x1e8c7018598862b 0x2fc45a34e038ede) (w 0x16f476a4bf183aa 0x8627cec3c30b76 0x3e767ce82bb04ce 0x86427c826710d5)))))) (q (q (q (q (q (w 0xb041e142198e4e 0x86415d886b0b7a 0xc2408580d88433 0x1ddc2cb42bb8aea) (w 0x11fc24085968787 0xffc328888889f3 0x21fc3674f9f87e6 0xc1c6a546cf9082)) (q (w 0x409e717846f2017 0x11aa82bc1c7046d 0x2d9a833c1991726 0x6c4339506f8312) (w 0x41d62589071835a 0x12a483bc83d1075 0x24dc710851d04c2 0x6c40d686768953))) (q (q (w 0x41e61da84408a3b 0x41ee2b6878b0281 0x128206bc55701ad 0x140478f507da02e) (w 0x42063d7907aa0ff 0x33fa433c8670bd9 0xffc73a50838bee 0x1a2616086889ceb)) (q (w 0x1f1a28ec4b10a39 0x121431b85850b72 0x1ebc3ff861e8c6f 0x421637c88668c3f) (w 0x376a754c5d51d51 0x376e0b985350a72 0x6c40d5869b15c1 0x422625f906ca10f)))) (q (q (q (w 0x13ca845c52b097d 0x18a42e085cd0a86 0x17345d8508d8c4a 0x17ec2f884f31763) (w 0x365a846c809211a 0x423e47d83d70f1a 0x302c32e85231a29 0x345637c879903d2)) (q (w 0x2da60d881ab16d1 0x234a848c6490dd2 0xffc20288bb1a76 0x5c00881af0036) (w 0x4242849c3f3035a 0x42460d881ab049a 0x425647d8d9d0651 0x196a84bc4071a85))) (q (q (w 0x240a6f1c65d1bc6 0xd441bb8371211e 0x426e42d89c2a133 0x1f5284ec5f716c1) (w 0x13cc64986dd0ba6 0x17e42fa8115097e 0x427e52480170036 0x422c850c195176d)) (q (w 0x428e2cc8597022a 0x4252852c5070c49 0x6bc1d283b50772 0x40e284ac1ab002e) (w 0x2ae62e78e451572 0x24c281cd099088d 0x3d42e790811a46 0x6bc81c83a50652))))) (q (q (q (q (w 0x6143c689170356 0x6c0088681003e 0x152c3104d23802e 0x29242479017213e) (w 0x3d42e78ee31572 0x6c12683291e4e 0x1e340d58011035e 0x24c484984429e4f)) (q (w 0xe9484c909fa102 0xdf47cf88baa14f 0x3e7e07a83270886 0x23dc79383a5214e) (w 0x348c16282c11126 0x6ac0d7871b0ca6 0x61484c878d122e 0x4400d8017003e))) (q (q (w 0x426484f89129a47 0x6c008801f030a 0x12dc3394f27802e 0x2ae45248d07202e) (w 0xe9419480f51dc6 0x1c6c691891f1e4e 0x6b40d581af049a 0x443c689170362)) (q (w 0x30f443c4ab98036 0xca407a90811a0f 0x6bc55c89031722 0x1ef448b82530356) (w 0x5c00d80110f1a 0x2e4674d88789573 0x173c00b801b0022 0x35ac43c4d23922e)))) (q (q (q (w 0x301453d891f0bce 0x33bc3ee87a32126 0x3d42e78ee31a46 0x6bc126871b0652) (w 0x2004498878d0356 0x245c55c880f1106 0x936008801b002e 0xb0447b907b1f3d)) (q (w 0x9341d287cb2072 0x203c4419099030a 0x6ac0d7878d1572 0x6c00b801f122e) (w 0x42447f5424d8022 0x2e4448d47cb8cf2 0x1df43e28a310b72 0x2ae600b801b0022))) (q (q (w 0xe9449681410f46 0x93448987930ada 0x33be2e086249723 0x17bc8444d238bde) (w 0x1e443e54f2789d6 0x1e4c07a47cb9fd6 0x4400d8d970642 0x307207ac30d0356)) (q (w 0x1af45834c1d8962 0x102c7ce8e9b1baa 0x345455c891b0716 0x6bc3d289391872) (w 0x248c48481b10356 0xd443c9843b061a 0x7a412687cb125a 0x21ec2b68c1d120e))))))) (q (q (q (q (q (q (w 0x22ec1c0886d121e 0x1c6c48b80f506f6 0x6c00b80111722 0x304c65e908c9273) (w 0xdec2b689391262 0x245c07a887b121e 0x5c00d80111722 0x21c42428e0e81eb)) (q (w 0x6c0088e9b0b06 0x13ca49cc56d002e 0x298449c85c1093a 0x1e4c43c856d122e) (w 0x24b41dc871b0f96 0x7c07a8883049a 0x244c008801b002e 0x9362f38a2681eb))) (q (q (w 0x247c487906911ed 0x6c40d686810d1a 0x245c7a689128363 0x2c5454440f581ea) (w 0x1f2e3be87a507fe 0x24e62e685c109e5 0x196c27e87a703c5 0x37d42328d270c76)) (q (w 0x21c435f862f1e6e 0x241c49c87991d36 0xed44878d6b093a 0x24ec3c089091106) (w 0x12942b681b101ea 0x24b448b85f720da 0x6c00889132102 0x107c3fd41e3802e)))) (q (q (q (w 0x65438a81151213 0x6c8468d6b093a 0x2d842b68253002e 0x242255cc8090bee) (w 0x17dc25f90a30a66 0x2ae443c49099012 0x6c00889130e36 0x78e48b81e3002e)) (q (w 0x179c2fc8a2711bd 0x241c66788709573 0x14f44878d6b1d36 0x22bc43d85d11b6a) (w 0x27dc46985f91956 0x3d449d81e31262 0x6c00889170362 0x341c4964b15802e))) (q (q (w 0x440f18917162a 0x21e258ac0170036 0x5043dd85c1121a 0x4400d856d0f1e) (w 0xd3a0a0c259002e 0x244a12cc111083a 0x245c0eb81e30282 0x6c00b8b151176)) (q (w 0x13c25441418022 0x30e44c48b97081e 0x1c5c28e89070dde 0x237c49182531cce) (w 0x11940d781ad04b2 0x6645a585b90d7e 0x21c451883bf115e 0x6c43c087970282))))) (q (q (q (q (w 0x1c6c0f189310f4a 0x75c49680f51276 0x5c0088b151176 0x4443c89170036) (w 0x241a0a0c0170036 0x424c1c48a931872 0x22ec0888ad3069e 0x16cc3e5891b11a6)) (q (w 0x6bc3d283b51462 0x24c43cb8883035a 0x411c49d81e30e36 0x6c008814101ea) (w 0x4443c41af802e 0x2c5a0d8c0170036 0x157403f81971cce 0x22bc44988f70bae))) (q (q (w 0x3c0462b82ab0582 0x5640bf8437080a 0x24c4441891704a6 0x3d4823893b03c6) (w 0x5c00d80110282 0x94e0d881af125a 0x12a645785d707e1 0x224c1d9855d0326)) (q (w 0x220c48b853f0886 0x50407a90471276 0x24b400b801b0022 0x94c46981b1035e) (w 0x6142ae84a881eb 0x14fc07a889302ee 0x6c412988d32126 0x50444181af125a)))) (q (q (q (w 0x5c48b81e31262 0xfc207ac01b0022 0x44460141418aba 0x11f4771887a835f) (w 0x17dc27c41e381ea 0x12a607a84f884a7 0x12a42fc817f11bd 0x138c27484ef1df2)) (q (w 0x3d412944a981ea 0xc043c68d7884a7 0x13bc1298ef88a3b 0x22be07a84e309d2) (w 0x165c2cd8be71df1 0x3ee42ae8e4891ef 0xb04449886d1df2 0x13bc1ff8445058a))) (q (q (w 0x138c274847f08fa 0x22bc44484a901ea 0x10145ec44a986ee 0x3b8c46f88871247) (w 0x3be443d85e70222 0x12a445d85970b36 0x13a423f847d09de 0x222407a848109c6)) (q (w 0x309c44344a9915e 0x2c563c785889527 0x1c5a58bc69110f1 0x2e46339866f0542) (w 0x138c277848111ed 0x23de07a847f09d2 0xbdc157806b00dd 0x3c54581821b05f2)))))) (q (q (q (q (q (w 0x22b443d406f8372 0x16e410c85bb1eaa 0x1afc5a58a311e4a 0x103c61388870f4a) (w 0x328446f8ef90812 0x11f423988651276 0x13bc2548cb90902 0x21b41bc81e109c6)) (q (w 0x21c433c88f703fa 0x13a43f08b91162e 0x1c6c24180f508fe 0x184430742198f2e) (w 0x35ac2c28111099e 0x36c033887b1a5e 0x8640dc806f0436 0x11cc43286a906f2))) (q (q (w 0x21c433c847d09de 0x13a43f08b91162e 0x1c6c24180f508fe 0x23dc0fe886d03c2) (w 0x3f3c549860e80df 0x165c2cd85e70222 0x12a465c848108fa 0x19dc37684e309de)) (q (w 0x11fc27487e100de 0x21e210cc48301ea 0x13a43f08b910d32 0x1c6c24180f508fe) (w 0xe940c88466855f 0x32dc63c8c7701c2 0xabc43683850372 0x138c27784a91972)))) (q (q (q (w 0x19dc76d867907e6 0x2c5c438830d00de 0x11fc27487e11722 0xbd438d848301ea) (w 0x22ec20688df06ae 0xdec1a341918432 0xabc3548c1d0602 0x1bc0c8893b1df2)) (q (w 0x120c38d8b91162e 0x12a465c848108fe 0x3d427184ef09d2 0x3f3a037c3f30fc2) (w 0x309c44385970bce 0x32e4240847f08fa 0x138c27784e90952 0x1bc48386ef01ea))) (q (q (w 0x6462f384f880df 0x138c274806f1df1 0x2d2a037c0f509de 0x1e4c2c142198f4a) (w 0x2f642f38596855f 0x1bc07a848108fe 0x13a477c81e3110e 0x1be07a84ef09c6)) (q (w 0x1be03788af1111 0x2d941de81bd1e71 0x1d747e841e38f0e 0x11ce1df80e119aa) (w 0xebc1e08f7910d5 0x337a254c5bd0b76 0x17bc66f46118bea 0x1de42da801c8d53))))) (q (q (q (q (w 0x2d8a432c631096e 0x4b2456cee70ae2 0x90c57748af9002 0x3f3a47bc4cd0487) (w 0x1f0a483c51f0dea 0x24ee42084550782 0x85e4088561042d 0xf0415c8c750f85)) (q (w 0x2cdc02f8bda8573 0x28c2549c30106f6 0x1e945838f250952 0xfe468044a98d7e) (w 0x2d4463c43f98c5e 0xafc0c0844695df 0x2c5e25b8c309607 0x39da5a5c03f1fe9))) (q (q (w 0xb4c5c94b51891e 0x2d465a88e7c85a7 0x2afa5cbc6031d65 0xb0483c4abf8f0a) (w 0x300e3ae8a3097cf 0x222260ec7851b65 0x972613c109021e 0x2962618c9cf060e)) (q (w 0x127465f4c7581c2 0x31de2b68a610b82 0x279474d878f13e6 0x17042e68b72996f) (w 0x405a5b9c6250c52 0x37342cd85a90a62 0x14dc2ce4cbd8ada 0x32dc4ea4ccf8a66)))) (q (q (q (w 0x176c2e48012996f 0x2e1625b8b8499ab 0x2d2c2e685c10025 0x15b453089d49a03) (w 0x12841574d078f26 0x341c65f8e510b82 0x27cc5c28d0103ba 0x121462d4d078ada)) (q (w 0x316e4ff856d055e 0x1e4c62d8c7713a9 0x27fc3bf81b303ba 0x316e6838a09129e) (w 0x9dc3a2909b1431 0x14ac29986a504da 0x12744b581d9077e 0x17d43c988cf20e6))) (q (q (w 0x34042c48a1b0ba2 0xfc01d8f2f1696 0x253c4ff856d18b6 0x28220ecc9f31a0e) (w 0x32dc0ec4c5b955e 0x17bc2cc41d993ca 0x12244ea4c778ada 0x166c2cc85311996)) (q (w 0x2aba298cc770ada 0x27ca683ca091fc2 0x117446745318a62 0x77c63a824f04e6) (w 0x15ec272851112d6 0x6cc6b984a10f26 0x31d4467445d807e 0x6cc6fd815582aa))))))))) (q (q (q (q (q (q (q (q (w 0x309c4988ebd130a 0x337c4444511807e 0x14440aa80d10b62 0x77c127827304ea) (w 0x6cc3c9857b12d6 0xfc4988ebd130a 0x35ac68341558ada 0x9ce4ff877f0b52)) (q (w 0x27fc3bf81b31a0d 0x1354111867484eb 0x35ac34c852d0a6e 0x9cc6a68ccb04ea) (w 0x117424481550b0e 0x14c475e8c27130a 0x12142b681b31262 0x17bc6a64155807e))) (q (q (w 0x24c44ea89f30912 0x12140d98c5a84e7 0x9d665b89ff0efe 0x24c46e682730b35) (w 0x3f8413a42738ada 0xfc4f28cb704e6 0x28645e08a1a84e7 0x1ec424e8cca84eb)) (q (w 0x312c37382750fba 0x6cc4ea89f30912 0x160424289ff0ada 0x19d213ac1550afa) (w 0x3f8411e84d50e66 0x9d433c89d518be 0x25ac0e2831d063e 0x18402f805309da)))) (q (q (q (w 0x3af406489851112 0xfc0aa80db04e6 0x76465b89e51262 0x16a40648e9e82ab) (w 0x88c65f888920d2 0x15142a8803100a6 0x12c46b584cd09a6 0x275462f8fe11a5e)) (q (w 0x156c4f942238cf2 0x2b2477a4273899a 0x1e4c6de42758496 0x131c13a81df063f) (w 0x1dc44482730962 0x9ce350856d0062 0x1a841398ebb13e5 0x279465b81d902aa))) (q (q (w 0x1e2c78c8a1a84e7 0xec5a585890b72 0x9d650c856d0366 0x22243b38b890b11) (w 0x134c29680771722 0x12c46b58699112a 0x36cc50d445d8ada 0x27ca276ca190efe)) (q (w 0x117450484ed1dc6 0x27fc0d9827304ea 0x32dc0ec81550446 0x14c11e415593ca) (w 0x1a5c25e81ff0b36 0x5560aa89d483b3 0x532111c5cd1f21 0xc4a139c0c901a2))))) (q (q (q (q (w 0x4e213ac0e1077e 0x15c418f41398b5a 0x38c1d6813c863f 0x296457b831501be) (w 0xbd41b2877d0672 0x11762e88eaa827b 0x3aca0c3c3b9030d 0x12c442544ed8bde)) (q (w 0x14c62e485868a23 0x2bc22bdc4851981 0x124c7c484d70a9e 0x15c407485868afb) (w 0x98418947338f26 0xd4c523489584c6 0x604397435385ea 0x291e4028d0a9263))) (q (q (w 0x161c726904318ed 0x2bc62b9878f0b82 0x3ca62dc6db1f25 0x173479685851712) (w 0x13ac2f14c5f8912 0x14b42b24c7589c2 0x353425580128acb 0x3fb46b5895898ef)) (q (w 0x17046f24cb78e36 0x13942ea80989997 0xa9e15380b28133 0x9725c1cb830fed) (w 0x5943144d07854a 0x353663b859a9a2b 0x15b474a8b610c06 0x42427c4d978222)))) (q (q (q (w 0x3ca6d9cdcd021e 0x410c6b94dbd801a 0x15242aa8de49ae7 0x1d2413d8d069bab) (w 0x189a683c3930e96 0x4445b04bd397a6 0x1c62707c9511bf7 0x24723a0c74105aa)) (q (w 0x98449b491d80e2 0x24de3bf86c31c42 0x2582724c4bd1c51 0x399e25284b11312) (w 0x3a7e3fb8fb508d1 0x1d2a755d00b08d1 0xb4c16e47418e82 0x1dbc3fc42d3975a))) (q (q (w 0x384e2a88e1285bb 0x3ef2702c4151c09 0x379277ac2d5185a 0x2e142888e510912) (w 0x29846654f198ada 0x3f8c3c78e9b1cb6 0x3792665c56d1e32 0x256278cc78f1eba)) (q (w 0x16bc3bc4ccb9996 0x33606480cd0b32 0x16ac65e80d30ef1 0x15b406685870b12) (w 0x3c62066c6310f1e 0x317465b8b850bde 0x257466589671fda 0x3c0664c5d8ada)))))) (q (q (q (q (q (w 0x32de088859e819b 0x1282153c539054d 0x161c28284cb0f1e 0x6340b744cb8b0a) (w 0x39446f24cbd8222 0x201c7324ccb8a86 0x3d762068a6e9e73 0x14ac7bcc0a30fbd)) (q (w 0xffc6c34f898a5e 0x30a63178c289f23 0x379a7c9c7390fb9 0x30b47d74de7809a) (w 0x31744ad4f9d901a 0x25746118a489f3f 0x3bd64068ef49f6b 0x3e82165c2cb1911))) (q (q (w 0x173c4ad4c899006 0x129432d4fa192ba 0x159c3af85971f7b 0x1a4415086728ebf) (w 0x1c4c38b84b10c62 0x25744d8895a9fa3 0x3f862b6895a9363 0x257c73385e70b2e)) (q (w 0x34bc4ad4e679362 0x101446b81111fc7 0xe227f5ce670fda 0x13c1a68ef70426) (w 0x23d432d893703c2 0x235c0888feb12c2 0xfcc20284030eb2 0xcb43f687e71a2e)))) (q (q (q (w 0x26c44af8f9f12c6 0x24de73387970876 0x399c49b823312a1 0x1fbc07d8fe28467) (w 0x31344a8823318a6 0x36a462947ef8e36 0x1fbc2f3871b0466 0xccc0f08aec926f)) (q (w 0x1fbc2f3893701f6 0x1bb44a88c4d07fe 0x1c6c1198c530962 0x24cc0fe8aec8fdf) (w 0x44446b84370582 0x8cc62984b10dda 0x16742f387ef0e36 0x8cc62984b10bce))) (q (q (w 0x3f8c62949338e36 0x8aa49bc71b0466 0x210c01082bd0582 0x235c0378405086e) (w 0x24dc088810b0226 0x1bdc3f789331a2e 0x258c4aa87970466 0x26c4639895f1f3e)) (q (w 0x1fbe2fb895c8467 0x256c4ae856d1475 0x8cc4b5871b1362 0x210e2fb8a0e8467) (w 0x32a2499ce9512b5 0x26d425d896b032a 0x29244998de51966 0x8cc4a981d7101e))))) (q (q (q (q (w 0x3b2a119c95d1fc2 0x3d443a4493789c2 0x283e3d68ba09363 0x24cc6f28fa10975) (w 0x25741198c231f6a 0x1c143038cf08467 0x28ee3478b169267 0x6ba58bcdd50c41)) (q (w 0x1e465d418b8316 0x308e25e859a835f 0x3136184810b0695 0x134603b84af09a1) (w 0x25a2552c56d1549 0x35744a88233144e 0x179c552810f11ae 0x2a962b6895919be))) (q (q (w 0x2a944b58e3b12b9 0x2a962b689590966 0x2892629cfbd0b39 0x3b47e64ca9880a) (w 0x33c62e68de49977 0x345e2d4895d0bea 0x37946d4c48912b1 0x345c2c285ef0bea)) (q (w 0x12744ac4d1792ba 0x15b44ae85c11bca 0x16dc06884ee9bab 0x399e2b68c770922) (w 0x41cc2cc8cdf12b2 0x37542c385850eca 0x345e68b856d11f6 0x36a668b8da90b09)))) (q (q (q (w 0x36a46eac5cd12b9 0x78447e4d179a2e 0x2544765c34f1b53 0x235c5ec83f3081a) (w 0x12942cc85e70bf2 0x317c4b4876b12c2 0x8cc5308a5d0a9e 0x13844ae8f1912be)) (q (w 0x4ec4ac84e50ada 0x3e7e5528cba92a3 0x345c4a88fa19166 0x3ed6408822292a3) (w 0x15547dec4a912cd 0x3f363cb896312aa 0x12944b08ba10841 0x35c42dd83af0782))) (q (q (w 0x256458387c318be 0x146435e84a912ce 0xbc4b487a51f9a 0x410c7e4803d006a) (w 0x257c6398f9f1166 0x15b44b189551e32 0x13d4270879718ba 0x25440648dd509ca)) (q (w 0x2cc21d7c95d1a2e 0x546de43c18b92 0x160c06585b692a3 0x17bc2fa8de48197) (w 0x410c01e8f2a9663 0x256463b8a410a86 0x257468b88fb1bca 0x410a62fc13b075e))))))) (q (q (q (q (q (q (w 0x259a639c59d1e5a 0x383a6dec9611312 0x312422188d707fe 0x20444a990470772) (w 0x5dc63984a51b7a 0x2cc468b86230c42 0x2bc44af85c1075e 0x257462f8e510276)) (q (w 0x3ef21d7c23312d2 0x8cc4b483af0ab6 0x1e5c62e896312aa 0x4ec62f8af112be) (w 0x345c7d0895912ba 0x235e2e48f94875f 0x89a578c7650b6d 0x1ed46e042278efa))) (q (q (w 0x332c2ad8de51663 0x188429589590a9e 0x25ac2fb880920da 0x12247334c5f875e) (w 0x32ec2c385850eca 0x23ec5b08aa50b2e 0x107c08a4c738ada 0x201c68c4ccb884a)) (q (w 0x122465d85849a2f 0x2572552c959154a 0x25aa65dc5b918be 0x2baa3f7c3af0fde) (w 0x1ebc3fc8d8b054a 0x25a411989589a33 0x161c06482529b17 0x15b46098cdf1c9a)))) (q (q (q (w 0xebc4b5896712ba 0x2c5a129c5b90fde 0x16e41d7896b100a 0x94c4ae8b178fde) (w 0x16e4552425389ca 0x36f60cb8622954b 0x25843cc86f10841 0x256442a8d6b1072)) (q (w 0x16148218021090e 0x259c35f8d27090a 0x304c8368b17094a 0x22cc63385bb12ba) (w 0x25ac2b6896312aa 0x139427a8c5d075e 0x254c6c585b90fde 0x94c3c7895f1976))) (q (q (w 0x31cc4ac4253954a 0x1ff24aac5b90fde 0x1e6422183f31ea2 0x25844af87b518ce) (w 0x35ac74d8c7712d2 0x41b425289590466 0x94c4aa88b3030a 0x254c3f78c5d208e)) (q (w 0x25ac47d85b91976 0x1bb45944253875e 0x319c21087c50886 0x25ac74d8c7312be) (w 0x25a43be8253075e 0x35ac4b087990466 0x1704678423398ba 0x254c0c2823284a7))))) (q (q (q (q (w 0x94c6398c5f1166 0x32cc2cb84a512ba 0x8ce1d7896b0ada 0x254c4ae825318bd) (w 0x15b4659823306ee 0x8ce4ac83af12d6 0x94e28585150c45 0xffc37782f11b0d)) (q (w 0xa9438b450b8f42 0x1fbe1ff88688e2f 0x21a62488ebd1a5d 0x324017805310f5) (w 0xe4c137900c9167 0x254e2ba81148727 0x25562fb859717ea 0x5ac2cd84c91c21))) (q (q (w 0x129412d8d3a8993 0x4442cc859d0eee 0x96012848684b7 0x24624b80910a31) (w 0xfde20083f71045 0x388a200c4b51365 0x144c37485ab1cc2 0x2d6c32381d30b16)) (q (w 0x123c804857101d2 0x10047d688870f22 0x15dc56b44b58c62 0x1a4425a89e28aef) (w 0xc941a08826896b 0x12d45a448278602 0x12d63c8863103a6 0x80c5d182a5069d)))) (q (q (q (w 0x1ba4730801c92b3 0xe74085834e92bf 0x18c418085750ef2 0x143c4af49638f22) (w 0xc7424f864d0c92 0x209c07480c91442 0xe643dc839d12c6 0x15d43bc8b630f66)) (q (w 0x1e441808631049e 0x26341dc88be904f 0x1e8c3be87c312bf 0x3a406784b50ef2) (w 0x9ec1948ca301ca 0x74c59c86490d7a 0xc04318820304ba 0x209c00d800f0f22))) (q (q (w 0x192436a8716896b 0x1de412e831d0fe6 0x33c4ac834f0696 0x6c3c883010192) (w 0x19c43398533104e 0xca225ac631096a 0x1e440e9864904f6 0x974085895892c7)) (q (w 0x6c41384b512c6 0x11f225ac3010c62 0x193401e849f0802 0xc0431881d312c6) (w 0x3892413c4b50f22 0x2d1c23e49598f22 0x1bc44549638c9a 0x1e444b181d512cf)))))) (q (q (q (q (q (w 0x444425860e92d3 0x25a427784e9141a 0x123c83a8d2f1ad6 0x18c42008fad0962) (w 0x75443c4a0d896a 0x1e4431884b512c6 0x6c650681b1141a 0x1ba24b1c4bd1365)) (q (w 0x192400983cf0e02 0xf469484990652 0xf63c8863108fa 0x1e8c3cb81910fcd) (w 0x120444587791f56 0x19340ea806f09c6 0x209c12e8ae3007a 0x19bc83882030dda))) (q (q (w 0x12d43c883010ce6 0xf631889630362 0x80c7b987cf0dd1 0x2b8c2b9825d0ef2) (w 0x127c24c83290026 0x11fc0ea864d0c92 0x12d43c88301104e 0x12c431889630362)) (q (w 0x38fa0c8c03d096e 0x64400881ab16d2 0x258c0d8803d0962 0x24a201ec7910c62) (w 0x2ab43dd419181ea 0x13941ce86e10dba 0x6c62b98b088357 0x193a1cec5571f95)))) (q (q (q (w 0x12663c881d50932 0xf424fc6911389 0x184083847e896b 0x7540e98427069e) (w 0x144c00941078602 0x1e445ab90630b56 0x176c08381348b57 0x12540d5858b0c9e)) (q (w 0x22b41a788650b6a 0x16ac23f810b1dce 0x12dc2b68da10ef2 0x18c433484b5097a) (w 0x1a3c0c887910602 0x6ae5c58107807a 0xca43e6851311b9 0x1e445ab81d520c6))) (q (q (w 0x14dc3f88716896b 0x81c2cf8677069e 0x3c425a45ab8226 0x12d40d58966896b) (w 0x18c42b687790b56 0xf434787910602 0xf841944107820e 0x2e020d5c79103a6)) (q (w 0x17643ee44b58f6e 0x2cbc0e98ca28b57 0x22aa334c7911eb2 0x44c5fe46e182fe) (w 0x1fc61d28c948e03 0xc0459a8c471051 0xf4083849e904f 0x3940758966807b))))) (q (q (q (q (w 0x25044de89ee820f 0x1e3c80b8646893f 0x160c2e489509053 0xd3a432c56f0b12) (w 0x168c573486390c6 0x1fa4143871f0a52 0x335c3cb844114f6 0x1e946fa85010f7a)) (q (w 0x1c7e3be83b5147a 0x222e2e085cd1d19 0x135a456c2bf030d 0x2ed24d9c4890aa2) (w 0x1b8c4764a0d8336 0x23b63ae8adc8dc7 0x1f0c37e85011101 0x1e943cb877d17a2))) (q (q (w 0x1df43d287c50b46 0x1bf65378bd90a52 0x15b46658c13122d 0x106448980170036) (w 0x188465989388833 0x17dc2ad88050ada 0x3d449489171226 0xed43c988fa81eb)) (q (w 0x65c6984881a12a 0x3d607a890e91f7 0x110a494c78f1c79 0xdfc6f64117822e) (w 0x20242fb870e94f7 0x1c3e53d841f1c3e 0x1e8c3ac8bcf0ff9 0x110413287c294f7)))) (q (q (q (w 0x4940b84441876e 0x5c68438190824b 0x4012552c78d2089 0x173c8204ad78b9e) (w 0x1c46404871095bb 0x37ea540c7931501 0x17c44574ae78bf2 0x2c260c99002915f)) (q (w 0x396258bc5cd2061 0x2a947db4b298bae 0x2ce60788bf0954b 0x11925a4c7b51d81) (w 0x1e7c50144658f0a 0x1aa62b986a89407 0x384a0a0c1930281 0x15b458a4b5b8d36))) (q (q (w 0x2d8e3cf9096962b 0xf025b4c6071f11 0x1e2c2d543c18ade 0x19a620d86688b57) (w 0x3ffa5c0c80d1f5d 0x20347df4ba386de 0x2fc61aa9020979f 0x376a5fec37320dd)) (q (w 0x152c5cf4c5d8c1a 0x1b3e35686ce973f 0x26218ac7850629 0xe4c6834099801e) (w 0x319e20e8cbc98bf 0x12d2639c6071ef1 0x1abc44244b58eda 0x328e1258f68910b)))))))) (q (q (q (q (q (q (q (w 0x40aa495c69b1255 0x20348274cbb8f42 0xf1e40883c6997b 0x426a54bc4f3152d) (w 0x1e1479e4ccb8426 0x2263ce808899af 0x3bf2413cf3f104d 0x20348074cf18f42)) (q (w 0x34c64068fd29a0f 0x2bba14bcff9052d 0x1e846f34aef8f06 0x1d563aa875e9b17) (w 0x310238fc36b0e3d 0x1f42be475f81de 0x12a634384a88afb 0xfaa3e5c7970f95))) (q (q (w 0x19f447343e787ce 0xdfc7ad43eb91d2 0x1ed481e4c419eb2 0x17cc7a94dd5900a) (w 0x2ab461a4ddb8b8a 0x3d607a8aac9bcb 0x19c26f3cc1f148d 0x37b63b68b13052a)) (q (w 0x48c6fdc01312cd 0x9a457b4e0f824e 0x38463be83bd044e 0x115449d85bf160d) (w 0x21cc26f87a50efa 0x122c54b44df9072 0x194c2888a3b1ca2 0x33044f445bf8e36)))) (q (q (q (w 0x168c3e2487393ce 0x3f646d947a78f4e 0x24ee72890a10bf2 0x17dc40090731a31) (w 0xd5c3c283169983 0x1c540224e1385ea 0x55a70fc24f04aa 0xd1a712c5d707c6)) (q (w 0x3a3a71ec37b1eb2 0x124c3264e3f8f0a 0xe2c19b4e598d22 0x1a4452d4e67871a) (w 0x6e457b4a5b8c62 0x3a3e2fb8cde9d1b 0x3b062e085cd1f71 0x3ab2773c80b1c89))) (q (q (w 0x42945db4ead81ce 0x12244e54f198bf2 0x3cae4ed8ee31c6e 0x17bc311855d1395) (w 0x3cae2eb81971e56 0x188a51bca3711d1 0x175c795854b0bea 0xb1421b4f2b832e)) (q (w 0x2a8c0cc8a051326 0x2a8e79588a1158a 0x3a742cb854f097d 0x2b163b784e10c42) (w 0x3cf61b581811891 0xf741f1899312c2 0x17e44748aa3074a 0x175c3d78a09158a))))) (q (q (q (q (w 0x264a79fcf2b1142 0x2a8c1d283dd1e7a 0x17e42fb88e91412 0x2b1c4b08f2b1142) (w 0x10dc50449619e7e 0x281442182c51547 0x6642aa88e91326 0x258431286211d02)) (q (w 0x3cac45085d709c2 0x38dc25d89ca92c3 0x25862eb8a4912c2 0x281416288011545) (w 0x258440789931016 0x25ea551cf2b1142 0x1674088853f07fe 0x2bec3118e370a56))) (q (q (w 0x175c55188e9031e 0x202c5028f2b1142 0x203c4c988011412 0x17bc71b4ac792c2) (w 0x23a2563cac70bea 0x200450485f9086e 0x264c4058a05058a 0x3cac4508961101e)) (q (w 0x63c75489ca92c3 0x2b1c4b08aa311d2 0x148c2928fce92c3 0x2a8e1ac8e108a4b) (w 0x3e045558e8704b9 0x2b1e089834e9557 0x2aae1a483071555 0x38de14482910cc1)))) (q (q (q (w 0x18a2677c5f319dd 0x2f0c1064e8196d2 0x2e6e2ca8b9b0696 0x1fba5e1cbff20e5) (w 0x2c4a3f7c189058a 0x7a42854bff8e1a 0x14346dc450b8d06 0x1a0c60a4e87899a)) (q (w 0x273c1258b9a982b 0x174472a4b9b8b36 0x2c5624d8b149e57 0x3cf64f18a4513a5) (w 0xbec06283911939 0x363441688231036 0x2abc686802704d2 0x3aa463b40278c5e))) (q (q (w 0x49c2e285b6818b 0x15bc2e0890c8723 0x6a603e81a89037 0x8fa555c76b1555) (w 0x30bc4104d8d839e 0x2e0c5e382ee9043 0x107c237846b04de 0xbbe4038d0a84df)) (q (w 0x2e0e67c84a51b8d 0x31225e3c4051261 0x1d946cc4cf986be 0x3666180834a9a17) (w 0x1dbc3bb8c851d21 0xf8c3c6858715b2 0x1352642c0ef0bba 0x19f46864f3f895e)))))) (q (q (q (q (q (w 0x10346684d0d8efe 0x2ac60fe8ab09ea3 0x10547ac8a7120ad 0x9f428b86ea9ea7) (w 0x1b2c7a2822684fb 0x3d6e4028a4e8a2f 0x31fa0c3c2c5030d 0x125c2c248399072)) (q (w 0x31fe6048e2e892f 0x2f0a5ddc18f1775 0x1f46d24bc38ed2 0x39dc0188ae09b4b) (w 0x1e0c35c4ae18ee6 0x20440ca8a728d73 0x2d560498b5494e7 0x1ff27b4c8091691))) (q (q (w 0x256a336c59f0cda 0x182c5b043af875e 0x17dc1194f798222 0x25741d7896b12b6) (w 0xebe4068f6c8467 0x327a05fc095017d 0x256e20e81111556 0x9ba4aec07d1b19)) (q (w 0x9be40483c905a6 0x41943b884ab0e1d 0x1a5c17742d3971a 0x1a145c142ef85ca) (w 0x34721e4c3ff03d2 0x1c3e2588695168a 0x36f24b5c0550421 0x60462b4aab8ba2)))) (q (q (q (w 0x13ac598418187fa 0x17629a805c9663 0x352a29ac4f318ed 0xf5c3c68ef51732) (w 0xc6c5f94b8385ca 0x2aee4058aba8637 0x8ca5ccc3bf174d 0x148c32d4bf3965e)) (q (w 0x156c34a8de698af 0x362c081800a993f 0x20c441182fb066e 0x98401581c1105a) (w 0x40e317863b0c72 0x2c8231cc3d70465 0x23b46c3483189fa 0x34ca476c3ff03d2))) (q (q (w 0x184400c4b2181d2 0x1a3c4ac46118d52 0x103479a468f8c62 0x34ce3da87f892b3) (w 0x2b0235bc6ff0d6d 0x1f246e84ac19016 0xe6412e4d879b6a 0x2d7e2e48b5e9b1b)) (q (w 0x134a6dec0fb1471 0x308c4b34dd190d2 0x5b60b68b789bcf 0x8ca77ac5cd092d) (w 0x393444143ed87da 0x11c27b6c7930e66 0x367a7c0c3d71706 0x2cc26ffcfef1bfe))))) (q (q (q (q (w 0x1c46754f898c02 0x3b4073896680e3 0x290e0768a4299d7 0x9945f88d7500e1) (w 0x884746821b0d5a 0x1e740dc867f1ce6 0x6e413a407183d2 0x99649e885b0443)) (q (w 0x19fe3a58f6b0e85 0x259a356c0ff1975 0x23bc5a687439d4e 0x27dc0cc8f2b0ba2) (w 0x2e9c1d283bf1196 0x367a6bac9e113de 0x29242e78e950976 0x359c6f44e8d901e))) (q (q (w 0x37c07181191c22 0x1e6c4dc8a0b1aea 0x3a3450b8f0705ea 0x28141ac89ef13c2) (w 0x6cc40941199432 0xe462f983909027 0x33526b3c10916c1 0x359c4b38e551b56)) (q (w 0xa4a6b3c56d14ce 0xa2c37d81ed1aee 0x2dac1494d758816 0x102c14586fb03da) (w 0x46608c89d08517 0x2c5c149ccb31b3d 0x27842fb856d1f12 0x2a126bbc9ef1cae)))) (q (q (q (w 0x2b363da8601159a 0x4664e88d770231 0x4f63cd81b90279 0x17dc6bbcd6b13c1) (w 0x6642e886249c23 0x274470889ee9ed7 0x17e44774e118232 0x35de50c8d7713ee)) (q (w 0xcdc73382890491 0x35dc4f742498672 0x4664e881191c22 0x16126bbc5b915dd) (w 0x1efe2dc87bf134a 0x28e419c82891dbd 0x269617a83590f36 0x23ba708c6011d65))) (q (q (w 0x2ec46ff4f95944e 0xa3a6ffc9ef1cae 0x338c116428f8b9a 0x1b2420687e90fd6) (w 0x1e9468688ef0d96 0x290450c8a050212 0x31ac6cf8dff170a 0x16e42e0848513f6)) (q (w 0x2ad45308a171196 0x3d340748733063e 0x1e6c4dc87931d1a 0x2782635c9e10aea) (w 0x8cc63589671b46 0x9a635c9d10232 0x121435381ed03d2 0x2fec5b689fb18ca))))))) (q (q (q (q (q (q (w 0x1e6c4dc8a0b01b6 0x1e4c07f877d06ca 0x140a013ca050466 0x20c43648b250116) (w 0x20fc5d0800b0b7a 0x17a446889fb0a2e 0x195c17d894b00ce 0x289c3f481ed0caa)) (q (w 0x327419b8f35023e 0x26e45058191103a 0x3fc3be83650f36 0x22e3d2840d02f2) (w 0x1e4c2b68a610c21 0x464635823313c2 0x12bc26641ed93a2 0x29842e08292895f))) (q (q (w 0x3a3c4b342938f26 0xa4e52282930e66 0x281401381ef0d4d 0x36c2c386151ad6) (w 0x8cc3c980ff06ca 0x5dc034811e804f 0x35ac0458a048a07 0x66446585870c2a)) (q (w 0x3a3450b85030f26 0x3fc2b682931432 0x66c452819511de 0x18444b3408b86ca) (w 0x9c04580e90a07 0xa4c50c8e8d142e 0x1e4c2b68a4514c2 0x27840ca88ef0466)))) (q (q (q (w 0x9e4e8811903da 0x27ba045c63111ed 0xdec1194027804e 0x18c02a84ce8233) (w 0xd3c6d489fa80c7 0x2f642e683f31d36 0x129463b8a19140a 0x427452e84ed0bce)) (q (w 0xc240858f111716 0x7b62b68a170322 0xbc25886a309ad 0x153c2e68ef51e5a) (w 0x8844fd42938922 0x232c6d18233142e 0x29846cf46559e56 0x259c32a881b0f1e))) (q (q (w 0x15b424e8d5d03da 0x42c4b341ed83ae 0x7b44f046558226 0x30441a441ed9302) (w 0x12cc4b383091e22 0xb4c32a8a1918d2 0x252c1bf81d7142e 0x8dc68089e08caf)) (q (w 0x3d4c1a3830714e2 0x129425588fd03c2 0x234603e837f0322 0x367c2fa906d13c1) (w 0x23de03e8b871ede 0x23da2bec69f0af9 0x15f44fd8a0511a2 0x2ac22bec1d706fe))))) (q (q (q (q (w 0x15f4468c37f0d32 0x7b44a5865700fa 0x2a7c78841ed9302 0x2864492896707e6) (w 0x285c169865514fa 0x2782169c30103ae 0xdc411982d318b2 0x27bc0f683510c26)) (q (w 0x9e4e880271302 0x25746d281a90dd5 0x6a617286a11c8e 0x156c40883510c26) (w 0x75c1bf81a883db 0x37920d4c55b1022 0x208461842d38bee 0x15f67ac8cc5069a))) (q (q (w 0x30bc1f783951c5d 0xfbe7558fa2872b 0x1af479e822713c9 0xe546eb86150a32) (w 0xb477a83ef074a 0x12347b78695005e 0x16442ca80131b6e 0x6a42ad85f50bde)) (q (w 0x2c2c2be82d31eb2 0xb60eb88110022 0xe5232bc5130dd5 0x1d1c34a8c7f0602) (w 0x20440eb845b1c8e 0x12c46db46eb8ab6 0x1c643a448218d2a 0x179247bc55b0d76)))) (q (q (q (w 0x12ee2fa84bb20da 0x1c6456484e109d6 0x12ac2fa853a91fb 0x3cf458389e49297) (w 0x37242e082470f2a 0x13b431083430b72 0x252c00985730bde 0x23f43a386bd0db6)) (q (w 0x107c20d80ad11ee 0x66c22984151eb2 0x42840068bcb07de 0x75c0088b0b1022) (w 0x91e0d4855b1042 0x112413d88fd0e8d 0x20440eb8f590836 0x116c81343438ab6))) (q (q (w 0x92c47e444985aa 0x156c0eb87470dd6 0x293a375c81108de 0x204413d8657005a) (w 0x1124375402d83ae 0x112658588110686 0x2e343fd877118fd 0x3b32375c41f0bee)) (q (w 0xe540ea89bb005e 0xfbc224827b005a 0x1bac0088b0b03ae 0x20440d4855b1042) (w 0x23dc34d8246805b 0x105420d83431a96 0x204458586eb005a 0x156c41081a90022)))))) (w 0x5b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,157908631861047200754963323571790759903236),(3,77077913200372033191690400),(5,1823994134176776196),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,178125984538633),(19,16107708528),(20,342311506240749574),(22,72846082571944217397354629),(30,127008962437301),(34,77078245444448234050519202),(38,4353900032388126400519),(46,126457260597391),(49,936859236566360199),(50,1040424433326628999),(55,80273342496881),(56,21103847469929265442427937297250295849),(57,14905541226988472623148),(67,1035941177416278183),(68,4685981958661636407358),(69,5111771407403501718994231305486532),(72,71334740884036637108084869),(76,68009641239055924328562821),(78,130302598054029),(79,4422080338314117699579800034803847),(81,1153061708313116883),(85,68009715161149554038136982),(90,1139540463197888669),(92,1328620168083259436),(95,62871706577752443885592718),(98,557140121105095484698547978397),(101,340322912878049595222002457726033773895814),(102,8523427206779299446931),(106,1491011),(107,8302034744997187920017),(122,140200551833772),(123,116560313417877),(124,32989040255009),(129,5926295196960866559467151926958760108858182276768875392860191),(131,1080963426908545158),(139,2398355985748245798933),(140,106115288719412),(146,67102393593621030745907342),(149,1139534415078768788),(150,1153060607929073883),(151,68010157747890537482051728),(155,9445746397715132317841),(156,995397782834733202),(158,309517050082104427102773518358),(159,279808000370424893023302664236),(160,1013430875927601297),(165,860276043876368440),(170,17047003262),(181,14094557334),(182,38387748713329811161595974),(184,125908377215139),(192,4169256925424154566673),(195,4612194960923167006737),(197,67102135271651103913255057),(200,1966243),(208,8301940153461960220805),(209,5111761501465224958596606862622853),(210,77380661380308926490812592),(211,125359158239381),(212,72846082571944217330131077),(213,9335083925129450070164),(215,62870636635070971340005509),(216,1139544861311721650),(221,3837377661683498295301),(224,10773132750418941878276),(225,10773348923201055662084),(235,139103321989303),(236,72846303973400550218997895),(237,1026915284316102788),(238,1026919682362613892),(239,1026919682631049348),(241,4612194980714376503341),(243,4169256928723025199145),(245,3837386668882283233287),(246,76171218979785596040421433),(248,10846928735012546469894),(249,262474118076930293647676858374),(258,1040455772629491847),(260,819750800968704134),(261,14094229639),(262,1035923583082487942),(263,1035927981128999046),(264,1035927981531652230),(267,1085491220019945617),(268,572025879736918108),(272,4612140912779635007517),(273,9445818456958840709280),(275,69827377856572),(277,262460819671553603842240454660),(278,2576140873485828577022894038941727),(281,1474612),(288,1000293939306801604551535665184),(289,623995533130310267332200112324),(290,1153060607592603709),(292,168799662255817198137249762238712055562262),(294,1004372544281042975),(296,563013732344258651),(297,1013431975707672717),(299,1031445275242373253),(300,869295345343185055),(301,549702808171365005138026365031),(302,102266259734690),(306,7379454302947474055197),(309,4169459613796068098093),(311,5172608728159231565936791244767389),(313,6936696433976968110220),(314,562980743303954461),(318,138554371768461),(325,38387748668267423387238447),(327,1013427027905683604),(329,594280135930694778417898127493),(331,628929157296981013622405972118),(332,4868293345967529398097962876371080),(334,828762948898250902),(337,572025879736934494),(339,131402243891334),(342,4685765759487485222944),(343,990909030104334517),(344,2398355983548618637329),(348,20771662175344479269669931797312577544),(349,100615649919123),(355,876598),(356,277330607474187983474303238160),(357,77380661434350472751751330),(359,837766848812695697),(361,77380661380305076589265058),(366,1153061707239284926),(373,4686036006804967137335),(375,9408924972109620846761),(376,4538430527368699109414),(383,14646976032994075500562),(389,1040453573807431815),(391,37783433390990833404936269),(393,270246767524872212),(394,4611938249146934599721),(397,633901773564526864856119681192),(399,117111143178387),(400,846777897163456660),(405,574464631308591724591334948998),(409,279253966913847318),(413,6161784539901053427806),(425,4279937392065435312157),(456,9224385467181551575197),(457,105016045478050),(459,12886392889),(461,1139543210634780829),(462,68009641311112967805321352),(463,100067639189659),(464,531458844581601311),(471,626470504780333200254396809376),(477,157908631861047200754963323570142096556038),(480,9224371956382870790301),(481,14899790003),(482,3726535067654991224852),(483,596755108134178589692453453983),(484,67100068925513140927914025),(486,851279847053607069),(488,1139514621251829917),(492,626464157218677831915835392145),(498,2878011867357325082628),(499,42540468473846978284891310308854055068),(501,1035953269224841246),(502,77078282130749906077515828),(503,42540184495342543738174855434734993570),(504,1013430876397371551),(507,14352044306644888551455),(508,292185285143143903719154114592),(512,8560329705973458854023),(521,9335178533710127866013),(523,869299742987010207),(524,140200686117036),(528,4353927054535982620742),(531,860288145685758111),(533,1148522919883980959),(534,8523220018653901873302),(537,1148555357825917087),(538,126459139391593),(539,69823350833183),(540,1144019320927789214),(544,37783433390964441904250925),(549,38387748699819012279222310),(554,309519165997544756919495245870),(558,8449622212786611527828),(560,19608465858292478390265315173784240169),(561,8302025738900263674041),(562,68726724976693),(569,68725651185693),(571,123315119605163336223219774),(572,571992890495377430),(573,572019282063188035),(574,887298196832829572),(575,896305396087570564),(576,950348591616016516),(577,124804368744580),(579,178125984538628),(587,990909029768396933),(588,8707894651364148945029),(590,123709152682185),(591,72543814074887989879242817),(592,1026932878649892996),(593,1026937276964839556),(596,314474553264290113420328976413),(598,1085494517682479270),(599,8560226112736668975239),(602,77078282306397989200248994),(604,122059683520647),(605,5192920848324748526285360471785628),(607,1035941177416278150),(612,1049465171108610185),(613,66498779337650835523969156),(616,69218862422775455957721223),(621,1098995421161300116),(623,21104030014092484674631916113218715694),(625,923326993851793540),(627,34088551882774),(628,932334193106534532),(630,15101288598),(631,986377388634980484),(632,531454996156563478),(633,119860593524899),(635,292764215905869846),(636,999888187517091972),(641,8855450580759155458180),(645,4685981958109330333737),(648,1085494518890438852),(651,38388006981257641843245101),(654,9408979012556504359093),(655,508963938873499696),(658,69827377619015),(664,9002997513400737833108),(666,981897982156284103),(671,62126769553425),(672,1148557008301383839),(675,7637857378905661513864),(678,72845418376549429549342860),(690,8855446084306689687696),(693,218259098591250),(699,9003029042996780089491),(700,9445881507353287975057),(701,887265758219247657),(702,5192920838652087482667328964100246),(706,120960574849172),(710,1130537661654278292),(713,38388006751547669346517023),(723,604186074354943536044875022504),(725,9335178530960543686844),(729,571992890830946335),(735,1085494519159070921),(776,123709152657543),(777,1376313),(779,819750800968704151),(780,76473782561664169179316385),(782,9335178524913699397813),(783,1148557009375502524),(793,15436906723),(795,64380760693730304969900069),(796,139101174472756),(799,623995532539951397781544075412),(800,4280113054993441464356),(802,571992890562445343),(805,1062977070777794724),(808,140204712927422),(810,131953677492356),(811,1135037413527888044),(817,1182081070101911365284797995835879892749189124),(820,8449478085502700003490),(821,619043772936270750636192448662),(822,631424986422665531154534555798),(831,5192925804921273141655914646208686),(836,4612194985665198825513),(839,1085494519158710445),(851,4685725226540479012886),(852,15101288583),(853,5172583969358076896419974768468118),(854,463901001746030623),(856,4686035980413533855775),(858,440756830163169145189180882972),(859,77077913371531361771774111),(860,563017030409134125),(861,8560302673930334167202),(864,626466576952146184164456439976),(867,38387195054275478918782998),(870,13429788193594314162220),(871,37480722248663321169739820),(880,711654507393851420),(881,9445872497405053116589),(882,1135039063399366828),(883,1080994217999302828),(884,1135039063399170220),(885,633902377621630823296012837032),(889,4169432591651031146543),(894,21104030011616605038728964089338888248),(896,1040432681274720391),(903,1085498367583961289),(904,1148541613930717359),(905,1144046262788341966),(906,1080995317645164718),(907,1144046262788145343),(908,1144045712428351662),(910,4686036006805369921598),(911,38388006918186353922916405),(912,855785096552530079),(919,2398355983548215984145),(920,572025878461554743),(921,120960574726291),(923,86871082803233),(927,544758000333995134207485255813),(928,5192925804921273141655915116216513),(929,8855450575808333234308),(936,3318039),(938,999859597395943507),(939,69825297104947),(943,40546078805587566669428981001855697053),(979,563013731471810620),(980,563013732344012859),(982,572022030170808351),(989,1144052860663316666),(991,4320519713612203513501321710182441),(995,68726725247036),(996,1148538315798208669),(997,4686036006802416959543),(1004,7342659925882862485639),(1005,1153060608667254972),(1007,140201827098822),(1014,69826371108926),(1015,572019279445549073),(1016,6973378202357989711904),(1033,90719708962869),(1037,1031448024424554697),(1038,571987942692929567),(1039,1787965337157812228),(1040,1085494517749588101),(1041,1751958533056086060),(1042,8302034753246343700625),(1043,73751559374979633022943380),(1044,71335183677961896652873934),(1045,77380587633858429953376356),(1047,3252517),(1048,563017031415865413),(1050,3252519),(1051,1769972931565568044),(1052,32039854985043497856811012),(1053,1783483730447679532),(1054,3252551),(1055,1819512527466643500),(1056,1842030525603495980),(1057,9408979020254428274894),(1058,9261364524271848161428),(1059,3318085),(1060,311992928795602618697113722910),(1061,8892371098750475092164),(1063,544758000333995134207485255828),(1064,544757996422839463842226282537),(1065,5132053815797784654234915712122974),(1067,2150158270771006118243477641109550),(1068,3318087),(1069,11274756149),(1071,3318111),(1072,1153045214430617760),(1073,7084405508850257805462),(1074,9002997513399798497415),(1075,32040039506528530462162974),(1076,8523355139288583299234),(1077,262470492037476332793191841836),(1078,756685010740740136),(1079,67402300447969143364706342),(1080,1026900988382969956),(1081,8486529217771300364329),(1082,113260906021007),(1084,109960961769604),(1085,116558031536260),(1088,959356339216719933),(1089,864771401797632064),(1090,33854018585804027250196524),(1091,1134987379439861884),(1092,1143994578694602878),(1093,8302030245798761267240),(1094,702640711069343772),(1096,1148550411231920335),(1097,657604719426961424),(1098,252230719479586836),(1099,9445872477612233072813),(1105,131948576833616),(1110,4611978783192244264977),(1111,140204712927451),(1113,116558367203465),(1117,819735405523927094),(1123,67405252300894482151415941),(1124,106113676853276),(1128,8523301091694068703368),(1131,66196547657539709675143308),(1134,1135039063399170237),(1135,711649014467035166),(1142,38387453520367191903887401),(1146,60480052568102),(1147,348491351604542345845277850501624374870178),(1148,35737819201567),(1149,77077913344508114605678737),(1150,5192925808245929817050639100133532),(1152,8449437548707872874653),(1154,1135032458007085123),(1155,4686036006805034360880),(1156,5172583969359073119696191598248070),(1157,123155101302916),(1158,1031445275242807497),(1160,4686022498755535036447),(1162,9445872508951535780027),(1164,9335137996365679403184),(1166,463901001410486289),(1168,139102516387988),(1169,572025878461554719),(1170,855784546662424726),(1171,990909030104211589),(1172,9224412494277075681458),(1173,631425893485996649898248151202),(1175,9445872508950931841197),(1176,2398355983548215975953),(1177,140204713058511),(1179,1144037465621373086),(1180,1013431426489106595),(1181,77379775864518751024332959),(1187,65965332877622918834555750471885463573),(1188,8892371089404626256068),(1189,8781663603365007401102),(1192,98966516703367),(1193,950359587537739910),(1194,9408852896371895943302),(1195,8523251547150365327510),(1196,572013781216206879),(1197,596756317059998205421609566367),(1199,954868684588818493),(1200,1139537164662710374),(1201,1044962122311065735),(1202,9335137994716411928752),(1203,131951194325124),(1204,4868352778273971378819967776604294),(1205,1035927981531652233),(1207,14899961991),(1208,572019281996062758),(1215,70126220825214540153864254),(1220,572019281996062790),(1227,626473526762809314453939830934),(1232,32644834507256671550906388),(1234,17614360195764928077464281604348329988),(1236,31435797858561011640344617),(1238,1134992872366907445),(1240,42540184500298836850315801370118889542),(1241,8892375595753301155976),(1242,1153045213558153376),(1243,8892362091552025682056),(1245,8892362091551219843205),(1246,4169459613797343305769),(1247,292763116058705949),(1248,633901773121827541579848073396),(1249,37783101282014371540017193),(1255,7121271975400583823510),(1263,1139511872942481555),(1270,32947065759492297493610504),(1275,69822679785503),(1276,572019281391763503),(1281,69825297080375),(1286,1153045213558087825),(1287,21103888032272592409060712196186931231),(1288,139103053611036),(1290,9335137994714801275044),(1294,292766964819157021),(1295,828761848849604741),(1296,855785096552554646),(1297,8302030215556687446044),(1298,572025880072405054),(1299,572025878461472799),(1300,6383316631413488566420),(1301,35738154885151),(1302,292185285143004287182836121622),(1303,7564052382712138514580),(1304,563017031214735420),(1305,544759509646406076895413289100),(1306,1035923583082487951),(1307,569500175327154179865655574583),(1308,531458844581601302),(1309,132506655170767),(1310,572025879938170940),(1311,56826191963905616159858828),(1312,123708951306390),(1313,9002970490153102188677),(1314,959382182841196677),(1315,77077913376038260135559344),(1316,140754468741339),(1317,1067469668241768548),(1318,9408979022452780179644),(1319,9445818456959444811977),(1320,77078356151935922735431837),(1321,508967237945262128),(1322,9408668240539762811030),(1323,9408668240540568117398),(1324,30240126828564),(1325,127008962584742),(1326,127007687516310),(1327,572025880072536158),(1328,9003024534998502449353),(1329,9445881522748867313852),(1330,572022031244599355),(1331,122059280867463),(1332,572024229194113079),(1333,1148541613527711879),(1334,126459139850345),(1335,69827377872958),(1336,869296994543542434),(1337,8892344074403931758751),(1338,860223266714157088),(1339,9335178535359059820653),(1340,16980549684),(1341,631416522428849307759711936582),(1342,828762948696875143),(1343,1139527816062607517),(1344,959370087072440467),(1345,77380144655278989490192553),(1346,905332937381265540),(1347,631407152995754114171500994708),(1348,571992890830938160),(1349,9445872513898734166197),(1350,9445872506202152812694),(1351,134155184283796),(1352,855785096552300691),(1353,1148524020133961863),(1354,1153060607123431581),(1355,68010121061592715355881574),(1356,1026937826452086931),(1357,1139527817807241364),(1358,1044947826982305928),(1360,9445872508950931939516),(1361,572025875844210733),(1362,9335137974922383892649),(1363,959379434061930643),(1364,4685765758937796517920),(1365,8302034749398522765457),(1366,1148522920622260386),(1367,4280113056093489889316),(1368,70126220802706441380372616),(1369,631424986090556572836222460054),(1370,1031441426146295955),(1371,141304224686144),(1372,557140420679917463730643771447),(1373,76473450493253093336817872),(1374,950360688727212182),(1375,4611978783193049743396),(1376,9335137992517187403981),(1377,572019281996005438),(1378,77380513756812893629415629),(1379,855784546461073543),(1380,1144045712428294318),(1381,72846562326919316090921136),(1382,631415919036201982025327157380),(1383,9335137994716412084412),(1384,77078319244940828349309135),(1385,101166009729078),(1386,3726512549656854339604),(1387,139103322218702),(1388,959379434061930644),(1389,139103322153108),(1390,139103053717710),(1391,508942496047759377),(1392,4706086068968265568331064403099785),(1393,1099002568590713010),(1394,77380144655275140729553056),(1395,123709353812127),(1396,4685765759487552258079),(1397,1153061709319880926),(1398,1071983719806976166),(1399,37782658519624205864443945),(1400,9039904516195934159002),(1401,1139514621721690274),(1402,9002970490152766119957),(1403,4279914871868275204132),(1404,309520072839564499570345345060),(1405,139102919057565),(1406,4353710855362368151590),(1407,571992890495377446),(1408,262463237744594295481530769412),(1409,2398346976348961234961),(1410,1148541615004549255),(1411,69827377856604),(1412,8301967182756440096913),(1413,72846082535910472508784797),(1414,633898146676441616215547707565),(1415,9445818464106941382829),(1416,1148557007496159389),(1417,1148555905367113890),(1418,125908376780933),(1419,9445746397715535339721),(1420,1067421839351775324),(1421,633901471333153050184327233708),(1422,4503148070659668846165739286274198),(1423,1080989268317282413),(1424,9298118379386046562428),(1425,9002857885867559002276),(1427,292187098568775819360322641958),(1428,9335137992517186986129),(1429,1040441476292984872),(1430,309520072839564499570345607236),(1431,869298644079460514),(1432,9445881515601102094555),(1433,1148545463832297679),(1434,9002839869819446468756),(1435,1148524020133961878),(1436,8560320691626237665413),(1437,9408965508355296051359),(1438,1103486374659940518),(1439,1148548761561579679),(1440,9224241334949502181530),(1441,131956429095017),(1442,15235530950),(1443,8560320698775009263749),(1444,9445881507354026451127),(1445,120960574595205),(1446,66498779238544706425299091),(1447,62870636653085369849487502),(1448,574473397090807682966138028164),(1449,37783211921946417150992404),(1450,72845455256526777952116878),(1451,1031445275242299525),(1452,40545916528978670063807276312559001650),(1453,9445818459157327061168),(1454,959367336615452819),(1455,66196547783641049131622548),(1456,14899912854),(1457,69826370822199),(1458,563017031214342189),(1459,2398346976348961243153),(1460,140754602827983),(1461,571987942693019695),(1462,134154714382484),(1463,562985691307704349),(1464,851268844621643832),(1465,633894821650777291323883446432),(1466,9445818464106941358256),(1467,4279937392065435312148),(1468,572024230469492830),(1469,569521335144933125875760955528),(1470,596759340850327303037004316812),(1471,1044962122512515238),(1472,76473450452703651844030626),(1473,76473450290564718604460194),(1474,127008694223055),(1475,15101288646),(1476,13288775827),(1477,13289054355),(1478,1148555359034024119),(1479,109960826789897),(1480,76775645027646455489872070),(1481,869298643609600157),(1482,1148555359034024095),(1483,14698143894),(1484,562980193548083220),(1485,4726353622384087290125746814910614),(1486,5192920848324896149781944565596316),(1487,1139534415414304913),(1488,314470321470415540720478142508),(1489,486444288650321940),(1490,569516195697485668369336287366),(1491,32989040254996),(1492,1153061707239112827),(1493,544758000333995118814121066557),(1494,633883637574137181230851162269),(1495,77380587539285585618550941),(1496,9445746392767196111008),(1497,9445872500153832251552),(1498,1153045213557817489),(1499,1153045213624926367),(1500,1153054010859184288),(1501,9445746390018416697501),(1502,1153045214363123869),(1503,1026930679424852100),(1504,4612194982366663966756),(1505,1103508367442821320),(1506,141304359002176),(1507,4685765759487082487825),(1508,77380587498735597457416340),(1510,8523251547150365376687),(1511,76473561187221734990135458),(1512,69827377725500),(1513,633893310382759229058416877628),(1514,77380587377132908953485472),(1515,77075699505508196780597405),(1516,69827377741886),(1517,9408708773487305965734),(1518,846777897163235461),(1519,5131994375935777747448446611333268),(1520,126457259827241),(1521,16913170549),(1522,105014636109975),(1523,37783101119885884466307113),(1524,1080990368634232943),(1525,1044962122310688903),(1526,172883050618400208580021305873242714898470),(1527,1022420481855627428),(1528,4686004449718382747689),(1529,869298643609600052),(1530,140202833658006),(1531,9445881521098123124919),(1532,69827377520690),(1533,125908377215124),(1534,35738154770449),(1535,9408970012505484394658),(1536,68009493737162027396350088),(1537,563012082606768179),(1538,572024230469492798),(1539,8449568153646822473861),(1540,1076461478293684399),(1541,4058752127206894788649),(1542,9445818464105330507885),(1543,8560329696077853819015),(1545,140202833756310),(1546,4685981960860659482665),(1547,8302025738900263403679),(1548,828762948696850495),(1549,77075810226509984157679766),(1550,4612194981816908029988),(1551,9408924972108614082722),(1552,1080980468465541161),(1553,127007687098503),(1554,455617249381100922193300258951),(1555,1144001726661034110),(1556,563012082741321796),(1557,9408852893623251124383),(1558,1139516821281816738),(1559,1135011022027219100),(1561,4685896363877215756310),(1562,77380661380303427791585442),(1563,1135017067729657917),(1564,572025879736934462),(1565,131954817966121),(1566,76776124611450679657119876),(1567,77380661380303426583543967),(1568,69822587350213886613987490),(1569,3726535069854014447636),(1570,130857387729097),(1571,77075810226508334890238102),(1572,4685765761687112384543),(1573,8892344063958369771656),(1574,101167352037523),(1575,77380661380311127124476073),(1576,633902378470167539337812926622),(1577,67100917543319268211089506),(1578,9371765731442414837814),(1579,35667370430758769427996751),(1580,959367338091946117),(1581,77380144830927622167199917),(1582,9408771827179080376470),(1583,77380144830929270763659426),(1584,131956697792617),(1585,131956697890921),(1586,131956832239721),(1587,8191223664071108960410),(1590,9445818456959444811983),(1591,563007134804615245),(1592,900819991635959871),(1593,1153061708312993990),(1594,1135030266232430748),(1595,981896882443313314),(1596,3726512549656854413353),(1597,4612194960923167137824),(1598,9002857885867424759941),(1600,4624934140076169162931527503552660),(1601,4612172464368527310884),(1602,76473413554718502404137117),(1603,626470506219336877185846263984),(1604,77078356178959722744389794),(1605,77077913371520365246292130),(1606,1787965339640979460),(1607,69823878752916079658573959),(1608,7822234725107067043972),(1609,16845947030),(1610,4169256927623245013024),(1611,9445746396616425996447),(1612,801728155182334099),(1613,99516473909395),(1614,531458844648726547),(1615,77077913371531360362569890),(1616,106115154485407),(1617,574473094121401951567706710185),(1618,77380587498728999716487330),(1619,4169450606598088564777),(1620,4686036009553142226975),(1621,68723168157725),(1622,9408979020800895238303),(1623,1139527817807437981),(1624,77380661434362020106969276),(1625,140201827098825),(1626,9335137992516583399625),(1627,999914579286220959),(1628,981897982156210240),(1629,463901001746030614),(1630,626471413245774516029014679720),(1631,1144034165945630846),(1632,9408979012007419756706),(1633,77077913344492169539747999),(1634,869299193969549462),(1635,604183655986723406334272274580),(1636,62129588469840),(1637,4612194980714644938793),(1638,109411876782108),(1639,16040714390),(1640,4353710855362368127007),(1641,126457260343401),(1642,995412629462950021),(1643,4612100382582213353508),(1644,572025879736918076),(1645,4624934147632914851794182187778205),(1646,115462211100807),(1647,14899888263),(1648,563013731270230075),(1649,563013731270221853),(1650,572024230804594735),(1651,5192893616968061177324143782051902),(1652,73751559392992931148497044),(1653,1080981019094589574),(1654,127008492896457),(1655,9445746396066267529375),(1656,33249297426071185527193622),(1657,9408924967160811716770),(1658,8412237773999182356521),(1659,77077913330981370322133154),(1660,4685765761687045275679),(1661,3726494533608875917317),(1662,563013731270271035),(1663,1148557009174143198),(1665,4280131070491999150116),(1666,1139516820879220884),(1667,5132046386948180423032405717491874),(1668,7047187691703095410726),(1669,1130504673687797908),(1670,59380540940356),(1671,1139516820879220900),(1672,77380587498735597255950484),(1673,680074332206170120),(1674,77379554490082915784056983),(1675,9408924972110560370878),(1676,77380661434358720095813794),(1677,16443154556),(1678,1071984270166999241),(1679,1148550411634622665),(1680,1098999269653250196),(1681,1153045214363558048),(1682,4686035980413735206944),(1683,4612172464368527114300),(1684,108312969494662),(1685,4611978784842518364191),(1686,1026940575633997924),(1687,127007888842902),(1688,5132053817308941951305837886832797),(1689,1153061707239350462),(1690,9408924972110560436392),(1691,77380587593332631719485585),(1692,860257356004376670),(1693,855784546461073567),(1694,10067107911),(1695,6375923735),(1696,522476387627212868),(1697,572022031244574779),(1698,35667111960142564081082390),(1699,531460493849018399),(1700,1148557009375469775),(1701,1085473625552068770),(1702,8043726284222788550806),(1703,9224471041622993944754),(1704,1000289707807993887083500838944),(1705,8892375605650314944687),(1706,77378373745326066475860143),(1707,77378373745326066475860127),(1708,72846082535908822301819039),(1709,4219251282054889266484086431613062),(1710,115462211297415),(1711,1148548762098712766),(1712,7859249836836194402440),(1713,4949465080691734459407733284421783),(1714,1153060606586691772),(1715,8855437071609339568285),(1716,9445746396615218036881),(1717,127008492921033),(1718,14898749463),(1719,1044962121103253640),(1720,1085494517749588104),(1721,4949472508331970144657336870035588),(1722,314472437127551890268254257199),(1723,66797763674623240762204201),(1724,9408979022453182972082),(1725,628950012817080536095509782721),(1726,999914578212274322),(1727,8892344070555641061533),(1728,76473450290564718738555040),(1729,633902377326298265033976938658),(1730,77379554359464781218594973),(1731,77077322994619921527349381),(1732,122609774608414),(1733,31435871780643096209276935),(1734,1130507421997170850),(1735,3837386691973973729321),(1736,1148519072331612319),(1737,1013429776953188487),(1738,342311508388257798),(1739,9335011878530863874207),(1740,828762948898177174),(1741,8560329703774234132630),(1742,959366236432547868),(1744,7859209291242790887558),(1745,117111478722693),(1747,66498779337645340180627590),(1748,91816133959750),(1749,115462614098079),(1750,140202431004822),(1751,5132053807939250390002940544860292),(1752,1459208065340842005),(1753,1040453570586206340),(1754,1013427028106666141),(1755,1044949476249747589),(1756,70126110207823587592184006),(1757,2398328961401165709343),(1758,680108419080183861),(1759,4686022496006085025847),(1760,77380661420845722727334094),(1761,77380661434356521609445582),(1762,7674750867053080666247),(1763,8191246115541879283750),(1764,1144052860663341242),(1765,122059281064071),(1766,1040453570586132612),(1767,1148519072331636895),(1768,574474001553717500177336778888),(1769,66498484090639526938181777),(1770,1148550411634614491),(1772,1148541614132084886),(1773,9445746396065931976861),(1774,35665710007592961953751062),(1775,9335137996365948010660),(1776,1067478469435760772),(1777,98531808225646813721149518),(1779,8855477602353295802500),(1780,144296838723706291112892663817567299846148),(1781,4353900032388126875727),(1782,631425288912419899384035377314),(1783,17114554566),(1784,1000289707807993885983989227552),(1785,77380144799411770892746909),(1786,563017030878896181),(1787,1076486768202145926),(1788,563013732343971891),(1789,8855419053362740609158),(1790,4685765761687112572960),(1792,9445746389468392456351),(1793,137998776655934),(1794,869297544701984918),(1795,139103322202266),(1796,9445872513900143747292),(1797,981897982156128310),(1798,37783101295547711215902773),(1799,72543150154257864512987270),(1800,17114554518),(1801,562982942461566996),(1802,8744279165676485886020),(1803,8744279165676620128324),(1804,42540427933790804040315581583260950596),(1805,131404995559591),(1806,110511590006879),(1807,5172633491494854327308035040927906),(1808,572019282331623472),(1809,1135026966690889852),(1810,76472859940697968619978892),(1811,14295810198),(1812,117111277412487),(1813,14899536007),(1814,9445818456959444656288),(1816,819742003734659205),(1817,14899290247),(1818,134155184283844),(1819,4353900032386247680047),(1820,127008693805203),(1821,140202833756358),(1822,58337423119986236008480930),(1823,562980743304069149),(1824,1035925232349929606),(1825,569509848836932696514374058118),(1826,9445872506202488479932),(1827,77380144848956865694474416),(1828,127007888695431),(1829,9335151496718194344093),(1830,1098999269653364869),(1831,73751743860435318383739014),(1832,127008694296777),(1833,62129655554115),(1834,990909029500035205),(1835,141304358510704),(1836,73752998423703006441930885),(1837,1085493418573553865),(1838,1049465172316979241),(1839,562985691240456221),(1840,1085494518957596873),(1841,9408884439714182586569),(1842,9445881521099398504670),(1843,4353706353412075347990),(1844,9445881514501254799550),(1845,9445881516150522241214),(1846,8228180212511533465736),(1847,35061247097784547854753812),(1848,8449545644995674964101),(1849,486445391383273513),(1850,4685968426419123314710),(1851,70126147096801536703266948),(1852,1031427681043259561),(1853,77380661380308926557970608),(1854,1031441426750709908),(1855,8486502188486216974470),(1856,9445881507354227892384),(1857,1044949476249731207),(1858,9335137999112780685444),(1859,70126110248358183530209478),(1860,9445881514501254660255),(1861,4611978785392207241236),(1863,140202833756295),(1864,9335178530960543547549),(1865,140202028425417),(1866,139102516781257),(1867,8892375592454497796232),(1868,1098998719897100436),(1869,125908847075529),(1870,16846143623),(1871,42540468498608802787177069223349813432),(1872,292768064666533917),(1873,562985691710423069),(1874,5571448165806331281446),(1875,123708548309127),(1876,8302034745000006516893),(1878,1098999269652930707),(1879,139102986608788),(1880,1153061707440685264),(1881,14899962006),(1882,9335137994715606622356),(1883,5152358504996896503837017345548434),(1884,77380144857966262831538351),(1885,8892375602350102446216),(1886,887309742778802308),(1887,6161744002556537618502),(1888,1013431426489106632),(1889,38385793101724776877252637),(1890,1139534415078768836),(1891,1040432131384615062),(1892,626471413208899039531325980860),(1893,57430728741749067451506758),(1894,8449437548707872800916),(1895,2150190453584401461496005454520324),(1896,9408663734191356371094),(1897,4611978786491785977888),(1898,2576128490155799620174094440783916),(1899,71637415128354257066598598),(1900,119860996194508),(1901,1144046262788145329),(1902,9371954918371362455710),(1903,17614360195764928077432756408097587204),(1904,4279914873517609754644),(1905,139103322153156),(1906,5963320608758734235036160794886150),(1907,9335137998564702724284),(1908,9445881521098123239623),(1909,1148557008704381135),(1910,4665409825786960047547857780129925),(1911,9445872506202622533789),(1912,4612100380382988746797),(1913,131957436235919),(1914,1013427027905249413),(1915,262460819745340580137078677510),(1916,123159933731020),(1917,77380587593335931865243849),(1918,292187098568775816061720510486),(1919,12027849154241111842822),(1920,2398355983549021282333),(1921,4611978786491785797661),(1922,1148550411634647241),(1923,4685936896273862271023),(1924,3837174991453258285073),(1925,1004372544080191591),(1926,4611978786491785805853),(1927,68723839320093),(1928,14899667091),(1929,5192923329947888899567644306800796),(1930,3726494533608876089364),(1931,68009752068149049088393352),(1932,1153045213423599775),(1933,17047535735),(1934,116558701961237),(1935,32039965719552235623956508),(1936,67102983947979283514835076),(1937,9445800424966601416864),(1938,38387896309805347112812623),(1939,8486515704233371172998),(1940,626473528865958842727098843298),(1941,1013427027636887685),(1942,8117526773515532419205),(1943,139103322153093),(1944,5963320608758734235036160794886167),(1945,59243416400319521383055493),(1946,463904850170945567),(1947,563009333223759925),(1948,9408965510005369061569),(1949,14905446628856040955950),(1951,8560226112736668483719),(1952,1040435979809628329),(1953,292768064398032927),(1954,4280113054993776877613),(1955,9335065931072912392355),(1956,1153061707239112815),(1957,8892235968219517862033),(1958,123709353795741),(1959,4611978786491987329056),(1960,4686004450268272803871),(1962,981897982155915292),(1963,9408965510005369086174),(1964,869299743725289634),(1965,9408924968812025708745),(1966,572025879535214623),(1967,8191075032088662097983),(1968,4888516330822665503396764843049092),(1969,2398328960301452754964),(1970,4686022498755535159343),(1971,4685981960860726730799),(1972,1148541614736023735),(1973,9445746397715535241373),(1974,66498779337641491889700928),(1975,8301958181607116439685),(1976,7121294493398921978018),(1977,8892375605650314879142),(1978,9335137992517052792977),(1979,76473450434699699634307231),(1980,140202028228767),(1981,572022031244574771),(1982,1013431426018943123),(1983,4686022498752112484391),(1984,633901773564405265466955940000),(1985,1085493418036633764),(1986,8265145769249046364316),(1987,5172633491494854327299237135769750),(1988,1153061708447400155),(1989,60150848751903525773131908),(1990,1035927981732978822),(1991,574473698252265855907775185030),(1992,572024230267854903),(1993,636377653975247134263221035196),(1994,72541378920030922370433079),(1995,48519174853271107922676982811491205124),(1996,4685981958111276572703),(1997,69219305189672520399831240),(1998,76473450452703651843915938),(2002,9445818460256972906672),(2003,4706083592785844875715963922743428),(2004,9445872510600199495868),(2006,8560320698774204096645),(2008,8523251546600273862791),(2009,131956697989225),(2010,8892344070555909496992),(2012,119860593524936),(2013,1153060608063275196),(2016,9445818463007429484711),(2017,77380144848956864553672879),(2018,2150098845719558045365482201071620),(2019,178128199131140),(2020,9335065928323260711058),(2023,69827377872990),(2024,9372026984762030276809),(2026,77380144830928721678827695),(2027,1130507972356915350),(2028,1013429776953188485),(2029,67103463518288104782012566),(2030,35060915042878772329218053),(2031,68916926115773679280496776),(2034,65894058146376852752597022),(2035,124809201172684),(2036,1080989265364328476),(2040,131956832010345),(2041,139102516387987),(2043,8560320698775479427205),(2044,101167352012950),(2045,4624775659569672199898780066349076),(2046,5152296578070586704073847222902804),(2048,67103020796430335752716433),(2051,802220208143072927155820462084),(2052,1040457422299799716),(2056,1026935627428962436),(2057,139103322218524),(2058,8302016734450324963473),(2059,1031444175731146949),(2060,75566055071188231870718099),(2061,531460493849042975),(2062,7674732831760427630725),(2063,564563529583925776382690467982),(2065,1076480171736342663),(2066,76472970819349935096955080),(2068,139102919499972),(2070,589316889502392268510893105294),(2071,77380144655278989490167977),(2073,65894242622850078675615876),(2074,9445872508951536099516),(2075,8486529217778011701301),(2077,77380144848951916751347888),(2079,8892375592454497812616),(2081,810733704968315012),(2084,5192925804921273132636621099106478),(2085,4058770141607484596265),(2086,8265123246852460323013),(2088,4685981960860659916841),(2089,123155771826209),(2090,5132068672287477158941551637012628),(2092,1085487370991116421),(2093,1080933736537448515),(2094,4685765759487887794205),(2095,6973441252752772825119),(2096,4169256927623245013021),(2098,1148541613326737591),(2099,633893309312767021187264168093),(2101,1148544913673724105),(2102,14899912902),(2105,16443490502),(2107,1472735356159115308),(2110,65894316409826377138217092),(2111,32947139713126520039424028),(2113,140204713033953),(2114,2576140874392818175220633540509726),(2117,1035942826683719814),(2119,1139516820946182196),(2121,89618721022015),(2126,140202833780886),(2128,1153045213625196703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2697164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6400985130e8d 0x114452084ed0c56 0x204419f841b089e 0x1de2123c55b1042) (w 0x13b42e0833d0f2a 0x2b44a580130ae6 0x93c7918dc90336 0x340eb86570a26)) (q (w 0x89a056c37b2142 0x22fc4f1827b877e 0x16443b28e4d13ca 0x9741838e050746) (w 0x116400981330db6 0x118c31585ef0332 0x1af439480ad149e 0x20448508011001e))) (q (q (w 0x91c1bd823303ae 0x6a4006820d005a 0x156c410869b0c66 0x1c640cc8bb8815b) (w 0x23dc056874711fa 0x2084008881103ae 0x175400940ad8ab6 0x6645de8bb90c56)) (q (w 0xefc51e43439022 0x1e044f288bf13c6 0x16e41198b17072b 0x4c2e083948747) (w 0x20442dc86150746 0x156c1a1823303ae 0x10d47fe894e8747 0x25344d089fc8893)))) (q (q (q (w 0x146435e89a0889f 0x27f40708ef5006a 0x12344a688cd13c6 0x3fec4584463886a) (w 0x1126224859184f6 0x3bd478e4657886a 0x297c4f248b181b6 0x146437680351dea)) (q (w 0x22c432b86bd0e8e 0x293c2f38f1b08c6 0x156c4108b5b091a 0xe8c52785ef0026) (w 0x11b411981a903da 0x2b42ad8343185e 0x91c408837b03ae 0x12ac25d40ad805a))) (q (q (w 0xe520d4c4e109d6 0x17bc2dc80130b9a 0x2b422f86290c56 0x6a4016837b0466) (w 0x75c408855b0686 0x91e13a88be815b 0x8ca1cacf1d0465 0x2df40d989e3048e)) (q (w 0x116462d8b170a2a 0x38b4310801305be 0x17dc5a487fb05a6 0xd0c0d480ad083e) (w 0x75c0f6802d06f6 0xb6008855b1022 0x390a056c2df18b5 0x9a0f6c45308be))))) (q (q (q (q (w 0x1bb45374247805a 0x3af423f84cc8687 0x13321d1c1130216 0x31dc00c801d08fa) (w 0x118e35d83a309da 0x42c5c584ed18ed 0x1aa452080188977 0xe9457745158226)) (q (w 0x2b942dc846d0466 0x66c1748d6907e6 0x2dec444808117b2 0x21b430985e70bee) (w 0x13e4443887108fe 0x11f4350869b0d2a 0x20440eb84630976 0x293a32bc5150ab6))) (q (q (w 0x127427989390bde 0x195c489886d8ada 0x22c612380271022 0x12242c282af01e5) (w 0x244c2b68d7f0b9a 0x1af422448f78036 0x11441a78e1b0e8e 0x2e2c75d8b9b03da)) (q (w 0x36c0648233086a 0x2434271876b0102 0x17dc10b8585055e 0x2ec42448d5d14c2) (w 0x15b46bf8b170b9a 0x194c47b855b1022 0x117c3a341ed8c26 0x1c64286850f0c56)))) (q (q (q (w 0xd3c1a4820100c6 0x29ac270855b1022 0x18e6ae87770226 0x106c6a586db2091) (w 0x18c224c4151eb2 0x156c408811314d6 0x1384224406389c2 0x194c21a844e8893)) (q (w 0x1e542c280db03da 0x130435e85130ef2 0x2dd43a387bb0c66 0x390470d825516b6) (w 0x13940eb8613041a 0x3314119834f1716 0x156c2ba8c130892 0x138c184810b1022))) (q (q (w 0xdfc47b865300c6 0x15d460984490692 0x18c27183090216 0x23dc2ad88110ca6) (w 0x2b41d1857c83db 0x75c1bf86a11b0a 0x1c62227c55b1022 0x1b6c34a87470dd6)) (q (w 0x15f412582df18b6 0x156c40881d71616 0x3c2445044c189c2 0x834720829f1e2e) (w 0x1324224834f03c2 0x138c18485751826 0x27d403189450372 0x204433c869b0d2a)))))) (q (q (q (q (q (w 0xdec11986130ab6 0x132647b844f0982 0x9ec31581991999 0x138c35e85131716) (w 0x18c5038a090e82 0x8cc270855b03ae 0x204426480ad05a6 0x23dc22784c106f6)) (q (w 0x11f402a834e80c7 0x14446b88b8b0eee 0x3d6403184b114ba 0x156c40884c9015a) (w 0x42c271406391ee 0x23dc0f680630226 0x9c12388b100c7 0x88c6918fb883db))) (q (q (w 0x310413242479772 0x16dc4e48131049e 0x1d943b5878f0466 0x3c4443c8e4d124e) (w 0x3b047dc8f270bde 0x2b9c0eb89d3121e 0x113e2b68611117a 0x338c15580dd0cc5)) (q (w 0x1af43a3811f0572 0x184c6698b8f160e 0x1df44e6899f127a 0x3763d289cb1132) (w 0x1d1c11986bd04f5 0x275406e82e518b2 0x242429985b90042 0x41b431080fb10f2)))) (q (q (q (w 0x17d40b58b851e22 0x274c308844f0a92 0x66c0bb856d03ae 0x20441238199117a) (w 0x1c64606827a81bb 0x11a47b88c2f0466 0xb941bf84e10892 0x1a5c0fe832a8573)) (q (w 0xdfc17282b903b2 0x331475e82ae83b3 0xfcc1328233124e 0x17dc4ea81d917b2) (w 0x3e6c31089c90bce 0x138427285550b9a 0x6640cd88bd01ba 0x9c408856d048e))) (q (q (w 0x75c0f689d3121e 0xc6a06ec1ed138a 0x20341bd8aa507ae 0x7b61bf8a8283b3) (w 0xc4a123c78f1a41 0xef4113826584d2 0xc6e06e89c68573 0xcae204840f10d5)) (q (w 0x15b46ae8d9d0b0d 0x368c4eb444f8f26 0x38f402f810b1216 0x242a260c9170602) (w 0x1e4c4eb44c98226 0xf4c08584c918fa 0x8cc180837b0982 0x179c5b089d68983))))) (q (q (q (q (w 0x130466283f317b2 0x8cc18d80dd13e2 0x40bc60f8e408983 0x42c48544c988d2) (w 0x1a6c13e80bd00f6 0x67c2af87490e8e 0x2cbc22d8707053e 0x2f6c0b384c907aa)) (q (w 0x1c67b8b371526 0x245c4f9841f1cae 0x37418d830106f6 0x59e11984c1004e) (w 0x154462d86950891 0x13a438c427d883e 0x34dc267869500ea 0x67c7c5855f0e8e))) (q (q (w 0x1b6413e8f131502 0x51c0d381db083e 0x2e042348d551aae 0x3e045c181d918fa) (w 0x2a941eb8d0f1a0a 0x59c847880d0f1a 0x9c119837b0602 0x16220a3c31b01ba)) (q (w 0x59e0ee803b007e 0x69e24880350b11 0x7661068c4d09d1 0x14dc0ec811316c1) (w 0x26c2af87470e32 0x1a540b3827f034e 0x352c7ac827d0836 0x67a04dc76f082a)))) (q (q (q (w 0x360404d874b0abe 0x352c20d8f9d083a 0x1f6c2ee87d7082a 0x26e4068f590db2) (w 0x9f404d833f1a99 0x1ec43b784151a96 0x20347ac86d90fae 0x183c2a2903a8137)) (q (w 0xcfc63b859e82cf 0x3e9456484ce834f 0xfc82c80130e8e 0x52413f81dd0062) (w 0x3c4c0b381a71b02 0x1f5c3b787b10136 0x9f420d8f9d083a 0x1b643ed84151a96))) (q (q (w 0x275a01fc80d1eb2 0xfc3c5809b81ba 0xc6c0a3830d01ba 0x3bbc0cf403f804e) (w 0x2ac40fe84c70ce6 0x2f54683867f0abe 0x1b6401f837f0d42 0xc6c06e8f591a96)) (q (w 0x107420a8027101a 0x106c48b8c2d0836 0x352c3a3403f81ba 0x1de429b87b30f9a) (w 0x5ac255833d0b2e 0x15b45e78add0a8a 0xfbc4eb880d0f16 0xfc0f6863301ba))))))) (q (q (q (q (q (q (w 0x9c18d8b81101a 0x3eec396866e82cf 0x67c0a184b10fb6 0x352c4ab8b4102be) (w 0x360423482e905be 0x34720d3c695101a 0x183a0ecc6950e5a 0xd042cf85b102c2)) (q (w 0x76423684b10ce6 0x1f6c7dd87691cc2 0x69c34a880d179e 0x11b439d8e8682c3) (w 0x20345c085e10286 0x1b5c25885ad0d2a 0x365c06881328287 0x4ce2d68d2f0bba))) (q (q (w 0x1da4339834114b9 0x4cc0a187d70ece 0x69c34a880d0962 0x5d2099cb4102c2) (w 0x3e140cf85ad0222 0x4c0ee41438bc2 0x50c0a485cb04fe 0x1e2c2af84010162)) (q (w 0x1f6c3eb874b0ece 0x9747d286d9015a 0xc340998d4b075e 0x1a5440681ed1702) (w 0x39840568ef88163 0x2c43b687b11e52 0x51c06e81670d2a 0x9c18d880d007e)))) (q (q (q (w 0x1642af80ae8163 0xaa43a4834f02c6 0x1c0c1018fa50eea 0x5aa02cc6951aa6) (w 0x2b740548709205a 0xfc06e89d70ada 0xb54234802705aa 0x2a6013880d007e)) (q (w 0x4ce0cf85dd13ad 0x2a40998d9713ad 0x2c412a83af01ba 0x2a6013831b007e) (w 0x51c0f680dd206d 0xb5412a83af00b2 0xc6c5c0803f0162 0x203405487db0d7a))) (q (q (w 0x7ac0144059804e 0x38431d88c509fe 0x26a4189876105f2 0x2504054c1b918f2) (w 0xe943c0843513ce 0x19d2058c85b07ba 0x1c0c10181338962 0x37461680b10d2a)) (q (w 0x51c01380590636 0xc341ca83128163 0x28542e381b310b6 0x42c24184930026) (w 0x3f043ba834f158e 0x2d6c7ea8cbd0b4e 0x2c434d87890da2 0x20340a3830d0636))))) (q (q (q (q (w 0xf741ed83a5007e 0x9c02c8c2d05aa 0x3d2c4ad819e807f 0x1a845ea81f51946) (w 0x30b416a803f06fe 0xc6c06e805907ba 0x9c4068147061a 0xa201fc0dd122e)) (q (w 0x16e472a402989fe 0x20dc426841080b3 0x50e3028fda8163 0x34ca0a4c75d1be9) (w 0x36c3df41618be2 0x58e0dc8c831342 0x59e72a8ead00dd 0x308a0bac5570c55))) (q (q (w 0x52418b41a7821e 0x7660cc826e8293 0x2f320eecd7710a1 0x19546f341ed885e) (w 0x1bc1038abc84df 0x1e0c57c427d84de 0x4e40a642d58d7e 0x17542e2801285d3)) (q (w 0xcf61e681568637 0xdee45f80eb1921 0x331a1cac3a314b9 0x2cb21d1c5c1170a) (w 0x125a1d7c6bf0f06 0x3d3a1ebc01319aa 0x408c26a43db87ea 0x36ca1f7c4d30cea)))) (q (q (q (w 0x7846cd44018c16 0x104623c8aff01f6 0x118220ac70b1cd1 0x14c21adc2f506b6) (w 0x18dc16a441b8ade 0x303a224c6bf1a4e 0xab4442446197d6 0x3df423f446d9a4a)) (q (w 0x3f646db44838636 0x130638b8674892f 0xfba264c0132065 0x37ea1f7c05300be) (w 0x3df42e2850d8032 0x7428645138baa 0x5d60cb81748a1b 0x5d45de8bb50a19))) (q (q (w 0x1eac4334531832e 0x169e00c84c88afb 0xd4a2d6c6f508a9 0x177c28643538766) (w 0x176428645cb8b96 0x2b5c31545d98b8e 0x17860cd8a0d173e 0x2392302c1951e31)) (q (w 0x153c286463793ee 0xff61fe8ed28cc7 0xc5470989471075 0xd5c17a832d01aa) (w 0x2da468a8cce862b 0x19fe2fb88432106 0x1d948398ee91785 0x13842978b9c8dd7)))))) (q (q (q (q (q (w 0x1bd65988dc10fea 0x239a384c35d1d41 0xffc62a47178bf2 0x1744756472d8886) (w 0x15d408485988e77 0x1e561ff8ed28f1b 0x3cfa3dfc1851119 0x39523e6c50d1b26)) (q (w 0x32c2c3484d8bba 0x32e3d885c70f16 0x1eea1eac3d50465 0x405c2c143998732) (w 0x32cc2fb8dc08f77 0xc8a42dc7690eca 0x2baa0e9c1d307a6 0x1f7e30387df0a66))) (q (q (w 0x2c343a386d50d49 0x2c62446c52b096e 0x22c63fa87470f46 0x23de5b08e550ca9) (w 0x2aca47ecc7d0465 0x1834800490d8c1a 0x243e4048f6a8c1b 0x862422c7651089)) (q (w 0x25163cb84a91e3e 0xd4a4a5ce51092d 0x3d34119494d8f02 0x364c7ef862092af) (w 0x256e35484b31c66 0x2b024aec0ef0465 0x3ae43fb49a18aaa 0x182c61f47f78e0e)))) (q (q (q (w 0x26e63c28b529353 0x10ce659876f0865 0x383a182c3050465 0x5bc0b980d70142) (w 0x3bc19e40d79612 0xcf6406892e81df 0x3d8a134c2691c41 0x14c2497c18501c2)) (q (w 0x1f8445f843b102a 0x2bec2ab90148a63 0x64c80985f90c46 0xee465c49fb8276) (w 0x304a505cf551c46 0x8ca067c0cf0192 0x74411943df87be 0x7160e2823283a3))) (q (q (w 0x8ca191c3230465 0x287c1194327864e 0x287e5108232942b 0x8ca192c3250465) (w 0xca411943d387a6 0xc8619082328653 0x3ca510ca3f0465 0x3ac11940f3861a)) (q (w 0x396072823281d7 0x8ca074c0e90465 0xc7411940f181e2 0x1e4e3c98232863b) (w 0x8ca3c8c7910465 0x72c11943818702 0xdf61be82328397 0x8ca180c3010465))))) (q (q (q (q (w 0xf3c11943038606 0x7360e68232879f 0xe220eac1d50465 0xc341c24389861a) (w 0xe0e1868382870b 0xfa20efc30d03bd 0xf8c11943e9861a 0xf861f0823287c7)) (q (w 0x8ca51fcb230465 0xc341cf43cd879a 0x2a0e5ee8232873f 0x8ca44bc8970465) (w 0x2bcc1194a93966a 0x2a9660d8232953f 0x8ca14ec29d0465 0x32bc1194ab197de))) (q (q (w 0x2af664d82329567 0x8ca563cd1b0465 0x343c1194ac9998a 0x2bbe656823295cb) (w 0x8ca579cce90465 0x2a641194af999b6 0x2c2665082329533 0x8ca522ca450465)) (q (w 0x36741194b0b9a22 0x2c666408232961b 0x8ca003c0070465 0x24041194b239b9e) (w 0x2c9672782329203 0x8ca545ca8b0465 0x249c119461d8c3a 0x2cb61868e76924f)))) (q (q (q (w 0x8ca597cda30465 0x369c1194b359d9a 0x2a5654a8232966f 0x3da5a0cda10465) (w 0x249411940f7861a 0x265e4cb8232924b 0x8ca209c4130465 0x314411946c18d82)) (q (w 0x2d4e76382329693 0x8ca5adc30d1ec1 0x39e41194b7597ae 0x2df66ac823296f7) (w 0x8ca543ca870465 0x29fc1194b819792 0x277e4ef823294ff 0xf9a5c7cfad0465))) (q (q (w 0x24ac11943e7861a 0x2e6e65282329257 0x27025cecf410465 0x1d7c11949c1861a) (w 0x2ce659c82328ebf 0x3d1a1e3c3c70465 0xc348214b9f861a 0x2ed61868fc89763)) (q (w 0x8ca399c7330465 0xc7c11942af855e 0x2a065408232863f 0x8ca5dec30d1ae5) (w 0x19a4119451d8a3a 0x209e41382328cd3 0x8ca24cc4990465 0x6ac119496992d2)))))))) (q (q (q (q (q (q (q (w 0x219618688648357 0x2542083c1070465 0x301c1194951861a 0xf601e82329793) (w 0x8ca5e5ce3d0465 0x36641194bcd9c4a 0x2f566858232979f 0x8ca570c30d15c1)) (q (w 0x3e041194bd7990a 0x2fbe7b6823297bb 0x8ca227c44f0465 0xdec1194b219642) (w 0x2e0e5c1823286f7 0x8ca186c30d16a1 0x74c119468f8d1e 0x3be077823283a7))) (q (q (w 0x8ce10980dd0709 0x1bb43fd83f31e69 0x238c0f4868519e2 0x4645f989751986) (w 0x201438d80fb0466 0x244c67982df0496 0x8ce4ed83510bee 0x11444c6895f0885)) (q (w 0x1dbc24187f907e6 0x29046098bf502ee 0x244c5278e2d14d6 0xb7e1a888050bee) (w 0x30c02882a71161 0x23ec0498b4f0b72 0x226c15581970ac2 0x238c0bf8931088a)))) (q (q (q (w 0xe1c45f82d30862 0x17dc489843b1d46 0x84c1a8877d100a 0x3cd44ba405187e6) (w 0x2634212841f11c6 0x25d2028c3f300a2 0x12940438c0b069e 0x1dbc3b886ed1bb2)) (q (w 0x14473587f90ff6 0x1a1440285f705be 0x12942cb405193b6 0x1b6c24c89d90842) (w 0x1dbc3da86ed1db2 0x39ac3fc87fb0eda 0x44c169833f10f6 0x8cc1c483870216))) (q (q (w 0x244c109868500a2 0x276c3cc88050bee 0x1a34161821e80a3 0x87e3188e58810f) (w 0x8ce31786ef1bc5 0xa9e2f585e90655 0x1fa4512852910cd 0x176c28642c38f4a)) (q (w 0x2fc4580432b8b92 0x192a19fc2f50672 0xd46369874b0a0a 0xcfa1c2c0e31fb9) (w 0x6d41ab8afd080e 0x2d8c6f441b7836e 0x3c941288944867f 0x1e5c3d2877d0d7e))))) (q (q (q (q (w 0xe2c67288568907 0x89c792872304a2 0x1e5c1878a5f14de 0x137a128c7a50efa) (w 0x17ac4338409081e 0x4c7f244998bd2 0xf9c54f44df8032 0x128c32182cb14c6)) (q (w 0x3471987cd099e 0x19fc52485f712aa 0x210c299854309c2 0x644400885b14a2) (w 0xa963289083054a 0x21aa165c5430cc5 0x329c148852118de 0x36ea1f3c6bf0d12))) (q (q (w 0x2a1c5ce44a386ba 0x190e60487148a43 0x2cc2331cabd0e85 0x18a471682cb1ca2) (w 0x1e3c3dd467f8bee 0x1dcc73e46898ada 0x135c02b8b4112d2 0xbc23a1c31f099a)) (q (w 0x337c27c42f18ea6 0x15b4797812b0192 0x1ff23ddd09d0bee 0x1c2c34c8aed17ca) (w 0x1dcc3b7859d1cc6 0x36da3e6c4b10b2e 0x2f9427c87fd0cce 0x15d43b7859d1c56)))) (q (q (q (w 0x23ea333c4b10b2e 0x52242bc5f10b8a 0x36d447341498f0a 0xd4c23c80ff1186) (w 0x27dc47343538efa 0xd4c4c888112142 0x1e162fb8f5a86a7 0x1ccc788835312f1)) (q (w 0xee462488e69163 0x255c43888c31d4e 0x25e41a9835f165e 0x20444c8862302ee) (w 0x293c40589fd1162 0x156c74d878513fe 0xddc2c98b3690e3 0x2b9c6ae88e720da))) (q (q (w 0x5dc4fe899110e2 0x293c311880b1022 0x27fc48d855b0ada 0x26422c9c7851d36) (w 0xd4c4bc80dd1246 0x32d424489fd055e 0x17d42f787171a5a 0x15b44ff85930bce)) (q (w 0x1e1474d855b0e36 0x8c4112829686a7 0x135c26687450b2a 0x1f9c24486a10dda) (w 0x1af40ee84df11aa 0xed45ec8227080a 0x1e5c3d285e706d6 0x8c607384e2844b)))))) (q (q (q (q (q (w 0x16ec28c88b7006a 0x240c11389b90d7a 0x3954118429781b6 0x164e1258d5a8463) (w 0xa4c372819d059e 0x17dc3c286231c3e 0x146435e827b133a 0x3cb401780350962)) (q (w 0x153c24e8ae71d36 0x12245308765055e 0x8c445b8e951336 0x15b46ae828f1206) (w 0xa5c0f08bec8e8b 0xfcc20486cb069e 0xdc433e8bd904f6 0x12c44ce8f1b1326))) (q (q (w 0x32406785e7094a 0x1d142718f111712 0x266c11888b7077e 0x26444c3890311b6) (w 0x13d46ae8ae71d36 0xabc1478e950a9e 0x15b4530876b0912 0xd3c19d89f4852f)) (q (w 0x2f6413d83f30d7e 0x3a6c06e806318ca 0x29843b58489055e 0x179c064800f0ada) (w 0xa3c5c484b11e22 0x281c4c480dc80c7 0x3a5474d806313fa 0xa3c5c484b1094a)))) (q (q (q (w 0xdfc6d4834a80c7 0x3741df8ccb129e 0x18c50d89ff1412 0x12241578e951d36) (w 0x29843b28b8d0ed6 0x12c425280c90ada 0x942031c28f1712 0x37433e86ef0d7e)) (q (w 0x233446188c5119e 0x2e2425880631172 0xcb41638e9b154e 0x1d945c6828f1d2a) (w 0x2312031c56d14c2 0x164412888d10dde 0x1afc1b880db005e 0x22e44618fe90b0a))) (q (q (w 0x1c6c0378f2b0922 0x2e34467433b81ba 0x393446687650676 0x113c06e806f1e56) (w 0xb1c2b68d5d1d36 0x38fa19dc1d7065a 0x2e344ff83711806 0x39345978765077e)) (q (w 0x357474d80dd00de 0x39322c8c33b0ada 0x1bc50d8b8d0eca 0x15b46ae80dd0b22) (w 0x2e1c165459183ae 0x262450347459e5a 0xb43a284a50962 0x3a6c44389fd01ba))))) (q (q (q (q (w 0x16440eb856d1aba 0xa8c24c8c38805b 0x1b144d588e713ea 0x2cbc258827b0d7e) (w 0x37438d806f0e8a 0x15b46ae8ae71d36 0x164419d832d058e 0x18c25d402d805a)) (q (w 0x23ba016c02d0036 0xfac47482a3044a 0x15b424e8ae70e2e 0x248c2f785f70bce) (w 0xfcc76540638bce 0x23cc504817b0886 0x23c2037c8cf13fe 0xdac03780630b66))) (q (q (w 0x3a5414b8aa7135a 0x17dc25284b10a9e 0x2e2c08584bb0612 0x3a6c00d87331e22) (w 0x356a037c02d15ce 0x1b940ce824b04e2 0x286c2fb87850c46 0x233428c817b1d86)) (q (w 0x23c4118802f006a 0x2b9c74d892d110e 0x153c037849d1aba 0xabc1b5828f1d2a) (w 0xb414b856d0912 0xb3c2c986e482f7 0x387c01780350122 0x6444b38293033a)))) (q (q (q (w 0x41ac3c288f70c46 0x35745738e9b0bee 0x153c037802d093a 0x29843b2828f1d2a) (w 0x1af40a440918ada 0x36c44480350a32 0x122415783b506d6 0x1cd440a42258ada)) (q (w 0x18c26b85190c42 0x3a5474d802f006a 0x5ec1128489055e 0xa3c01682970122) (w 0x15b46ae806f0a9e 0x18c2d988de80c7 0xabc1da836b15ce 0x2440bd82250912))) (q (q (w 0x153c147802d052e 0x18e2b68d5d00de 0x12c44258f2d04dd 0x12242a7806f0ada) (w 0x387c40a406380c6 0x135c0ce80bd0e7a 0x1892048c6210c46 0x157470f819d102a)) (q (w 0x95405980910ab6 0x16dc01780350262 0x4c3b285850bde 0x3cac72684911e5e) (w 0x12746ae8ae70022 0x18c037802d0ada 0x179c44084f88123 0x10141bb8bd91892))))))) (q (q (q (q (q (q (w 0x21b423e40b382fe 0x2cc443880b1dc6 0x220c4b387851112 0x3574573809111be) (w 0x18c037802d0ada 0x2a5c38d850c805b 0xb43298e5100df 0xb62b6849d00c6)) (q (w 0x20440bb87951325 0x1e1452786231412 0x25ec2f783590ab6 0x121a031c02d1ca2) (w 0x383479b81bf09fa 0x23a2048c6bf157e 0x9ec2068ccd1ace 0x28244048b308167))) (q (q (w 0x211c04889930166 0x78c2328289107e 0x281435f8a390672 0xd64503806318ca) (w 0x2cdc06580fb05ea 0x15b43088b871d66 0x1e6c74d89f51402 0x39444bd85ef123e)) (q (w 0x15b424e4063805a 0x2ce0ca83f08123 0x11e4206899311d2 0x23a20bdc79b1472) (w 0x2d842f385f9144e 0xb44bd817b01f6 0xabc74a8a070a9e 0x264a0bdc56d0912)))) (q (q (q (w 0x20244628ba70772 0x3a3c3c2885b0462 0xabc06d817b1412 0x12241478a61140e) (w 0xb44bd856d1d2a 0x18c037417b923e 0x5ee0bd80638122 0x324267805312cd)) (q (w 0x144469784b10e8a 0x153c244828f02f6 0x3714713406380c6 0xe0c776417b8966) (w 0x1b940ca824b04e2 0xa4c08a851907e2 0x3a6c0648967006a 0x3a540318653005a))) (q (q (w 0x15b40bd82af051e 0x233a0f1c54f0912 0x5b44c28a1b1732 0x8963298c650f32) (w 0x28644c08f95142d 0x179c2fc84a5044a 0x78c84e8b610b36 0xb474d81910462)) (q (w 0x36c1578e9500c6 0x12242b6817b051e 0xefc45541e38a9e 0x23c212aca27174e) (w 0x233a12ac25513ee 0x95612a8a1b1956 0x20443a086a11269 0xefc4b686bd0152))))) (q (q (q (q (w 0x23640bc8ec304f6 0x9544c18985116a 0x2a633e865306e2 0x22ec4448ab9110d) (w 0x3a540168e5501ce 0x153c244817b051e 0x146212ac1e30f0a 0xbc01a84d70e6a)) (q (w 0x2c5c5b080359762 0x138401680a90bf2 0x1dec06d82af1d2a 0x29840f183530f0a) (w 0xa3c2a784890ada 0x4545b040a980c6 0x2a46da80e704aa 0x153c244817b005a))) (q (q (w 0x36d401a40a9851e 0x2c5c5b080c9022a 0x5ec0f180a90bce 0x153c244828f055e) (w 0x4a01ac02d0ada 0x2ec40af8e4d15e2 0xd42b6849d16c2 0x250c0f489788153)) (q (w 0x1bb47c784210cc2 0x194c5ca8b3b0706 0x26943aa80c682bf 0x399c13388490fca) (w 0x2e9c5168a3914b2 0x31e3cc85e705ea 0x26144bc84a91169 0x10ec01380c71306)))) (q (q (q (w 0xdc4451815f102a 0x4840b4879918ca 0x156c26287650b6e 0x2d2c009802f0a7a) (w 0x18945da80211c9a 0x3ec0648bb10c46 0x41b45b080a9094a 0x35474d856d093a)) (q (w 0xd40318653005a 0x3a9c0ac85e701b6 0x2c841ff8f0c818f 0x22244058bef072e) (w 0x60c3c28a4f14e6 0x2c3444989671176 0x5040638b2f0e66 0x179c016856d1d4e))) (q (q (w 0x2fbc72f8b20818f 0x22ec3998b0d11be 0x293c408880b0c22 0x31c2f38035005a) (w 0x140c399856d165e 0xd42b68b2f0e66 0x5ee06481148243 0x31c090895116c2)) (q (w 0x166a063c02d0bce 0x184408a84ed0a6a 0xb42b68121893a 0x13b400e41e3806a) (w 0x95601a80c91482 0xe5c84988810885 0x29cc0c18c2717de 0x259c4498b210f0a)))))) (q (q (q (q (q (w 0x2cbc5868b371b5e 0x3a9c01a802d0f26 0x2d842b6849d0282 0x20520c1c5f920da) (w 0x31940af8225004e 0x156c26281690f32 0x188c31287650b6e 0x39345a58013005e)) (q (w 0x60c0798bb50152 0x12745b0906d094a 0x9540f18ea70bf2 0xb474d856d018e) (w 0x36c01a80630ca6 0x2a653b8d0c80c7 0x4844b3855b1b69 0x18c72a80e70c22))) (q (q (w 0x18e01a802d0ada 0x31e80c85ef0039 0xb42ad8db50241 0x161c3b2849d018e) (w 0x259c03180350ada 0x1d942c28491018e 0x18c2c38611093a 0x7a063c0350ada)) (q (w 0xb445d88871956 0x1e4c2c284911d5e 0x15b403185870c22 0x16da00fc0c7006a) (w 0x742f78eb301a2 0x161c3b2849d003e 0x7e2b6803500c6 0x17042b6849d0039)))) (q (q (q (w 0x2662016c01f0b9a 0x12742864035804e 0x17342e0856d00c7 0x207426f40c7803e) (w 0x204470590a103d2 0x184c3e28a0b0cae 0x32fc35087a51116 0x11f43be8e3b099a)) (q (w 0x24e40098e2308fe 0x156c048806f0032 0x17342e8802d018e 0x7c2dc85cf0b82) (w 0x13b4009401f8ada 0xb64dd80311f06 0x1be2e185d318ed 0xffc4718b7d1319))) (q (q (w 0x1c22048c913081a 0x31e21d88bf12be 0x276c35083c9127d 0x21ec4ba88211b6e) (w 0x1674084811106ee 0x17144c689e5018a 0x2edc3118811100a 0x156c2fc8913031e)) (q (w 0x2d9c44d415f9d4e 0x184c2ad88050af2 0x57c21d895f127e 0x27941ff80c682d3) (w 0x57c45f818502d2 0x279415f8aa882d3 0x3b640c989331136 0x202c0968ac10c52))))) (q (q (q (q (w 0x17e40c2816913c6 0x24fc0af88bf0ab6 0x156c40890a082d3 0x16e40a0889a8307) (w 0x27940f1cbd1115a 0x2b044f1895f05be 0x16642588c77174a 0x25d4088859d1d66)) (q (w 0x244c309893f02d2 0x22fc753855b0bf2 0x5a60c1898d02be 0x29bc5ec85bb2109) (w 0x16e451e422597a2 0x8942de8bd084ab 0x1e9c83f42258772 0xa263be8bd1044e))) (q (q (w 0x194c5f4815f1389 0x27744d18225117e 0x57e1ff8a6f02b2 0x363a149c12312cd) (w 0x3ada14bc3350ec2 0x3bac5c28a410aea 0x21c0dc8b0a857f 0xc4017893f13b2)) (q (w 0x278434c869100ce 0x226c4108db71ede 0x153c4078e510bc2 0x20426740878962) (w 0x18e41928d650702 0x297406989f714f2 0x30f400a85751712 0x33042a789e5010e)))) (q (q (q (w 0x178415f8ad71db2 0x24ec2588e5111c6 0x276c407832d1226 0x84c431408786ca) (w 0x3ec19889751dee 0x34e4ee83f303c2 0x20142fb82dd1c75 0x2784366852513ca)) (q (w 0x37ac2438a531a1a 0x12946f189d709b2 0x20fc42c884707e6 0xe2c4ee884110fe) (w 0x18bc3bf8f45087a 0xafe33e842107f2 0x2fd4753810910f5 0x275c167c9e511c6))) (q (q (w 0x7c473a84a3138a 0x34c15f80210376 0x10f41c5883b106a 0x129447a804f13ba) (w 0x3d141fc843b0842 0x34e317877f0cfa 0x149c23b815d059d 0x378c4eb84d90a46)) (q (w 0x12943178021138a 0x401a0aec67d0842 0x3bdc6f1821509b2 0x21640ae800b193a) (w 0x277441f8841108e 0x108447a804f1346 0x18bc3bf8f4507f2 0x57633e80d3088a))))))))) (q (q (q (q (q (q (q (q (w 0x2b1c18085671af1 0x25d43b189e513c6 0xe3c1c68d430752 0x18bc0ae83a71cce) (w 0x194c31a86330efe 0x36242cf415d81a6 0x159c28e897501fe 0xea43b189e513c6)) (q (w 0xe9c1c7838d1a86 0x16720ddc0fb094a 0x148c2f641f19b12 0x7c47c887ed0f56) (w 0x217c07d84a501fe 0x34c0ae81bb107e 0x194c31a86330842 0x1dfc33e8f4507f2))) (q (q (w 0x275a0f8c9dd0c5e 0x2794180834b00a2 0x13fc3668a6f076a 0x85482589e10c7a) (w 0x7c44ba8ef70582 0x3ec0dd884110fe 0x3d14069844502ba 0x18cc3bf862f13ba)) (q (w 0x13c0f086530c6a 0x19f41fc842111ea 0x338c015822a81a7 0x57635f8c83075e) (w 0x6ee3fa84570ff9 0x7c61df836f19ad 0x8563da86010fe9 0xca42db83a504a9)))) (q (q (q (w 0x17bc27680c901a2 0x1dcc24e81211db2 0x19247c1876d0eea 0x1a841968791039a) (w 0x2f641168a6e8457 0x276436586c9045b 0x1df44d186bd0456 0x2460af88e30122)) (q (w 0x34c57486fb0205 0x1e6c4d189dd0cfa 0x34e0bf877d06ca 0x40e3bb83050241) (w 0xdec25980771895 0x7347c181030652 0xee406989d90f22 0x238c0bf872d074a))) (q (q (w 0x84c4eb89c502be 0xffc3f08365065a 0x5fc1b283db0122 0x2e2443d409193ae) (w 0x20842df84b1191e 0x275c2ad809113b6 0x257c0688a2e81a7 0x15d46248a5d074a)) (q (w 0x14446dc807710f6 0x20842df84b11ade 0x1a8404880d313b6 0x156c0bf843b06ca) (w 0x11b2048c8e313ae 0x29bc35385eb03d2 0xffc3d286b917b2 0x16fc36389da81a7))))) (q (q (q (q (w 0x24449f80d313b2 0x238c0bf80ff13ae 0x275a048c3650e36 0x5a44e240d382be) (w 0x6bc43d412193ae 0x226c2b082e700ca 0x22145b584450312 0x1e9422089db0e36)) (q (w 0x1c7c55e89d7031e 0x31c09d82890752 0x2f6453785290efa 0x27744d1836507fe) (w 0x1e480e8f3282bf 0xdec053854b0396 0x14c4032851310f6 0x57c4f0853f1136))) (q (q (w 0x31c09d818f157a 0x1ef44d1871f13ae 0x3112032c9db07fe 0x16e429840c78686) (w 0x1afc44d8b0713ae 0x4844f084a90a7e 0x1e6c4d189dd00ca 0x1964ec83ff0f7a)) (q (w 0x257c090c5b91049 0x110c44d8b070bce 0x27840c086bf17b2 0x5fc1fe89d70122) (w 0xd944ec806511c6 0x31c4e283ff0876 0x1961ff89db138a 0x31e3298be914dd)))) (q (q (q (w 0x5fc1fe80911389 0xffc03280c711c6 0x19603280d306ca 0x16942b588770bd9) (w 0x3b8a048c7630fd6 0x7c7738f2f1d0a 0x23c45738982818f 0x236a069c9e313e2)) (q (w 0x57e0eb898d15ce 0x29244308d6520f9 0x3cbc0ca8c2d101e 0x25b4771801f0b9e) (w 0x57c4ba88d911fe 0x160c287885282bf 0x166456e8ef90bce 0x30b43cb816b172e))) (q (q (w 0x245c088878b0ada 0x263c47289d712ee 0x102c14880d302be 0x57e1408403081e) (w 0x3b8c0b584ed202d 0x7c4c541698ada 0x8ae7e88c44835f 0x263212ac0ff1865)) (q (w 0x19646e34281835e 0x17dc7404289894a 0xafe3cb8f648523 0xa5a167c7971221) (w 0x302a14bc1e90f42 0xb7614b83f31e92 0x27b216fc2e902ad 0x1a6c32341b5836a)))))) (q (q (q (q (q (w 0x2212174c48b0da6 0x1dbc57c43318bd6 0x25742ee8bd720aa 0x7a457f433987c6) (w 0x1a6c82c84d68677 0x2abc06f80288687 0x19f43bf863b14b2 0x6541e340298c5e)) (q (w 0xe2e28385e286a7 0x178c7f386d11051 0x123c74a9029071b 0x9d21c7ce5b0d36) (w 0x2b8473e43978366 0xebe247807d005e 0x16a42f183971f05 0x1a6c1d78bb116c2))) (q (q (w 0x23041c789f117f6 0x2d821cbc01f06e2 0x27ca1e3cbfb0192 0x1cac39c821504f6) (w 0x13bc01d864b0d7a 0x135c1c585a9078e 0xe3c4f888c1072e 0x123c0b88bfb003e)) (q (w 0x26dc2f1403b8d36 0xc343b9807705d2 0x25444328e7d1d6a 0x123c3c7803b001a) (w 0x3fdc079403b8d36 0x160c2c287730ae2 0x1a6c247878f0076 0x1dc74b80188077)))) (q (q (q (w 0x15bc596848105d2 0x160c12b8ead0ee6 0x1a6c247878f02e2 0x151426842e98076) (w 0x15c42d38b2d0902 0xc3634d848f02e2 0xe3e00c8545095d 0xc3473e80e71215)) (q (w 0x176c2e4838f0ba2 0x123c34d803b05d2 0xc341d78342861b 0x123c01d82e90b92) (w 0x2e3c274403b8d36 0x106c3b985a7071e 0x5c44ae8ad91cfa 0xec18f869b0f1e))) (q (q (w 0x156c1c642e9891e 0x13a424084cd055e 0x1a6c0b8847f09c6 0xba4247803b063e) (w 0xe3c2a88e8285d3 0x2e3c3b98a44861b 0x123c18682e88687 0xba634d803b0686)) (q (w 0x16a42598e3309a5 0xba42b784ef055e 0x5c401d831f0686 0x169a01dc69b091e) (w 0x1f620b8c5710ade 0x1df43e0406180c2 0x1f447e18a9e85d3 0xd0e0738ab4861b))))) (q (q (q (q (w 0xe3633481190699 0x259a1c7c6551591 0xec5fd8b2f01d2 0xebe00f893c872f) (w 0x374a1e3c8051cd5 0xebc4a043db8bb6 0xfae3c08e6e875f 0x3bda1fcc2cb0c41)) (q (w 0xe9c770404f809e 0xebe1d7893e874f 0x55a1fec40313f1 0x2bda21ec08d01d6) (w 0xb2c333426184c2 0x378a220ce510bee 0x1fa441b875910ba 0xbc222bc79d1a86))) (q (q (w 0xa0e3ce8ce50506 0x28e2236c1d50651 0x1d52025cafd0096 0x11de377875b1e16) (w 0x122e63b870518e5 0x1e8c3ac8e150fb9 0x202c1f187da895f 0x200445783f8898b)) (q (w 0x174c55043f98bee 0x174c385850c89a3 0x7c1fc9083054a 0x138e00f89e489b3) (w 0x13cc00c801309f1 0x17dc4998ac1003a 0x203c524855b09c6 0x138c26c89e489c7)))) (q (q (q (w 0x203c196801f1492 0x138e78e8ba689b3 0x1dc45c488fd1879 0x185430c85951702) (w 0x13a653c8639101e 0x1f6c3b786150b2d 0x194c04344ef8fae 0xd5c6894087803e)) (q (w 0xd5e2ba8f1d0b36 0xd5c2748c931515 0x1a8c03e8235187a 0x7c76b84cf00ce) (w 0x153c2e986210a1e 0x203c5d9819902ee 0x21c36b84d90fc2 0x34e423443578dba))) (q (q (w 0x30f406c80f70702 0x1e7c3f0880f00fa 0x28da06cc01f09b2 0x135c33c836502da) (w 0x1f3c09a8a7101b2 0x1e7c3b887a30f66 0x143c3028a4909b2 0xd40c88bb30332)) (q (w 0x21c2f3843b0dae 0xd5c2c78595094a 0x203c2a785d30c42 0x27dc0b688e881b3) (w 0x36430e879f18ca 0xd436e860509b2 0x18842f3843b0dae 0x21c407854f0ba6))))))) (q (q (q (q (q (q (w 0x3d4206cc357094a 0x5b617a81358f3e 0x5b44748e7311cd 0x117c22882a882db) (w 0x83c0b68b9b0d82 0x2bc06c83af0c26 0x21c38983570966 0x1b5c36e819b0322)) (q (w 0x18142e98bb30dc6 0x1f84407832d09c2 0x35ea043c6bd09b2 0x38c2057c80f1492) (w 0x15d424e40d9801e 0x428406c8c3d02db 0x21c05785431482 0x13643f0880f065a))) (q (q (w 0xe942718638810f 0x26d483984ef041f 0x7c40784ab0bea 0x1f6a154c087016a) (w 0xaa405785d3041e 0x203c00f8087016a 0x1672043c4d90fc2 0x18842958f2f1762)) (q (w 0x173c43081990bea 0x173c3c58a8f101e 0x2e9a057c087138a 0xe7c0d840b5874a) (w 0x5c08a420f9c0e 0x1c0c5468c2d0036 0x24643a386a50cca 0x1554302862b08b6)))) (q (q (q (w 0x174c40786d70fb6 0xd5e04389c48553 0x3ed41ee801d01e5 0x15b40638d230256) (w 0x2d6a079c80f1e5e 0x97404187470542 0x409415490111bc2 0x116422d8951173e)) (q (w 0x270410b83cb07ba 0x31c079812b1492 0xcf47718f2f0ada 0x203c19683570b9e) (w 0x3592079c0af010e 0x292406d850d016a 0x203c771856d0256 0x2714057c0f3015e))) (q (q (w 0x2b3c81240b5810e 0x18e472280870dae 0x2d42e78a8b0ede 0x11f2043c357101e) (w 0x3cbc6b287330c22 0x1dbc04381911dc6 0x203c1ab85cf1516 0x2bf2043c0b50c72)) (q (w 0x2d6205879f1efe 0x3ce37782f11809 0xeba10bc02f16d9 0x1bb468e42a996f6) (w 0xf2e2d185ec86af 0x2792205c4b11c75 0x278c4ba88e3144e 0x116e82c84ce88b3))))) (q (q (q (q (w 0xe3a11fc23f075d 0x1dd4192438f8cd2 0x7341d7445f8ece 0x11f64068bdc839b) (w 0x165449b8565099d 0x1d943b8832489b3 0x138e01d89c6864b 0x1b543a344e993ae)) (q (w 0x8ee11d83ae89df 0x181c599876d1e71 0xbbc34b85091df2 0x85448b8c1f189e) (w 0x19da177c6ff100e 0x107c3b6859f0c2e 0x345c79c80a30846 0x201c37f8607096e))) (q (q (w 0x3be464589c68847 0x1bfc17782150846 0x2d12177c917100e 0x3aba211cd1f0962) (w 0x38446089d70b96 0x1d8478a44f381b6 0x230424280e10c7a 0x1e2c2b68a9b0b12)) (q (w 0x3be227ec7870372 0x31da281c6090c06 0x12cc2b68e950196 0x142629488848197) (w 0x1d743ab85119f22 0x14760af8f648a33 0x1b3a293c4fb0af9 0x284106452b89f6)))) (q (q (q (w 0x182c0c581730496 0x155c05f45318862 0x152c20d8018817f 0x1121cec39d0182) (w 0x2c14125829b0b6a 0x155c077814f1466 0x25742e88015016e 0x1143da8018816f)) (q (w 0x23ec176829b0a76 0x2ec0498095160a 0x1e4c4ae839d016e 0x9cc16f40958ba2) (w 0x2de12783df0126 0x5cc49280a51469 0x22ac35a85ff0862 0x5dc180832d0f7e))) (q (q (w 0x2ee0c2817f0fc2 0x87447080671801 0x1fec40288ef0582 0x17ec05f84de829f) (w 0xa84342814f0be2 0x834720842f053e 0x23a430983af03c2 0x41a05fc3010d56)) (q (w 0x238a0a7c15711f6 0x17dc0a782738ba2 0xd3c55683df0126 0x234c39b8177017e) (w 0x5fc18080bb0d56 0x9cc07788e2817f 0x3be556842f0126 0x53e18086ab11a6)))))) (q (q (q (q (q (w 0x15402d809511c5 0x2fc0a7834f00c2 0xc04355873711a6 0x2ec0bf81770876) (w 0x285407288de80ab 0xd2c5528a8703f6 0xdf44928a571ff2 0x5fc18080bb00aa)) (q (w 0x3b44492853080ab 0x245c44e88e50862 0x5dc18080551182 0x1560c2817f0312) (w 0x15202dc11111c9 0x255c47140958222 0x15402d80950177 0x444455405b82fe))) (q (q (w 0x5fc0c2805500b6 0x16e0c286e080ab 0x2c64541861b0531 0x7b46c183cd100a) (w 0x234290803d0602 0x1c2c3db87fc812b 0x10f40a6831b0272 0x12dc286408d811a)) (q (w 0x1fec3da84b5100a 0x2341e6870d0ffa 0x2dc55680950682 0x237c39b80eb0132) (w 0x44c02d817f11a6 0x10ec08885f70216 0x2392046c05502ee 0x234088809582fe)))) (q (q (q (w 0x61422088bc811b 0x6b482985ff0d6e 0x2d4c180805b1da2 0x243204cc055011a) (w 0x55c194831b0eca 0x48c4b3809703a2 0x5bc58e83cd020e 0x3b442ff81ad0d6e)) (q (w 0xc042188fb1085a 0x10f409488de812f 0x5440ab809304ba 0x80c08383cd04e6) (w 0xd3a05bc8d3040e 0x1cdc18080b701de 0x5dc046809711a6 0x137a05bc05502fe))) (q (q (w 0x37cc1708dd9111a 0x17dc1698d350146 0x20146ea86ff11a6 0x2d4c0bf8737016e) (w 0x5dc02a808d012e 0xf6c4eb40978132 0x3be4510890b01d6 0x62444e860d0126)) (q (w 0x50c0d68b75079a 0x10c47d8842d1da2 0xc0404c8097012a 0x15602a808d02ee) (w 0x1672046c17f0175 0x287c2138a151f16 0x4442fc8abd1ff2 0x27ba046c301011a))))) (q (q (q (q (w 0x10d44f482e101e6 0x242c3808a7d184a 0x2854480809313e6 0x287c0f083f3084e) (w 0x44455e8ff9179e 0x25402a81770602 0x2360468189113a 0x61404bcae7117d)) (q (w 0x236046905300b6 0x25e0c2809720a5 0x1df436488311a19 0x175c36c84c48133) (w 0x25740d58338816f 0x3ae4fd889a817f 0x25c05b80bf0312 0x16aa05bc30102ee))) (q (q (w 0x8042868fd70dba 0x25745af8bdf0156 0x4342eb83e301d6 0xce407540ab884e) (w 0xdc14940ab8156 0x41c5e68af302a2 0x2ac2eb83e314f2 0x11fc2fc8cb6806f)) (q (w 0x1b5c009801d0032 0x13147bb876f0f62 0x10ec05b80370826 0x624046837d02ee) (w 0x2ca201bc0970bae 0x5c0c888930bf2 0x25c01b801b0022 0x13242cc40378312)))) (q (q (q (w 0x3a9c5208ea9172e 0xc6c21e40ab8bf2 0x30c2a680a1010a 0x158417083df16aa) (w 0x2ac2fc818b0126 0x244c44d8111157a 0x2341be817712ae 0x542042c189012e)) (q (w 0x1432055c12301ca 0x2de2898c9702ea 0x5dc05b85fd026d 0x21402a8815012e) (w 0xa3a05bc43b006e 0x17cc44d850d12ba 0x227a05fc5130c4a 0x2262072c8a1007a))) (q (q (w 0x205404b8177017e 0x154042843b006e 0x2c1a05fc189016e 0x2f4c2dc843f0e3a) (w 0x3be0bb853d0c4e 0x329c37786bf01c9 0x2fc2fe80ef137a 0x229445488a70d1a)) (q (w 0xdc0428815016e 0xdf41d780550876 0x275a01bc189011a 0x1afc042c9f1152a) (w 0x1bbc4f4803d13ce 0x29c7af40b793de 0x177c2e587e90a06 0x1f5c76481110f46)))))))) (q (q (q (q (q (q (w 0x29e3cb8a7907c6 0x241c21f87a710cd 0x27c43be8a6f1f9e 0x2dc24f84fb014e) (w 0x25c0ac81770d7a 0x27ac4d38189113a 0x2d0c160843b1032 0xdc02a89f313de)) (q (w 0x29e046837d075e 0x31bc21f848317b1 0xf44f3808519b2 0x29c3938e2113d2) (w 0x20644f78b430582 0x25c1be83af0876 0x1544f989eb134e 0x271a042c08d006e))) (q (q (w 0x10fc5e885b9089e 0x27cc04b813b17b2 0x29e01b89d700aa 0xf8c2ee8d970ebd) (w 0x275c3c980a713e2 0x25c1be81770c6a 0x29e01b8917011a 0xdc05384e913cd)) (q (w 0x177c1ec40a7810a 0x9fc2a6831d1df2 0x92c36c809305c2 0x245c1f18afb0316) (w 0x15640938ef8816f 0x9fc673831d1452 0x28f4583843f0d7a 0xf7c3d2877d0f2e)))) (q (q (q (w 0x5dc17080930a9a 0x642ac8b54817f 0x54c48581270142 0x153405f85b9087a) (w 0x62c1ef809305c2 0x10ec40b8917157a 0x29c2f380b713e2 0x25c0c4889d010a)) (q (w 0xdc02a89f302ee 0x2ec04a4037811a 0xde01b817f00b6 0x156470801f11c5) (w 0x3cbc4e3405b91ca 0x337c2cb84f90196 0x1a6c55d40858ada 0x7c4ea408d8ab6))) (q (q (w 0x3ea2049c9e513e6 0x134204bc60f1dba 0x1ebc65840a79016 0x21e400f887a816f) (w 0x2fe4028eb08177 0xeba072c0bb1215 0x156c16540ef8d42 0x48e00d80e4821b)) (q (w 0x12e2093cb0d06f5 0x17e428141298c12 0x4e60c4889c826f 0xf5a0a1c79f17e1) (w 0x423c5c1414d81da 0x54600d84ba829f 0x1f320a9c79103a5 0x1e6c278416f8c0e))))) (q (q (q (q (w 0x6ae01d892a82eb 0x32220d6c01f1e4d 0xc045e541d18f5e 0x7b640282d283a7) (w 0xfaa100c36717cd 0x1e6c025420386d6 0x81e1b683848097 0x321a139c17f0945)) (q (w 0x1dfc28b427f803e 0xa663d08a2c8527 0x60214fc4751071 0x1e6c1d0418186be) (w 0xa0e14382828597 0x522143c6f70b59 0x1e5c2544149876a 0xb7e3a98a7a85a7))) (q (q (w 0x325213ec65504f9 0x1f4c18642ed86ce 0xc6e3a784ae861b 0x1c218ec35f0791) (w 0x1e746ba407186aa 0xa2e3d0828a8673 0x8ca1a5c01f0745 0x58c0ee42338cf6)) (q (w 0x2a4c6c6832482c7 0xeba1aac7710eca 0xb641d742d785ae 0xb6e16d83ae85b3) (w 0xeba0e3c1c7075d 0xb341d741c5838a 0xb8e17183ae859b 0xeba172c2e5075d)))) (q (q (q (w 0x1a4c1d743678d3a 0xe1634f83ae86f7 0xeba1cec697075d 0xdfc1d743a18d32) (w 0xe061c083ae86ff 0xeba173c2e7075d 0x1fc1d742d185a2 0x1e603c83ae80ff)) (q (w 0xeba03bc077075d 0xdf41d741cb8396 0x8d611a83ae86fb 0xeba0fac1f5075d) (w 0x7e41d741f783ee 0x7fe0ff83ae83f3 0xeba0fec1fd075d 0x73c1d741c98392))) (q (q (w 0x1f603e83ae839f 0xeba114c229075d 0x7ec1d7422f845e 0x8e611c83ae83f7) (w 0xeba11bc237075d 0x84c104423d847a 0x836109820c8413 0xe1a0edc21303b5)) (q (w 0x84c35143878426 0x20610980808747 0x339a109c2130711 0x1e0c0ae43898f2e) (w 0xebe08684cc82bb 0xf263c881cd0c99 0x19ca1ebc2e50479 0x204c32643d983fa)))))) (q (q (q (q (w 0x335c57a831287b7 0x16e43ae8b5887bf 0x193c35e87c70f86 0xf7e3c783df0366) (w 0x2e4a1f1c3670791 0x2b4c1a6846703ea 0xcb41bf8111083a 0x17dc484906c869b)) (q (w 0xb221f5c01f0ada 0xa3428c42c999ca 0x1ae419b833305f6 0x104e3d283ff1f22) (w 0xc41178c4d01c9 0xf5e1bf83d6883b 0x3d62216c55b1add 0xdfc11d8347038e))) (q (q (w 0xb6403c80c2838f 0x8241ce442f811e 0x1bfc3b6866f0cee 0xe0423444359cca) (w 0x113e37c84208883 0x119e16d82d104b9 0x68a23ac3b51d15 0x47a0d1c1cf0926)) (q (w 0xdfc5ed447f809a 0x1e7c19b448383fa 0x17e4471449f87fe 0x12543c78e348947) (w 0x28410644a98b9a 0x1fec5ff87f8895f 0x12e60e78238896b 0x12545c284ed1f71)))) (q (q (w 0xf7c72689c71d7a 0x1e044e2856d0f1e 0x1f144e485b90c62 0x1e9438d819119b2) (w 0x39c07244bb8f02 0x174442780ed098b 0x15b472489c70332 0xefc4c588bd138a)) (w 0x274c25d83a5076a 0x25dc9f712e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,157908631861047200754963323571790759903236),(3,77077913200372031916605492),(5,1823994134176776196),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,15101239497),(18,178125984538633),(19,16107708528),(20,3800484172986658881542),(22,72846230253990346096820357),(26,16107044928),(27,100609676443681),(29,132506520821961),(30,127008962437172),(31,1144053406526529648),(34,77078245444448234050519202),(37,279253966913970183),(38,4353900032388126400519),(39,262464748901864310168371920935),(40,631422266302691421989530214441),(42,15100788766),(44,959377232085688413),(45,1294366),(46,126457260597391),(48,896320791733747847),(49,8855450585157605097673),(50,954832948380049463),(55,9335065932722716860578),(56,2576153255606599785452628997480489),(57,14905541226988472623148),(59,110510113611816),(60,79723788017704),(62,110510113595432),(63,110510650499112),(64,648593671881523241),(66,1139532765810933906),(67,139103321989175),(68,4685981958661636407358),(69,5111771407403501718994231305486532),(70,9335137999664482885833),(72,21103969179246096722171381075090325522),(73,2080894),(74,123155906043937),(75,5192925808548345712372336549134494),(76,563017030543646797),(77,116561186054256),(78,130302598054029),(79,4422080338314117699579800034803847),(81,1153061708313116883),(83,1139543211977056444),(84,626473226745130336671664742468),(85,66497856775239681491230772),(86,77380144830927622167339181),(87,9335065928324132298805),(88,262462633466165444101101944862),(89,1013430876397641887),(90,4686022464666782310447),(91,9445881522748867059900),(92,1328620168083259436),(93,123704857116804),(95,1148550411231920336),(98,557140121105095484698547978397),(99,1139543211977121980),(101,9335052417525788237986),(102,8523427206779299446931),(103,140202833256595),(105,138546787041310),(106,1491011),(107,4868335444996472794894335831359633),(108,100066162565253),(110,123708011634800),(114,9798992004),(116,117107988783156),(117,9335065927772095619088),(119,132506789158952),(120,117107988668468),(121,4685981958661636341798),(122,140200551833772),(123,116558702747701),(124,32989040255009),(129,68009604530228557247660084),(131,1080950232232017972),(134,123709689569481),(139,2398355985748245798933),(140,106115288719412),(144,8302034742798030348381),(145,10939842692),(146,67102393593621030745907342),(147,81922609283100),(148,13892837511),(149,1139534415078768788),(150,1153060607929073883),(151,68010157747890537482051728),(153,1071984270166794406),(154,571987942693027871),(155,14966947999),(156,123154966519841),(158,309517050082104427102773518358),(159,279808000370424893023302664236),(160,1013430875927601297),(161,571987392802971689),(163,106115153920052),(164,4612172442925030350868),(165,860276043876368440),(166,981901830580838533),(167,9335137974922450968628),(168,1013422079834775699),(169,8449478081654073696308),(170,17047003262),(174,170159960956102633712411874417619782402077),(175,69827310379055),(176,1153061707440677054),(177,527400239652400104080341901353),(179,73752592523262043945484401),(180,1139536614907355286),(181,14094557334),(182,123708951306387),(183,140203236384969),(184,117112150016204),(186,30240126844950),(189,819742003734683782),(192,508942495712010257),(193,1085491218744877215),(195,4612194960923167006737),(197,67102135271651103913255057),(200,1966243),(208,8301940153461960220805),(209,5111761501465224981105808101122088),(210,77380661380308926490812592),(211,127007687172231),(212,9445867996554339098780),(213,77078356138427324688515124),(214,1035951624051925126),(215,123709353885760),(216,1139544861311721650),(218,32947065759496695808598024),(219,2576158205552002931318699212455973),(221,9408965508355497402529),(224,10773132750418941878276),(225,10773348923201055662084),(226,95118829191208),(227,4705996928217275731088006416736296),(228,125905692565544),(229,90718635196456),(230,125905154768936),(231,125905155432488),(232,9408979014206577189026),(233,7121267465752837111860),(234,125905155432500),(235,139103321989303),(236,631421963886624947013768462493),(237,1026915284114505769),(238,527400239504812618151795007529),(239,1026915284114505781),(241,306289358847890951042154355266372820607005),(243,4169256928723025199145),(245,3837386668882283233287),(246,9408924968809408069794),(248,4612100378732915884061),(249,262474118076930293647676858374),(250,100617059360808),(251,96218475716648),(252,127005338427432),(253,100616522227752),(254,127005875298344),(255,127004801294376),(256,4612194960923569856553),(257,292763116192899092),(258,1040455772629491847),(259,522446697188892677),(260,819750800901324841),(261,14094229639),(262,1035923583015108649),(263,76473561119670491103543349),(264,1035927981531652230),(265,105565531840553),(266,140754603065563),(267,1098995420221218949),(268,572025879736918108),(271,9003051565391755378821),(272,4612140912779635007517),(273,9445818456958840709280),(274,2576175536713918035250196687077405),(275,69827377856572),(276,101716033871912),(277,9372026980363983765705),(278,2576175535806227546357594954498079),(279,101715899654184),(280,544758000149532182776164556934),(281,98532140303073885314392142),(282,128105520898088),(283,6789194543930004275240),(284,8560118009300832780328),(285,8560118003803140194344),(286,8560118009300832550952),(287,8560118009300698333224),(288,1000293939306801604551535665184),(289,623995533130310267332200112324),(290,1153060607592603709),(291,1031445275242692756),(292,168799662255817198137249762238712055562262),(294,1004372544281042975),(296,314474553079809162984198832194),(297,1013431975707672717),(298,572008833481105439),(299,1031445275242373253),(300,869295345343185055),(301,549702808171365005138026365031),(302,102266259734690),(304,35061062630344910472355885),(306,4021660454836207198228),(308,4685981958108189401125),(309,4169459613796068098093),(311,8855477602355510395012),(313,35737819283487),(314,562980743303954461),(317,572025879400980509),(318,72544072401402750844305521),(319,76473450466227645402628272),(320,15101067328),(321,572014334193311791),(323,314474553079813667132507963450),(324,67099478629706081159807031),(325,4685936896273862246447),(327,1013427027905683604),(328,1153061707440578720),(329,4686036001857030864941),(331,31435871654545605244936233),(332,31435871654542306642804758),(334,828762948495392820),(335,3911115110478942609412),(337,572025879736934494),(338,631425893449107672498020360374),(339,314468810017930061362114166815),(340,1031427681042202664),(342,4685765759487485222944),(343,990909030104334388),(344,2398355983548618637329),(348,4686035975465530138644),(349,100615649919123),(351,572024230469156911),(353,2576175540340806282650965108047902),(355,876598),(356,21103969179244888091409592485492883472),(357,34088551882783),(358,106114751782952),(359,572024230469034015),(360,132503030849576),(361,38388006967747942472499229),(362,4612194982366663901220),(363,106114751766568),(364,97318390079528),(365,132503030833192),(366,5192928275054083547759193950183465),(367,77077212210552893074104390),(369,106114751537192),(370,132504104607784),(371,132503030603816),(372,68727664902236),(373,4686036006804967137335),(374,4169256927623043686432),(375,1148550411634606273),(376,554003234286264358),(383,14646976032994075500562),(384,12282388532),(385,12550823988),(386,12013690932),(389,1040453573807431815),(390,5132046386948660105942762339450932),(391,37783433390990833404936269),(393,270246767524872212),(394,2535593386344478243053819394375721),(397,626471412470813048267707555908),(398,8190926382508928327721),(399,117111142899764),(400,846777896022474804),(401,9002857885867223318580),(402,1130506872912248884),(403,9002839868169239298100),(404,9002857882567748780084),(405,1080985420899664029),(408,2576143351784017126993728188547103),(409,279253966913847318),(412,38387232159433359519793199),(413,4685936901221664596009),(414,1139543211641413805),(415,1416247061962499978175765609681405525509685252),(417,1031441426146369683),(421,604184563050077048023656579220),(422,58337423097458341394489384),(424,77380144830940816575168676),(425,72846082535910471099473972),(426,9261094283002015547444),(427,1044962122311213167),(429,292188910518474554870438731817),(435,132506789388328),(445,128108608659496),(446,101717106917416),(447,106115288719400),(448,106115287646248),(449,105565532897333),(450,128108474212392),(451,105565532897321),(452,633898146602546530435076145214),(453,9298167940976811319452),(454,69218124440399974285623348),(455,72543998654958853726175284),(456,9224385467181551575197),(457,105016045478050),(458,574474001443068562581738504324),(459,1031441426146181172),(460,1144052860663316669),(461,1139543210634780829),(462,132506789404712),(463,100067571884085),(464,128108608430120),(465,1080992019110461481),(467,4279937391515746607124),(471,8560302679977648242884),(477,157908631861047200754963323570142096556038),(480,9224371956382870790301),(481,14899790003),(482,3726535067654991224852),(483,1148550411231813822),(484,8560320698773867495464),(485,1576312102623756318),(486,851275997957562420),(487,139100906020916),(488,1139514621251829917),(489,106115557072948),(490,106115556941876),(491,72846340790326953545629736),(492,8560329705973257527336),(493,604184865318429929679805145141),(495,38053735731339574712175744941281443893),(496,139100905906228),(497,8892362092100639424552),(498,2878011867357325082628),(499,1393950400152392775371474128913746846206492713),(500,9298023808194401632309),(501,77077507516133543381188742),(502,77078282130749906077515828),(503,70126220915305778919956615),(504,1013430876397371551),(507,14352044306644888551455),(508,9408979020254092689609),(510,572019281391788079),(512,1148544909445423236),(517,1148544913673699529),(520,574474001885745343664644087861),(521,21104030026473698899040575318445711382),(522,9445881510652964102334),(523,869299742987010207),(524,140200686117036),(525,1098998719897116820),(526,6752256019234743697448),(528,4353927054535982620742),(529,1148550411634589897),(531,860288145685758111),(533,1148522919883980959),(534,8892375605650247983240),(535,7674624745369370665000),(537,1148531717923266719),(538,5192928280801167199922137614106758),(539,69823350833183),(540,1144019320927789214),(542,66497856775238581174181940),(544,77378373754336014173110312),(548,64380760693736904388812860),(549,38387748699819012279222310),(551,38387748672796864625107014),(554,309519165997544756919495245870),(555,2576138398512776533970430170873900),(556,9372081013110997237854),(557,72845824317529935047622789),(558,8449622212786611527828),(559,1022420481855356980),(560,8560329705973928763527),(561,574472187980534149944628756612),(562,68726724976693),(563,1085469776657268776),(566,73752924452052735045443636),(569,68725651185693),(570,562985691240636436),(571,572019282063188051),(572,571992890495377430),(573,572019282063188035),(574,76473450290564717329252404),(575,2393581855892524138257275651424263),(576,950348591616016516),(577,9408879915220948369448),(579,178125984538628),(581,633902378027427675418155098274),(587,8560302679977648242821),(588,2576175538829649030650676776525855),(590,123709152682185),(591,4685765759488022167574),(592,1026932878649892996),(593,123710025138206),(596,125909182619853),(598,1085494517682479270),(599,69519654846967387146805289),(602,77380661335267431517880482),(604,70126146975193350708174888),(605,623991602645184052146660089887),(607,1035941177416278150),(608,628946084066479752377378791590),(610,959353042293014660),(613,66498779337650835523969156),(620,42207857199140497996365410265264685192),(621,1098995421161300116),(625,132506520912085),(627,34088551882774),(630,15101288598),(631,77380144857962414540718253),(633,9335133488366729207829),(635,292764215905869846),(638,5132004291242233066776521305661481),(644,33854018585813373099032620),(645,4685981958109330333737),(646,131956026753228),(648,21103969164386584899639153138088656940),(650,1013422079834775687),(654,4686031508154149117999),(655,508963938873499696),(658,69827377619015),(659,2576170585860566069517697589723166),(661,37480722248666069948809260),(671,62126769553425),(672,1148557008301383839),(675,7637857378905661513864),(699,9003029042996780089491),(701,887265758219247657),(706,120960574849172),(710,1130537661654278292),(729,571992890830946335),(735,1085494519159070921),(748,1139542661952872654),(776,123709152657543),(783,1148557009375502524),(793,15436906723),(795,1008893186472861749),(796,139101174472756),(799,623995532539951397781544075412),(800,4280113054993441464356),(801,72544367756486159990448306),(802,571992890562445343),(805,1062977070777794724),(808,140204712927422),(810,131953677492356),(817,72543851117021866593648692),(820,8449478085502699847732),(821,619043772936270750636192448662),(822,631424986422665531154534555798),(831,1153061707440529568),(836,1031445275578376398),(839,1085494519158644788),(852,15101288583),(854,463901001746030623),(856,4686035980413533855775),(860,563017030409134125),(861,8560302673930334167202),(867,38387195054275478918782998),(870,13429788193594314162220),(883,1080994217999302828),(884,1135039063399170220),(885,9445881518349881163976),(889,4169432591651031146543),(890,42540468503563585627910612355464724636),(894,21104030011616605038728964089338888248),(896,1040432681274720391),(903,1085498367583961289),(904,1148541613930717359),(906,1080995317645164718),(908,1144045712428351662),(912,855785096552530079),(919,2398355983548215984145),(920,572025878461554743),(921,120960574447668),(925,1099002018432000147),(927,544758000333995134207485255813),(929,4868352778273491740967050589519924),(936,3318039),(966,14899470483),(968,16443547700),(969,16443416628),(979,563013731471810620),(980,563013732344012859),(982,572022030170808351),(989,1148557008301629602),(995,68726725247036),(996,1148538315798208669),(997,4686036006802416959543),(1005,1153060608667254972),(1007,1153061709319651535),(1014,69826371108926),(1015,572019279445549073),(1016,6973378202357989711904),(1019,77380661420846272885686447),(1037,1031448024424554697),(1038,571987942692929567),(1039,1787965337157812228),(1040,1085494517749588101),(1041,1751958533056086060),(1042,8302034753246343700625),(1043,73751559374979630942552116),(1045,77380587633858429953376356),(1047,3252517),(1051,1769972931565568044),(1053,1783483730447679532),(1054,3252551),(1055,1819512527466643500),(1056,1842030525603495980),(1057,9408979020254428274894),(1058,1130524467044843668),(1059,3318085),(1062,1139527817203261573),(1063,544758000333995134207485255828),(1064,544757996422839463842226282537),(1067,9408924968811823866001),(1068,3318087),(1075,32040039506528530462162974),(1076,8523355139288583299234),(1077,262470492037476332793191841836),(1079,67402300447969143364706342),(1081,8486529217771300364329),(1082,113260906021007),(1090,33854018585804027250196524),(1096,1148550411231920335),(1098,252230719479586836),(1099,9445872477611964604468),(1111,140204712927451),(1113,116558367203465),(1123,67405252300894482151415941),(1124,106113676853276),(1131,66196547657539709675143308),(1134,1135039063399170237),(1142,38387453520367191903887401),(1148,35737819201567),(1150,9002857885867223064628),(1154,1135032458007085123),(1157,123155101302916),(1159,9408852909568116138141),(1162,9445872508951535780027),(1164,9335137996365679403184),(1166,463901001410486289),(1168,139102516387988),(1171,990909030103818292),(1172,9224412494277075681458),(1175,292764765661798429),(1176,2398355983548215975953),(1177,140204713058511),(1179,1144037465621373086),(1187,65965332877622918834555750471885463573),(1188,8892371089404626256068),(1189,8560329705423703163013),(1190,35737819324445),(1193,950359587537739910),(1194,9408852896371895943302),(1195,123709353599028),(1196,572013781216206879),(1197,77379665184065854175879303),(1198,117108525670452),(1199,954868684588818493),(1200,1139537164662710374),(1201,1044962122311065735),(1202,9335137994716411928752),(1203,131951194325124),(1205,1035927981531652233),(1207,14899961991),(1208,572019281996062758),(1215,70126220825214540153864254),(1227,626473526762809309505466318900),(1232,1139543211977195725),(1234,17614360195764928077464281604348329988),(1236,9445881516146965102751),(1240,42540184500298836850315801370118889542),(1241,8892375595753301155976),(1244,4612100382582213353492),(1245,8892362091551219843205),(1247,292763116058705949),(1249,37783101282014371540017193),(1255,7121271975400583823510),(1263,1139511871331786804),(1275,69822679785503),(1281,69825297080375),(1286,1153045213558087825),(1287,21103888032272592409060712196186931231),(1288,139103053611036),(1290,828757449729155124),(1294,292766964819157021),(1295,855785096552300596),(1297,8302030215556687446044),(1298,572025880072405054),(1299,572025878461472799),(1301,35738154885151),(1303,7564052382712138514580),(1304,563017031214735420),(1309,132506655170767),(1311,9002857885867558862900),(1312,123708951306390),(1313,9002970490153102188677),(1314,959382182840803380),(1315,77077913376038260135559344),(1316,140754468741339),(1317,1067469668241768548),(1318,9408979022452780179644),(1319,9445818456959444811977),(1321,508967237945262128),(1322,9408668240539762811030),(1324,30240126828564),(1325,127008962584742),(1326,127007687516310),(1327,572025880072536158),(1330,572022031244599355),(1331,122059280867463),(1332,572024229194113079),(1334,126459139850345),(1335,69827377872958),(1338,860223266714157088),(1340,16980549684),(1343,1139527816062410804),(1344,959370087072161844),(1345,846777894210412596),(1346,905332937381265540),(1348,571992890830938160),(1350,9445872506202152812694),(1352,855785096552300691),(1353,9002839868169843277876),(1356,1026937826451808308),(1357,1139527817807241364),(1358,1044947826982305928),(1359,1139514621251829812),(1361,572025875844210733),(1363,959379434061930643),(1365,8302034749398522765457),(1366,1148522920622260386),(1367,4280113056093489889316),(1368,1022420481855488052),(1369,1139527817807241268),(1371,141304224686144),(1373,76473450493253093336817872),(1374,87421711704116),(1377,572019281996005438),(1378,77380513756812893629415629),(1380,869299193969295412),(1381,72846562326919316090921136),(1382,631415919036201982025327157380),(1383,9335137994716412084412),(1384,77078319244940828349309135),(1386,3726512549656854339604),(1387,139103322218702),(1388,959379434061930644),(1389,139103322153108),(1390,139103053717710),(1391,508942496047759377),(1393,1099002568590713010),(1394,1139516820879081524),(1395,123709353812127),(1396,4685765759487552258079),(1397,1153061709319880926),(1399,9408979020799620145204),(1403,4279914871868275204132),(1405,139102919057565),(1406,4353710855362368151590),(1407,571992890495377446),(1409,2398346976348961234961),(1411,69827377856604),(1412,106115154305076),(1415,9445818464106941382829),(1416,1148557007496159389),(1417,1148555905367113890),(1418,125908376780933),(1421,633901471333153050184327233708),(1423,1080989268317282413),(1425,1148519072331456564),(1426,73751743860435316169031732),(1427,292187098568775819360322641958),(1429,1040441476292984872),(1431,117111478329396),(1433,1148545463832297679),(1434,8449437548706731819060),(1435,66498779337645338905329716),(1436,8560320691626237272116),(1438,1103486374659940518),(1439,1148548761561579679),(1440,7859209280796557885492),(1443,8560320698775009263749),(1444,633902378470167539337678536756),(1446,66498779238544706425299091),(1447,62870636653085369849487502),(1451,1031445275242299525),(1454,959367336615452819),(1455,66196547783641049131622548),(1456,14899912854),(1458,563017031214342189),(1460,140754602827983),(1462,134154714382484),(1463,562985691307704349),(1464,851268844621643832),(1465,633894821650777291323883446432),(1466,77075441242078467832651828),(1467,4279937392065435312148),(1468,572024230469492830),(1471,1044962122512515238),(1474,127008694223055),(1476,13288775827),(1477,13289054355),(1478,1148555359034024119),(1479,8560320698774203703348),(1480,76775645027646455489872070),(1483,14698143894),(1488,314470321470415540720478142508),(1489,486444288650321940),(1491,32989040254996),(1492,1153061707239112827),(1493,544758000333995118814121066557),(1494,633883637574137181230851162269),(1495,77380587539285585618550941),(1496,702644564997996597),(1498,9335065928321650016309),(1500,1153054010859184288),(1501,9445746390018416697501),(1502,4949472508331970144644142394802229),(1503,1026930679424852100),(1504,4612194982366663966756),(1505,1103508367442821320),(1506,141304359002176),(1507,4685765759487082487825),(1508,8449568153646620778548),(1511,828762947891413044),(1514,1130504672546816052),(1516,69827377741886),(1517,9408708773487305965734),(1519,5131994375935777747448446611333268),(1520,126457259827241),(1521,16913170549),(1524,1080990368634232943),(1525,1044962122310688903),(1529,869298643609600052),(1530,140202833658006),(1531,9445881521098123124919),(1532,69827377520690),(1533,125908377215124),(1534,35738154770449),(1540,1076461478293684399),(1541,4058752127206894788649),(1545,140202833756310),(1546,4685981960860659482665),(1547,8302025738900263403679),(1548,828762948696850495),(1550,4612194981816908029988),(1551,9408924972108614082722),(1552,1080980468465541161),(1556,563012082741321796),(1557,9408852893623251124383),(1561,4685896363877215756310),(1562,77380661380303427791585442),(1563,1135017067729657917),(1564,572025879736934462),(1565,131954817966121),(1569,3726535069854014447636),(1570,130857387729097),(1571,77075810226508334890238102),(1572,4685765761687112384543),(1574,101167352037523),(1577,67100917543319268211089506),(1579,35667370430758769427996751),(1582,9408771827179080376470),(1583,77380144830929270763659426),(1584,131956697792617),(1585,131956697890921),(1586,131956832239721),(1587,8191223664071108960410),(1590,9445818456959444811983),(1592,900819991635959871),(1594,1135030266232430748),(1595,981896882443313314),(1597,4612194960923167137824),(1606,1787965339640979460),(1610,4169256927623245013024),(1612,801728155182334099),(1614,531458844648726547),(1615,77077913371531360362569890),(1620,4686036009553142226975),(1621,68723168157725),(1629,463901001746030614),(1635,604183655986723406334272274580),(1636,62129588469840),(1637,4612194980714644938793),(1640,4353710855362368127007),(1642,995412629462950021),(1644,572025879736918076),(1646,115462211100807),(1647,14899888263),(1648,563013731270230075),(1650,572024230804594735),(1653,1080981019094589574),(1654,127008492896457),(1655,9445746396066267529375),(1657,9408924967160811716770),(1658,8412237773999182356521),(1660,4685765761687045275679),(1661,3726494533608875917317),(1662,563013731270271035),(1663,1148557009174143198),(1665,4280131070491999150116),(1668,7047187691703095410726),(1670,59380540940356),(1673,680074332206170120),(1676,77380661434358720095813794),(1681,1153045214363558048),(1682,4686035980413735206944),(1683,4612172464368527114300),(1684,108312969494662),(1685,4611978784842518364191),(1687,127007888842902),(1688,5132053817308941951305837886832797),(1693,855784546461073567),(1694,10067107911),(1695,6375923735),(1696,522476387627212868),(1698,35667111960142564081082390),(1699,531460493849018399),(1700,1148557009375469775),(1703,9224471041622993944754),(1704,1000289707807993887083500838944),(1710,115462211297415),(1711,1148548762098712766),(1712,7859249836836194402440),(1713,4949465080691734459407733284421783),(1715,8855437071609339568285),(1717,127008492921033),(1718,14898749463),(1719,1044962121103253640),(1720,1085494517749588104),(1726,999914578212274322),(1729,633902377326298265033976938658),(1731,77077322994619921527349381),(1733,31435871780643096209276935),(1735,3837386691973973729321),(1736,1148519072331612319),(1738,342311508388257798),(1739,9335011878530863874207),(1749,115462614098079),(1750,140202431004822),(1752,1459208065340842005),(1753,1040453570586206340),(1754,1013427028106666141),(1755,1044949476249747589),(1756,70126110207823587592184006),(1758,680108419080183861),(1759,4686022496006085025847),(1761,77380661434356521609445582),(1765,122059281064071),(1766,1040453570586132612),(1768,574474001553717500177336778888),(1770,1148550411634614491),(1772,1148541614132084886),(1773,9445746396065931976861),(1774,35665710007592961953751062),(1775,9335137996365948010660),(1776,1067478469435760772),(1777,98531808225646813721149518),(1780,144296838723706291112892663817567299846148),(1782,631425288912419899384035377314),(1783,17114554566),(1784,1000289707807993885983989227552),(1785,77380144799411770892746909),(1787,1076486768202145926),(1788,563013732343971891),(1790,4685765761687112572960),(1792,9445746389468392456351),(1793,137998776655934),(1796,9445872513900143747292),(1799,72543150154257864512987270),(1800,17114554518),(1803,8744279165676620128324),(1804,42540427933790804040315581583260950596),(1806,110511590006879),(1811,14295810198),(1812,117111277412487),(1817,14899290247),(1818,134155184283844),(1819,4353900032386247680047),(1820,127008693805203),(1823,562980743304069149),(1827,77380144848956865694474416),(1828,127007888695431),(1829,9335151496718194344093),(1830,1098999269653364869),(1832,127008694296777),(1833,62129655554115),(1834,990909029500035205),(1835,141304358510704),(1838,1049465172316979241),(1842,9445881521099398504670),(1843,4353706353412075347990),(1846,8228180212511533465736),(1848,8449545644995674964101),(1850,4685968426419123314710),(1853,77380661380308926557970608),(1855,8486502188486216974470),(1859,70126110248358183530209478),(1860,9445881514501254660255),(1863,140202833756295),(1864,9335178530960543547549),(1865,140202028425417),(1866,139102516781257),(1868,1098998719897100436),(1869,125908847075529),(1870,16846143623),(1871,42540468498608802787177069223349813432),(1872,292768064666533917),(1874,5571448165806331281446),(1875,123708548309127),(1876,8302034745000006516893),(1879,139102986608788),(1885,8892375602350102446216),(1886,887309742778802308),(1887,6161744002556537618502),(1888,1013431426489106632),(1890,1139534415078768836),(1892,626471413208899039531325980860),(1895,2150190453584401461496005454520324),(1897,4611978786491785977888),(1898,2576128490155799620174094440783916),(1899,71637415128354257066598598),(1901,1144046262788145329),(1902,9371954918371362455710),(1903,17614360195764928077432756408097587204),(1904,4279914873517609754644),(1905,139103322153156),(1906,5963320608758734235036160794886150),(1909,1148557008704381135),(1912,4612100380382988746797),(1913,131957436235919),(1914,1013427027905249413),(1915,262460819745340580137078677510),(1916,123159933731020),(1917,77380587593335931865243849),(1918,292187098568775816061720510486),(1919,12027849154241111842822),(1920,2398355983549021282333),(1921,4611978786491785797661),(1922,1148550411634647241),(1923,4685936896273862271023),(1925,1004372544080191591),(1926,4611978786491785805853),(1927,68723839320093),(1928,14899667091),(1930,3726494533608876089364),(1932,1153045213423599775),(1933,17047535735),(1934,116558701961237),(1936,67102983947979283514835076),(1938,38387896309805347112812623),(1943,139103322153093),(1944,5963320608758734235036160794886167),(1946,463904850170945567),(1949,14905446628856040955950),(1953,292768064398032927),(1963,9408965510005369086174),(1964,869299743725289634),(1966,572025879535214623),(1969,2398328960301452754964),(1971,4685981960860726730799),(1972,1148541614736023735),(1973,9445746397715535241373),(1975,8301958181607116439685),(1977,8892375605650314879142),(1978,9335137992517052792977),(1980,140202028228767),(1981,572022031244574771),(1985,1085493418036633764),(1987,5172633491494854327299237135769750),(1988,1153061708447400155),(1990,1035927981732978822),(1992,572024230267854903),(1993,636377653975247134263221035196),(1995,48519174853271107922676982811491205124),(1996,4685981958111276572703),(1997,69219305189672520399831240),(2002,9445818460256972906672),(2003,4706083592785844875715963922743428),(2009,131956697989225),(2018,2150098845719558045365482201071620),(2019,178128199131140),(2023,69827377872990),(2024,9372026984762030276809),(2027,1130507972356915350),(2040,131956832010345),(2041,139102516387987),(2052,1040457422299799716),(2056,1026935627428962436),(2057,139103322218524),(2059,1031444175731146949),(2061,531460493849042975),(2063,564563529583925776382690467982),(2066,76472970819349935096955080),(2068,139102919499972),(2074,9445872508951536099516),(2079,8892375592454497812616),(2086,8265123246852460323013),(2088,4685981960860659916841),(2089,123155771826209),(2090,5132068672287477158941551637012628),(2092,1085487370991116421),(2093,1080933736537448515),(2094,4685765759487887794205),(2095,6973441252752772825119),(2096,4169256927623245013021),(2098,1148541613326737591),(2099,633893309312767021187264168093),(2102,14899912902),(2105,16443490502),(2107,1472735356159115308),(2111,32947139713126520039424028),(2113,140204713033953),(2117,1035942826683719814),(2126,140202833780886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2697164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c2f485eb08a9 0x30e4128840f0812 0x12ec7f889cb0dde 0x274c4e6899f0e36) (w 0x289c4f8440986e2 0x12ee2e0850c881f 0x12620b1c6bf02c5 0xa8c187840d058e)) (q (w 0x12663d286ef1872 0x3ec2f3875918a5 0x10342738ac30fd2 0x22f2264c6ef0f2e) (w 0x378470183a51d22 0x5a420285b320ba 0x25cc0eb8ebd1316 0x271c7978ee313ee))) (q (q (w 0x6442048371138a 0x179c2cc44098e36 0x15b469789e916f2 0x179c085808489a3) (w 0x1a042648b7912ee 0x2b7226fc71b0322 0x19542c18589118e 0x1fac206897710d2)) (q (w 0x27a42588d6b0bce 0x1e2c2b684d109be 0x1c6c0c889d70812 0x16446044df8f2e) (w 0x279c35f82d3160e 0x25dc3768655188a 0x35ac2f38a2714be 0x27ac4d387970e36)))) (q (q (q (w 0x27a4340849880b3 0x134426f89f100b2 0x16620489a70f02 0x14bc2308db701c9) (w 0x311434886311fa2 0x1644eb44098962 0x3b3c6ca8f1488c3 0x133c03381b50436)) (q (w 0x21cc681848509fe 0x1dfc4f589a703d6 0x6e453689e906e2 0x20846db80ef13ce) (w 0x2e2c08980e50042 0x7ae31b8976836b 0x36dc4f48cbb01dd 0x42408780e51042))) (q (q (w 0x3ec0da897703d6 0x134624489d68437 0x36e2038c33b00e1 0x86c71384cd09a2) (w 0x3be42b98cec89a3 0x13442a88545026e 0x27a434a89f711ca 0x279c3bf871b00e2)) (q (w 0x1c6c03889e90962 0x27c2038c9e70efe 0x275c06d816309fa 0xdc403889ef14b2) (w 0x1c64f381b90d16 0x239478a875d00b1 0x27c427e8d9701b6 0x27bc4bb891702c6))))) (q (q (q (q (w 0x271c4eb868b06e2 0x27cc296821b00b3 0x31dc0b58e930b2e 0x15b42c1902915ba) (w 0x279c48b878b1d2a 0x3574262858489a3 0x7fc4f444c58ada 0xe0c6868271046e)) (q (w 0x38a403b86bd0dce 0x160c0b38ec9090a 0x1e2c74a884d150a 0x23044f885dd1fe6) (w 0x245c21d83b3076a 0x18d44eb856d138e 0x1672138c9ef074a 0x27dc07d88e5026e))) (q (q (w 0x38a43cb89770492 0x1774588816713e6 0x263c4f583710276 0x271c4f88e950f16) (w 0x4dc472424993ae 0x1674274c9f709bf 0x29347268bb113e6 0x3a543c5856d1d5e)) (q (w 0xa2c83b823289e3 0x239409b8d6b13d2 0x146c74989f313ee 0x27ac1b884f115ba) (w 0x1e6c4eb89c71d2a 0x1f47368adc8467 0x21407284911c9a 0x8cc4bb8d5d1716)))) (q (q (q (w 0x1e2c12488c10756 0x15b44e3891713e2 0x27bc1d281bd13ae 0x8ce0d98271131e) (w 0x3a4c35f8b0713e5 0x1e3c2dc8cd513ce 0x9262b68a431caa 0x27a4676846109bd)) (q (w 0x27cc3d282510dde 0x27ac4d384e11d26 0x7fc0b342718ada 0xe845c886750ece) (w 0x1bb437789e902c6 0x27ac4d387e104a2 0x59e38d832b0d7e 0x47c61488550049))) (q (q (w 0xad40be89e91046 0x4f4393889d0742 0x133c54e853d0aa6 0x2e9c02983bd075a) (w 0x25dc47280db0462 0x182c27a848915b2 0x165c28680fb0caa 0x59c4f98def1c4e)) (q (w 0x269c35f82710656 0x1c6c2b689eb122e 0xdc44eb89c70492 0x239426489e8804b) (w 0x4a44f9840912ee 0xcac0728e931c52 0x944f38e9b0686 0x275c4e382490e36)))))) (q (q (q (q (q (w 0x123c3c7808a804b 0x19e43408fb313d2 0x271c4eb871b004a 0x3242c240258f7a) (w 0x1f477c890b0b52 0x134c2a8854500ee 0x37bc77c408b899a 0x59e4f98e930253)) (q (w 0x4dc4bb88e513ee 0x22c24884891d7a 0x29b46978ced0962 0x15b448b86790d16) (w 0x271c4eb803b13ce 0x2394513816682fb 0x122475e813712ee 0x12c469789170922))) (q (q (w 0x59e2b68ced0bce 0x3be401785a90b09 0x15142af80530102 0x1334269808b0aa2) (w 0x34bc67684b102ce 0x3ba040c56d0d2a 0xbc1df84d303ba 0x39542c289f11182)) (q (w 0xec4f385a92052 0x8844f84167965e 0x116c74a88c100fa 0xec4f38ef9029a) (w 0x59c2cb41ff965e 0x271c597837103fe 0x3920b3c9d70ada 0x133c7138b8900a6)))) (q (q (q (w 0x16242d48ef90a0e 0x7fe4e3856d0b06 0x39c0dc81f11181 0x7c62dc89f1063e) (w 0x7fc0298545099d 0x7c454280e51c4e 0xec4f389170afe 0x1ab447241f1938e)) (q (w 0x8866ae8cdd12ee 0x39c46083bf10a1 0x7c415782211216 0x27c404089e90ada) (w 0x271c4eb803b13ce 0x6f414680b881cf 0x197c2108f3105ee 0x19c08f8e3f04ea))) (q (q (w 0x23942a8817909ae 0x245c708860b18ee 0x1e642c280db13d6 0x5f404089e90c5e) (w 0xdc42c1878b13e2 0xec4f3856d055e 0x129446089c713ae 0xfcc75f834e8173)) (q (w 0x129405c89f317b2 0x3247888b890bce 0x1dac2c2890b098a 0x2044f4862f0f32) (w 0x160c3c589f102fa 0xec4f3856d055e 0x2e64bb89c713ae 0x38fc21082f71741))))) (q (q (q (q (w 0x27a482c84a50b42 0x1b2436584d709a6 0x5f413d807d0102 0x269c15780b906e2) (w 0x3574077803b13ce 0x275c2b689c712ee 0xc7c48540c98f2e 0x16e423981f1965e)) (q (w 0x271c4bb8d5d0192 0xaea064c9d70ada 0x16bc2d887790b02 0x389c319830918ee) (w 0x3af443485991216 0x357448b84910912 0x151426642218ada 0x3a548148c771df2))) (q (q (w 0x3244f94249922e 0x25dc110824913e2 0x275c4e380ef0076 0x11412781308193) (w 0x108430086ed0b6e 0x59c26b84a520b2 0x2e43b2800f00fa 0x1e6423985b90b06)) (q (w 0x7c40be808113d2 0x245c4bb8d5d1ef2 0x3bc01d89e70ada 0x271c4eb8e930276) (w 0x4c665581f08173 0x5f64e389d70966 0x5f4713808b0b2d 0x3bc4eb856d0172)))) (q (q (q (w 0x1dc09840b9938e 0x2e4064817d09a6 0x2e64e380ef13ae 0x269c04884071bd1) (w 0x15a476a409193d6 0x2642278091193a 0x3c1c551876313ee 0x6fc4f589a70f4a)) (q (w 0x18bc17a8d8b0052 0xa63cd877f06ca 0x2a72048ccd51ca9 0x9477c89ef01de) (w 0x242c54280771bde 0x271c7498091122e 0x106c77c413193ae 0x5f63c9895d15b2))) (q (q (w 0x1a2c01280e713dd 0x4c45428cdf13ce 0x176c55382311d36 0x15b448b848915b2) (w 0x271c749817d0122 0x2b32073c7bd13ae 0x3a4c0488def0b92 0x39c74a89f08263)) (q (w 0x5f409883711df2 0x245c4eb89c71d26 0xdbc1da81dc81cf 0xdbc0b141318d16) (w 0x7a414c41638d16 0x36c5fd89d683bb 0x3be4303859c849f 0x9c6708891718ee))))))) (q (q (q (q (q (q (w 0x2f1452687df15b9 0xecc4f8898f0f16 0xad62b683a5077e 0xaee1d98c4313cd) (w 0x1bb43b08d090ff9 0x7a43d08c0b1b1e 0xd0e173823e863f 0x10865d380db0891)) (q (w 0x2d1a105c20b0421 0x113e1bd8631039e 0x2fec2278bb114b9 0x15b43408fb313d2) (w 0x12c46e844618e36 0x1241f244c58742 0x8432e865f0de2 0x3ec32a81e1023e))) (q (q (w 0x1d8417c834917b6 0x27a43cc831705e6 0x107c4728179098a 0x2e9c4bb837f1ef2) (w 0xad41b8878108c2 0x230448b89a701c2 0x133a024c71b138e 0x3a5424482af0716)) (q (w 0x3a4c2b68def1df2 0x12c431985768717 0xe5c56e83050c7e 0x12cc59b8a851682) (w 0x245c3c98a450716 0x263a1c5ce930ada 0x1264e3838b0092 0xfcc21282cb11c9)))) (q (q (q (w 0x1ed45fb87f912ee 0x3bc4d98ef90c02 0xe2c02489ef1cae 0x1264e38e93131e) (w 0x3bc25284c71361 0x1e644e3803b13ce 0x165c826808a8597 0x3a4c2b68def1c4e)) (q (w 0x27a453682cb01de 0x395c17782e50076 0x4a2045c9c713de 0x4a674984890986) (w 0xdfc20f86551521 0x38415a8ba712ee 0x22c38d812903e2 0x12403e807701ca))) (q (q (w 0x263c07388c1138e 0x16e474d89e68093 0x27c423989c30117 0xad41b682711d2a) (w 0x23940bc8d130597 0x19c5d389771ef2 0x5e615a80e106da 0x27bc01d8ad513cd)) (q (w 0x38415a817905df 0x14c713417986da 0xf960f8836d8966 0xbba0bcc12902f2) (w 0xad407083790596 0x22e04584728597 0x32c4f882b51996 0xbbc48b82cb0b2a))))) (q (q (q (q (w 0xb2e15a80e106f2 0x27bc74d8ccb13cd 0x3a544f885510a0e 0xb2c6f78ef91ac2) (w 0x3a4c0bc838b056a 0x39c02489c71182 0xec11080b88093 0x2e64e380e71182)) (q (w 0x5e61b486bf0291 0x22a15ac5b908e5 0x25dc05c89ef02f2 0xecc07089c7174e) (w 0x22e07388c10092 0x3abc05cce4d1761 0x1e2c74a8add04e2 0x15b4073808b13e2))) (q (q (w 0x7c2045c9c71d26 0x22c1c580770252 0xf92045c9c701ce 0x27ba094c38b0252) (w 0xbc5d8417985da 0xaec01d8178805f 0x22c09480e10766 0x23040248185138e)) (q (w 0xee4830404981ce 0x275a073c3730117 0x151404f40498092 0x25c0cf843909d6) (w 0x394042836d19ba 0x53c74a8a8108d2 0x245c53f863908fa 0x2cbc2b687930092)))) (q (q (q (w 0x289c4724085938e 0x337c66e85e7013f 0x1de2094c04913e6 0xc1454085770732) (w 0x124094890b0e66 0x27c4597856d0f26 0x194c31980850253 0x27bc01d814712ee)) (q (w 0x4dc04f414f938e 0x2adc094409f8bce 0x25dc3298633029e 0x27bc01d898f028e) (w 0x242a094c9c713ae 0x53e533859d0212 0x4dc304848903fd 0x363c47284a5029e))) (q (q (w 0x29b402489f3103a 0x279c31783650ca6 0x5e60f489c70076 0xd9409b881d11c9) (w 0x5e41c0419f83d2 0x27bc0a389770252 0x271c5978793131e 0x3dec668412993ae)) (q (w 0x41320bcc365081a 0x2d041828c991d32 0x53c48581f10956 0x2cbc3c9891714ce) (w 0x3a5415189f083ff 0x23940ff85e7026e 0x1bbc4e3879d02f2 0x7c2138c04913e6)))))) (q (q (q (q (q (w 0x35741c782bb8442 0x4a438d827112ee 0x245c4e3856d165e 0x1952094c9d7131e) (w 0x13620a3c1470e36 0x69c0298edd0a8e 0x15b402481f1055e 0x69e6b584b11a5e)) (q (w 0x122409b8c3311c9 0x1244f9871b034e 0x35ac2f38d2f01f6 0xfbc14a8208834f) (w 0xe0427584ad1f4a 0x2adc31c8085012e 0x35ac25887930092 0xd940d389ef0d2a))) (q (q (w 0x2cbc697814712ee 0x27a44e389d7131e 0x4dc472840f0252 0x35ac2f3804913e6) (w 0x2cbc697814712ee 0x27a44e389d7131e 0xfbc0f840858252 0x1a5404284e50912)) (q (w 0x25dc1b281a713de 0x2cbc69784b1028e 0x263c09489e9138e 0x2044f8408593ae) (w 0x154409b81eb007e 0x34bc2588d6b0436 0x275c01d804913e6 0x4a6042898f0e36)))) (q (q (q (w 0x197c0648ecf1c7d 0x59c04884a51182 0x1e5c4f589a70042 0x29b41b8804913e6) (w 0xec4f389e90c5e 0x23945078a5e8193 0x42c7888b970bce 0x13ac2d080c91216)) (q (w 0x15b46ae832d134e 0x26431782930442 0x279c3d289e914da 0x1244f987970076) (w 0x15140da816a828f 0x6d648b8ef918ee 0x24dc2528ebf04b1 0x242c7888b8b0612))) (q (q (w 0x51c0da84e10192 0xfc11089f10526 0x1e5c2b6832d1aba 0x1c6c536804913e6) (w 0xec4f389e90c5e 0x13342528028807f 0x3a54244855113e2 0x27cc03880ef13ce)) (q (w 0x18da064c03b0092 0x1244f9809f029e 0x2adc70b874a829f 0x36dc242814f13e2) (w 0x3be463b8545099a 0x3bc4f38787122e 0x1244f9807105ca 0x29b401f89770192))))) (q (q (q (q (w 0x263c09489e90076 0x38620f5c9d7010a 0x40a456e87b1090a 0x13ac3c3878b156e) (w 0x53c24881668413 0x8244f88029094a 0x25dc06481eb09d6 0x4a44f48a6d007e)) (q (w 0x1244f9803b13ce 0xa64eb8085131e 0x23946b38cab1181 0x269c3408499013e) (w 0xfe4f7878113ae 0xfc4f484e91ad5 0x1afc13d403f93ae 0x102446089e70193))) (q (q (w 0x34bc258810b004a 0x4a64f7804913e6 0x12644728111172d 0x25dc09489e90d02) (w 0x1244f989a7007e 0x1e0427289ef13ae 0x8cc09b80ca807f 0x2e9c4fb831911ca)) (q (w 0x8844bb82f500e2 0x13cc814848f13ce 0x1e041b8803f13e2 0x275c02489f3122e) (w 0x21401fc4e509d6 0x12ac19541298052 0x11cc460414f804a 0x53e4f785b9029e)))) (q (q (q (w 0x1bbc01284b113d1 0x1afc13d82511182 0x53c74d89e71f66 0x1244f989eb134e) (w 0x53e4eb802593de 0x88432a807d099d 0x279c619897700b2 0x3ec02489f306e2)) (q (w 0x177401784ce80b3 0x16474d8bfb091e 0x165c47285e70a5a 0x31dc2b68dab02d6) (w 0x27c4017ce951df2 0x245c0148129029e 0x1d8a014c08513ae 0x271a02cc79d08ee))) (q (q (w 0x1740b940298052 0xc1c0e340858b3a 0xb5c16681df04ba 0xe840fe823d0476) (w 0x3be463b903e8253 0x34f4044414f922e 0x67c18e40899586 0x59e02489f30052)) (q (w 0x12142e387b10151 0x59c0778249029e 0xec4f38443074a 0xddc1ff827113de) (w 0x414c3c9804913e6 0x275c4e38e950052 0x35741cb82ba8153 0x3e4c04b41678ada)))))))) (q (q (q (q (q (q (q (w 0x53c2a285c70f62 0x33e434a8d71074a 0x69c09b89ef11ca 0x3a5405489e919da) (w 0x1e4c1bb804913e6 0x275c0b389770ada 0x25e0149053138e 0x414c04b8f0d13e1)) (q (w 0x25dc1ff83771182 0x27cc4e389d702ce 0x27ba04bc0290092 0x33b40d3852d1ae2) (w 0x25dc2b6802906ee 0x275c04b817d02ce 0x3bc0a740a9938e 0x9c404f89ef063a))) (q (q (w 0x2acc4f880a913d2 0x25c4ae841b15b2 0x1e4c2b6816712ee 0x1244f989c713ae) (w 0x46c23c40978052 0x25c014804913e6 0x32c6de859c813f 0x27cc1ff879f122e)) (q (w 0x275c04b80290092 0x4dc80d88e48153 0x27cc3cf8e950152 0x275c04b80290092) (w 0x2a476989f08153 0x1244f983ff013e 0x27e014809706d2 0x51c07789b30369)))) (q (q (q (w 0xec4f380810262 0x25c4eb856d004a 0x27c404f89770052 0x6d411090288103) (w 0x275c2b68e950076 0x27e04f8977012e 0x27c01f802f13ad 0x271c04b89170102)) (q (w 0xfe0198216805f 0x2c941948387045d 0x239404a8c488103 0xa402489f306be) (w 0x4dc0ff4095874a 0x3a41828081012a 0x1e4c0f8890b0912 0xbc014843b165e))) (q (q (w 0x3fcc4f84081865a 0x37f41da83b31182 0x242c038807f0272 0x27cc0178033091e) (w 0x204014835f0092 0x23043c58e4a8067 0xa41da83b313e2 0x1c407c8dfc80e3)) (q (w 0xd7c2b680810066 0xce014804913e6 0x88409884d113e1 0x25dc0b3802913ce) (w 0x19540b585d88103 0x1e3c012803f13e2 0x15b4017803b1d36 0x8a41a7402582ce))))) (q (q (q (q (w 0xc2422183f30692 0x1fc48581390216 0x884040807100fa 0x25dc0b3836b004a) (w 0x15b401780290066 0x4e43974025938e 0x271c03b8075113a 0x38a44bb835f07fe)) (q (w 0x1244f9802500ae 0x275c012c02f0052 0x8fc7c6823a8053 0xce16f87c4805f) (w 0x1bf201fc1cd1669 0x3b8202bc3ff0f96 0xdec5bf4071875a 0x1e41a1408183fa))) (q (q (w 0x1a0427189ee812b 0x74a04bc9e914da 0x27e1e98bf303ea 0x1f5454f85070fed) (w 0x29e43d786d7016e 0x4400b81228153 0x14c36a8fa6816f 0x643008dad19e6)) (q (w 0x1ca400a800d150a 0x2da43a4400d8e56 0x71419140158e0a 0x33cc375877107a6) (w 0x1c38286070376 0xd6457b40078702 0x7e47b940538f02 0x7a459340cb873a)))) (q (q (q (w 0x48e2fa8c6c81f3 0x25ca09bc2d10e31 0x51e043813983ae 0x263404381d712e9) (w 0xa5c14480f8829f 0x40d46ef4167881a 0x2dc1b381cd061a 0x1b5416d874a82d7)) (q (w 0x3a3c73f417d86ce 0x2c3c6f6419f8bee 0x8da0d3c6ff148e 0x6ea0dac0830392) (w 0x2d045b9871106aa 0x41b40cf8e8f0a66 0x67a0ddc5f70ada 0x15b483687fb0a66))) (q (q (w 0x136c25d41c78bee 0x14320e9cb410b0e 0x3920b0c41502c2 0x4e009801d0032) (w 0x17dc1e387f90f6a 0x1d242778e5c8033 0x376200ec5490e0a 0x129437680fb0146)) (q (w 0x7a416e80f90666 0x20a0efc3790bee 0x17c6ec408383ee 0x1bfc05184350cee) (w 0x17e2fb8e650eda 0x4c2aa86db0e8d 0x4a02fc05f096e 0x2ee400940a38446)))))) (q (q (q (q (q (w 0x7ae0ca8f1919de 0x28a052c0a5095d 0x190a051cbb91a46 0x2e343fd84b10ee2) (w 0x17dc20f906506fe 0x844228823883e3 0x2b413b800d0032 0x2dc64f85f719e6)) (q (w 0x1d2438381a51c8e 0x36077855b05ca 0x1ddc3fc84511525 0x256c7478e9d0ed2) (w 0x1922056c67f0bee 0x6963c486df0392 0xc9a0e4c1c5147d 0x10c47c341f78396))) (q (q (w 0x2c6a841ff8c16 0x7ec0898bce8413 0xf840e441fb86fa 0x8220e4ca7906fa) (w 0x82619680d5193a 0x1dbc74e8df70b2d 0x2c8a108c7f90ff6 0x129c32d421786fa)) (q (w 0x65c0c7888e8437 0x19440a582908443 0x27620a5c8011086 0x2684009422385aa) (w 0x4c2a48e7a8453 0x20141b381cd06a2 0x1ed42b98390845f 0x4400b80ba8467)))) (q (q (q (w 0x2b5c68c40118036 0xb5c20c846a802f 0x20240cc83d508e2 0x10645d4401b8702) (w 0x2ee1d283d30f8a 0x165a11dc0111855 0x78411b423d8ede 0xfcc2158afd05b2)) (q (w 0x4341f84249816e 0x9c64998ad684b3 0x60644d818111c5 0x10bc45f818b11c5) (w 0x62e0bb818502fe 0x1d8409f821b08a9 0x52400285bb0b7a 0x3c742398e3f00e2))) (q (q (w 0xaac15e81a1117e 0x62c2218447050a 0x372c78880e50042 0x15744d189dd016e) (w 0x1e043408adf1136 0x2692002c36b0f32 0x16e407d8cfd1de2 0x6cc412824901ae)) (q (w 0x238c11080e301be 0x351c5d38af7117e 0x25d41c182f5129a 0x278c44d807f000a) (w 0x268c4ee814b15be 0x27841b587810bee 0x26344ed879913ae 0x404c1fc4005938a))))) (q (q (q (q (w 0x141da83b313c6 0x164eb898d138a 0x22fc1f985d50031 0x20141b584730886) (w 0x9c44f183b50b72 0x201405f867f02ee 0x26344eb80050ab6 0x7d454f4005938a)) (q (w 0x3d432a834711fa 0xc041be81c9188e 0x2d240d8401994f2 0x2a431980130c02) (w 0x29e449987ff0356 0x6415240d795de 0x31200cc011138a 0x20940cb84d50b8a))) (q (q (w 0x3d6008855d00fe 0x198c083807d0345 0x1c546af413f9d4e 0x17dc1c28b8f0d76) (w 0xdf41a381f50022 0xe4c11f414b8602 0x441c282a90296 0x52e0e5807d06fa)) (q (w 0xc840228c090799 0xc040838a1517aa 0x48609087c6808b 0x48209fc385027d) (w 0x486473888f0d7e 0xf0c21983cd0651 0x31400981cb20e6 0x3a9c1198663020e)))) (q (q (q (w 0x2b7c1108ea90242 0x48638d80110bee 0x72c83983c30651 0x63c3318107018a) (w 0x442fb8ea70466 0x271406b8018818b 0x11200cc011000a 0xdf478880e50396)) (q (w 0x122c009404583f6 0x293c00885d50b8a 0x3920c5c5f7100a 0x3c440ce81c5012a) (w 0x7ec10b81ed06fa 0xca2008c0110bee 0x317c3548e1102f6 0x26a461a81030bca))) (q (q (w 0x7343c8817d1f06 0x2014527818b0ab6 0x3d40c040958bee 0x3d64f08385027e) (w 0x23e41db82fd1dbd 0x312081ca2b1a8e 0x40c4718121074a 0x1bcc31d87a90056)) (q (w 0x276431786bf1852 0x244c022897501ea 0x278c2fb89a313ba 0x2784340879917c6) (w 0x3bcc59f85e48057 0x50406180c104a6 0x1162ae85f70326 0x840a581c10445))))))) (q (q (q (q (q (q (w 0x20b40fd8f1101ca 0x238c50e83f712ea 0x226c1f9807f008a 0x61c22182ab057a) (w 0x22fc4af818516de 0x644f183770056 0x278434089d70bee 0x27744c68005138a)) (q (w 0xfcc019401993b6 0x3a1c33e84a50886 0x5dc008809513b2 0x2fc33f895f0b72) (w 0x156c402818b06ee 0x2f8c4f189d70bee 0x271400c80ef01ae 0x276c4c68913000a))) (q (q (w 0xd141c98236800b 0xb8c03f823e8023 0x11bc16690668033 0x66433f402b8332) (w 0xd6417a8e3f117e 0x53c4f18809138a 0xce002843b13ae 0xcc4ba86bb03e1)) (q (w 0x6441c289d71012 0x7c2022c9c5000a 0x16ec0df829f0a36 0x11cc6868c1d0b7a) (w 0x25d41bf81d9117e 0x53c4f186bf0066 0x1144ec89d71012 0x276c4ee81910876)))) (q (q (q (w 0x9e4e28005004e 0x45405d80cf0649 0x3a745628c130b72 0x3e2437a850d0ede) (w 0x20242fb823b0352 0x6c0a789e317c6 0xe044e2843b13ae 0x3a7a00dc005004e)) (q (w 0xb5c5898d830bf6 0x7d44eb880908d2 0x107c180809f17b6 0x64401383810036) (w 0x3433f401b800a 0x6c40389c513ae 0x6c38d809b000a 0xfbc2404005800a))) (q (q (w 0x102c5fa84970aea 0x4a006ce510962 0x1db40d38b330aaa 0x375440285f71cca) (w 0x120c3b88b8c8037 0x27141d0800c804f 0x85400940339226 0x11649987ff0152)) (q (w 0x2562fb8801002d 0x200453c8eeb002d 0x2c6f840178bee 0x275c01980048137) (w 0xce1d184d6800b 0x1384255852f1b71 0x7446e18aeb0746 0x21d204fc8031226))))) (q (q (q (q (w 0x31740b98fd7014a 0xc7a054c11103fe 0x16642ce876f094a 0x2a621880a88177) (w 0x1ff41a782a10419 0x63c054406180c2 0x351407d80ba8153 0x29543bb866c8177)) (q (w 0x79c12287228183 0x1dc406040c38582 0x12d2060cd910222 0x9b45a740c58832) (w 0x35e1818ae2819f 0x304c5fa876f00c1 0x1a4405640618bee 0x92c10640ad92aa))) (q (q (w 0x3a7408c8bdb1b06 0x27c37a89750ee2 0x20242fb80051226 0x31483280ac813f) (w 0x20242fb84b1001a 0x2a62fb80a8815b 0x22bc08685f70c51 0x49c23640c59002)) (q (w 0x1e4418081130caa 0xfcc7a188e281eb 0x53c32885410582 0x304054410386f2) (w 0xfcc64a817f11c6 0x17dc1098201076a 0x278c5b788bf0876 0x25d44eb83790206)))) (q (q (q (w 0x2a600289e10582 0x6741d1807b1ce1 0x175c0378db71dd6 0x3141fc810d15ae) (w 0x372c4b38541115e 0x182060c5f71e22 0xde45fa84b114ea 0x275c4e289e10582)) (q (w 0x2a401b8301000a 0x1374243406192ea 0xfdc1f38c2910aa 0xea407a844513b2) (w 0x111c1d283b9076e 0xb0434689a313ba 0x444471803713c2 0xc43f88328818b))) (q (q (w 0x1da40098f6f1166 0x33b40b784b11ca2 0xdc03080c513b6 0x3044f180a90602) (w 0x27146e589670042 0xde44f089130876 0x275c2fb8f11000a 0xad404f403192ea)) (q (w 0x4340cc8621117e 0x1dbc4e28ced0cfe 0x20245c68f6913c6 0x17dc018898d029e) (w 0x30a018c97513ae 0x253437683f32026 0x20040a790830ca2 0xd8c4f0868d13ae)))))) (q (q (q (q (q (w 0x2762030c031000a 0x2fd434880fb027a 0x2ec4ed84b1001a 0x244c03089e3138a) (w 0x278434689a313ba 0x1401883630f36 0x276a006c9d70bee 0x5c37683f301f2)) (q (w 0x244c4f190830ca2 0xd8c3cd89e10d1a 0x344eb80050062 0x1861608272802f) (w 0x66c44d8c211239 0x2024056867f13b6 0x244c0ac8061131a 0x2784018800d13ae))) (q (q (w 0x2dd204fc9c5000a 0x3aa450a850d0866 0x22fc119818f0cc6 0x10ec1608b6f070e) (w 0x275c2fb832d1226 0xc41b18017001a 0x238c4e2800513c2 0x65433f400d813e)) (q (w 0x238c006898d1012 0x364eb89c5013e 0x20146a4812d0451 0xeb467040178bee) (w 0x1143838a9e8063 0x375402f40458c3e 0x33cc12588050dfe 0x17dc37f87fb083e)))) (q (q (q (w 0xed418a405f900a 0x4a04fc3fb07ea 0x65c42b8df3003a 0x7617088050316) (w 0x275a054c3b506b5 0x26e200bc00d002e 0x2fc00e85b91e3a 0x1448985f703da)) (q (w 0x2c0c44d800d0ac2 0x5c4f189d7076a 0x3c0a00ec00506ea 0x372c45f820d1832) (w 0x92c4e280510316 0x3448985f703da 0x278c4eb800506ea 0x5e00e8301002e))) (q (q (w 0x10c474486ed04b5 0x1e6400b88e30bfe 0x344eb880513b6 0x17dc21189c4802f) (w 0x275c00b800d003b 0x129411e87f8802f 0x17dc0ef82dd07e6 0x1e6c0068805000a)) (q (w 0x275c002837500a3 0x275a00bc01712ea 0x3400b89db003a 0x271478289d8802f) (w 0x5c342868b13b6 0x14200bc00d000a 0x141bc89d70d0a 0x1406e8974800b))))) (q (q (q (q (w 0x2634006871b13b6 0x17a002c9d7002e 0x26344eb8005183e 0x16489800d002e) (w 0x364c184f711e1 0x7da00bc10901c9 0x7632a830106fa 0x14605b88090375)) (q (w 0x3b412b8449113d 0x407a02fc5d11556 0x259c24d889f0326 0x7bc04d40ad8212) (w 0xa6407180df023a 0x274c4b983b508ea 0xdac4e889cb139a 0x3fc4252859901f6))) (q (q (w 0x337c25f853319fe 0x354002856d0b2e 0x114c22881b48137 0x3c1058b13177a) (w 0x1fd41488a0d1ed6 0xfac38886eb0422 0x166404d898b1012 0x165c66f84bf0a66)) (q (w 0x2dc02480050ada 0x28c40e18274801f 0x17c16f882d117a 0xaf416283f307ee) (w 0xed40bf84470886 0x27444e589d311c2 0xfac010898b06e2 0x3c4432a8111058e)))) (q (q (q (w 0x12467f800f065a 0x422c7f884a50b32 0x165c66f84bf0a66 0x2b2007c0050ada) (w 0xb141598c7102ba 0x614223844318f6 0x273461b88bd13a6 0x255c4c5837713a2)) (q (w 0x17c1c0805080bf 0x16242dc804919fe 0x1e4c5a0801d0b0e 0x422c2708533001e) (w 0x16647f884bf00ba 0x142b6859719be 0x7c012400f816e 0x3e002800f003b))) (q (q (w 0xdec80b83db048d 0x16dc1cf892880a3 0x1e3c2b680510f6a 0x252028c631000a) (w 0x25ca02fc0b70f16 0x256002800f1ad6 0x233420087c90299 0x3605b8005001a)) (q (w 0x40442b18d8701b1 0x1442c286230a0a 0x2e1484e8d6b0ba2 0x3c002856d0092) (w 0x113c4614051812a 0x22ac46584010842 0x23ba04dc0b7000a 0x144110818f15be))))))))) (q (q (q (q (q (q (q (q (w 0x11d41da80db0136 0x6bc4a6901b001a 0x2e1402f909d01f6 0x14024800f0ada) (w 0x361b880950f36 0x17346b185050c41 0x20243fc81610eca 0x25427383f3001a)) (q (w 0x3c2b68b8520da 0x14024909d01f6 0x334072400d816e 0x3184254844f0a1a) (w 0x1247478b85001a 0x140078d6b0ada 0xc24072400d816e 0x19542cf834f097a))) (q (q (w 0x36c0a4405183fa 0xed469384850b0a 0x274c7608b1f1392 0xa041b8805f089e) (w 0x42740138b850caa 0x3c6b5856d0092 0x19aa013c005001a 0x19c407287f30612)) (q (w 0x18c432a805112c6 0x19e4630844f0f1e 0x15b400681fd004e 0x36002800f1ad6) (w 0x3a3c8368b8503a5 0x12405b87930ada 0x36002800f001a 0x2ef2007cc8d02e9)))) (q (q (q (w 0x119c00a836701b2 0x5943fa85d10f6e 0x1bac0e387051122 0x427400f856d033e) (w 0x9e05b88050146 0x14605b839d0035 0x2ef404780790179 0x107c233817d033a)) (q (w 0x9c2148aad0862 0x71c37580a3213a 0x3a3c845805d100a 0x67c44885d120da) (w 0x2dc00f856d00a2 0x128401c80bc804f 0x6741178015046a 0x2d0423383ed16da))) (q (q (w 0x9c00381650f6e 0x1c1444887f50ba2 0x71c02e908b09c2 0x1440cf81ad0dd6) (w 0x4274747906d0146 0x340248805003e 0x1e05b80050ada 0x1e6c006c09f0151)) (q (w 0x9e05b87ba802b 0x38fc4c5890f1179 0xbd44e68379001a 0x30ec00d8be0801b) (w 0x12400f80070cf2 0x272a00dc0b7000a 0x161c7608b8503ba 0x1df400687931682))))) (q (q (q (q (w 0xde44b9879b13a6 0x15b4747801f000e 0x41b4252909d01f6 0x6c0028049004e) (w 0x3d5c4e8400d816e 0x1d943c789c91386 0x15b45c28ec11c9a 0x7c01389d306f2)) (q (w 0x126c6af83de8037 0x4c422189c907e6 0x5fc00d819f0a66 0x41b40038379076a) (w 0x3a3c84e810b01ca 0x3457388e10ada 0x7c01389d30efa 0x393200dc0050092))) (q (q (w 0xfac20a87651d82 0x7c4048b8d083e 0x3a3c84e810b01ca 0x39c4e840518ada) (w 0x3b041a58e5d15a2 0x2d0449388bd162a 0x262c00d879312ae 0x42c07289d300a2)) (q (w 0x3a3c8368027001a 0x1c024801f213a 0x1e05b80050ada 0x2522006d017048d) (w 0x8c45d8401b8962 0xfbc03e85070996 0x12c469784d3099a 0x9e05b84890ada)))) (q (q (q (w 0x1e00385f70091 0x1acc3578f91058d 0xd6c0258fc48093 0x1e6c1b7878107fe) (w 0x13408240518286 0x3fc3a68ddc809b 0x3841d982f516ee 0xdec324405d86d2)) (q (w 0x974183834880bf 0x27a203cc0b7084e 0x155c009408f92c2 0x51405140958a96) (w 0x26e56d80c71016 0x268452481230025 0x2e42c3409f9016 0x63420b8d308153))) (q (q (w 0x392056c0b7067a 0x39205ccceb16ae 0x2ee2b6830b089e 0x1a2205ec18d0699) (w 0x12e205fc5ef0bea 0x19c425b80e51db6 0x7f41ec8963189a 0x3d62060c37b0c62)) (q (w 0x30e05b8bad05ae 0x1e2062c4ed04b1 0x2f408882d7059a 0xef441d407986fe) (w 0x40410440bd875a 0x3663cf83ff08f2 0x35746d5809101c9 0x4a048c56d16ba)))))) (q (q (q (q (q (w 0x972073ca4109da 0x2dc20b40ed816e 0x3e605b83d081eb 0x2a7a080c0b717e5) (w 0x2dc63b4103816e 0x48605b8dcc822b 0x265a093c0b71e41 0x2dc213412d816e)) (q (w 0x4f605b8bae8263 0x1aea09fc0b717bd 0x2dc75e4141816e 0x51605b8db28287) (w 0x19a2066c0b70199 0x2dc1ca4149816e 0x53605b84628297 0x1ba0acc0b706a5))) (q (q (w 0x2dc3a1406f816e 0x58605b838c82bb 0xaa0b2c0b7071d 0x2dc008402b816e) (w 0x5be05b84c48023 0x112094c0b70251 0x29047074045816e 0x319c0888a671d52)) (q (w 0x3aea05bc1990bf2 0x39403e823f1a52 0x2fc04f417b81de 0x157404e417d8b9e) (w 0x73c02084d70c96 0x1061c2807d0926 0x292448c811504fd 0x1bc743409d9016)))) (q (q (q (w 0x606258894a80df 0x61e25881fd0ce9 0xae0cc80c30055 0x1bbc3ce8f0b04b5) (w 0x8e44b5823e8187 0x25ec57388e88317 0x2940b9419193d2 0x1d942c640a58682)) (q (w 0x18c43c7805e82e7 0x1ee413c83e880bf 0x67e1e088d716be 0x2c41d80730561) (w 0x1a6034806d103e 0x113c01c884520a9 0xb5c374403982ae 0x392036c23f0c92))) (q (q (w 0x3b20d0c07d00ee 0x1db46ef4125824a 0x81405c41a39c12 0x177409f8b4d001a) (w 0x2d7c318837b034a 0x20ec0f9800e801b 0x2efa007c32d01aa 0x12c0f940398072)) (q (w 0x1e0408b8316827f 0x696131826a822f 0x238a060c37f0181 0x142075c8bf01d6) (w 0x22aa028c47901fa 0x219a07ec8b515ce 0x2c47e78ce50a3e 0x1b142dd82c3050e))))) (q (q (q (q (w 0x38413d847300e2 0x1e943cb83710f02 0x6a62268b3c834f 0x6ae44a82690625) (w 0x19720a7c14f13c5 0x6aa027c65b009e 0x75c4c241ab834a 0x1bbc0d541ad810e)) (q (w 0xae471b80b08357 0x6c63c080711872 0x6d63c08df9062d 0x15b47978ff304dd) (w 0x39340d4884e8377 0x1744724826f19d6 0x6a662681990ada 0x17442b6873f0289))) (q (q (w 0x50c0b441bf8bf2 0x13a0b4cee31e5e 0x1e643ae87610a3a 0x1dd438041c18dde) (w 0xf5c11c841d12c6 0x7f41ce82e506fe 0x17e471c80ba838b 0x71e0038a1a8177)) (q (w 0x28a0e7c78119e9 0x7460d788111192 0x1e04232907f0061 0x74e00388f28063) (w 0x27ca0ebc0071339 0x1e0400a41d9800e 0x27e2e7809e802b 0x1eb43d385eb0061)))) (q (q (q (w 0x28a018c781075a 0x34a0eec8110332 0x34a0efc0fd0136 0x3f1408b40eb81d6) (w 0xce41ff849f0096 0x37c071837105ea 0x3f607e8f1c822f 0x6d20f6c0071425)) (q (w 0x29620dac3bd04ca 0xe9a0f7cba704ce 0x2a220f8c36b0f02 0xec41b5878104c2) (w 0x42c18489ce83e7 0x281c04788c483ef 0xbdc1d58316811f 0x53c4eb41ff8f02))) (q (q (w 0x233c49089e48403 0x1c0d689f2840b 0x4fc57f41ad838e 0x4346b7413f87fe) (w 0x271a104c3a11ca2 0x22f44e289730376 0x3ae07589d68377 0x1c9428f8527057d)) (q (w 0x1bdc1fe8403086e 0x4e2105c2b31ece 0x6bc00f89d3015e 0x276a057c0290402) (w 0x6be4e58139803e 0x2ed400f8e3911c1 0x238c0fe8d3a841b 0xbcc1f9820d12ea))))))) (q (q (q (q (q (q (w 0x4ec1d982030886 0x6ea108c3710052 0x84e01481bb803e 0x238c25881110b39) (w 0xa44e284a312ea 0x84c0c28210842b 0x6ea108c71b042a 0x35ba0ddc0290e36)) (q (w 0x85e1d0807f0aba 0xb140dd89c51136 0xdc4108843720ba 0x7c4f141bb8052) (w 0x4fc0dd421193a6 0x39209fc37103e2 0x12c47288b8b092e 0x84c4e289750742))) (q (q (w 0x90406c800b0086 0x38c07080df023a 0x1c6c1b8820b027e 0x1c04940438052) (w 0x6bc108804301b3 0x25ca021c029015e 0x23a208ec98b038a 0x272c4c989e90306)) (q (w 0x3bec38180f8827f 0x286207cc80b014e 0x7c4f041c5800e 0x16cc106420b93a2) (w 0xdc4063809b074a 0x2a34084819c841b 0x1fc0d0862b01f2 0x16fc7438db91dae)))) (q (q (q (w 0x2714258855b085a 0x82c1ce880b041a 0x36407cc43b0052 0xa405781af0422) (w 0x3e4405740438086 0x1acc35782c703da 0x5bc4d140438086 0x267c2588b8b0342)) (q (w 0x25d20b7c0d5135e 0x31340d040818102 0x3e9400941298252 0xb94406839b15f6) (w 0x8364c688e3117e 0x182430180270025 0x2044ec40279ad6 0x84e5c584088103))) (q (q (w 0x10440f085e712fd 0x405a10dc3ff15fe 0x1e2c7718631041e 0x17e4173819c841f) (w 0x27c04d80a31232 0x19e463090251016 0x5a4107409b8ada 0x27142b68b850136)) (q (w 0xe9451788be833b 0x37f400980d100ba 0x2e1452e897511c6 0x2e245c58e390312) (w 0x1fc0d0889b0aea 0x39441d7810d1ade 0x10ec0ce84b1003e 0xa405781af0422))))) (q (q (q (q (w 0x5bc021867906e2 0xa2021c0070126 0x3401c405d835e 0x2b41ee818d02ae) (w 0x17744c588e10b16 0x7cc4fb856d0f16 0x36c07089c5117a 0x3600389d503de)) (q (w 0x2b6c07c80db0375 0x3401480af138a 0x10c02e800713aa 0x9c54d88aa801b) (w 0x49201cc3a10ada 0x2e440fc85390a6e 0xe843188a5b188a 0x18b41ab407f8962))) (q (q (w 0x1e04029863b034a 0x276463186c3037a 0xd407a818d00fe 0x263478e820d11c6) (w 0x81410d89f70072 0x97c0f780db01c2 0x17425883a1000e 0x34ea01cc00d0086)) (q (w 0x1dcc0a540438262 0x25d4086849707b2 0xe84014801f1ca2 0x3401c80538962) (w 0x844014400d80ba 0x142006c00d0073 0x35417a8781040e 0x27540578051865a)))) (q (q (q (w 0x1fe0068007139a 0x14433c8691039d 0x17405784b10436 0x1c049807f001a) (w 0x3dd416089e080a3 0x3ac80981970c8a 0x1fe45f89d71136 0x39482e8ff31179)) (q (w 0x39245738f2f11c2 0x1fa056c9c512e6 0x10141b889311e02 0x2b400f821500ff) (w 0xdc401480af00ba 0x1c0498051001a 0x1e4471400d8072 0x51c4e3405192ea))) (q (q (w 0x80400e80ad9316 0x7940af844a803b 0x2be34287990df6 0x47a068c1ad03ad) (w 0xb243a88069009a 0x1d8417c81c100e6 0x7fc4df84430eba 0x2534497820320ba)) (q (w 0x12407083b3030a 0x315a026c79906e2 0x3e4422b87ed0eb2 0x20aa034c3ff0092) (w 0x404c039c20b1016 0x1a437780291c06 0xe9479d800b19f6 0xce464e804b01f6)))))) (q (q (q (q (q (w 0x11e40f98117174e 0xdc402482f507fe 0x3b92005c01d0f32 0x1ca025c04f1dfe) (w 0x41420280f31c06 0x8c1d2811f01f6 0xdc43c08319062e 0x12a001c0010006)) (q (w 0x20dc419883f10b2 0x3cc0ef820a8047 0x5fc0c4843f01d6 0x8c3b083170006) (w 0x1d4480980011dee 0x1e0402481f1107e 0xe00e879906e2 0x202c0638a4b0fb5))) (q (q (w 0x704189820b074a 0x20b40018f970386 0x740f880491046 0xe80983710f02) (w 0x62410581df01d5 0x22547b181ab086e 0x2c1b880290006 0x279a001c01d009a)) (q (w 0x312025c9c7049e 0x115a034c111031e 0x2fa47cc85eb0762 0x16cc1d28acf13c2) (w 0x276403488e3080a 0x2b6c4e28975117e 0xc06d804b2026 0x2c1b880490ca6)))) (q (q (q (w 0x3432001c01d009a 0x4c27a84870d9a 0x82c4058a490246 0x1bbc00080292026) (w 0x13c011884710fe 0x7c41e2883f1082 0x743cc83710092 0x3f1c31d40018c5e)) (q (w 0x3cec1888847155e 0x238a011c62f0f02 0x3f44e2897500d2 0xa406d901315b6) (w 0x407180230b66 0x2c1b880490006 0x6006801d009a 0x378c2f6883d10ed))) (q (q (w 0x1d643d5865b0a46 0x100c3f487ed086e 0xe3cc86fb0506 0x6006801d0002) (w 0x2e00f817d0135 0x2740a081371575 0x27144ec89750ab6 0x2ddc014820b0016)) (q (w 0x10ec32987810766 0x19f433c87e1003a 0x8e00680010d02 0x8a024c09713ad) (w 0xb4409e402381c2 0x271445f89d9013a 0x82c40580230016 0x7421d86530092))))) (q (q (q (q (w 0x4340867d0cf2 0x7c4d14001801a 0x8e4cf89a70017 0xeec3b0806b08fd) (w 0x3841d981850406 0x1e641b887810d0a 0x25cc0b489c88093 0x2bec12c404d938a)) (q (w 0x238c45f804f831e 0x1a6809801f00fe 0x2714026857b1dc5 0xb1c024802900d2) (w 0x7401180af0676 0x36400680230002 0xe8401340018072 0x76028898c801b))) (q (q (w 0x262c470807912e5 0x9e00389d48047 0x279201cc007119d 0x7478e404d800a) (w 0x1a665581a680a3 0x272a035c4970289 0x17e46b34073823a 0x272c46288e913b6)) (q (w 0x238405d89c880f3 0x87c0a2407f938a 0x238c4ec84b120e6 0x25e03f801f0946) (w 0x32340ba8047023d 0x94437b883b001e 0x25c35f868719f6 0x2e9c52c83bd0366)))) (q (q (q (w 0x5bc1b8878100e2 0x1c6c655807905ea 0x276471c8408801f 0x1a1c03f801f11c6) (w 0x11e014871b00f2 0x271445e81bf11c1 0x26c1d081328137 0x1afc0f082510dda)) (q (w 0x5dc08d809702ea 0xe9452c800f0366 0x32ac03c8047174e 0xa400087e102de) (w 0x6444ed400f8e36 0x25e029807e808f 0x2104512887d0795 0x6d437b83ad0162))) (q (q (w 0x2c1c1288f25044e 0x11c04b86bf0d0e 0x1e5c0b78371001e 0xa400080d90f4a) (w 0x11e0e889c4801f 0x25e4c6818311c5 0xa4023c04703a2 0x32ac02980728137)) (q (w 0x3c01a813f0136 0x344eb400f8002 0x238a006c9e911ca 0x394425884a300d6) (w 0xe440094053803e 0xa3c60b817302e2 0xe8402940af8ba2 0x2ee00680790163)))))))) (q (q (q (q (q (w 0x23242e88bab19b1 0x22f44e3807f0ada 0x2ec4e5898b138a 0x26c01a80d90e36) (w 0x400780db01c2 0x2e40878084801f 0x2c7c46485d1169a 0x262c4e288bd11c2)) (q (w 0x3a9c3c680e480ff 0x8403f801f11c6 0x20ec1d2882f0386 0xbd41458ba714b2) (w 0x1c40da871b0ca6 0x2de42f38c3907e6 0x1bbc12886bf0f4a 0x86340878108f6))) (q (q (w 0x1fc00f801d117d 0x149443387a7074a 0x179c01480210362 0x1a4128830f07e6) (w 0x1bbc61c8b7908f6 0x6d438d86530f4a 0x1e641b887810d02 0x77445e401d81b2)) (q (w 0x25a010c98b138a 0x8c45e4071803e 0x238440881ea8047 0x1c403fc98b138a) (w 0x26e01a802900e3 0x3c1c19f401d803a 0x12a05cc37105ea 0x2e40288023003e)))) (q (q (q (w 0x11ec5b282510d7e 0x38407187a50dde 0x1a04000801d01be 0x3e06c809b001e) (w 0x764c580dd12e5 0x7c4ee4023938e 0x3e00789eb139a 0x7f41bf8b7f0251)) (q (w 0x263c4bb83a10962 0x2712028c9e9138e 0x9ec45e802b0352 0x25cc060837f163e) (w 0x1f844e5898b1656 0x12c4040402b8e36 0x61a040c01f13b6 0x7c4ed89750742))) (q (q (w 0x1afc34382510dda 0x27dc028802b0102 0xae0b7800f0002 0x25d2040c2e51595) (w 0xa0406e809b803e 0x27dc03980510173 0xae007802b006a 0x2d9482d82a716f1)) (q (w 0x1bbc3408c39061e 0x1463d287810e36 0x2e2039c9f70039 0x144014807313ee) (w 0x36400780010056 0xb1c7ae81ec8057 0x3c000802b0d5e 0xae0c780ae801f))))) (q (q (q (w 0x276a057c3710d61 0x2c447488c50056 0x12dc00940b181b6 0x41b40c7819f1dea) (w 0x22f44e285f9028a 0x36c05889cb11c2 0x2c405780d88163 0x3c21d80010f7a)) (q (w 0x2c4cf40b181c2 0x44475480e68017 0x128c4718975031e 0x7c05dc065117e) (w 0x3c05780e10183 0x15245e140c58002 0x15b43128587102a 0x17e46da818f0ba2))) (w 0x31447088bd138a 0x43de87e1015e 0x38406d800f0876 0x2c606c80b10ca6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1015861),(1,572014334193442863),(2,2089172),(3,255),(5,1843267),(6,8265046624625630707742),(7,4295401512),(8,472950223541218124266982146088),(9,14631420108),(10,4612163435725708501033),(11,87421308944516),(12,70125113998062017532010536),(13,1085494517749588164),(14,1013419874837856310),(15,15101239497),(16,1085491218676711452),(17,109958679494710),(18,1835221),(19,1638526),(20,224),(21,8301994210401518330004),(22,72846230253990346096820357),(23,574473698252265853157117050920),(24,2576175540340806174555227329650716),(25,594280740504262529977246875689),(26,16107044928),(27,100609676443681),(28,10470015004),(29,132506520821961),(30,127008962437172),(31,8449437548705657290792),(32,69219305113079986491793448),(33,824256599887757471),(34,1148557009375502388),(35,1085491209549627420),(36,262474420603618675825448394781),(37,15033204757),(38,1736830),(39,9335065932172960719005),(40,38388006967747942606610463),(41,1044962122244104222),(42,15100788766),(43,2576175536713881141762049133969463),(44,314473646496138425054232592434),(45,1294366),(46,1884262),(47,8707903660213207859240),(48,508942495712092191),(49,8855450585157605097673),(50,954832948380049463),(52,172884213875445638685382249542577507516445),(53,574474001996533944534865330335),(54,2810226050486519311394213959276384946062688296),(55,626467785988668796629067366601),(56,132506251165726),(57,68009456622971104520478751),(59,110510113611816),(60,8855473106996783464476),(62,110510113595432),(63,1085491218676711454),(64,72846562326919316090921000),(65,60452748093337568881442856),(66,69521425883034294403981462),(67,139103321989175),(68,5534595241394928672830),(69,4612194960923167105053),(70,9335137999664482885833),(71,126452159528988),(72,959377233830731933),(73,2080894),(74,123709689569425),(75,8892344070005884190750),(76,563017030543646797),(77,123708548497462),(78,9335137996365679370416),(79,1139543211977195733),(81,1153054010859233440),(82,38219808044221476516680770420911251497),(83,1139543211977056444),(84,73752592523266991680839733),(85,66497856775239681491230772),(86,16980181056),(87,572025876515299359),(88,123698615222293),(89,1013430876397641887),(90,4686022464666782310447),(91,72543851117040560036372637),(92,1013420424593670198),(93,557137098163023842558620188700),(94,14610384314609596538926),(95,1031448024693047509),(96,68009493516466398832082972),(97,470472529151328513416516927591),(99,1139543211977121980),(100,4686036006804832821277),(101,1085494518957334568),(102,1040457422702551187),(103,62870525936592130573213838),(104,8456732736),(105,138546787041310),(106,1491011),(107,1099002568590712884),(108,126),(110,123708011634800),(114,9798992004),(115,123708749979798),(116,117107988783156),(118,12483674284),(119,132506789158952),(120,117107988668468),(123,116558702747701),(128,106115557081140),(129,139100905914420),(131,1080950232232017972),(134,123709689569481),(138,119860459282631),(139,2576128494387962280992435463430165),(140,106115288719412),(144,127008492404868),(147,8191282220211509444740),(149,1139534415078768788),(150,76473819184913245789143092),(151,68010157747890537482051728),(152,105015642783903),(154,571987942693027871),(156,126458938335334),(160,1044958822501261495),(161,108314177495172),(162,127008492478596),(164,1031430430359216180),(166,70125999509342547600662660),(167,123709286219840),(168,1013422079834775699),(169,8449478081654073696308),(170,17047003262),(172,8892344059559383654452),(174,594281345004088347286016917556),(176,8449478081103512387636),(177,7858875987482875699241),(178,8855468585810406703156),(179,4503009404447798386006558039679007),(181,5192923329040936266926642786893864),(182,123708951306387),(188,572022031244517407),(189,596755108429326492121953255464),(192,1044962122244104325),(193,1085491218744877215),(197,574473698252265859756737200168),(208,110510717607976),(209,77380587593332633129156772),(210,508967238012215341),(215,15436882022),(218,562980743304028180),(219,2576158205552002931318699212455973),(226,16107159664),(227,16912466044),(228,1139511322648936488),(229,90718635196456),(230,125905154768936),(233,10604232734),(234,125905155432500),(236,1835134),(237,1026915284114505769),(241,306289358847890951042154355266372820607005),(243,4169256928723025199145),(250,100617059360808),(251,869295895434592403),(253,100614374064168),(254,127005875298344),(256,14228095040),(260,1040455222470705192),(261,16107970672),(264,16913277052),(265,76775645023141754673086647),(266,127007820529694),(267,1040455222470778920),(268,572025879736918108),(274,2576175536713918035250196687077405),(275,69827377856572),(277,9372026980363983765705),(278,2576175535806227546357594954498079),(283,6789194543930004275240),(284,8560118009300832780328),(287,8560118009300698333224),(289,623995533130310267332200112324),(294,1004372544281042975),(296,314474553079809162984198832194),(298,572008833481105439),(299,1031445275242373253),(300,8302025744947577356447),(318,72544072401402750844305521),(320,15101067328),(329,4686036001857030864941),(331,31435871654545605244936233),(334,828762948495392820),(337,572025879736934494),(340,1031427681042202664),(342,4685765759487485222944),(353,2576175540340806282650965108047902),(355,876598),(358,106114751782952),(359,572024230469034015),(361,38388006967747942472499229),(370,132504104607784),(372,68727664902236),(373,4686036006804967137335),(376,554003234286264358),(383,14646976032994075500562),(384,12282388532),(389,1040453573807431815),(394,2535593386344478243053819394375721),(397,626471412470813048267707555908),(398,8190926382508928327721),(400,846777896022474804),(401,9002857885867223318580),(403,9002839868169239298100),(408,2576143351784017126993728188547103),(409,279253966913847318),(435,132506789388328),(445,128108608659496),(446,101717106917416),(448,106115287646248),(450,128108474212392),(451,105565532897321),(452,633898146602546530435076145214),(459,1031441426146181172),(464,128108608430120),(481,14899790003),(484,8560320698773867495464),(487,139100906020916),(489,106115557072948),(496,139100905906228),(497,8892362092100639424552),(516,9372026980363983724690),(521,21104030026473698899040575318445711382),(539,69823350833183),(540,1144019320927789214),(542,66497856775238581174181940),(544,77378373754336014173110312),(551,1040457422299242536),(556,9372081013110997237854),(557,72845824317529935047622789),(558,8449622212786611527828),(559,1022420481855356980),(569,68725651185693),(588,314474553190503136026113359903),(590,123709152682185),(593,123710025138206),(608,628946084066479752377378791590),(644,33854018585813373099032620),(645,4685981958109330333737),(648,21103969164386584899639153138088656940),(650,1013422079834775687),(661,37480722248666069948809260),(671,62126769553425),(729,571992890830946335),(735,1085494519159070921),(776,123709152657543),(800,4280113054993441464356),(802,571992890562445343),(839,1085494519158644788),(852,15101288583),(860,563017030409134125),(867,38387195054275478918782998),(894,21104030011616605038728964089338888248),(903,1085498367583961289),(912,855785096552530079),(920,572025878461554743),(921,120960574447668),(925,1099002018432000147),(966,14899470483),(968,16443547700),(969,16443416628),(979,563013731471810620),(1015,572019279445549073),(1037,1031448024424554697),(1038,571987942692929567),(1041,1751958533056086060),(1042,8302034753246343700625),(1043,73751559374979630942552116),(1053,1783483730447679532),(1077,262470492037476332793191841836),(1079,67402300447969143364706342),(1090,33854018585804027250196524),(1099,9445872477611964604468),(1113,116558367203465),(1134,1135039063399170237),(1142,38387453520367191903887401),(1150,9002857885867223064628),(1154,1135032458007085123),(1162,9445872508951535780027),(1171,990909030103818292),(1176,2398355983548215975953),(1187,65965332877622918834555750471885463573),(1193,950359587537739910),(1195,123709353599028),(1196,572013781216206879),(1198,117108525670452),(1202,9335137994716411928752),(1207,14899961991),(1208,572019281996062758),(1232,1139543211977195725),(1245,8892362091551219843205),(1263,1139511871331786804),(1275,69822679785503),(1281,69825297080375),(1288,139103053611036),(1290,828757449729155124),(1295,855785096552300596),(1297,8302030215556687446044),(1299,572025878461472799),(1309,132506655170767),(1316,140754468741339),(1317,1067469668241768548),(1319,9445818456959444811977),(1321,508967237945262128),(1325,127008962584742),(1330,572022031244599355),(1331,122059280867463),(1332,572024229194113079),(1335,69827377872958),(1340,16980549684),(1344,959370087072161844),(1345,846777894210412596),(1350,9445872506202152812694),(1356,1026937826451808308),(1361,572025875844210733),(1368,1022420481855488052),(1374,87421711704116),(1380,869299193969295412),(1383,9335137994716412084412),(1387,139103322218702),(1394,1139516820879081524),(1395,123709353812127),(1396,4685765759487552258079),(1405,139102919057565),(1411,69827377856604),(1412,106115154305076),(1418,125908376780933),(1421,633901471333153050184327233708),(1436,8560320691626237272116),(1456,14899912854),(1458,563017031214342189),(1463,562985691307704349),(1464,851268844621643832),(1467,4279937392065435312148),(1474,127008694223055),(1476,13288775827),(1477,13289054355),(1480,76775645027646455489872070),(1489,486444288650321940),(1491,32989040254996),(1501,9445746390018416697501),(1504,4612194982366663966756),(1507,4685765759487082487825),(1508,8449568153646620778548),(1516,69827377741886),(1521,16913170549),(1524,1080990368634232943),(1525,1044962122310688903),(1532,69827377520690),(1533,125908377215124),(1534,35738154770449),(1541,4058752127206894788649),(1546,4685981960860659482665),(1563,1135017067729657917),(1564,572025879736934462),(1572,4685765761687112384543),(1574,101167352037523),(1586,131956832239721),(1594,1135030266232430748),(1610,4169256927623245013024),(1620,4686036009553142226975),(1635,604183655986723406334272274580),(1636,62129588469840),(1647,14899888263),(1650,572024230804594735),(1654,127008492896457),(1670,59380540940356),(1682,4686035980413735206944),(1685,4611978784842518364191),(1693,855784546461073567),(1695,6375923735),(1696,522476387627212868),(1703,9224471041622993944754),(1718,14898749463),(1726,999914578212274322),(1752,1459208065340842005),(1759,4686022496006085025847),(1765,122059281064071),(1773,9445746396065931976861),(1792,9445746389468392456351),(1806,110511590006879),(1817,14899290247),(1818,134155184283844),(1828,127007888695431),(1830,1098999269653364869),(1832,127008694296777),(1833,62129655554115),(1843,4353706353412075347990),(1850,4685968426419123314710),(1859,70126110248358183530209478),(1869,125908847075529),(1872,292768064666533917),(1874,5571448165806331281446),(1875,123708548309127),(1888,1013431426489106632),(1890,1139534415078768836),(1899,71637415128354257066598598),(1918,292187098568775816061720510486),(1921,4611978786491785797661),(1927,68723839320093),(1928,14899667091),(1930,3726494533608876089364),(1933,17047535735),(1943,139103322153093),(1946,463904850170945567),(1966,572025879535214623),(1975,8301958181607116439685),(1985,1085493418036633764),(1997,69219305189672520399831240),(2040,131956832010345),(2052,1040457422299799716),(2059,1031444175731146949),(2088,4685981960860659916841),(2095,6973441252752772825119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2697164 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24433e811712ed 0x230405788e5001a 0x269c0ec804b13ae 0x38405889eb138e) (w 0x25ca006c00f0002 0x23844e28ae716ee 0xed43c080af0182 0x32407789e08097)) (q (w 0x153c24689d909ae 0x68407280e70082 0x3dc7888a670222 0x26c00f84a311c6) (w 0xed43c08b770276 0x3c006804b015e 0x2b9c4b940418002 0x104025c8e1138a))) (q (q (w 0xed43c08b77015e 0xa4000800f001a 0x76400f8026801b 0x36006804d001a) (w 0x25cc57380af11c1 0x25ca007c9cd002a 0x564708ae7174e 0x393405f80a9024d)) (q (w 0x16e43c78e49170a 0x25cc23989c91396 0x1cc4fb816300a2 0x4ec07083bf002a) (w 0x7c007856d139a 0x39200ac001001a 0x95c05f873b19be 0xd40b189c90f1e)))) (q (q (q (w 0x5445e80210ba2 0x3400f856d001e 0xc024400f8002 0x2c10a89db0d0a) (w 0x3845bb80af058e 0x2ea001c3b50f02 0x1a2001c003015e 0x60c01a868d036a)) (q (w 0x263400589dd11c6 0x56070800306e2 0x276c010c4b10425 0x1c6c064805113b2) (w 0x544fb80b90136 0x5600187e113ba 0x7840f48a5b13b5 0x3c5418c89d9036e))) (q (q (w 0x27743cb83710f02 0x1e9c161404185ea 0x1f142808a03080e 0x1e5c3c08227062a) (w 0x251c05e40498f4a 0x2d40208049075a 0x238c05b809b1546 0x2c4ee88bf008e)) (q (w 0x1e943cb8371131a 0x3400780150006 0x36c45d140418002 0x86442a8bc10c82) (w 0x276441181b90d7e 0x845b28031059e 0x1c6c346805113b6 0x1f843c080b90136))))) (q (q (q (q (w 0xc00a87a50f2e 0x1044fb89dd0016 0x27140078001001a 0x606c8029001e) (w 0x1aa001c11101cd 0x17e41d08e510962 0x8ac0b684088017 0x3b400080d6801b)) (q (w 0x28ec06583e3202e 0x43c886310d1e 0x27c400f89d2801f 0x1a44121815c802b) (w 0x43188791091e 0x2a045f580e48043 0xf2428788dd00da 0x18c41bd805f089e))) (q (q (w 0x41c081cd0f22 0x8ac4ae8c748063 0x400f8bfb1d36 0x12cc03b84d28083) (w 0x42478397070a 0x39d407d8088808f 0x392024c6ef07fe 0x3cbc07484950c22)) (q (w 0x15b4012812b1d8a 0x392012c001002a 0x7ec01f8bc901d2 0x146000830106fa) (w 0x68a02fc0f11629 0x40e6880b06ce 0x41e7891480d3 0x8fc0cd808280d7)))) (q (q (q (w 0x28c59c82390316 0x3c1b382e51022 0x41c08047039a 0x206c086815c801f) (w 0x1b6000848f070a 0x22f4039cc371d41 0xec013895707fe 0x1de00080250f7a)) (q (w 0xec03b800f1315 0x17a007c32d0416 0x3c014405f8002 0x1ef41ff8072801f) (w 0x337c00b4073917a 0xfcc0ca85f9010a 0x272c24c8c3911c2 0x1cc4c580311fe2))) (q (q (w 0x9c2b6895700be 0x1df419680d50f7a 0x438d806d004a 0x22f2007c029001e) (w 0x255c1ff8f35044a 0xa44e680271396 0x5e000832d01aa 0x255c1ff8c370885)) (q (w 0x943de8029004e 0x1cc2018c0010076 0x1e941568d250a22 0x2fec329801680db) (w 0xee4465895d00da 0x7141ff8443076e 0x5e00080250062 0x401489571179)))))) (q (q (q (q (q (w 0x1b60c2803b0063 0x1b44f789571195 0x5e0008017030a 0xe40ec895d0055) (w 0x27a2015c00103a6 0xac3d28dbf00f2 0x142c4e5402b8e36 0xae012802b004e)) (q (w 0xc401287bd0041 0xb040308b6f0056 0x3c01280170e36 0x8636389ca802f) (w 0x17bc4b780cd01c9 0x3fc0108a3b1f36 0xec014807100be 0xd401d80270ada))) (q (q (w 0x262c00f898e8057 0x7c4ae88c0806b 0xe6000803117f6 0x1264010801f13d1) (w 0x1df419680d501fe 0x387415140218d1a 0x271c4f488e5072e 0x3a92030c001004a)) (q (w 0xfcc32e80850ec2 0x30e437785f9032a 0x7c4e588e103d2 0x1a3401a802100c2) (w 0x364012879b0056 0x1ccc35480e48043 0x2e1402f8ec11f36 0x1ef42b68041138e)))) (q (q (q (w 0x84015871b004a 0x3c00b80010fc2 0x402400381548057 0x5c010802b004e) (w 0x1172003c365001e 0x25ca007c00112ba 0x5e01480070136 0xc2010c3f31e1d)) (q (w 0x3e09d8029001e 0x30dc5738c4911c1 0xec0118027006e 0x401287bd0e36) (w 0x17c0b2898a8047 0x940458001003e 0xa401180390416 0x1c00b800f00a2))) (q (q (w 0xde40238972801f 0x3c1bc800700a2 0x7a4437831c800f 0x1f8c19a400f87fe) (w 0x39200bc75d05e2 0xc8a011c07500f6 0x419340258002 0xd60008a148057)) (q (w 0x46201cc001143d 0x41e9403b8002 0x11e00083208083 0x3c2028c00101d1) (w 0x453c405f8002 0x1b6000879280c3 0xc02038c0010f21 0x40ea40738002))))) (q (q (q (q (w 0x1de00083e080eb 0x2a0a03cc0010201 0x444b40838002 0x2260008102810b) (w 0x2ac2045c0010539 0x455e40918002 0x2be00082fe8153 0x2b92058c0011591)) (q (w 0x454c40b58002 0x2f600088fc816f 0x4b205fc001124d 0x44ef40c58002) (w 0x32e00089568193 0x209a066c0010291 0x401e40d78002 0x36e0008152807b))) (q (q (w 0x41a06fc0011611 0x40ac40e18002 0x39e000843c81c7 0x732074c00102c1) (w 0x41c040eb8002 0x3ce000845e81e3 0x2aa07ac0010395 0x401b40ab8002)) (q (w 0x3de000837c806f 0xfa07cc0010551 0x4220403f8002 0x40600081c881fb) (w 0x7ea081c00102d5 0x402241058002 0x11600389c48003 0x1a143d0824d02cd)))) (q (q (q (w 0xea41db8508820f 0x43e37e8bd914de 0x1a456b85490205 0xa400389e31016) (w 0x40e003806480d3 0x1c026406980d2 0x278a034c069022f 0x1bb400389c5011a)) (q (w 0x3b208cc35d11da 0x2344b280850536 0x6ba035c80b00d6 0x46400389c50b7e) (w 0x71c0358026810b 0x40c21d8387010a 0x9e08b802900d2 0x8e2009ce010025))) (q (q (w 0xb94040818b0542 0x1c4c6406981e2 0x16fc2ad8069010b 0x38a034c36701d6) (w 0x1a44e2408d81e2 0x1a60148027000e 0x1fac1998d3f052d 0x1aa00bc1e9002e)) (q (w 0x23c2035c99b070e 0x21c0c18a0712b2 0x1ae2df80d100d6 0x1c1b08107012d) (w 0x24c2df800713b6 0x1a4013802900d6 0x1c4e28007000a 0x13e2eb804e804f))))))) (q (q (q (q (q (q (w 0x9e003802713c1 0x9407087770615 0x9c4ba4025808e 0x376c0094027800e) (w 0x2443244013831e 0xba43e286bd074a 0x1a04024406980e2 0x80402ec05d06ca)) (q (w 0x4ba035c007004e 0xbc12c81a10212 0x16e44718ea7032a 0x214078801900d2) (w 0x9c00386ef02f2 0x40c3be87a50052 0x3ac1c2879f00d6 0x66022800713b6))) (q (q (w 0x1f84006c00d0089 0x64013871b0052 0x1f84006806a8033 0xbe013871b0052) (w 0x276a022c0ad13a5 0x9c003840d1872 0x35b477e402f805e 0x2fa425181e91816)) (q (w 0x1c1bc879f13b6 0x64346802f0e36 0x1f8400680270052 0x134013871b0052) (w 0x1c4ba400d800e 0x2eec009400d801a 0x6616086448027 0x3e0c0a6807d1375)))) (q (q (q (w 0x3400389c50ab6 0x1c4eb836701d6 0x42013c00713c2 0x7d404583471166) (w 0x3e40758073000e 0x4600680f7007e 0x16cc1f9872111c5 0x4404489e31872)) (q (w 0x1c4ed804d06ee 0xe9407b803d00e6 0x46006802701f2 0x7d411b88b301d1) (w 0x1c4c68079059a 0x3dc01f80f901d6 0x275a008c011001a 0x12744e24027800e))) (q (q (w 0x2b3c3eb8ad70ede 0x1c013880b00e2 0x22c0c980a4805f 0x2ff408880431136) (w 0xfcc20288e30946 0xe9403b80890886 0x1cc1ba8027005e 0x3401e80370022)) (q (w 0x44f286351496 0x600389e313c2 0x294c60a81a50a55 0x18d464a82ad14ca) (w 0x3c6c34182c1006e 0x1c002800d007a 0x134377801106ea 0xf400389db0002))))) (q (q (q (q (w 0x32a42514001801a 0x2f1c44d40278bce 0x26ec088807b11c6 0x372c78880e5005a) (w 0x27844e2869b0282 0x441ba8029004e 0x14006803d1e36 0x160038001009a)) (q (w 0x30e447183f30185 0x1a143d280050032 0x276c008804d06ea 0x4006803d000e) (w 0x163d183888003 0x2600480af17f1 0x2f8c4eb849901b9 0x39403a80b513c6))) (q (q (w 0x36c0fb80b10226 0x238c34280cd0076 0x1c4d189db131a 0x44006803d00e6) (w 0x46003804d0002 0x3400380df1319 0x392000c0110002 0xaa003c05100be)) (q (w 0x36036805f01ea 0x394028810b01ad 0x1cc07b8105001a 0xd4098400d80da) (w 0x444054834901ca 0x4608280f700e6 0x38407280f5008d 0x272400f89d88057)))) (q (q (q (w 0x293a016c0290002 0x202c2ad80ef00de 0x2a32017c001013e 0x60476b8e870286) (w 0x156c258801b0d2a 0x95200dc0011016 0x2dc405140358bce 0x271201ec80b018e)) (q (w 0x143eb403f805e 0x16014880b00c2 0x43c023c09910d5 0x2f6467285290bd2) (w 0x34942028ae914de 0xb43d287970d72 0x26417d822c809b 0x1340ad8413066e))) (q (q (w 0x1cc41ff87a50d72 0x202028c797005a 0x3f202fc55b01de 0x35f2020c0410872) (w 0x1a6000856d016e 0x179c10880c7007d 0xa42d98255074a 0x128c01789e2807f)) (q (w 0xfc014802f803e 0xa401e8014807f 0x5601f89c507fe 0xab415b8e670661) (w 0x10dc0bc85b304aa 0xf63cb817f01fe 0xf40d7869500a5 0xa43cb8015001e)))))) (q (q (q (q (q (w 0xffc79a803c801f 0x27c2fc88e0807b 0xf44e2802913a6 0xc2007c015001e) (w 0x29bc3578051044a 0x7c1ff832d01aa 0x2d8200ac02900ca 0x19400a841301f6)) (q (w 0xb43cb8bd90bce 0x10da007c00f07fe 0x3bc017809d0556 0x56014801f13c6) (w 0x394011848508b5 0x14540a881151a1a 0xe9400280a70d7a 0x24c42d982ab1136))) (q (q (w 0x276c2ad8405086e 0x202c524801f0036 0x268400140058052 0x54002805b0946) (w 0xa400f897513c6 0x3140fe8d4e800b 0x3942ba810b189a 0x3dc0828101017a)) (q (w 0x56000806100e6 0x25d446c85f9013d 0x10c0fa80888037 0x1cc080805b002a) (w 0x274c06389c4805f 0x1401485b3074a 0x271201ec02d001e 0x34c00d805b15ce)))) (q (q (q (w 0xb40148005007a 0x2441d4005801e 0x10dc695804d19ca 0x1e943cb86b902fe) (w 0xaac0bd4009805a 0x3dc0828f1116de 0x1e5c04d80270176 0x22fa00dc029003e)) (q (w 0x44400880390042 0x25cc07b800d11c6 0x2400d80090876 0x4600782c7000a) (w 0x2ec47183b903c5 0xa200dc029003e 0x6c16380090096 0x3c16380090022))) (q (q (w 0x7c0a78005800a 0x5c4ed40098052 0x1bb42f3805f0e1e 0x26342068179144e) (w 0xa400f8797012e 0x112004c0050012 0x2212007c009000a 0x1d8417d8293008e)) (q (w 0x1abc2f585e9051a 0x5e4513881d026a 0x1e5c016832d01aa 0x32c45b40118f4a) (w 0x4403f4017931a 0x3c00280290012 0x11400f82008013 0x3c7ae8054801f))))) (q (q (q (q (w 0xb940208b1b0dda 0xa044088087011a 0x19e419680290fc2 0xb4004868b0002) (w 0x2e400e4009800a 0x2400280290023 0x5482f802e800b 0x82c0144009806e)) (q (w 0x17046634005800a 0x5145c28007017e 0x15b403685f90616 0x38cc4a940078002) (w 0x4200acced0242 0x141b2802906ee 0xc6a008c50b000b 0x179c2678a69090a))) (q (q (w 0x85c02e401d8046 0x7c44d80050052 0x8600287ef0052 0x140148049035d) (w 0x1a401a88e08047 0x8c4e28029000e 0x1401686870042 0x25cc04d8028800f)) (q (w 0x4a003c0070043 0x61446689d30aba 0x14fc47888a7088a 0xa43f08815086e) (w 0x1c160843b0e36 0x2722009c3ff000a 0x239c0c288c3009e 0xb040148019088a)))) (q (q (q (w 0x72011c001000a 0x22ac44788250192 0x7601480611446 0x17e40a283c30179) (w 0x12c4728810d003a 0x33a00ec0610052 0x39404a81db0142 0x2ac0738afb004a)) (q (w 0x226450888bd0bf2 0x1438d802911c2 0x23c00e800100c2 0x11141d28177030a) (w 0x8c21b853f03ce 0x1a341ff80110026 0x1c1c380050582 0x192003c0210876))) (q (q (w 0x2712008c029003e 0x15c1dc80138062 0xbac0088a6f0d5e 0x1c06a800507fe) (w 0x22d406589748023 0xa4163897905a6 0x4400080d5000a 0x244f14007800e)) (q (w 0xca004c43b001a 0x153c07284b1091a 0xc753878d0b3a 0xa42fc80050e36) (w 0x19c4e280010222 0x2b9c69d81e1043a 0x64222805b07e6 0xa4004868d0582)))))))) (q (q (q (q (q (w 0x1c01b8073000a 0x3c4401588be8007 0x312478185e7074a 0xdc002871b17b2) (w 0x10ec006810501ee 0x13041a34009880a 0x31940a081fd0962 0x1c6c01487e10cf2)) (q (w 0x407b8073000a 0x10ec00689d88023 0xb4c06040198002 0x4400489050032) (w 0xcb416380050052 0x400380030f7a 0x1c21d800d138a 0xb0421b801a8013))) (q (q (w 0x4c00280090006 0x2416084470772 0xc0038037000a 0xa4007800386ee) (w 0x264b88004800f 0x20c3b48f6f00c5 0x12c45c5827d017a 0x1438d80291ca2)) (q (w 0xcbc02c400d80e6 0x18bc004825112fa 0x30e4340802d0d7e 0x35400287a50dde) (w 0x5a004c0070efa 0xa44c8899505a6 0x1c06a80050006 0x4e401440018002)))) (q (q (q (w 0x17d40798b90801f 0x6040d080151712 0xe8400584b10412 0xa4002871b0fc2) (w 0x4a005c0f1001e 0x89c1d2800b05a6 0x401680050d7e 0x600380d50012)) (q (w 0x2774242806d1c69 0x2c1c2dc80011a82 0x1df401686870d7e 0xa2000c005000e) (w 0x2e00180098502 0x96431185e708b1 0x22fc7288199021a 0xa400f87e113b6))) (q (q (w 0x1afc82887bd0026 0xb4c00582190b72 0x1c000802d01aa 0x2cc475400f800a) (w 0x25f466481790a7a 0x16e4005800f0d5e 0x4346802d0432 0x1400380290f2e)) (q (w 0x7c00689da8003 0x2401d80130052 0x394c12886ef05a6 0x89c1d2832d058e) (w 0x1401686870d7e 0x3640018001000e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h60 h64 h76 h107 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u42 := (R u60 (R u44 (R u12 Z2239 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2242 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2243 12) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2697164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3293,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z4148,Z979,Z979⟩,Z1561,(R u107 Z2420 107)⟩,⟨⟨(R Z188 u76 76),Z3820,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1129,(R u101 (R u65 Z1703 65) 101),(R u60 Z2652 60)⟩,⟨⟨(R u12 Z520 12),Z3987,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1265 121),(R u37 Z1913 37),Z2838⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1431,Z2163,(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,Z1016,Z1587,(R Z2482 u108 108)⟩,⟨⟨Z331,Z3911,Z331,Z331⟩,(R u85 Z1168 85),Z1761,Z2692⟩,⟨⟨Z618,Z4006,Z618,Z618⟩,Z1335,(R u37 Z1961 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z830,(R Z4080 u36 36),Z830,Z830⟩,(R u85 Z1493 85),Z2276,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z87,Z3525,Z87,Z87⟩,(R u21 Z1044 21),(R (R Z1628 u64 64) u160 160),(R Z2567 u178 178)⟩,⟨⟨Z404,(R Z3952 u48 48),Z404,Z404⟩,Z1200,Z1847,Z2765⟩,⟨⟨Z700,(R Z4025 u48 48),Z700,Z700⟩,Z1375,(R (R Z2033 u36 36) u48 48),Z2906⟩,⟨⟨Z904,Z4101,Z904,Z904⟩,Z1520,Z2356,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),Z1650,(R Z2619 u179 179)⟩,⟨⟨(R u12 Z471 12),(R Z3969 u36 36),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1224,(R u101 Z1889 101),Z2798⟩,⟨⟨Z754,Z4043,Z754,Z754⟩,(R u12 Z1402 12),Z2057,(R u57 Z2927 57)⟩,⟨⟨Z936,(R Z4120 u42 42),Z936,Z936⟩,Z1544,Z2377,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3300,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z4153,Z983,Z983⟩,Z1569,(R u107 Z2426 107)⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,(R u21 Z1140 21),Z1749,Z2660⟩,⟨⟨(R u107 Z551 107),Z3991,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u121 Z1277 121),(R u101 Z1934 101),Z2842⟩,⟨⟨(R u12 Z794 12),Z4066,(R u12 Z794 12),(R u12 Z794 12)⟩,(R (R Z1446 u76 76) u124 124),(R Z2167 u108 108),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,Z1592,(R Z2486 u108 108)⟩,⟨⟨Z336,Z3917,Z336,Z336⟩,Z1180,(R (R Z1787 u36 36) u43 43),(R Z2699 u124 124)⟩,⟨⟨Z650,Z4010,Z650,Z650⟩,Z1339,(R u37 Z1972 37),Z2886⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4086 u48 48),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1504,(R u101 Z2304 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1634,Z2589⟩,⟨⟨(R u65 Z434 65),Z3956,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,Z1854,Z2770⟩,⟨⟨Z712,Z4029,Z712,Z712⟩,(R Z1390 u123 123),Z2045,Z2910⟩,⟨⟨Z922,(R Z4106 u36 36),Z922,Z922⟩,Z1529,Z2362,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3665,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1083 21),Z1654,Z2630⟩,⟨⟨Z495,Z3974,Z495,Z495⟩,Z1228,(R u101 Z1894 101),Z2803⟩,⟨⟨Z762,Z4048,Z762,Z762⟩,(R u12 Z1406 12),(R u57 Z2083 57),(R u121 Z2933 121)⟩,⟨⟨Z945,(R Z4134 u48 48),Z945,Z945⟩,Z1548,Z2398,(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z4159,Z988,Z988⟩,Z1574,Z2463⟩,⟨⟨Z286,Z3898,Z286,Z286⟩,(R u21 Z1144 21),Z1753,Z2676⟩,⟨⟨(R u107 Z557 107),(R Z3995 u42 42),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1305,(R u101 Z1938 101),Z2852⟩,⟨⟨Z811,Z4071,Z811,Z811⟩,(R u21 Z1462 21),(R u107 Z2209 107),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,Z1598,(R u121 Z2516 121)⟩,⟨⟨(R Z349 u69 69),Z3943,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,(R u107 Z1799 107),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z665 u69 69),Z4016,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1358,(R u101 Z1995 101),Z2894⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4090,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1511,(R u101 Z2317 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3612,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),Z1638,Z2593⟩,⟨⟨(R u65 Z443 65),Z3961,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,Z1867,Z2790⟩,⟨⟨Z720,Z4034,Z720,Z720⟩,Z1394,Z2049,(R u57 Z2918 57)⟩,⟨⟨Z926,(R Z4110 u36 36),Z926,Z926⟩,Z1536,Z2368,Z3200⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3701,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1106 85),Z1658,(R Z2642 u123 123)⟩,⟨⟨Z505,Z3979,Z505,Z505⟩,Z1232,(R u101 Z1901 101),Z2812⟩,⟨⟨Z774,Z4052,Z774,Z774⟩,(R u60 (R u12 Z1410 12) 60),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z957,(R Z4139 u48 48),Z957,Z957⟩,Z1552,Z2411,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u148 148),Z4164,(R Z1011 u148 148),(R Z1011 u148 148)⟩,Z1583,Z2471⟩,⟨⟨Z291,(R Z3906 u36 36),Z291,Z291⟩,(R u85 Z1158 85),Z1757,Z2683⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4001,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1312 u154 154),Z1957,Z2858⟩,⟨⟨Z819,Z4075,Z819,Z819⟩,(R u85 Z1482 85),(R (R (R u107 Z2219 107) u108 108) u123 123),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,Z1605,(R Z2562 u178 178)⟩,⟨⟨Z400,Z3947,Z400,Z400⟩,Z1194,(R u107 Z1809 107),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z670 u69 69),Z4020,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1365 u155 155),(R u101 Z2000 101),Z2899⟩,⟨⟨Z898,Z4095,Z898,Z898⟩,Z1516,Z2329,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),Z1644,Z2613⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,Z1220,(R u37 Z1873 37),Z2794⟩,⟨⟨Z724,(R Z4038 u36 36),Z724,Z724⟩,(R u60 Z1398 60),Z2053,(R u57 Z2923 57)⟩,⟨⟨Z931,(R Z4116 u42 42),Z931,Z931⟩,Z1540,Z2372,Z3207⟩⟩,⟨⟨⟨Z179,Z3755,Z179,Z179⟩,(R u85 Z1110 85),(R u37 (R u1 Z1677 1) 37),Z2647⟩,⟨⟨(R Z511 u76 76),Z3983,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u57 Z1245 57),(R u37 Z1907 37),Z2823⟩,⟨⟨(R u12 Z778 12),Z4057,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u60 (R u12 Z1414 12) 60),Z2152,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z969,Z4143,Z969,Z969⟩,Z1557,(R u107 Z2415 107),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3294,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z4149,Z980,Z980⟩,Z1562,(R u107 Z2421 107)⟩,⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u21 Z1130 21),(R u101 (R u65 Z1704 65) 101),Z2654⟩,⟨⟨Z524,Z3988,Z524,Z524⟩,(R u121 Z1268 121),(R Z1931 u166 166),Z2839⟩,⟨⟨(R u12 Z788 12),Z4063,(R u12 Z788 12),(R u12 Z788 12)⟩,(R (R Z1443 u76 76) u124 124),(R Z2164 u108 108),(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,Z1588,(R Z2483 u108 108)⟩,⟨⟨Z333,Z3913,Z333,Z333⟩,(R u85 Z1169 85),Z1763,(R Z2695 u124 124)⟩,⟨⟨Z645,Z4007,Z645,Z645⟩,Z1336,(R u37 Z1969 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4081 u42 42),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1496,(R u37 Z2278 37),Z3105⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,(R u21 Z1045 21),(R (R Z1629 u64 64) u160 160),Z2579⟩,⟨⟨Z405,Z3953,Z405,Z405⟩,Z1201,Z1848,Z2766⟩,⟨⟨Z701,Z4026,Z701,Z701⟩,Z1379,Z2042,Z2907⟩,⟨⟨Z906,Z4102,Z906,Z906⟩,Z1521,Z2358,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),Z1651,Z2623⟩,⟨⟨(R u12 Z473 12),(R Z3970 u42 42),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1225,(R u101 Z1890 101),Z2799⟩,⟨⟨Z755,Z4044,Z755,Z755⟩,(R u60 Z1403 60),Z2060,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z941,(R Z4122 u42 42),Z941,Z941⟩,Z1545,Z2379,Z3226⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3304,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z984,Z4154,Z984,Z984⟩,Z1571,(R u107 Z2427 107)⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,(R u21 Z1141 21),Z1750,(R u60 Z2662 60)⟩,⟨⟨(R u107 Z554 107),Z3992,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1282,(R u101 Z1935 101),Z2849⟩,⟨⟨Z805,(R Z4067 u36 36),Z805,Z805⟩,(R u21 Z1449 21),Z2168,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,Z1595,(R Z2487 u108 108)⟩,⟨⟨Z346,Z3940,Z346,Z346⟩,Z1182,(R u107 Z1796 107),Z2700⟩,⟨⟨Z651,Z4013,Z651,Z651⟩,Z1340,(R u101 Z1985 101),Z2888⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4087,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1506,(R u101 Z2310 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),Z1635,Z2590⟩,⟨⟨(R u65 Z437 65),Z3957,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1206,Z1857,Z2771⟩,⟨⟨Z714,Z4030,Z714,Z714⟩,(R Z1391 u123 123),Z2046,Z2911⟩,⟨⟨Z923,(R Z4107 u36 36),Z923,Z923⟩,Z1530,Z2365,Z3188⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3668,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1085 21),Z1655,Z2632⟩,⟨⟨Z502,Z3975,Z502,Z502⟩,Z1229,(R u101 Z1895 101),Z2804⟩,⟨⟨Z763,Z4049,Z763,Z763⟩,(R u60 Z1407 60),(R (R Z2086 u42 42) u43 43),(R u121 Z2934 121)⟩,⟨⟨Z946,(R Z4135 u48 48),Z946,Z946⟩,Z1549,Z2402,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3311 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4160,Z989,Z989⟩,Z1577,Z2464⟩,⟨⟨Z287,Z3899,Z287,Z287⟩,(R Z1154 u151 151),Z1754,Z2677⟩,⟨⟨(R u107 Z558 107),(R Z3996 u42 42),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1309 u154 154),(R u101 Z1939 101),Z2853⟩,⟨⟨Z812,Z4072,Z812,Z812⟩,(R u85 Z1475 85),(R u107 Z2211 107),(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1033,Z1599,Z2537⟩,⟨⟨(R Z352 u69 69),Z3944,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,(R u107 Z1800 107),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z666 u69 69),Z4017,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1362 u155 155),(R u101 Z1996 101),Z2895⟩,⟨⟨Z883,Z4092,Z883,Z883⟩,Z1512,(R u101 Z2320 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),Z1640,Z2594⟩,⟨⟨(R u65 Z446 65),Z3962,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,(R Z1868 u108 108),Z2791⟩,⟨⟨Z721,Z4035,Z721,Z721⟩,Z1395,Z2050,(R u57 Z2919 57)⟩,⟨⟨Z927,(R Z4112 u36 36),Z927,Z927⟩,Z1537,Z2369,Z3204⟩⟩,⟨⟨⟨Z173,Z3742,Z173,Z173⟩,(R u85 Z1107 85),Z1659,(R Z2644 u123 123)⟩,⟨⟨(R Z506 u76 76),Z3980,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1235,(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨Z775,(R Z4053 u36 36),Z775,Z775⟩,(R u12 Z1411 12),(R u121 (R u107 Z2102 107) 121),(R u121 Z2942 121)⟩,⟨⟨Z959,(R Z4140 u48 48),Z959,Z959⟩,Z1553,Z2412,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u148 148),Z4167,(R Z1013 u148 148),(R Z1013 u148 148)⟩,Z1584,Z2475⟩,⟨⟨(R Z295 u69 69),(R Z3907 u42 42),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1159 85),Z1758,Z2685⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z4002,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1314 u154 154),Z1958,Z2859⟩,⟨⟨Z823,Z4077,Z823,Z823⟩,(R u85 Z1487 85),(R (R (R u107 Z2220 107) u108 108) u123 123),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,Z1606,(R Z2563 u178 178)⟩,⟨⟨Z401,Z3948,Z401,Z401⟩,Z1195,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z671,Z4021,Z671,Z671⟩,(R Z1366 u155 155),Z2009,Z2901⟩,⟨⟨Z899,Z4096,Z899,Z899⟩,Z1517,Z2339,Z3155⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),Z1646,(R Z2615 u179 179)⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,Z1221,(R u37 Z1874 37),Z2795⟩,⟨⟨Z731,(R Z4039 u42 42),Z731,Z731⟩,Z1399,Z2054,(R u57 Z2924 57)⟩,⟨⟨Z932,(R Z4117 u42 42),Z932,Z932⟩,Z1541,Z2373,Z3208⟩⟩,⟨⟨⟨Z180,Z3756,Z180,Z180⟩,(R u85 Z1111 85),(R u37 (R u1 Z1678 1) 37),Z2648⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,(R u57 Z1248 57),(R u37 Z1908 37),Z2824⟩,⟨⟨Z780,Z4058,Z780,Z780⟩,Z1421,Z2160,Z2946⟩,⟨⟨Z970,Z4144,Z970,Z970⟩,Z1558,Z2416,(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3298,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z981,Z4150,Z981,Z981⟩,Z1563,Z2424⟩,⟨⟨(R Z191 u76 76),Z3825,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u21 Z1131 21),Z1712,(R u60 Z2656 60)⟩,⟨⟨(R Z538 u43 43),Z3989,(R Z538 u43 43),(R Z538 u43 43)⟩,(R u121 Z1271 121),(R u101 Z1932 101),Z2840⟩,⟨⟨(R u12 Z789 12),Z4064,(R u12 Z789 12),(R u12 Z789 12)⟩,(R (R Z1444 u76 76) u124 124),(R Z2165 u108 108),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,Z1589,(R Z2484 u108 108)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,(R u85 Z1170 85),Z1765,(R Z2697 u124 124)⟩,⟨⟨Z647,Z4008,Z647,Z647⟩,Z1337,(R u37 Z1970 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4082 u42 42),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1500,(R u37 Z2287 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1049 21),(R (R Z1631 u64 64) u160 160),Z2583⟩,⟨⟨(R u1 Z415 1),Z3954,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1202,Z1850,Z2767⟩,⟨⟨Z709,Z4027,Z709,Z709⟩,Z1384,Z2043,Z2908⟩,⟨⟨Z920,(R (R Z4103 u36 36) u42 42),Z920,Z920⟩,Z1524,Z2359,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z139,Z3661,Z139,Z139⟩,(R u21 Z1080 21),Z1652,Z2626⟩,⟨⟨Z491,(R Z3972 u48 48),Z491,Z491⟩,Z1226,(R u101 Z1891 101),Z2801⟩,⟨⟨Z756,Z4045,Z756,Z756⟩,(R u60 (R u12 Z1404 12) 60),Z2061,(R u121 Z2931 121)⟩,⟨⟨Z943,(R Z4123 u42 42),Z943,Z943⟩,Z1546,Z2380,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3305,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4155,Z985,Z985⟩,Z1572,Z2428⟩,⟨⟨Z284,Z3896,Z284,Z284⟩,(R u21 Z1142 21),Z1751,(R u60 Z2665 60)⟩,⟨⟨Z555,(R Z3993 u36 36),Z555,Z555⟩,Z1288,(R u101 Z1936 101),Z2850⟩,⟨⟨Z806,(R Z4068 u42 42),Z806,Z806⟩,(R u21 Z1452 21),(R Z2169 u108 108),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1028,Z1596,Z2488⟩,⟨⟨(R Z347 u69 69),Z3941,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1187,Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z654,Z4014,Z654,Z654⟩,Z1341,(R u101 Z1986 101),Z2889⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4088,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1507,(R u101 Z2311 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3608,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),Z1636,Z2591⟩,⟨⟨(R u65 Z440 65),Z3959,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R Z1865 u108 108),Z2777⟩,⟨⟨Z718,Z4032,Z718,Z718⟩,(R Z1392 u123 123),Z2047,(R u57 Z2914 57)⟩,⟨⟨Z924,(R Z4108 u36 36),Z924,Z924⟩,Z1532,Z2366,Z3192⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3670,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1103 85),Z1656,Z2639⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,Z1230,(R u101 Z1896 101),Z2806⟩,⟨⟨Z772,Z4050,Z772,Z772⟩,(R u12 Z1408 12),(R u121 (R u107 Z2093 107) 121),(R u121 Z2939 121)⟩,⟨⟨Z954,(R Z4136 u48 48),Z954,Z954⟩,Z1550,(R (R Z2404 u43 43) u48 48),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z4161,Z990,Z990⟩,Z1580,Z2465⟩,⟨⟨Z288,Z3903,Z288,Z288⟩,(R u85 Z1156 85),Z1755,Z2679⟩,⟨⟨(R Z559 u76 76),(R Z3999 u48 48),(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1310 u154 154),(R u101 Z1940 101),Z2855⟩,⟨⟨Z813,Z4073,Z813,Z813⟩,(R u85 Z1478 85),(R u107 Z2214 107),(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1035,Z1600,Z2541⟩,⟨⟨Z353,Z3945,Z353,Z353⟩,Z1192,Z1801,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z668 u69 69),Z4018,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1363 u155 155),(R u101 Z1997 101),Z2896⟩,⟨⟨Z894,Z4093,Z894,Z894⟩,Z1513,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),Z1641,Z2601⟩,⟨⟨(R u65 Z449 65),Z3963,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,(R Z1869 u108 108),Z2792⟩,⟨⟨Z722,Z4036,Z722,Z722⟩,Z1396,Z2051,(R u57 Z2921 57)⟩,⟨⟨Z929,(R Z4113 u36 36),Z929,Z929⟩,Z1538,Z2370,Z3205⟩⟩,⟨⟨⟨Z174,Z3752,Z174,Z174⟩,(R u85 Z1108 85),(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123)⟩,⟨⟨(R Z507 u76 76),Z3981,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u57 Z1239 57),Z1905,Z2814⟩,⟨⟨Z776,(R Z4054 u42 42),Z776,Z776⟩,(R u60 Z1412 60),(R u121 (R u107 Z2106 107) 121),(R u121 Z2943 121)⟩,⟨⟨Z967,Z4141,Z967,Z967⟩,Z1554,(R u107 Z2413 107),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u148 148),Z1585,Z2476⟩,⟨⟨(R Z297 u69 69),(R Z3909 u48 48),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1166 85),Z1759,Z2686⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4003,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1328,(R u37 Z1959 37),Z2862⟩,⟨⟨(R Z824 u76 76),Z4078,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u85 Z1488 85),(R (R (R u107 Z2221 107) u108 108) u123 123),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,Z1608,(R Z2565 u178 178)⟩,⟨⟨Z402,(R Z3949 u36 36),Z402,Z402⟩,Z1197,(R u107 Z1811 107),Z2753⟩,⟨⟨(R Z694 u142 142),(R Z4022 u36 36),(R Z694 u142 142),(R Z694 u142 142)⟩,Z1370,Z2011,Z2903⟩,⟨⟨Z901,Z4099,Z901,Z901⟩,Z1518,Z2349,Z3158⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1647,(R Z2616 u179 179)⟩,⟨⟨(R u12 Z460 12),Z3967,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1222,(R u37 Z1875 37),Z2796⟩,⟨⟨(R Z749 u143 143),(R Z4041 u48 48),(R Z749 u143 143),(R Z749 u143 143)⟩,(R u12 Z1400 12),Z2055,(R u57 Z2925 57)⟩,⟨⟨Z933,(R Z4118 u42 42),Z933,Z933⟩,Z1542,Z2374,Z3209⟩⟩,⟨⟨⟨Z183,Z3757,Z183,Z183⟩,(R u85 Z1112 85),(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60)⟩,⟨⟨(R u12 Z515 12),Z3985,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u57 Z1251 57),(R u37 Z1910 37),Z2829⟩,⟨⟨(R u12 Z782 12),Z4059,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1422,Z2161,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z971,Z4146,Z971,Z971⟩,Z1559,Z2417,(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3299,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,Z4152,Z982,Z982⟩,Z1566,(R u107 Z2425 107)⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,(R u21 Z1133 21),(R (R Z1734 u36 36) u42 42),(R u60 Z2658 60)⟩,⟨⟨Z550,Z3990,Z550,Z550⟩,(R u121 Z1274 121),(R u101 Z1933 101),Z2841⟩,⟨⟨Z791,Z4065,Z791,Z791⟩,(R (R Z1445 u76 76) u124 124),(R Z2166 u108 108),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,Z1591,Z2485⟩,⟨⟨Z335,Z3916,Z335,Z335⟩,(R u85 Z1171 85),Z1784,(R Z2698 u124 124)⟩,⟨⟨Z648,Z4009,Z648,Z648⟩,Z1338,(R u37 Z1971 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4085 u48 48),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1501,(R u37 Z2291 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1053 21),(R (R Z1632 u64 64) u160 160),Z2588⟩,⟨⟨(R Z429 u137 137),Z3955,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1203,Z1851,Z2768⟩,⟨⟨Z710,Z4028,Z710,Z710⟩,(R Z1389 u123 123),Z2044,Z2909⟩,⟨⟨Z921,(R (R Z4105 u36 36) u48 48),Z921,Z921⟩,Z1527,Z2361,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,(R u21 Z1081 21),Z1653,Z2627⟩,⟨⟨Z492,Z3973,Z492,Z492⟩,Z1227,(R u101 Z1892 101),Z2802⟩,⟨⟨Z757,Z4046,Z757,Z757⟩,Z1405,Z2064,(R u121 Z2932 121)⟩,⟨⟨Z944,(R Z4133 u48 48),Z944,Z944⟩,Z1547,Z2382,(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4158,Z986,Z986⟩,Z1573,Z2432⟩,⟨⟨Z285,Z3897,Z285,Z285⟩,(R u21 Z1143 21),Z1752,Z2674⟩,⟨⟨(R u107 Z556 107),(R Z3994 u36 36),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1294,(R u101 Z1937 101),Z2851⟩,⟨⟨Z807,(R Z4070 u48 48),Z807,Z807⟩,(R u21 Z1456 21),(R u107 Z2207 107),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,Z1597,(R u57 Z2490 57)⟩,⟨⟨(R Z348 u69 69),Z3942,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1189,Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z657,Z4015,Z657,Z657⟩,Z1352,(R u101 Z1987 101),Z2890⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4089,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1510,(R u101 Z2316 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3610,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),Z1637,Z2592⟩,⟨⟨(R u65 Z441 65),Z3960,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R Z1866 u108 108),Z2778⟩,⟨⟨Z719,Z4033,Z719,Z719⟩,(R Z1393 u123 123),Z2048,(R u57 Z2915 57)⟩,⟨⟨Z925,(R Z4109 u36 36),Z925,Z925⟩,Z1533,Z2367,Z3193⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3690,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1104 85),Z1657,(R Z2641 u123 123)⟩,⟨⟨Z504,Z3977,Z504,Z504⟩,Z1231,(R u101 Z1898 101),Z2811⟩,⟨⟨Z773,Z4051,Z773,Z773⟩,(R u60 Z1409 60),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z956,(R Z4137 u48 48),Z956,Z956⟩,Z1551,(R u107 Z2409 107),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3313 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z4163,Z992,Z992⟩,Z1582,Z2469⟩,⟨⟨Z290,Z3905,Z290,Z290⟩,(R u85 Z1157 85),Z1756,Z2680⟩,⟨⟨(R u12 Z566 12),(R Z4000 u48 48),(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1311 u154 154),(R u101 Z1941 101),Z2856⟩,⟨⟨Z818,Z4074,Z818,Z818⟩,(R u85 Z1481 85),(R (R (R u107 Z2217 107) u108 108) u123 123),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,Z1603,Z2560⟩,⟨⟨Z395,Z3946,Z395,Z395⟩,Z1193,(R u107 Z1808 107),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z669 u69 69),Z4019,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1364 u155 155),(R u101 Z1998 101),Z2897⟩,⟨⟨Z897,Z4094,Z897,Z897⟩,Z1515,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z1642,Z2607⟩,⟨⟨(R u65 Z450 65),Z3964,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1219,(R Z1870 u108 108),Z2793⟩,⟨⟨Z723,Z4037,Z723,Z723⟩,(R u12 Z1397 12),Z2052,(R u57 Z2922 57)⟩,⟨⟨Z930,(R (R Z4115 u42 42) u48 48),Z930,Z930⟩,Z1539,Z2371,Z3206⟩⟩,⟨⟨⟨Z177,Z3753,Z177,Z177⟩,(R u85 Z1109 85),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123)⟩,⟨⟨(R Z508 u76 76),Z3982,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u57 Z1242 57),(R u37 Z1906 37),Z2815⟩,⟨⟨Z777,(R Z4056 u48 48),Z777,Z777⟩,(R u60 (R u12 Z1413 12) 60),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z968,Z4142,Z968,Z968⟩,Z1556,(R u107 Z2414 107),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1015 u148 148),Z1586,Z2477⟩,⟨⟨(R Z298 u69 69),Z3910,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),Z1760,Z2689⟩,⟨⟨(R (R u12 Z586 12) u140 140),Z4004,(R (R u12 Z586 12) u140 140),(R (R u12 Z586 12) u140 140)⟩,Z1331,(R u37 Z1960 37),Z2863⟩,⟨⟨(R Z825 u76 76),(R Z4079 u36 36),(R Z825 u76 76),(R Z825 u76 76)⟩,(R u85 Z1490 85),(R (R u107 Z2222 107) u123 123),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,Z1609,(R Z2566 u178 178)⟩,⟨⟨Z403,(R Z3950 u42 42),Z403,Z403⟩,Z1199,Z1814,Z2764⟩,⟨⟨(R Z697 u142 142),(R Z4023 u42 42),(R Z697 u142 142),(R Z697 u142 142)⟩,Z1373,Z2021,Z2904⟩,⟨⟨Z903,Z4100,Z903,Z903⟩,Z1519,(R (R Z2351 u42 42) u48 48),Z3178⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z1649,(R Z2618 u179 179)⟩,⟨⟨(R u12 Z462 12),Z3968,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1223,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨Z751,Z4042,Z751,Z751⟩,(R u60 Z1401 60),Z2056,(R u57 Z2926 57)⟩,⟨⟨Z934,(R Z4119 u42 42),Z934,Z934⟩,Z1543,Z2375,Z3210⟩⟩,⟨⟨⟨Z186,Z3817,Z186,Z186⟩,Z1128,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨(R u12 Z518 12),Z3986,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1256,(R u37 Z1911 37),Z2837⟩,⟨⟨(R u12 Z783 12),Z4060,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1425,Z2162,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z972,Z4147,Z972,Z972⟩,Z1560,Z2418,Z3292⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
