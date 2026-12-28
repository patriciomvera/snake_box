import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2750638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (lf 11879686309) (lf 5704933395) (lf 140204578693311)) (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 846777897163571348) (lf 14966972575) (lf 3424553)) (node (lf 18143619768341) (lf 35738356244535) (lf 7584194605) (lf 3424597)) (node (lf 1466531) (lf 12101532530700077023300) (lf 1007699) (lf 3473791))) (node (node (node (lf 2483134469) (lf 16107462768) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 1728663) (lf 3227907)) (node (node (lf 7674566190327676371080) (lf 786516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015777091751) (lf 6644342821) (lf 3506485)) (node (lf 1286173) (lf 105015911309471) (lf 69826572574799) (lf 3490145)) (node (lf 6912598055) (lf 5436448837) (lf 958549) (lf 1335320))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 4362477585) (lf 53332555816989) (lf 3178765)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 8254906427) (lf 131407143526567) (lf 3350935)) (node (lf 86441664369572614550798350) (lf 11806208975238779502624) (lf 8855513644349823500462) (lf 3244397)) (node (lf 3288637449) (lf 7449747535) (lf 8255135803) (lf 10940022812))) (node (node (node (lf 40133852209159) (lf 688192) (lf 40133852209159) (lf 40133852209159)) (lf 12148170899) (lf 139103053652125) (lf 3490073)) (node (lf 17044108140563) (lf 68723839311917) (lf 925801) (lf 3375433)) (node (lf 53328528793625) (lf 4899512325) (lf 9445818464107210014928) (lf 3539315)) (node (lf 1532077) (lf 62128917192783) (lf 14020088509751603462204) (lf 100066161770526)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14698569875) (lf 1153061709118423230)) (node (node (lf 112711552835717) (lf 16912449603) (lf 112711552835717) (lf 112711552835717)) (lf 1499191) (lf 53332690051105) (lf 3162411)) (node (lf 1261025489527685140) (lf 35738356211743) (lf 8389500973) (lf 3359067)) (node (lf 368677) (lf 12101532530700077006856) (lf 679987) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 122059885166742) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 16107044948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855785096552530086) (lf 13134604257418583752740) (lf 3424567)) (node (lf 88521223397517) (lf 140200551833775) (lf 69826438094895) (lf 3391845)) (node (lf 56628540203047) (lf 6241755205) (lf 8523800631) (lf 548888))) (node (node (node (lf 10134560903) (lf 12214403126) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 53332555767885) (lf 3440913)) (node (node (lf 29138736029701) (lf 16912449643) (lf 29138736029701) (lf 29138736029701)) (lf 16845889723) (lf 1071984270166999206) (lf 3473729)) (node (lf 105014032031887) (lf 565315) (lf 62129856946225) (lf 3285391)) (node (lf 1333122667527847972) (lf 7449862223) (lf 17114816731) (lf 10469531676))) (node (node (node (lf 40133852209157) (lf 1925184) (lf 40133852209157) (lf 40133852209157)) (lf 33538661720085) (lf 69825498701915) (lf 3293467)) (node (lf 30238247673863) (lf 95507501207548606221221916) (lf 1925227) (lf 3490121)) (node (lf 53330676293661) (lf 1630279) (lf 9445818464106941382832) (lf 3219847)) (node (lf 1925295) (lf 62128917192777) (lf 1153060609606910140) (lf 10603790366)))) (node (node (node (node (lf 1335443) (lf 1335380) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 12544308438262509879364) (lf 141304359002353)) (node (node (lf 96217938927759) (lf 688200) (lf 96217938927759) (lf 96217938927759)) (lf 11437260579116744491030) (lf 12986944728738600452128) (lf 3309867)) (node (lf 10404224882845128286226) (lf 69823350956063) (lf 132507057627309) (lf 3293533)) (node (lf 3557138469) (lf 12175328519692063703106) (lf 2056371) (lf 9664364560))) (node (node (node (lf 11074183301) (lf 12080185396) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 14967087323) (lf 3449251)) (node (node (lf 5570224147) (lf 876640) (lf 5570224147) (lf 5570224147)) (lf 855784546461073558) (lf 1892455) (lf 3359035)) (node (lf 6936696433977169445004) (lf 1144019321196298414) (lf 140203907735783) (lf 3539301)) (node (lf 127005875298439) (lf 14832771277) (lf 1908921) (lf 786456))) (node (node (node (lf 11208351879) (lf 12214689846) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 53332555702301) (lf 3211543)) (node (node (lf 46732801122309) (lf 138554572243056) (lf 46732801122309) (lf 46732801122309)) (lf 35738222026805) (lf 1908841) (lf 3178821)) (node (lf 8191075032088930599054) (lf 1630403) (lf 13577312605488242360368) (lf 3408241)) (node (lf 1333122667527831560) (lf 16040714439) (lf 2072701) (lf 126454307012636))) (node (node (node (lf 4899151881) (lf 589891) (lf 4899151881) (lf 4899151881)) (lf 11363716796102272647188) (lf 69825498701855) (lf 3490077)) (node (lf 10256632915856606773254) (lf 139100906021021) (lf 1007723) (lf 3244363)) (node (lf 53330676293649) (lf 12027736546106338197510) (lf 958563) (lf 3441021)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 2089087) (lf 10604077086)))) (node (node (node (node (lf 872488965) (lf 15436374118) (lf 872488965) (lf 872488965)) (lf 3288719375) (lf 102762974726246480931749908) (lf 3162371)) (node (node (lf 82209907429036952849055752) (lf 1925192) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437512784544503480342) (lf 1859683) (lf 3375413)) (node (lf 102815008792731) (lf 69823216672815) (lf 1957999) (lf 3375457)) (node (lf 94569074278532) (lf 1794255) (lf 137454121795762) (lf 139647641436176))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 62126769446959) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 17046683744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 108202919607636519910162470) (lf 3277117)) (node (lf 8117414157133615890572) (lf 35738221944865) (lf 140203907735727) (lf 3457383)) (node (lf 2617548809) (lf 8707854109071898083468) (lf 8389615707) (lf 16107044888))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 68725718556701) (lf 3375385)) (node (lf 99516339626131) (lf 35738221977645) (lf 62129454243913) (lf 3211591)) (node (lf 8191210140077751713934) (lf 46734412161093) (lf 141303419363505) (lf 3506545)) (node (lf 876591) (lf 8781650092566125265038) (lf 14020088513050675347516) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 786499) (lf 1155085) (lf 1155085)) (lf 101716973740197) (lf 17114587355) (lf 3227943)) (node (lf 100615985488007) (lf 139100905906333) (lf 2056427) (lf 3178833)) (node (lf 417827) (lf 1035941177349128326) (lf 974947) (lf 3359103)) (node (lf 3020201997) (lf 114912791199888) (lf 14093884496544902398014) (lf 139648580960286))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 524323) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 6107586579) (lf 140203773386943)) (node (node (lf 95117487743109) (lf 1597547) (lf 95117487743109) (lf 95117487743109)) (lf 828761849185206420) (lf 17114587295) (lf 3457321)) (node (lf 13745439023113) (lf 35738356244511) (lf 68727060930637) (lf 3473749)) (node (lf 1859747) (lf 12101424440460528091144) (lf 1007667) (lf 3506559))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 1827015) (lf 3252619)) (node (node (lf 7674638247921714299016) (lf 15435874388) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107859607) (lf 7315726405) (lf 3522869)) (node (lf 51131384569877) (lf 140200551866551) (lf 69826572574767) (lf 3514795)) (node (lf 3691307015) (lf 6241787981) (lf 958517) (lf 12080021528))) (node (node (node (lf 4764917767) (lf 12214337590) (lf 4764917767) (lf 4764917767)) (lf 7583834161) (lf 68725718605909) (lf 3244301)) (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665754) (lf 127008828350631) (lf 3375425)) (node (lf 86441664369572614550765582) (lf 1441187619047604256) (lf 9372026984762365821102) (lf 3309933)) (node (lf 7046733833) (lf 5436465167) (lf 17114833147) (lf 98966515908636))) (node (node (node (lf 4899020807) (lf 786496) (lf 4899020807) (lf 4899020807)) (lf 12550856883) (lf 121510666272924) (lf 3522841)) (node (lf 30238247673875) (lf 68723839311901) (lf 860233) (lf 3408201)) (node (lf 53330676293663) (lf 5704884293) (lf 9445818464107210014896) (lf 3252619)) (node (lf 1925293) (lf 53331750395977) (lf 141304224768189) (lf 10603724830)))) (node (node (node (node (lf 1204359) (lf 589859) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 51132995625029) (lf 1153061708313116862)) (node (node (lf 112711552966797) (lf 16913031292) (lf 112711552966797) (lf 112711552966797)) (lf 30239992635415) (lf 53332689952801) (lf 3195179)) (node (lf 1261021641035644936) (lf 69823350956087) (lf 110016824881924623630434348) (lf 3391835)) (node (lf 3557072901) (lf 745549) (lf 111830139851395718072385586) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 12080119860) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 6376104027) (lf 3326211)) (node (node (lf 1543675923) (lf 16912449620) (lf 1543675923) (lf 1543675923)) (lf 855785096552530070) (lf 13134568226422138634276) (lf 3473719)) (node (lf 103914386186381) (lf 140200551833759) (lf 110620845065368920025317422) (lf 3424613)) (node (lf 56628540137479) (lf 7315497029) (lf 7986798647) (lf 1597464))) (node (node (node (lf 11208302727) (lf 12214501430) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 68725987057749) (lf 3457297)) (node (node (lf 46730922074117) (lf 16913358972) (lf 46730922074117) (lf 46730922074117)) (lf 16845856923) (lf 1044962122311188646) (lf 3506497)) (node (lf 122608365592731) (lf 581699) (lf 62129856716849) (lf 3309935)) (node (lf 10920940892388130586632) (lf 14027448519) (lf 17114816699) (lf 10469572636))) (node (node (node (lf 4899020805) (lf 16107044928) (lf 4899020805) (lf 4899020805)) (lf 11363464594523139899412) (lf 53332690034719) (lf 3326235)) (node (lf 30238650327059) (lf 95509714816837451367415836) (lf 893035) (lf 3539273)) (node (lf 35736342700049) (lf 56630151028807) (lf 9445818463007429755056) (lf 3375485)) (node (lf 1532067) (lf 53331750363153) (lf 1153060609606779068) (lf 10603888670)))) (node (node (node (node (lf 1597587) (lf 786467) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 12544200348022960848916) (lf 17249067249)) (node (node (lf 113810124972175) (lf 786504) (lf 113810124972175) (lf 113810124972175)) (lf 11437512784544503578662) (lf 1585320401457348640) (lf 3326251)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 139104127393965) (lf 3211615)) (node (lf 3557072901) (lf 1695949) (lf 1859795) (lf 9664462864))) (node (node (node (lf 13221666949) (lf 12080283700) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 16846135515) (lf 3457285)) (node (node (lf 10134659219) (lf 1925216) (lf 10134659219) (lf 10134659219)) (lf 12416639157) (lf 61029808136231) (lf 3178813)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 132507192058063) (lf 3359079)) (node (lf 819750800901554310) (lf 15906513101) (lf 17181769912) (lf 15435874328))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 3691421747) (lf 68725987057693) (lf 3227927)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35738222026781) (lf 7584161895) (lf 3227973)) (node (lf 8191210140627843104918) (lf 1728707) (lf 13577312604388730732592) (lf 3441009)) (node (lf 385069) (lf 13893165199) (lf 68727732019261) (lf 10469859356))) (node (node (node (lf 79791760533807327459983364) (lf 1597512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 93091568025196665124454420) (lf 69825364353055) (lf 3359007)) (node (lf 100615985488019) (lf 103915996946589) (lf 1941739) (lf 3260747)) (node (lf 88521357631633) (lf 15503843527) (lf 958547) (lf 3473789)) (node (lf 4094042157) (lf 132505178595473) (lf 69826438225983) (lf 15771877406)))) (node (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 12544308438262509764628) (lf 3187075)) (node (node (lf 114909770817679) (lf 16107044936) (lf 114909770817679) (lf 114909770817679)) (lf 93696104730988573316399126) (lf 843875) (lf 3391797)) (node (lf 120407194837147) (lf 69823216672799) (lf 69826572574823) (lf 3408225)) (node (lf 1368103) (lf 1794243) (lf 1024117) (lf 10469212184))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 4362477613) (lf 1810525) (lf 3383707)) (node (node (lf 1220629) (lf 15435915366) (lf 1220629) (lf 1220629)) (lf 4094124083) (lf 108203214755541699262988326) (lf 3326269)) (node (lf 1302559) (lf 11806208975238779502624) (lf 140203773452495) (lf 3506535)) (node (lf 3288653833) (lf 1695823) (lf 8389615675) (lf 16912449560))) (node (node (node (lf 1122313) (lf 548928) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 99516339626117) (lf 35738221977629) (lf 7584161895) (lf 3227975)) (node (lf 1318945) (lf 5167980613) (lf 141303419347177) (lf 3539313)) (node (lf 876603) (lf 1712209) (lf 14020088513050675216444) (lf 139648446742556))) (node (node (node (lf 9887797121270329483268) (lf 1597536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915996995749) (lf 14967070879) (lf 3309863)) (node (lf 10671546503) (lf 851282596235411612) (lf 1941613) (lf 3342673)) (node (lf 811043) (lf 44535120453701) (lf 974931) (lf 3383707)) (node (lf 7315234853) (lf 131955422773392) (lf 14093884496544365527102) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 1335360) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1794259) (lf 1153061709118554334)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 140202699514015) (lf 3506473)) (node (lf 18143619768329) (lf 69823350956091) (lf 68727060930605) (lf 3490133)) (node (lf 1351717) (lf 12101532526851584983048) (lf 811091) (lf 3539327))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 1826967) (lf 3260675)) (node (node (lf 7674638256168252850316) (lf 876628) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015642841255) (lf 7315431461) (lf 3359031)) (node (lf 85837127663781805736230924) (lf 140200551866527) (lf 69826438291535) (lf 3539297)) (node (lf 6912663591) (lf 7315529805) (lf 7852433461) (lf 12214255640))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 51133398294557) (lf 3326221)) (node (node (lf 29139004497941) (lf 16107044971) (lf 29139004497941) (lf 29139004497941)) (lf 12819341499) (lf 131407143297191) (lf 3408193)) (node (lf 122608365609119) (lf 1441187618913386528) (lf 1974385) (lf 3342701)) (node (lf 7046832137) (lf 6375989319) (lf 16980599003) (lf 100066027552796))) (node (node (node (lf 40133315338245) (lf 15435874368) (lf 40133315338245) (lf 40133315338245)) (lf 1482805) (lf 138553297944732) (lf 3244315)) (node (lf 17044108140551) (lf 68723570810925) (lf 7584161865) (lf 3424585)) (node (lf 35736342732825) (lf 5704818693) (lf 8892402629997261095088) (lf 3449251)) (node (lf 1433763) (lf 62127843418185) (lf 139105067180221) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 1335368) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 51132995510293) (lf 1148555359906676926)) (node (node (lf 9961593105863934074886) (lf 17046683715) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 34638307581975) (lf 53332555735073) (lf 3244331)) (node (lf 1261025489527685128) (lf 35738356146207) (lf 139104396091597) (lf 3178845)) (node (lf 434213) (lf 745551) (lf 2056419) (lf 9664200720))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 6241869851) (lf 3350935)) (node (node (lf 1812111379) (lf 17046683732) (lf 1812111379) (lf 1812111379)) (lf 828762948696850582) (lf 13134604255219157598244) (lf 3506487)) (node (lf 121506572230797) (lf 140200551768223) (lf 110621361578709332567638062) (lf 3457381)) (node (lf 88859811120685952352403462) (lf 7315628109) (lf 2105577) (lf 589848))) (node (node (node (lf 13355786375) (lf 12214599734) (lf 13355786375) (lf 13355786375)) (lf 131953275027628) (lf 53332555767837) (lf 3178773)) (node (node (lf 46732801155093) (lf 17046683755) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150620029082) (lf 1071984270166769830) (lf 3522881)) (node (lf 122608365592719) (lf 680003) (lf 13577312605488510992464) (lf 3342703)) (node (lf 1333122666856742920) (lf 14966989007) (lf 16846119099) (lf 10469670940))) (node (node (node (lf 1677860873) (lf 16912449600) (lf 1677860873) (lf 1677860873)) (lf 11363716799950764785700) (lf 69825498701903) (lf 3391773)) (node (lf 30238650327047) (lf 103916399665309) (lf 909419) (lf 3162443)) (node (lf 53328528744465) (lf 56629748359175) (lf 974965) (lf 3391869)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 1139548160517701820) (lf 10603986974)))) (node (node (node (node (lf 873787397950718084) (lf 1335392) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 12544308438262509879316) (lf 17249050865)) (node (node (lf 927837190414786694) (lf 15435874376) (lf 927837190414786694) (lf 927837190414786694)) (lf 11437512784544503578646) (lf 1585320401457250336) (lf 3178801)) (node (lf 10404369013426366930962) (lf 69823216705567) (lf 1080994218401956012) (lf 3277151)) (node (lf 99517413499013) (lf 1679555) (lf 1859763) (lf 131951059927056))) (node (node (node (lf 7231862348606289805445) (lf 12080382004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362477615) (lf 14832853147) (lf 3482023)) (node (node (lf 10403094675) (lf 16107044960) (lf 10403094675) (lf 10403094675)) (lf 12416630964) (lf 108203214782563847118798918) (lf 3195197)) (node (lf 8117414157133615939724) (lf 35738356260913) (lf 132507192058031) (lf 3408231)) (node (lf 1035923583015338118) (lf 14027432077) (lf 2056315) (lf 876568))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 68725718556749) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 139654889193596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723839311931) (lf 7047274569) (lf 3293509)) (node (lf 8191210140627843104910) (lf 1859779) (lf 132507192107241) (lf 3457393)) (node (lf 483373) (lf 16040845519) (lf 68726792364093) (lf 15771861020))) (node (node (node (lf 9195012228) (lf 688195) (lf 9195012228) (lf 9195012228)) (lf 11363716799950764670996) (lf 12913153249393756454942) (lf 3522847)) (node (lf 10671546515) (lf 139100905971885) (lf 1958123) (lf 3293515)) (node (lf 303139) (lf 13893165191) (lf 958515) (lf 3506557)) (node (lf 7315267629) (lf 132505178579089) (lf 14093884496544902529118) (lf 131951999451166)))) (node (node (node (node (lf 2483101701) (lf 1925283) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 1827027) (lf 3195139)) (node (node (lf 114910844559503) (lf 16912449608) (lf 114910844559503) (lf 114910844559503)) (lf 105015777091763) (lf 1053968771877191842) (lf 3424565)) (node (lf 120407060603027) (lf 69823216607263) (lf 62129856897103) (lf 3440993)) (node (lf 3691372583) (lf 1053962173398220994) (lf 8389566549) (lf 10603446296))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 7583703085) (lf 53332555817045) (lf 3178761)) (node (node (lf 15944596496403) (lf 15772467302) (lf 15944596496403) (lf 15944596496403)) (lf 4094124059) (lf 128108608413863) (lf 3211583)) (node (lf 52231030431767) (lf 1441187619047702576) (lf 140203773452463) (lf 3539303)) (node (lf 7046832167) (lf 5436465223) (lf 8523833435) (lf 17046683672))) (node (node (node (lf 40133315338247) (lf 1597504) (lf 40133315338247) (lf 40133315338247)) (lf 12282405043) (lf 105181121517887267174711324) (lf 3424537)) (node (lf 85771907383428) (lf 68723839311925) (lf 7047274569) (lf 3293511)) (node (lf 35736342749213) (lf 5704851525) (lf 141303419347121) (lf 3359091)) (node (lf 10994736881380318609442) (lf 53331750412361) (lf 14020088513050138345532) (lf 10940039198))) (node (node (node (lf 9887797121271134814221) (lf 15435874371) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 103916265447589) (lf 140202699612319) (lf 3375401)) (node (lf 12282224791) (lf 1135011022429847708) (lf 8389533805) (lf 3375445)) (node (lf 1351843) (lf 40136939708425) (lf 974899) (lf 3408255)) (node (lf 7315365933) (lf 1728595) (lf 14093884494345342271550) (lf 12080930868))))) (node (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 1728659) (lf 1153061709118554302)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 846777897163456660) (lf 53332690051153) (lf 3522857)) (node (lf 10330320810210796666888) (lf 35738356211759) (lf 8389501005) (lf 3539285)) (node (lf 3557138469) (lf 12101532530700077023240) (lf 811059) (lf 9663873040))) (node (node (node (lf 78582687194285503361908741) (lf 17046986878) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819226791) (lf 1630359) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 1925204) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617327796375) (lf 13134604257418583752772) (lf 3408183)) (node (lf 88521223397525) (lf 105015642808479) (lf 69826438291503) (lf 3375461)) (node (lf 6912532487) (lf 5436448781) (lf 8523800679) (lf 524312))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 91882494649641645491191824) (lf 68725718605853) (lf 3293455)) (node (node (lf 46731190542357) (lf 16108052592) (lf 46731190542357) (lf 46731190542357)) (lf 12819325083) (lf 1071984270166999238) (lf 3440961)) (node (lf 87421577519247) (lf 1597507) (lf 62129856946257) (lf 3211631)) (node (lf 1333091880531165192) (lf 7449731143) (lf 16980598971) (lf 10469507100))) (node (node (node (lf 1677795333) (lf 876608) (lf 1677795333) (lf 1677795333)) (lf 29140480991253) (lf 1826911) (lf 3277083)) (node (lf 30238650343447) (lf 68723570810909) (lf 16175145191) (lf 3457353)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 9445818464107209818288) (lf 3187075)) (node (lf 1532079) (lf 62128917192781) (lf 1153060609606910172) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 688163) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 64327672045589) (lf 17249067261)) (node (node (lf 87420906365063) (lf 17047249022) (lf 87420906365063) (lf 87420906365063)) (lf 65424633159703) (lf 1585320401457348688) (lf 3260715)) (node (lf 1261025489527668744) (lf 69823350956079) (lf 139104396091565) (lf 3277149)) (node (lf 303109) (lf 876623) (lf 2056403) (lf 9664266256))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 104576584825608357357961242) (lf 3416479)) (node (node (lf 1812127763) (lf 15435874400) (lf 1812127763) (lf 1812127763)) (lf 855785096552431766) (lf 13134604257418583506980) (lf 3522871)) (node (lf 88521223348365) (lf 860289795624386718) (lf 110621361574202983892762670) (lf 3506533)) (node (lf 127005875364007) (lf 7315496973) (lf 2105529) (lf 688152))) (node (node (node (lf 10134610055) (lf 126456051843126) (lf 10134610055) (lf 10134610055)) (lf 131953275027600) (lf 68725987057741) (lf 3277077)) (node (node (lf 46732801187861) (lf 17047576702) (lf 46732801187861) (lf 46732801187861)) (lf 1548349) (lf 1071983720075411622) (lf 3547567)) (node (lf 7010483411371519295630) (lf 811075) (lf 13577312605488510992432) (lf 3375473)) (node (lf 1333122667527847944) (lf 16040730831) (lf 9372081034554964132026) (lf 10469769244))) (node (node (node (lf 4899086345) (lf 17046683712) (lf 4899086345) (lf 4899086345)) (lf 11363716799950764785684) (lf 53332689936415) (lf 3440925)) (node (lf 10256524826167014998022) (lf 139100906021045) (lf 876643) (lf 3195211)) (node (lf 53330676293657) (lf 12027628456416746422278) (lf 1007733) (lf 3416479)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 1153060608667254972) (lf 126454441230366)))) (node (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 12544308434414017740820) (lf 141304291885296)) (node (node (lf 927837191354310790) (lf 876616) (lf 927837191354310790) (lf 927837191354310790)) (lf 11437512780695877238806) (lf 1585320401323032608) (lf 3211569)) (node (lf 87421711769747) (lf 34638307647519) (lf 1135037413930401964) (lf 3318163)) (node (lf 98967590576290) (lf 1695939) (lf 1728691) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 16846119067) (lf 3514795)) (node (node (lf 10403111059) (lf 16912449632) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 108203214782563847118798886) (lf 3244349)) (node (lf 8117414155484147122316) (lf 35738356260897) (lf 140203907735759) (lf 3424615)) (node (lf 3288653861) (lf 15906611405) (lf 8523849851) (lf 1925144))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 51132995575837) (lf 3326231)) (node (lf 83418980840616371454885892) (lf 68723570860085) (lf 860263) (lf 3342661)) (node (lf 8191210140627843072142) (lf 1613893) (lf 141303419363537) (lf 3482023)) (node (lf 483375) (lf 16040714383) (lf 14020088513050675347548) (lf 131951865233436))) (node (node (node (lf 9664798854) (lf 1597524) (lf 9664798854) (lf 9664798854)) (lf 103916265447603) (lf 12913288357382577569822) (lf 3211559)) (node (lf 12282159251) (lf 139100905971869) (lf 1925347) (lf 3342667)) (node (lf 319523) (lf 15503777927) (lf 1007735) (lf 3539325)) (node (lf 4094009381) (lf 131955422773452) (lf 14093884496544902529086) (lf 138549069316126)))) (node (node (node (node (lf 4630585349) (lf 16107044899) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 1728711) (lf 3219847)) (node (node (lf 6493974569610265067656) (lf 17046683720) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 7315677221) (lf 3473717)) (node (lf 120407194820755) (lf 96114251522628260181950494) (lf 62129856897071) (lf 3473761)) (node (lf 3154436103) (lf 1679437) (lf 8389566517) (lf 286744))) (node (node (node (lf 2617368583) (lf 138550545711156) (lf 2617368583) (lf 2617368583)) (lf 62126769446957) (lf 68725987057755) (lf 3227913)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 8254890043) (lf 131407143526599) (lf 3277119)) (node (lf 86441664369572614550798358) (lf 1441187619047702560) (lf 140203773255855) (lf 3178861)) (node (lf 7046750217) (lf 6376005711) (lf 8523833403) (lf 86871887822876))) (node (node (node (lf 1677795335) (lf 589888) (lf 1677795335) (lf 1677795335)) (lf 12550840499) (lf 139103053766813) (lf 3473689)) (node (lf 1237015) (lf 35738221912093) (lf 7584161865) (lf 3342663)) (node (lf 35736342749209) (lf 46734143692805) (lf 141303419314353) (lf 3391859)) (node (lf 1433773) (lf 62127843434569) (lf 114852565098911132447113276) (lf 98966650126366))) (node (node (node (lf 9887797121271134789636) (lf 15436636262) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 846777897163571364) (lf 17114587343) (lf 3408169)) (node (lf 12282159239) (lf 1564735) (lf 7584194637) (lf 3391829)) (node (lf 1368227) (lf 44535120453641) (lf 1007715) (lf 3441023)) (node (lf 7315234829) (lf 6107603027) (lf 115457101795695841518534718) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197446bc7650e39 0xaaa46dc49311b3 0x16dc2fc48dd84ba 0x23862d4831b11bf) (w 0x238e2eb85810821 0x23962bd85810bf1 0x1d44473c76f0e51 0x23ae3bd86a491d3)) (q (w 0x42414a88ed8cb2 0x2382477c0cd04a6 0x1dbc3b648e188e2 0x175c479c71b11e3) (w 0x19c00148f58926 0x67414948f780be 0x188c34681dd0632 0x23e62d480030c42))) (q (q (w 0x181247dc51b0bed 0x160c14a48fd8b1e 0x170c2f348ff8bf2 0x240e3bd87789203) (w 0x36409849058ed6 0x31c0834907822e 0x23c43a8410782ca 0x2402484c54d0bae)) (q (w 0x20fc42089018c1e 0x19b63b7866c9217 0x243634e87650cdd 0x21b2487c76f0d89) (w 0x1bba488c86f0c1e 0x170c2f549138ed2 0x1de43bd8718922b 0x162a48cc495122f)))) (q (q (q (w 0x7b23aec63b0eba 0x1d9434e491b865a 0x247e2c284ac923b 0x1bfa490c32b0555) (w 0x249638d89238ede 0x9ce092890d04e5 0x1b2c486c7230e41 0x1a6a494c495124f)) (q (w 0x1d94380492b921e 0x49420c866f125b 0x19be2e185e88833 0x1b0a497c30b0bf1) (w 0x1dec3b549318ef6 0x24d647586c29267 0x17b249bc6a50525 0xc7a49cc43b09f6))) (q (q (w 0x24ee2c182550bea 0x9ae13a857504d5 0x9d644e860f113d 0x1ccc49ec77b0e9d) (w 0x250649a8342927f 0x154a338c6370ce1 0x1c5c37a494391d2 0x25160ee83910d22)) (q (w 0x106a4a3c2610501 0x1a4a209c4130ae6 0x12b2349c1dd0c5a 0xbdc2f549498b0e) (w 0x25362e381ec9297 0x194a4a7c2ff0685 0x97414046538ec6 0x1254493834292a3))))) (q (q (q (q (w 0x195e316865692a7 0x1a6a4aac20103d9 0x14342f749578ede 0x1c8c350495988c2) (w 0x9c44aec70512b7 0x1d5c381495f882e 0x12b420b89618e5a 0x2596492849692c7)) (q (w 0xa024b3c5c31295 0xc8c0f6496985ee 0x24c649887788647 0x24ac1a2496b8686) (w 0x25be4b2841a92db 0x1c124b8c5911295 0x16944af49738e46 0x25d622587ba92bf))) (q (q (w 0x1cca4bbc4fb0bdd 0x25ee39389798ef6 0xe724bec5bd0bf1 0x162420b497f88be) (w 0x260e34881dc9303 0x10e249ec93d0ef1 0x5208ec409023a 0x2002204c7dd0fce)) (q (w 0x1f9e0bf8181055a 0xcfa4b4c25d12d1 0x183c44e4985926a 0x9bc48e8770930f) (w 0x31422982e70bb6 0x1d943b842e78b3e 0x90c4b6826a923b 0x634136496d831a)))) (q (q (q (w 0x2626362862f0d36 0x176c14988eb0ed5 0x262e2db830b0b52 0x26363de86130f71) (w 0x263e3d182b30f49 0xa4a4c8c18d0391 0x112c43049938616 0x261414949958bb6)) (q (w 0x1db24cbc5a90616 0x266e19f8999921e 0x19fa4cec2dd1315 0x268634d899f8ede) (w 0x90c270826d0392 0x1d9436349a3831a 0x18e43bb49a58d02 0x162413749a78bb6))) (q (q (w 0x26ae0ac879c9353 0x37c0ad81570f39 0x26be27e8552935b 0x26c61f4824309ca) (w 0x1d1a4d9c1630f39 0x26d629583911226 0x26c24dbc0a70f0d 0x1b244dcc6350eaa)) (q (w 0x1e6c16d83449377 0x26f60ab817302b6 0x58c4dfc3110685 0x26f64de879d1383) (w 0x1b1c31886811321 0x27163b286e49387 0x27261c389c78e3a 0x5c403789cb892a)))))) (q (q (q (q (q (w 0x273e2e18604939b 0x1dfc4e8c7650d51 0x27562fc829313a7 0x1a344ebc7630c41) (w 0xbd40f649d98006 0x27763b2868093b7 0xbbc4ed49df8ea6 0xc4eb86f085df)) (q (w 0xc3c29549d78722 0x276e2db88df0bea 0x166405c82cb0b9d 0x23cc2ed42cb84c2) (w 0x9b24f1c49713c3 0x97414149e584a6 0x16dc27e898c93cf 0x1b8a4c6c5db0bc2))) (q (q (w 0xe044f4c6ff0ede 0x27b6492841093d7 0x26f2127c223049d 0xa9c12e87a31386) (w 0x93c0d982a7854a 0x66c0bf82330446 0x183c3de87a700b2 0x10142e285990c2a)) (q (w 0x66c153424f8986 0x56c05342a78486 0x1b0c0e7834300b6 0xa4c352863b0cfa) (w 0xa9c3d285a90616 0xa9e128819b0486 0x113421c811b0f35 0x18c438e84970876)))) (q (q (q (w 0xe1c23886e50f3a 0x1e1c0b8806f139a 0x1ebc1b4824f054e 0xfa430787bd0f4e) (w 0x17142cc86150f72 0x1edc1b9839d080a 0x10e2127c4c306a2 0x93a153c11b08be)) (q (w 0x93e30a87b909ca 0x139421cc35d0701 0x1c7431886e5137b 0x17b4167834093df) (w 0x154c2a884fb0be6 0x1b9431886c70ea6 0x27c627282430702 0xa4a4f9c30b0685))) (q (q (w 0x16c4db49f584a6 0x73c111815b02e2 0xa2418581b30686 0x2824dbc19b02fe) (w 0x16c3c3879b010e 0x73c0ad817102d2 0x56c0ab40a18686 0x17cc3ce849501fa)) (q (w 0x1e9405082ff0622 0x1d4c3428551136e 0x18c431b86c70e3a 0x90c1c086e50dd2) (w 0xda4127835d09ca 0x1e9c3d780590336 0x1ee41f4860f0f7a 0x5cc0ab40a18c2a))))) (q (q (q (q (w 0xc443d2879d01fa 0x1e72127c2ff0616 0x56c0b9849508e2 0x1e942d489f4936f) (w 0xbe43d181ed035e 0x26dc09c82f705e2 0x2ec226879b049e 0x1bfc38e84170822)) (q (w 0x18ec31786310d4a 0xe0437086e30dca 0xed41ae85a109be 0x2841fd83f70762) (w 0x1edc0cd817f06d2 0x1ef43d383730f5e 0x18543dc83e90c1e 0xbc417c81ec8143))) (q (q (w 0x11343cd813905e3 0x1bfc20b84110176 0x137c1c086e30c5e 0xed404d835d0b42) (w 0xfa43db83f70762 0x11844bf409b8f72 0x144c01983b887f7 0x2d41ce81ed002a)) (q (w 0x4e409a811b0232 0x4724bfc3fb05e2 0x2041ce80150b8a 0x4761fd897f010e) (w 0x5a44dbc9ef092d 0x1e9c1b489ef889a 0x4724fbc7b907d2 0x26c4fb879b02e6)))) (q (q (q (w 0x2841148095012e 0x1640bf836906a2 0x18541b987af0f6e 0x5401882108137) (w 0x4d42e380b503da 0xed404e85ed0272 0xbc408e83f70766 0x5fc1148095012e)) (q (w 0x634256409787f6 0x1e8c3178729013b 0x541c080db0dc6 0x4e409a80b509be) (w 0xda41fb83b506ba 0xbc41a883fb0f72 0x245c2fc40a18f6e 0xfde2388495076b))) (q (q (w 0x93c08e879d02c6 0xc441fb411d8f6e 0x192c0378098849f 0xcc21fbc71f0c6a) (w 0xb1e0ab8151058e 0xa6e3d2829b01be 0x7b41ce80890029 0x544190811b022e)) (q (w 0xa044c0fd02ae 0x1b8202ec06500ba 0xc2c1c1829b11d6 0x188404487a500ba) (w 0x11b41c886f10c46 0x125c24a84490816 0x1e744bf807907ee 0x1e1c1228171049e))))))) (q (q (q (q (q (q (w 0x5fc1b480a1023a 0x1ea43da879f0336 0x1ee41f487bd0f4e 0x16142c0857b0ae6) (w 0x25c20083ff0b12 0xd4402c87b706e6 0x18ec370843880cb 0x139418582930d4a)) (q (w 0xda403281af0f4a 0xfa43de87a70336 0x1962c4857b0f72 0x17403cc62d0c55) (w 0x11b41c883830dee 0x125c24a84490816 0x10041ff86e10e32 0x19043b386ec80bb))) (q (q (w 0x7e41d7807f0722 0x2642a981cb0042 0x18dc32487530d0a 0xe1c37286e90c62) (w 0x17dc29084e500de 0x1ea43da819b06d2 0x27c2010c2450242 0x2734155859106ba)) (q (w 0x1e9407e84e50b5e 0x1de401082ff0616 0x5cc3c3805d0c76 0x1940ad824f0f3a) (w 0x1edc1b4835107f6 0xdcc3d487b50f3e 0xfa430787bd0f4e 0x16042bd86150f72)))) (q (q (q (w 0x863d7809b07fe 0x1e6a02ec2cf050d 0x1ee41f4802113de 0x1ebc1b486150f4e) (w 0x1e9c4ce87bc8043 0x129a032c2530c26 0x1ca4208807f8b0a 0x1b8c044c62f0dfe)) (q (w 0xc8410381ec8133 0x97446e82830502 0xc3c11d81dc8137 0xb7419f8345060a) (w 0x3f42d7809b0f46 0x276c238848b0f3a 0x187c31487470d22 0x2ec1c886ef0dea))) (q (q (w 0x1044209857b07fe 0x1ed43cf87b70962 0x1514225859d0f52 0x1b1430987bd0f4e) (w 0x36400a40a18efa 0x97414080db023b 0xb8c3d1898f0f36 0x7e614482cf05ba)) (q (w 0x282122c2630b31 0x1db431783e307ba 0x176c3b886310e02 0x16dc2ce87a703f2) (w 0x28622586130f7a 0x1e8c4c780fd0135 0x70c0b1826d0f3a 0x2841c18381092e))))) (q (q (q (q (w 0x104420985890176 0x1c6c34e870106ba 0x1dc431786310dc6 0xa240fc85db0eda) (w 0x5fc1b483510366 0x112c2ce87b700b2 0x1ef42db87a70f5e 0x28601087bb0c26)) (q (w 0xa6424b88e11359 0x16a4353871b0efa 0x1dfc29585f68387 0xa4c23686a90c62) (w 0x34a14dc5a913aa 0x96c208841506be 0x19343a3829b0b12 0x1a24345861b0c3e))) (q (q (w 0x7f416a82e303ba 0x1bfc3b685d70bb6 0xc2c2db844b0b3a 0xf7423489b48663) (w 0x70c46f85f707c6 0x16a4198862f0efa 0x6bc3d280650616 0x2841098229044e)) (q (w 0x184c3d387bd0b6e 0x1e7c0cd84b10a8a 0x112c2ce87a90f6a 0x19601087af0f76) (w 0x541d8802b0271 0x21c483809f014a 0x1e8c3cd87870f3a 0xb8c0ad817102c6)))) (q (q (q (w 0xcf41a182cf05ba 0x2864dc871e8057 0x18bc02d86e3070d 0x176c043876d013e) (w 0x5a419b87870f36 0x28424b815b02e2 0x16d42e4839d0056 0x90c30b89bb0c1a)) (q (w 0x1eec3db836906a2 0x1e9c3dc84e507d2 0x5fc11482270446 0x16741b984c500b2) (w 0x1943d787bb0896 0x1b8c4de402b8042 0x18bc3b6898c8143 0x6cc3d381f90142))) (q (q (w 0x1943dc83e90056 0x1640bf836906a2 0x1ebc3dd844b0b3a 0xa7c15a40218042) (w 0x3644a3402b84f2 0x9e6270899080cb 0x25a2198c26303d9 0x843d643f781b6)) (q (w 0x2b605681108043 0x102e13282890569 0x1662010c4230041 0x33c20a44398b8a) (w 0x7b2314c5a5089a 0x17142e3839d0a26 0xfec17885ef0bd6 0x18ac0d782b48c57)))))) (q (q (q (q (q (w 0x18b613287b702fe 0x13ec2b184fd0f71 0xf6c2b487b88c83 0x18bc3a881c31362) (w 0x16dc32085d70eda 0x1eb43d7859d0896 0x10d44d541c38616 0x9dc4ea85eb08e2)) (q (w 0x16a42e2859904a2 0x1d1c121829a886b 0x1bbc0ad861f0686 0x1e741c886c302ae) (w 0x11a4238846d0c76 0x1ed414989d50d4a 0x190618585a90f52 0xd0c3a382430a55))) (q (q (w 0x55c377815b0c3e 0x11c4236879d0722 0x1b142fc85f708d2 0x1bfc31d862f0ef2) (w 0x19042c484110dfa 0x10d41ce839f06ba 0x16a43d487b50f6e 0xd7420846498616)) (q (w 0x1a9431d86fd0c97 0x19242c085830526 0x282324c30b0b52 0x137c1f484a711ce) (w 0x161c1ae850d0f72 0x171427d8641073a 0xbdc4a585ef0b6a 0x10ec22684490f36)))) (q (q (q (w 0x1edc1b483510c92 0x19041cf839c8c93 0x19242b78575086a 0x89c11181c30f76) (w 0x6cc18582130452 0x1e8c4c782b30f4e 0x66c0bf84b106a2 0x1edc26184c500b2)) (q (w 0x107c3d683730f5e 0x12f42d98423084e 0x18ac3cd41c38042 0x1edc16e82db0f76) (w 0x12f420585b2886b 0x19063de81c30042 0x90c27289c30689 0x175c47984968c93))) (q (q (w 0xe742e287bb0896 0x158c1ed83b309f6 0x1a462da87b70ad2 0x112c3cd862d0f75) (w 0x18b61a88497089a 0x17640f685c70f75 0xf6c2b084fb040a 0x18dc3b687210c5a)) (q (w 0xd1436286cb0c5e 0x19243dc86910466 0x1eb43db84c50336 0x1e9c21a87af0b4a) (w 0x5fc1b981c3035e 0xa7c2cc85b506a2 0x12f4010841f0b66 0x4642e741c38986))))) (q (q (q (q (w 0x1e740a9862b0236 0x56c0b481630f36 0xa7c3d385990386 0x19043d281af0542) (w 0x16cc20f84270846 0x130c25e817f06a2 0x1ef41b980210f6e 0x63427184ac8387)) (q (w 0x89c15081b2886b 0x18ae2d984230c16 0x182a316c05902fe 0x192615086418846) (w 0x1902348c265056a 0x1640bf81b3044e 0xa24348898e8c83 0x16cc26281c30c82))) (q (q (w 0xcfa010c021097a 0x18120e1c493124e 0x1042348c5c30846 0xd7442f46a98b12) (w 0x241e4cd85da91e7 0x9bc495c92b067d 0x25fe1f48496928f 0x158c1e585110739)) (q (w 0x19024c6c3510ad2 0x27842494641898a 0x15a41028560933b 0x190432485b29357) (w 0xd0a320c4c5097a 0x88c0d946498486 0x26c62e581ec935b 0xd144dcc9990bb1)))) (q (q (q (w 0x17624ddc2dd0b3e 0x1c8c37449c38a0a 0xe1c4edc685139b 0x13941f481cf13c3) (w 0x9444cb49ef8486 0x10dc3e6859905c6 0x1fac0ab815902e6 0xecc127839d07f2)) (q (w 0x16a42b4856307b6 0x212c11482270446 0x229c0cd817f0366 0x5cc0a949f18b6e) (w 0xe741fc87eb086e 0x158c1ed83b3049e 0xd12127c8a70ad2 0x262616e859f1312))) (q (q (w 0x83408780bb026d 0x18bc0f6865b010a 0x1db42e684370866 0x13ec1d985d9073a) (w 0x9042b485630f22 0xb9c3e689890466 0xb742cf816f114e 0xb9e31c8662826f)) (q (w 0x3143bb8433821e 0x93c27d87cd0bb2 0x167c0b785b70ac6 0x99c0e3424f85ba) (w 0x18c432e8681021e 0x93c11983450d8e 0x20cc16e81370afa 0xa8414f82b30b32)))))))) (q (q (q (q (q (q (q (w 0x27bc45489f1035e 0x5fc1b4835102de 0x131425e80590336 0x224403885b70986) (w 0x108c21388ad10c2 0x26ea09bc373083e 0x82127c24309fa 0x43209bc641026e)) (q (w 0x27840e6426781be 0x4dc2d9443789c6 0x158c41e4137897a 0x1f0a2e6c4fb09fa) (w 0x24b43b84663818e 0x176c2c084149313 0x18c431b87710e0a 0xa34ec69d0d42))) (q (q (w 0x24da4ddc6230c42 0x167434e49378c76 0x1a740c6826a8d3b 0x112c4f8c2dd13c3) (w 0x18c4380841493ef 0x176c13787710b12 0xe0a4fcc59d0d3a 0x43a4fdc41313d2)) (q (w 0x27dc43749fd8cb6 0x4dc01080cd0c82 0x7344cf86fe93ef 0x267e1ae84e30826) (w 0x217a4ffc07110bd 0x66c4ff8a01933e 0x112c2db89f905ba 0x4dc01080cd13ee)))) (q (q (q (w 0x27fe2c4841493ef 0x280e34d86ff04e2 0x27da46dc8db021d 0xecc28b49f7831a) (w 0x27ba1d9c5630ad2 0x138c1c2451780e2 0x234c4c9886a940b 0x13f42b182b310aa)) (q (w 0x8cc25384fb0b9a 0x73c2bd85850b12 0x1bfc39486850822 0x18ec31786370d4a) (w 0xe1437086e30dd2 0x66c1ae807109c6 0x54a2e6c44b0b3a 0xda42e641538232))) (q (q (w 0x190409b84c5097a 0x12f42d989f70042 0x281e27e889a8b9b 0x77c0f482230766) (w 0x16cc41882b30366 0x1640bf89f70b9a 0x282625e84c50ba2 0x226c0b7830b0c91)) (q (w 0x1b14505c85f1092 0x28242eb876d0c5e 0x77c0f482230766 0x16dc41882b30366) (w 0x1744262805902fe 0x17342d9844b0b3a 0x12f4010813713ee 0x4de32085cd113e))))) (q (q (q (q (w 0x1a9438086a90525 0x1dac3b8863b0c62 0x27de0388a048b9b 0x27e2502c35d1061) (w 0x1d324fcc0cd05ba 0x13ec2b24a098d26 0x283624b85d707b6 0x18bc318871b0ee2)) (q (w 0x112c2ce86ff0e02 0x1c643b58a0c941f 0x284e225859d1423 0xc3a387690c39) (w 0x3a423684ed0a56 0xa6449785f702f2 0x212250ac5a90526 0x16bc09b4a1786ba))) (q (q (w 0x286e1d585d69433 0x1bc431783910eda 0x11a41a186230d8a 0x76410d85290c42) (w 0x285400185f70bf2 0x105431d80cb0ef2 0x16742db8a0f1426 0xd242a2816f0896)) (q (w 0x5e414c80e301d2 0x26b42d482930b12 0x174430b819b02fe 0xd0a0ecc2890be2) (w 0x14a63618a130466 0x175c25284a30391 0x18bc318876d0d02 0x66c1a186c50d8e)))) (q (q (q (w 0x26b6225859d0b6e 0x18dc3b687211419 0x167436286cb0c5e 0x1c43e54a0d8896) (w 0x43c00a80d9143b 0xa0413f80bb0062 0x281450b8a1f84ba 0x1c74318865d1443)) (q (w 0x5fc2b283db092e 0x196c0bf8a209447 0x13ec2eb876d0c5e 0xcfc16782e31446) (w 0x7644d68233141a 0x12c4294863b0d4a 0x174430b816f0b3a 0x16dc22589f90be2))) (q (q (w 0x6bc19882aa83b3 0x109c46e433182fe 0xbfc1858a05142e 0x1641a889f903b2) (w 0x112c2db84c5097a 0x14a6271838083b3 0x176c16789511062 0x18bc318876d0dca)) (q (w 0x33424b871b0e3a 0x283c2b2841307b6 0x7b24a8c44b0b3a 0x166446e84f90592) (w 0x104a4d6c19704ba 0x112c50789510176 0x283610089ac92a3 0x1e22510c25d04fd)))))) (q (q (q (q (q (w 0x176c16e883107d6 0x106c38086310ee2 0x288e225859d12de 0x125c46bc8d70d01) (w 0x1c41f581cf144b 0x334418878909c6 0x92c1018a211446 0x288e119816f0896)) (q (w 0xcc413182c90b31 0x289e0d7817f03da 0x16644fc825d1075 0x28345118a2709f2) (w 0xda4213841f12a2 0x131425e819b02fe 0x6bc0b7844b0986 0x1a1e31c868692a3))) (q (q (w 0xe0a506c6390d5d 0x1b944c9884900e2 0x1a9424b871d0c62 0x18ec1ed857b0b12) (w 0x283c50985650822 0xda44a881b30446 0x12f402c819b02fe 0x112c2ce85b7098a)) (q (w 0x17c42e8861702de 0x138c253438383b2 0xcca511c84912a3 0x237404d85990592) (w 0x109c51181af04ba 0x20c2164c4c302fe 0x1cac4c982c912a2 0x16142c480bb0d4a)))) (q (q (q (w 0x18ec31883fd0af6 0x284c3b884110826 0x13ec2ae85d7141e 0x7644fc838309e6) (w 0x66c0b786171432 0x174401084c5097a 0x16742db85f1026e 0x10d442f41d98896)) (q (w 0x106c38186350e5a 0xb262ce882b019a 0x127c13843838b0a 0xb244158587019a) (w 0x18dc3b886a10bae 0x104438087050c62 0xb262ce85b70706 0xe0e1f484e5070d))) (q (q (w 0x23cc164449f80e2 0x94c13842c98896 0x18e4351455d819a 0x1a8e4ec81dc8c2f) (w 0xb2601081d90591 0x125a382c2b313cd 0x28940e34951938e 0x1e5412083eb038f)) (q (w 0x27660b7807113de 0x90c03683ed038d 0x5bc4ec889b0f1e 0x20ac4f7883c838f) (w 0x1a7413749e780e2 0x16744fc82dd0b06 0x184c437469d819a 0xd744f5841a93f3))))) (q (q (q (q (w 0x227c46984df07d2 0x137c1f4838093d7 0x1c0c31a86e710be 0x27e4479886b0836) (w 0x33434e82c913f3 0x1674010836904ca 0x20f2507c1370896 0x2814309896f07d2)) (q (w 0x772509c8311082 0x161c149468d8d1a 0x288e038810e9433 0x289637f862f0cb6) (w 0x1674513c35d0836 0x1832514c16f0896 0x160c2da829305fe 0x1a943b885d70aee))) (q (q (w 0x1bf4380863b0c62 0x28b64c484149457 0xacc50f4a2f8bae 0xb3c1718a2b1092) (w 0x1dc424985e108ce 0x18bc318865b0e36 0x66c0bf86ff0e02 0xf844eb470182de)) (q (w 0x43c08484970072 0x1db4317865b0e36 0x16041ff84010bae 0x104c20a836506c6) (w 0x5bc225859d0e02 0x13f4405889710e2 0xd444f58a291136 0x1674262805906d2)))) (q (q (q (w 0x15fc25347018896 0x184c513889e93d7 0x27e40b78a130e02 0x1c06225859d06d2) (w 0x1bfc31786e313ed 0x23cc42f841b13f3 0x106e225859d06d2 0x106a509c6f10721)) (q (w 0x4dc010870103b2 0x16bc143441b941e 0x287e2568701830a 0x10444ca8585059e) (w 0x18bc37f87290eda 0x138c03883850dc6 0x2ec225859d06d2 0x7b24cac85f11e6))) (q (q (w 0xb22513c2f305da 0x4dc2db81d9132a 0x1f1a0ecc0210836 0x1782164c869144e) (w 0x107c4d649959332 0xacc3828207084e 0x26b602c817f0366 0xda447989f710bd)) (q (w 0x176c3b6862f0dc6 0x28a6167844b0b3a 0x184c44f83eb0f31 0x125c1ed80a3038e) (w 0x18bc38d8a2902de 0xbc2da85db0eda 0x9ec0cc8599005a 0x66c0bf8369030a))))))) (q (q (q (q (q (q (w 0x77c167844b0b3a 0x2ec4d682230452 0x10442c085da838f 0x9ee31786ff0eda) (w 0x138c03883850dc6 0x28a62ce889f06ba 0xa0a515c4230c19 0x163c2c881c70b5e)) (q (w 0x26b41138a291456 0x2ec2258369059e 0x153c110852e838f 0x18bc36287510686) (w 0xe442dc85d70eda 0x187c3a383e107ce 0x188431186f10c3a 0x1d563ab8754935b))) (q (q (w 0x125c2a98a298e3e 0xbfc233860c9457 0x175c1a184930b6a 0x18c43b686c70e3a) (w 0x73c33f86810c5e 0x90c51589ad11ee 0x226c503816f09c2 0x21c444b880b10be)) (q (w 0x1a1438081cc935b 0x138c4fb86e90c6e 0x1c06038819b06ba 0x281e24b89c70701) (w 0xfa44db4a3189be 0x184c38089ac936f 0x112c2ce819b0962 0x10442c28a1e8e03)))) (q (q (q (w 0x1b8c31786ff0e52 0xd742718071070a 0xda40e38701113e 0x112c2ce84c3098a) (w 0x28c20e3c0c10176 0x20ac41e816f07d2 0x20c44208a050c26 0x283c20d81d9038e)) (q (w 0x841b481370896 0x183c30988d0838f 0x235430a88d283b3 0x26dc13a41d983b2) (w 0x106e488816f03b2 0x1a4644f86911139 0x7b40d985c70489 0x5fc2b489ab0446))) (q (q (w 0x18c43728528848b 0x14a61ae84970e3a 0x912380c16f10dd 0x26dc29488d307b6) (w 0x2354467841f0e02 0xda420d86910c5a 0x1644142441b80b2 0x2104294c2f71296)) (q (w 0x73405d80cd030a 0x18dc32f8685021e 0xe1437386e90c6a 0xd74380807109c6) (w 0x66c1b488d50fb6 0x26f2316c44d0876 0x18ac316470187d2 0x12f402c817f0d22))))) (q (q (q (q (w 0x1c4086462b898a 0x1a461b485168c5b 0x76448887298336 0x12f420d862b04ea) (w 0x25ba13ac4c3098a 0x1dbc32d441b889a 0x26b6087862b8d36 0x10ec1d880a313b1)) (q (w 0x1b8a4ecc5ef0ac6 0x27dc2578a0f91ce 0x16841ae8a1f89c6 0xb401789d909f6) (w 0x8a411181850332 0x5fc28985e503da 0x27662e384f90336 0x1f5c03880c7133d))) (q (q (w 0xfec1d88561136e 0x26de1b483510876 0x65e13e8207032d 0xe744ec89b70bde) (w 0xac2cc85c509f2 0x5fc1b4835102de 0x9f62d981850336 0x1f1c06380711401)) (q (w 0x17bc21d84f907f6 0x66c0bf81970bd2 0x168450f49b7830a 0x26dc27d818511e6) (w 0x16cc1b4835104fa 0x7244d28a0a84fb 0x226c42f84e10486 0xe740f6850d035e)))) (q (q (q (w 0xac2cc85c50b8e 0x6140cd817f0416 0x282a015c5b31132 0x280c36388310566) (w 0x19fc340862f0c62 0x226c27082430392 0xec43e58561018e 0x171421d83fb08c6)) (q (w 0x17a42f7885f0b42 0x9f444c802b032e 0x5fc1a885b3083e 0x130c26284bd0336) (w 0x840e3827506e6 0x90c13c402b830a 0x9e644d8831032f 0x9f637586870399))) (q (q (w 0xe0a4dbc9f709c6 0x21ac03884e504fa 0x2604138427d90be 0x27662d2869b0dfe) (w 0x19fa500c5af0055 0x18e43ad4a0391ce 0x264a50fc6cd0aa6 0x282c2d486c713a2)) (q (w 0x9e24e8c85f1092 0x169406682711342 0x9444e8825d1062 0x268642f81850336) (w 0x18c434084e10391 0xaac17f83430d8e 0x217c12181850336 0xa0401881989463)))))) (q (q (q (q (q (w 0x27440ef82531062 0x178c51881b31092 0x217c0b789a10b32 0x268630a819b02fe) (w 0x1d2518c0310501 0x145c13e4075805a 0x18540c2819b06d2 0x2804213841f1342)) (q (w 0x840e382750056 0xa024d0c0590986 0xd744db4207840e 0x268444d89b780e2) (w 0x614010819b06d2 0x9c2015c02b0c2a 0x264a4d0c5a5019a 0x16bc2f54a018b52))) (q (q (w 0x28ce2c884970876 0xcfc12882cf04fd 0x18c435286c71326 0x16a432c865d0c76) (w 0x178c2cc4a358616 0x25044c945e384fe 0x217a4a0c5a90616 0x1d5c37347018e02)) (q (w 0x1c0451cc65f146f 0x3343314701821e 0x28e651c810e8cc7 0x1de44c98583125d) (w 0x125438c863b0d4a 0xa1251dc5a902de 0x1c0405d82871466 0x36c1288284947b)))) (q (q (q (w 0x2dc06f8015052e 0x5843f1815502ae 0xd4417b8a3d02b6 0xc4c47c40b786d2) (w 0x42c14980e301d2 0x279c06682530316 0x1a140e7823d016e 0x18dc352871d0cbe)) (q (w 0x1ba431d86310c6a 0xe0c37086e50dce 0x219c13e84e500e2 0x16a4348880310b6) (w 0x2de1f4854506d2 0x1c02348c5171085 0x1f1c0388167018e 0x89c05b47018a2e))) (q (q (w 0x5fc14481b30452 0xda40cd870100b2 0x1c061598a20816f 0x2da47cc6c70685) (w 0xda40cd86910846 0x15140c6827c816f 0x107c2f1427d86d2 0x20ac159825d0b66)) (q (w 0x66c39480b704fa 0x71c13a84c3097a 0xe0a05bc02b0042 0x1fa213ec0711472) (w 0x1a460ad816102ae 0x1ca608788d9092d 0x279e311862111ed 0xe4427086f1039e))))) (q (q (q (q (w 0x17e41cf846908da 0x17143bc8681073a 0x1b1c2cc863b0c62 0x9442c1825b0d86) (w 0x274450585a90616 0x225c43885451092 0x217c121880b1132 0x274615988dc8de3)) (q (w 0xd5c03b80350029 0x5cc0948117024e 0xb6c31787cb13b2 0x9e40c6896d0cfe) (w 0x1bc44e88831019a 0x5bc2a2819b02fe 0x107c0ac815710be 0xdcc261805906a2))) (q (q (w 0x840e382750056 0x5cc04b4035816e 0x25b203bc229012a 0x1dc3e5809785b6) (w 0x6cc4e88831019a 0x5fc1a880350452 0x22642a2837300b2 0x2dc010885f02de)) (q (w 0x107c2f18278806b 0xa9431885b30d02 0xd0c0d986c70542 0x66c0bf82ff044e) (w 0x108c01a407780b2 0xac261842700ee 0x217c121816f0a8a 0xd605b84bd0042)))) (q (q (q (w 0x1de2d480e70531 0xbdc03b87011091 0x124c22687cb04f2 0x18dc35286810e42) (w 0x1b1c365863b0c62 0xc4423883430d86 0x5bc12180350fd2 0x66c2a280b710be)) (q (w 0xac01081c704ea 0x28cc31c8724806b 0x265c4c982cf0d5e 0x217c05bc2510b52) (w 0x14341ce85c50b32 0x89c11186910ac6 0x5fc0d988490452 0x16cc12283db0336))) (q (q (w 0x17ba093c8990c2a 0x4a61d8898d0406 0x171c1ce81ed0a1a 0x6bc14f85990b8a) (w 0x109c20f8245024e 0x226c30a85b30846 0x1640bf83511132 0xdcc26184c5097a)) (q (w 0x1640948244824f 0x6344db41298a26 0xe740f68129107a 0x166427c85c50b8e) (w 0xd442d782b3053e 0x9e60cd817f06d2 0x63441e825d0bc5 0x9e42d98615136e))))))))) (q (q (q (q (q (q (q (q (w 0x131425e819b06d2 0x107c0d783730986 0x27d4476810e84f3 0x1744cb42a5819a) (w 0x178c08782510176 0x1c4152883d146a 0x21540b7830b0b52 0x66c2d9861510d6)) (q (w 0x1f5c1fd852880bb 0x2852152c0bb018e 0x162412d841706be 0x1bfc4c985750b06) (w 0x18ec31786a50ef2 0xa9408786590cb6 0xad4435816f0616 0x1c442a85a9110a))) (q (q (w 0xd5e06389fa854b 0x1f122f1c8f30f8e 0x178c05b8a1706ae 0x59c3e3435780e2) (w 0xfec1ab85e382de 0xad413b85eb0876 0x14341ce85c50b32 0xa94122856307b6)) (q (w 0x12c41b483510b5e 0x7a41b984c50336 0x5fc0d982230426 0x49c13c805d00b2) (w 0x71c13a802b006a 0xae25e84c30042 0x264c01ac5830bf1 0x16a4352877900bb)))) (q (q (q (w 0x23b408641278616 0xae20f802a848b 0x101c08f80b50595 0x28540ac8017002a) (w 0x5fc1098229044e 0x264c12d85830be2 0x66c2d4829901be 0x248c32d40b58616)) (q (w 0x10420acc417023f 0x2d40d942778892 0x27d423387f7107e 0x1a943bc812700ee) (w 0x232c0cd817f0962 0x215c18585a91112 0x186c30c800284f3 0xb2e1ae889c854b))) (q (q (w 0xb2c44e836913ed 0xd4413c863b0dc2 0x9d613a84c300b2 0x3340c28705107d) (w 0x1a1408781cd0176 0x1ba431a86370cbe 0xd7427189f70dce 0xda40b7827500e2)) (q (w 0x9d6436889d0336 0x66c1b4851710d9 0x1da13ac89d04ea 0xac13a42798636) (w 0xd12015c021038e 0xc408e41c78d8a 0xacc51387010502 0x1d5c341411d84ba))))) (q (q (q (q (w 0x26821abc65f04eb 0x13e44d843fb8c2e 0x105408f81088c33 0x5d40bc89a08c37) (w 0x5fc0d7811c82f3 0x18d6074810c823b 0x188c31088f70006 0x188e08d839c8c43)) (q (w 0x1b1c31bc7650cb9 0xd0c32ec1090c73 0x1a462e186068d07 0xa42357c90f0dfd) (w 0x10e2148c2990afa 0x14341ed839d016e 0x145c45485690ac6 0x107c44888ad1096))) (q (q (w 0x66c1b4835106e6 0x16cc01584c3098a 0x2184010816f097a 0x89c11181af0d22) (w 0x2de01584c503d2 0x171c1ce812903d9 0x145c2cc88a90b8a 0x21844488373083e)) (q (w 0x66c1b48351114e 0xa7c26184c5097a 0x2dc02c817f0366 0x12f42d9802b0042) (w 0x4a61298296816f 0x224214cc18d086d 0x10de1b4829f8a2e 0x218430a88a90336)))) (q (q (q (w 0x2de010802b016e 0x432091c1230925 0x269c36646e78c72 0x274417f833f0b36) (w 0x22ac45685b7084e 0xc2c2ba89068de3 0x1bc44258721932e 0x22a430988ad0b6e)) (q (w 0x66c1b488910a2e 0x114c010816f026e 0x2dc01588ab05c6 0x1c862db87208de3) (w 0x49c2fb846d0a55 0x15d4508863b0ef2 0x1a2c30f87470536 0x1c8417082d503ba))) (q (q (w 0x22b42db85a90616 0x12c421b88a90c26 0x203c26284bd0336 0xac4558137114a) (w 0xa6e010816f016e 0x1dc23380b50fd5 0x66c3528779024e 0x2d618588a710ea)) (q (w 0x4e409980870c45 0x9043f5879102e6 0xd0c07380bb059e 0x1b0c086810f067e) (w 0x1c405a863b0cb2 0x22b418583731122 0x130c25885450c26 0x5bc05b88ab026e)))))) (q (q (q (q (q (w 0x88c14d843b0042 0x212c0bf81b30426 0x229c37887cd023a 0x2d6015835100b2) (w 0xda405a829f1151 0x218401580210336 0x32408740b58056 0xda428b8860823b)) (q (w 0xf6c14c41279122 0xa6644883690aca 0xa6e0c684e30399 0x17643b6862f0cfe) (w 0x1c42cf819b09f6 0x22b42db886105ba 0x1a0414d429f8c26 0x8cc1a286c70c62))) (q (q (w 0x5bc16e829f0532 0x1c409388a910c2 0x8426284bd0336 0x22ac09b80b51066) (w 0x860158891016e 0xae31d86a5052d 0x29205ac98513e9 0x160c2ed40b7810a)) (q (w 0x1a6c3b6826f024f 0x256c13741378c5e 0x92c05242998cc2 0x10de03887e8853f) (w 0x183225ec0710535 0x10cc39244c5864a 0x145e49384968867 0x1dec33e461f8686)))) (q (q (q (w 0x15a2317c6a50c47 0x24ac13646318c2a 0x1a0627e85d68c77 0x1a6e1c889130e25) (w 0x172c26246a588ee 0x2561148094898b 0xd0a0d9c17f0365 0x24d414842298d5e)) (q (w 0x190445c45cb8686 0xacc2d946418042 0x1bc601088b88d5f 0xd740e789db0709) (w 0x277c0e7471380e2 0x23de34381c88edb 0x1c4a487c65d0689 0xda444988a109ca))) (q (q (w 0x22d443182430f62 0x1904378819b0c26 0x1dec39346418042 0x244e2c384a88de3) (w 0x91403b492b84e2 0x43a03bc30b01ce 0x1c427281cf06ae 0x256e03881ce848b)) (q (w 0x161425a498589ca 0x269e04880a69327 0x1de24d8c51b0be9 0x24f42a846f18de2) (w 0x24f63b2877e8ef3 0x26de0ef81e10665 0x1caa4ecc9e90711 0xb1417e491d923a))))) (q (q (q (q (w 0x974518870085fb 0xd7448f841693bf 0x1b43c749fb8b42 0x1c8c39d4a1180e2) (w 0x28c62d08416942b 0x176a499c9330e65 0x28b62db8459145a 0x9fa374ca150dd1)) (q (w 0x7860f0825f0332 0x12d250ac76f0e69 0x16415649339266 0xf442a1405780ae) (w 0x150e507838487a3 0x283e29285271289 0x153c519c7650ea5 0x153a51ac4b70e6e))) (q (q (w 0x15fc25a4a3991d2 0x1cae3b2872a947b 0x129a51fc7230e5d 0x24f439b496192c2) (w 0x1ce63ab8738927b 0x1cca37fca150dfd 0x13f42ec46238c46 0x14641b484ce8e67)) (q (w 0x177a520c19b142b 0x1cb22efc4af123a 0x28cc372472d8eae 0x8c604882308dcb) (w 0x12ea519c1af0551 0x4641664a4386d2 0x22a428d88a2859b 0x25561128954948b)))) (q (q (q (w 0xa523c58d0c0d 0x1bc1c4407980f2 0x292e0d882ac9493 0xcca526c09102ad) (w 0xca41914a4f858a 0x181c11582a88647 0xab2528c5c30652 0x89e12e88dd044e)) (q (w 0x293a529c49b096d 0xa0a527c8dd044e 0x146c2a74207840e 0x90c120879494ab) (w 0x1b3636786cc8f2b 0x16d42f643418682 0x26c5274a5789f6 0x296612e8281044e))) (q (q (w 0xbba52dc5b70bb5 0x1982528c25d14a2 0x14404f4a3f947e 0x1406e4a5d8096) (w 0x1541544a5f8016 0x1cde3b2873694c3 0x186233ac6cf0ce9 0x1b3e30586090a72)) (q (w 0x1d9644e82e30f95 0x16d414a82ff0c11 0x246c3674a638b06 0x1822262c531098a) (w 0x246e30c81ed064a 0xbe01782090331 0xba04ac0510129 0x13e42e7402f82fa))))))) (q (q (q (q (q (q (w 0x150627a85408413 0x12721bcc35106f1 0x5fc0da449d86aa 0x14562798514836b) (w 0x25520ccc17d0331 0x13d41e845cf82fa 0x142e275850a87a3 0xdba0d6c1770359)) (q (w 0xd2c1b8436f8696 0x14b6276852c86e3 0x14ba1b3c34906cd 0x13b4295452f89da) (w 0x15762d2855c8a57 0x277a164c8050591 0x169c47d49558566 0x24be2d4892e91f7))) (q (q (w 0x263221ac5a30869 0x7ac0f0498d83c6 0x1de0af807683c3 0x1c4a4eac5a913a9) (w 0x1674517471389c6 0x177e2cd85de93bf 0x298a507c4ed141d 0x89c04d4a2f8aee)) (q (w 0x7e63d581f88137 0xa49dc2531275 0x187400146278c4e 0xe31280028c3b) (w 0x772013c633004d 0x1a2c0ee46258d12 0x77634781dc8c67 0xe42161c6b10585)))) (q (q (q (w 0x1bbc1c846898dda 0x1a3e37983908d17 0xe42358c6f50721 0x1c2421743918dee) (w 0x10be385842e8ddb 0x162a377c75f0b15 0x1dec339458b8ec2 0xb0e3bd82c28ce7)) (q (w 0x10ba376c77b0dd9 0x1dbc377442f8ede 0x9e3ab80268ddf 0x1892330c7230cc1) (w 0x1d9c34446258ece 0x1ad63b486b48d13 0x18ca30ec7690c39 0x1da434546338ed2))) (q (q (w 0x18fe3b1863e8d17 0x1b4a33cc7630cf1 0x1d8c36d46d38ec6 0xe3a480028db7) (w 0x1a3a0eec74903b9 0x1c5c323468f8e92 0x19a638b86688c8f 0x1b7236ac7170da9)) (q (w 0x1c5c38846dd8e2e 0x189e38b86268de7 0x19aa358c7170d61 0x1b0435d466b8d82) (w 0x191636086448d77 0x521cbc3970029 0x220c00a435386a6 0xd1e1a380148d83))))) (q (q (q (q (w 0x521a8c3510029 0xe5400a435586aa 0xe6e1cd8014872b 0x5237ac8730029) (w 0x217400a46f790ee 0x1c2e44580148e13 0x52388c88f0029 0x211c00a4717910e)) (q (w 0x1d2643f80148e47 0x523abc7ab0029 0x20bc00a475f90f6 0x4e009839c802b) (w 0xe723b0c8090739 0x3c1ce40098012 0xe7640e8760801f 0x1b0224ec1830939))) (q (q (w 0x201c1a346c19036 0xd560c18354868f 0x1bda37ac80d0de9 0x201438446f79022) (w 0x1c2e411870a8e13 0x1c5a388c8270e21 0x200439147179042 0x1d2640c87488e47)) (q (w 0x1d7a3abc7a10ead 0x1ff400a475f902a 0xabe19882ae802b 0x7e2198c5a31345) (w 0x15f449d41f98f42 0x1d8e0c6892a8ec3 0x1d9e0c6894904d9 0x62c12b82550d45)))) (q (q (q (w 0x6623b4c26b04de 0x1dbe1418207005a 0x168c4ab88e70ecd 0x1b1447384a88ecf) (w 0x13f412783450afe 0x93e27085a3031a 0x185c395891304d9 0x13f42ec87770ee2)) (q (w 0x1dee2cf818d09c2 0x17aa399c59b0e65 0xaaa3d5c515041a 0xeac4a248098646) (w 0x12a425684eb03ea 0x1824116832e903b 0x20da417c5c3139e 0x2162423c83d0a36))) (q (q (w 0x1f0a42ec3110612 0x179a439c2dd05c6 0xc2442447ab8f56 0x1cb425448778fd2) (w 0x9b42bf887b8d3e 0x6342d184e10ef6 0xb74127487f89fa 0x160c43f424f8486)) (q (w 0x2974156477b8ef6 0x26940e4487f81fe 0x221e12882949107 0x9fa445c16f12fd) (w 0x7860f0825f0062 0x63c368c6d106cd 0xf8425484a70d12 0x16e4225844f07d2)))))) (q (q (q (q (q (w 0x1ccc2f085530afe 0x1b2447388f10eaa 0x166c27083450d8a 0x175a399c24309fa) (w 0x239c47884a90afe 0xffc4eb488f8b36 0x24ae1f089138802 0x11340638415092e)) (q (w 0x5dc44888710b42 0x1c4033803b143a 0x90c0b781d10392 0x104a49dc4ff09d6) (w 0x22443e58949818e 0x243436289231116 0x113444849a38d96 0x2ec0878071143a))) (q (q (w 0x10ec2f385910506 0x24ec0c284a51346 0x1b14491816f09f6 0x243436389dd0c6e) (w 0xe4489493b8d96 0x243c08784150032 0x1684063844d024a 0x22443e588711016)) (q (w 0xfa41f083e709da 0x19b449d85530a9e 0x1b1c31b86c51246 0x90c1a286c90eaa) (w 0x19b616782f702de 0x1c449dc3e90711 0x268e45582cb113a 0x154c22583e91121)))) (q (q (q (w 0x268c2cd84fd0bc2 0x23c44e287550cda 0xd1436286c70d92 0x19b60b782cf0486) (w 0x268e22680c712dd 0x1f2c50e835d1275 0x47c2094a638f9a 0x31c533c10f14cb)) (q (w 0x25441c44a69889a 0xc1c07186a292a3 0xbfc06f89d11092 0x1b3417383430212) (w 0x29ae44b880b10e2 0x105424b83631255 0x29ac38387250826 0x90c0b7806700be))) (q (q (w 0x168444b880b10e2 0x13fc1f38a2a9257 0x87415c894494db 0xd141a183ff0312) (w 0x1b1c20a81d1039e 0x197c31b892304ea 0x29be2d0810f0cb6 0x161414381850959)) (q (w 0x168420984110176 0x29ce49188e714e3 0x244a53ac16f0e65 0x119c2144a7780be) (w 0x248c4c0826e94f3 0x8144a6498192ae 0x1a8a4a6c5ef0bd6 0x182253dc1a1034e))))) (q (q (q (q (w 0x82c0cc4a7d8b86 0x164413f82810062 0xa02018c5ef0bd6 0x26ea53fc25f03c2) (w 0x11a44be4a8181c6 0xf841f3839092fb 0x73c146810a9507 0x2a0c2de85f4950b)) (q (w 0x17b2543c48b0a96 0x21c14285150b22 0x2a2609c802f010a 0x17cc35884ff0a99) (w 0x2a1c247846d08d2 0x2a1e18986931306 0x6dc2fc846d1039 0xa442c1858704b2))) (q (q (w 0x10ec543897d052a 0x151405d81011512 0x17f2545c23d046e 0xa422a5c48b0a96) (w 0x2a3e0858a8d8376 0x154a548c1a514a5 0x124a49cc4971272 0x97c1664a9388d6)) (q (w 0x43414681ce952b 0x2a6607189d6952f 0x63c54dc2590d45 0x125254ec1cd0526) (w 0xd1254fc5510be6 0x13b42a74aa18486 0x5d40e44aa389d6 0x3043514aa582ee)))) (q (q (q (w 0x2a140c4818f0346 0xa9a542c1d1039e 0xa9e2e2847b080a 0x98420380f50171) (w 0x2a5a05cc0d9022e 0x2a7a07ac68705ce 0x195208bc7250eb6 0x104078c0f10006)) (q (w 0x4340e780cb0182 0x1a1c55282e7021e 0x10540338a7684c3 0x1134063810f0cab) (w 0x404443828494ef 0x13fc4eb48878176 0x104254bc521031e 0x12940d18a9f9226))) (q (q (w 0x16840e881cf031e 0x3040748078954f 0x2aa6087810d0196 0x2aae07180c10211) (w 0x2ab6033805f00f1 0xe42557caab1552 0x125c24a844908da 0x2ace5578ab19506)) (q (w 0x25f455ac9170925 0xe4255bc43d08d2 0x154c2a884ff0a42 0x2acc541871f0eaa) (w 0x38c14a4ab3955e 0x674349807904b2 0x73c0c781890346 0x96c14a4ab983a2)))))))) (q (q (q (q (q (q (q (w 0x2ab455c4abb81c6 0x10f42084aad9576 0x2af623484929573 0x120c53e4abf887a) (w 0x154c21d89769583 0xa2c25086ee9587 0xa2e08681d1039e 0x422250c43d1525)) (q (w 0x1052562c0c101c2 0x1c64491890311ca 0x10ec472c4930e36 0x16242bd8294958f) (w 0x196449188eb082a 0x2b2607381090cb6 0x2b2e05d81850509 0x211420b84ad04ba))) (q (q (w 0x2b361a68349069e 0x2adc36386371565 0x2b3e2e385ea9567 0x29ba558cabf1561) (w 0x168422680c70caa 0x77435c465582de 0x112453646b985d6 0x43c56581d094db)) (q (w 0x193a537c9dd0c6e 0x35c074864f8006 0x4340e88abb0046 0xb9c50680f5021e) (w 0x110455e4ad18d0e 0x2af610081988883 0x2b4e07180bd0211 0xc1c07a89e70d19)))) (q (q (q (w 0xd1416f83430602 0x2b4c3438aa50d9a 0x11c42fe49e785ce 0x2ab41c84ad38636) (w 0x28343438aac95ab 0x17aa56cc39115af 0xf8424b43b7876e 0x29de536844d14ee)) (q (w 0x2400780130e11 0x744252855295b7 0x2b7603883e90712 0x152a53bc5a114ed) (w 0x17d22a5c48d150e 0xe44290854d14ae 0x10ec224843d0912 0x152c1898a870d26))) (q (q (w 0x295e2c182928a97 0x14842df84491289 0x25f42fe85f9091e 0x1c41ae8388950f) (w 0x32c0d18a9a95bf 0x2aec5478291052a 0x240078710951f 0x146c25a4a9b919e)) (q (w 0xf9c24b4ae18936 0xc5618a85f895c7 0x19c0658365004d 0x3940864ae5831e) (w 0x5ec2544ae780be 0x3a45404ae982ea 0x2bae0c28a209503 0x2a2c54384890825))))) (q (q (q (q (w 0x8f411b85a90a96 0x4fa2a5c15b0b42 0x125a543c7850cea 0x17644644a8b8896) (w 0xba2576c4eb09e2 0x2a0a359c6250d66 0x125c2dc82bf0d26 0x223a15fc5e10bae)) (q (w 0x26ea447c4fd0896 0x68c0658aef8182 0x16ec14b84150d1a 0x1aca578c5830b02) (w 0x2a3c57885db0572 0x17cc2348ad88d67 0x2a942a8848f0a42 0x1252547caa30d0e))) (q (q (w 0x2a0c1c885510792 0x13c42eb4ad99546 0x176a15fc2bf15e3 0x86c2fb4af38b76) (w 0xd242084af5842e 0x1040e64af7869a 0x1a1c173805f021a 0x1a2439f850a95f3)) (q (w 0x5bc4304afb89d6 0x2bfe0fa8afa95fb 0x2bd2580c1850399 0x2c0e10b821514ae) (w 0x1a5612386250d29 0x1be2582c025095d 0x2c1e1f786f98d12 0x8c2584c1f50a15)))) (q (q (q (w 0x18444e74231864e 0x213c42c85311617 0x6ec14b4b0d90aa 0x2c3e1738a0d021a) (w 0x27da588c025021d 0x12a2589c34b0692 0x184453e4b1589de 0x85c10a8290962f)) (q (w 0x85412346b38d66 0x129430e81cd0d2e 0x38c074841306ca 0x7d435981050202) (w 0x63c0e6410595ee 0x2bc62758af08d67 0x2c660bb81750399 0x22258dc1f30bc1))) (q (q (w 0x2bca58ec50706c6 0x193c06b4af385aa 0x1f8c241886e81af 0x2c3658688568c9f) (w 0x294a58fc0430975 0x43a590c21b042a 0x244a591c0670196 0x2bdc20a841306c6)) (q (w 0xf141e484b4964b 0x43c0388366964f 0x2ca603c80d70dae 0x1e2588c0671621) (w 0x63c087810d0156 0x10458f4b2b8382 0x2cb62418608963f 0x1fda597c5c30656)))))) (q (q (q (q (q (w 0xe945844b318906 0x2cc659888d49667 0x2c1259ac49b094d 0x38430e4b05831e) (w 0xfba59bcae7021a 0x1c8a1c5c38d0716 0xfbe004800f0026 0x2ce61d483ad095d)) (q (w 0x1c3c06080bd08b9 0x2f6509868f1376 0x2cee07480e30c39 0x13bc5888a99161d) (w 0x2ba425484af0b0e 0xb9c57c8b3915fe 0xa142c885ea9533 0x2bfe1d68afe95d3))) (q (q (w 0x13ac58486930e89 0x13c427685f4961f 0x1a5c59d82969623 0x2ce634a824704b2) (w 0x2cee10b82190285 0x1f8259ec3ad094d 0xb3c19f4b3f8906 0x2d0e03883869683)) (q (w 0x11b424a83c10be9 0x2c562758b14968b 0xba25a3c305067d 0x1a5c0ed8aed0d6a) (w 0x1762123c2471672 0x2cfc42c469793d6 0x35e05580d68d6b 0xcfa4f5c3c30929)))) (q (q (q (w 0x43a59fc2d50606 0xb9c02f8af91596 0x18d602f86349597 0x105257cc0230399) (w 0x2c6a058c0c10162 0x19c0e84b1b83ea 0x10406b4b49831e 0x2a940e7810d021e)) (q (w 0x2d2e36e8370954b 0x2d3632f8275039d 0x2d3e087835703a1 0x2d125a8c5310999) (w 0xf741b84b538afe 0x2d5e07e82b096ab 0x22256dc86915b5 0x17e25acc3a1074a))) (q (q (w 0xc341a14b5b88da 0x13ac27784a696bb 0x2d862df85f696bf 0x19ba5b1c0e7052d) (w 0x7b25b2c2f50a1e 0x4b40524a7f94fe 0x3c24083f302a2 0x292096c0fb011e)) (q (w 0x240a8c09307e6 0x226409686f50102 0x14cc1b983d896cf 0x2da6240809307e6) (w 0x238a5b5c6111229 0x275a5b6c3a1074a 0x2c8c2508ae7158a 0x2dbe3a6852a93af))))) (q (q (q (q (w 0x2c8c5738ac50d45 0x8d436682e7167e 0xefc4a24b718476 0x124c2508af316da) (w 0x1c1c3928777092e 0x112c11d823516e2 0xc3417086a296db 0x2cfc5918ae7158a)) (q (w 0x1b341738343068a 0x2dc622584930e4a 0x175c24b83a51289 0x16dc22582e1168a) (w 0x23640864b45957e 0x273c29c82ee96e7 0x2d1a5bacb6b0c22 0x8ec4c14b4785aa))) (q (q (w 0x6bc2644b77846a 0xc4c1744b798a6a 0x271e4e3838885d3 0x169c2954b7b892a) (w 0x240c5bec5f90bf6 0x266459f4b7f8d86 0xc344a286a515e6 0x1b1c1a2834305c2)) (q (w 0x2e0635289d70c6e 0x131a18fc6bf063d 0x43235fc4290b26 0x26645a34b8381e2) (w 0x26940e74b8595e6 0x1acc4dd4b878686 0xc04071828d0d1a 0x1a1c19f8635021a)))) (q (q (q (w 0x176c3bb86cd05ce 0x279c55246b38b36 0xd841ae82e70d0e 0x1c424b89510e4a) (w 0x6741838b8693cf 0x39c0718112954b 0x1b1c1618637021a 0xc0412c833f0d86)) (q (w 0x2b5a5c4c2d50b76 0x19ac3758b8916ee 0x121c35883910712 0x114c18585a908da) (w 0x2e26038843f089e 0x63c0338b05004d 0x125c4dd83a1074e 0x1cac4868abb0c6a))) (q (q (w 0x1dcc3ba8a0d05ce 0x141c2eb87770ee2 0x8d411d868d128a 0x141c1c840278b36) (w 0x23c44ee85d7155a 0x1b0c36286c711d6 0x11b423480270686 0x2e1418585a90b6e)) (q (w 0xc8c30440278b36 0xe862e1861116ca 0x12ea1d3c9c9092d 0xb7c4c149c9834e) (w 0xd0c1a28305061e 0xb4c5bf833e955b 0x1c3418285bf08ba 0x1a2c34489450e8e))))))) (q (q (q (q (w 0x43c59180bc960b 0x2f25bfc2e71596 0x43c5a481cf0082 0x1b1c31b89dd021a) (w 0x1ac4386845d155a 0x2f603884e30d12 0x1d1c18285bf16f9 0x1042386c68b128a)) (q (w 0xbbc53f4aad87fe 0x18dc363833e94ff 0x284c55d862096fb 0xd841ad8a0d05ce) (w 0x138c24b89510e4a 0xb9c557462180e2 0x1c341c88b050f0a 0x2b52582c23b046a))) (q (q (w 0x43a56ac8eb13ba 0x15dc2fd4b8b8c72 0x17f648185fb8bfa 0x2e361a189310bf5) (w 0xb4c5c7c62716ed 0x1b34506833f1576 0x19c02f8b250e0e 0x17ea5c8c0c70b42)) (q (w 0xb9c0864b93927a 0x2e5e2d58a90972b 0xda45ccc3610709 0x38c07484291376) (w 0x280c0e64b9b81be 0x2e7624d81a5095a 0x2a4436d863506e1 0x17cc50982e712f2)))) (q (q (w 0x18841ad87250e32 0x138c1d38951092e 0x16a4234846d00e2 0x2e7e31181cc8c43) (w 0x7325d0c9030bf1 0x1d2c2954ba3834a 0x160c04685ff0c8e 0xa5401f81a5033a)) (w 0x23ac481814304f2 0x39c08686590ce6 0x1fc5a90636 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,810728206269186100),(16,127006949040225),(19,11602063187185955583240174726301487527495972683801),(21,15237542059880044871702),(23,1351821),(24,9445872497403912192181),(26,14093884494344268267571),(31,21103766295717451937855376464271245320),(43,896317493198864519),(46,7748648029807043665458262461308966),(50,846777897163399315),(58,11074084998),(59,38385793097212930845515784),(60,15089733908562725355524),(63,13134604257418583629892),(68,126034796825896132614463556),(74,113260906021007),(75,4169256923773343604756),(76,99438428794374290770927684),(77,579411555725583813176189960340),(78,13134604255219157598261),(80,15348200022818853298246),(86,10404224882845128286229),(88,102762974726246477106176019),(90,292173496603584993958035767328),(91,62870636653085369849487502),(92,99516473909395),(94,778600532259307858895085280120236483913215008263345799193),(107,1703885830509216145508482672541700),(120,163424406938748711427205283844),(122,1072087508416986776078519574536),(130,47250868247570418246661802241345266099750069951777627744381144883304832401117655781810192),(131,84627943612266493228793864),(139,8762315419703491873508791253598240),(142,10330415389651463372805),(143,2793753),(145,106389051217809569252352021),(147,14020088509750529458227),(148,11437512780696078565398),(150,328071086113613713493833922336332071444615),(155,126035128903311657187844116),(168,72845418376549429549342860),(169,67102393593621030745907350),(172,10367592633716290650132),(188,1387155418031349785),(203,1333127616471146534),(204,11544076420),(214,10847144912193109417990),(217,100067236438150),(218,126455515504774),(225,29319919527907518889558048),(227,1873533183140954144),(236,141295700902000),(238,14794766160564486242338),(240,846779546632364181),(252,6752111882051602849816),(259,828761849185280148),(260,1144052860663316666),(275,828762948898250902),(276,1535763211222384672),(280,71937838568131166416920721),(290,34154847844941710762385428),(291,10491699248727722450628803280971306467046587690612620089967679054343700484),(295,563012080190791712),(304,71946574852927107341645486102986039304),(307,1261090910939324424),(309,1387141674136010772),(313,19275672069133640936976286897315938316),(314,3481897),(315,102762974748764479068676164),(316,11437553313091718209561),(317,126035128903311658865688636),(318,34155733401264831691169812),(325,312063486479258123549956907336679641703616809365872648),(328,1396149973036613654),(332,10367592619970448998420),(333,1333105625433161736),(335,72845455256526777146785932),(338,14351864145614343290884),(339,139102919057565),(343,70730683699002957085638806),(351,34714588987924345255598247656242140619316398407712),(353,124826092160020613624643610),(355,628940642055360348704992313486),(356,851279847052804124),(357,138546787295301),(358,75564874335441879278280861),(371,3547417),(372,6409555890869044018894327312121884),(375,9335106447525834768546),(376,9335106447525364908189),(382,1135012122142802076),(394,115457101795695840444506143),(399,120897230824728158263427102),(401,9408893424920318804130),(408,4169256927623043760166),(416,15975173135897138167840),(419,80273342496835),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(427,2433305),(435,11953868503918762827780),(439,1468216364308684806),(440,1468229558850871302),(444,126457663250566),(449,12101573072442572193800),(453,12396716470724299653136),(456,15053020595190753755202),(458,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,119860593524899),(464,631425893486019173392735183010),(467,257520848017045989606123896840),(473,633901471333153051284107296940),(474,13023973340269748404286),(475,9445872513899875115196),(488,1144046262788087982),(503,8634058124478226284598),(507,9334881264245931221125),(509,15975263202941212065817),(516,711649014467035166),(517,12415590453),(521,1531274456545656852),(524,19275672131039408277628379748389519372),(525,287231408701640696420439924756),(535,126035018123768025208995866),(537,1589788262325714952),(538,1603335348313161781),(539,86863432065033),(540,1139534965237235890),(544,12987079838376621506589),(590,15705358563),(591,12101573072442572193817),(592,12986944727088862855199),(606,1333105625433161753),(610,5192928280801277920932169986097311),(645,13429788193594314162220),(650,131957301805228),(651,1445708812874547232),(660,77380587498728999045275796),(661,13503521126143398363182),(662,13503584177088541343790),(663,13503584176538181550126),(672,1080995317645164718),(673,13171443683126738976776),(677,3187668014049989568917407680687040037019940188487457855058738815812013251102118949832691974152217),(686,11363577185613537116185),(709,130568490055422470280331314),(741,19647332212727234408218646),(742,7727890247902801133845943440302118),(743,1053947328648847525),(751,309521886043808459779218047012),(753,85768416796697),(765,1720444884026638398),(766,1860056472475123774),(779,3547445),(780,1148555905367113890),(781,287229897544375165541547163668),(782,14499438098204019703812),(783,29319845686888028522807328),(784,1416241615949085553005626887219823360908460057),(785,2941225),(786,14352044302795457003554),(787,14942159955973048942596),(788,12544222866021097578525),(789,2531609),(790,1261048029985841174),(791,2548009),(792,9335137999664684073136),(793,14499618255385133416482),(794,1261038134381191175),(795,3449113),(796,2629913),(797,287221736446443471758726299680),(799,3252489),(800,127006949040254),(802,3350797),(804,1441214007528112160),(805,12544308438262509879369),(807,122604002738206),(809,3252503),(810,31058091874350792387612054922558600897520801652761),(811,3350807),(814,1445673074249875476),(816,3514649),(817,810733700538114069),(820,3318043),(821,3350811),(822,5192764855486943434865972099948569),(823,1153061709319864508),(824,3514653),(825,3383583),(826,3547423),(828,3252519),(832,14020088513050675388508),(833,19647332181193240051105812),(835,3547433),(836,14352044320389790793794),(837,14499618272979467206722),(838,14610298719827390726178),(839,14794766178158820032578),(840,1153061709319880894),(841,15089914065743839068194),(842,2271892338242268744948661323317264),(843,940942028867043206284653920316),(845,12950091770787864870978),(846,4612100396326712680473),(849,2150098843603384418178676142686212),(850,311992929939422357805041467422),(852,12544308438262509764659),(855,140753059111093),(856,14942340130748496445506),(857,766339071354826778001490090423091032780915534988153397256),(858,1004402780917907486),(860,2515281252579394438835855339831324),(861,3350845),(863,8781695141207789322390),(864,80273342496875),(870,3547457),(871,77380661380303427791585442),(872,14315051745353585434628),(873,3252549),(874,3318085),(877,3252551),(878,3318087),(882,3023177),(883,1445673074249875464),(884,2941257),(886,124826092304153396034289690),(887,126035018231867610875183154),(888,3137893),(889,3318109),(890,80273342496840),(891,80273342496852),(892,12433582936723997425730),(895,2941269),(896,103366375415972),(898,100617461989524),(900,80273342496832),(901,1134987379439861884),(902,34894767841059528424976400193305442996530736103458),(904,1143994578694602878),(905,3136275293789550329881),(907,1080944183911415920),(912,314474552304843223513463832608),(913,819735405523927094),(916,29319845686869884097691656),(917,3449189),(918,3481957),(921,309519165886895811077492670496),(923,3449191),(924,3481959),(932,1035908187637710950),(938,3481969),(939,80273342496792),(942,124826092412252981700476978),(943,80273342496864),(944,7748667831708851914846762539794462),(945,107605761662528339015278612),(946,1134992872836702269),(947,1878058223782035509),(948,419247152002633912475140212974033052008454),(950,1661885440325894152),(951,828761849185075337),(956,14130714927699528908848),(957,68727060529205),(970,131951059542065),(981,9445872513900076564684),(1011,101166009729078),(1028,631420148985217471730276384918),(1038,3969690553638654078838252629882683502704754722),(1047,77380661434346623051677854),(1059,8855473082259450224692),(1070,1144014365272825887),(1081,810733703222796349),(1083,819741998432395327),(1085,11400610314489885900836),(1087,455617249381100922193300258951),(1089,1445712658212110372),(1091,51511398377854841122684939789886758933),(1093,106389641527147772022104089),(1095,126035128889807457858789412),(1131,2892073),(1132,2892057),(1133,29319919527889374464344072),(1134,855785096552554646),(1135,14093884498194169839678),(1136,14093884498192760234015),(1137,940937193163764747767149928516),(1138,2576153251072795879983591515750420),(1139,3416421),(1140,3023205),(1141,3383607),(1142,2547993),(1143,292179541232660548004851425302),(1144,3416445),(1145,5704818752),(1146,309521886338974382107604516896),(1147,1950115816477605924),(1148,1891547581784653856),(1149,14093884496544566927422),(1150,1153061708313116883),(1151,945879886451055134943434170390),(1152,140204713017564),(1153,3383679),(1154,3137917),(1155,309521886338902306919232798752),(1156,2535603292889062664220725840937040),(1157,8707854093673433104436),(1158,3514721),(1159,19647258394216945212899348),(1160,141295700901952),(1161,2150145892881844370974053398265860),(1162,1153061709319733436),(1163,3137889),(1164,1724931989905735712),(1165,633902377769191254640641196191),(1166,3121509),(1167,13134604255218150965284),(1168,9408668240540568117398),(1169,3416405),(1170,2892117),(1171,2892097),(1172,1445708813008764960),(1173,2018371264215625299541678603240572238099021833),(1174,3449173),(1175,14093884496543291547703),(1176,3137857),(1177,115154538245347964873359430),(1178,2629943),(1179,15237542063728671211558),(1180,500954135271504611083693451522241779335200),(1181,99136086640987943144554504),(1182,3137895),(1183,3023207),(1184,38385793097219529056239648),(1185,13171484234767120597040),(1186,2150158270771006118241827568320546),(1187,287221736446443471758726266900),(1188,12544200348022021005337),(1189,9445872513898734067869),(1190,633901773306272447823716139170),(1191,1441256888481480736),(1192,257520848017045989605989679112),(1193,29319919473864323361013792),(1194,103366375415941),(1195,3416373),(1196,9445872508949925167261),(1197,10920940906132697038873),(1198,2793781),(1199,25692699239112873404039188),(1200,12581201935207297204292),(1201,287233524801462893635078225940),(1202,1535780805421957152),(1203,9445881522747256250525),(1204,9334881264245931221140),(1205,1724914395571945504),(1206,4169256927623043612692),(1207,287231408959917638049996210196),(1208,9445872497403442389149),(1209,3514709),(1210,1134960438653132824),(1211,1153060607593250925),(1212,3383655),(1213,2941285),(1214,14093884494344469831742),(1215,12987016787981905764384),(1216,126034796722293547827896340),(1217,14905446625006743552034),(1218,10920981438529343373337),(1219,141304357945416),(1220,3121493),(1221,2576175539735826751410799137669158),(1222,633898146676441616215547707565),(1223,101708449873944),(1224,1333122667863474214),(1225,108203214782563847118676038),(1226,11843372709053876371516),(1227,38385793119740276106379296),(1228,3121473),(1229,1715907196317302816),(1230,309521886338924840862301519904),(1231,27808430126412667577073672),(1232,11363577184513824161817),(1233,287231408701640696420439924761),(1234,2629929),(1235,62870636662092569238446216),(1236,11363716812595618291732),(1237,9445818464106941382829),(1238,1391629878721413128),(1239,13577366650333038247984),(1240,115457101795695841719935070),(1241,711622071800832024),(1242,2271904730338006202848682145497134),(1243,139650795937950),(1244,11843372712352948256828),(1245,14647012050793696116740),(1246,12101573065845972213830),(1247,11806488200064138477599),(1248,11806488217657465503775),(1249,114852565098911132782395437),(1250,3449161),(1251,13023869734385554587656),(1252,108203214755541699262988295),(1253,257520848090832965900962103304),(1254,3514697),(1255,1153061709319880926),(1256,104465887043734),(1257,3137847),(1258,38387896201690914952200230),(1259,3925312288806579672344438459752489112400289817),(1260,12581147876616525348872),(1261,2695465),(1262,3449129),(1263,37783433354950489835978772),(1264,4612100396326377136148),(1265,309521886338924839761984585760),(1266,11363716799950899028004),(1267,9683608118112401535551949717966941718187182653465),(1268,2793801),(1269,12986944728737727643663),(1270,13023923784178958221380),(1271,34155733401264833905868808),(1272,4612100396326712680468),(1273,11806488200064608370720),(1274,11437512784544503603238),(1275,1477220814650114073),(1276,1535767609805930521),(1277,107606942200093214433902612),(1278,1873515038850056200),(1279,12544308438262509625364),(1280,11437553318590417354790),(1281,2924841),(1282,98961751318580),(1283,257520848017045989606124191776),(1284,13540387563552236732450),(1285,96722920826050672241213465),(1286,3547447),(1287,2576140873485644109582156943425570),(1288,9663881225),(1289,14610298737421724516418),(1290,1040455769877504071),(1291,100061262946358),(1292,11437512804885938495526),(1293,114852565098911131373248581),(1294,85763786219529),(1295,11843318661460032880688),(1296,846777897297813668),(1297,1261048029985841172),(1298,1535767607255441428),(1299,8633927506343123763357),(1300,3023201),(1301,279807093712985204193264795680),(1302,314474553190377023139033096212),(1303,93701196901639459355156502),(1304,1531270608053633044),(1305,8523251547150365376687),(1306,2393604140929220610521119093817382),(1307,3481929),(1308,13171484235866900856880),(1309,314466089897960454147268722713),(1310,108203399286036679835312198),(1311,2924825),(1312,1040455766186188839),(1313,108206203191132585085124646),(1314,1080990362929848404),(1315,1153061708313157822),(1316,12101532530700077006865),(1317,8523224525002509566087),(1318,67102393539577835217404049),(1319,76773763243551763702464662),(1320,5192928284428055190603983178080418),(1321,13208400242012188368934),(1322,111225861386506744800010288),(1323,11437535333329435811878),(1324,628944268906646712829074391188),(1325,14020097521899197399100),(1326,6494006103054195196039),(1327,10470203527),(1328,7010591510958326341767),(1329,99137673101514528713310233),(1330,1265562078530797588),(1331,27808430103891370167140360),(1332,29319587378409656903999496),(1333,4828357711879901131894063994353065838235402244),(1334,34155991763776504039079968),(1335,8539359963302585398318117291237384),(1336,7221379674953011468427562521894980),(1337,1032498819066746064675529203780),(1338,309519165886895811077492670489),(1339,263428731118376082255868782529615435358495714121588761),(1340,115462009700447),(1341,2150190453584585897408795909439492),(1342,1153061709319749822),(1343,76473191995613640287158434),(1344,119988322814686348131360772),(1345,123314603042287727034376258),(1346,221519073601507356971821795401133054986098118565765128),(1347,115758115495227372037423126),(1348,5132043907440586469606429576822929),(1349,12987070831176964505632),(1350,11437260579116677251081),(1351,2654557679226671121312918853290534062135968599683583311897),(1352,13208400242012188368951),(1353,12986944727639021322271),(1354,75564874335441879479607453),(1355,172882219992894570349853627786997115535366),(1356,21746062777828251010696842025102468131321456088849890679193625),(1357,9371927887426608054398),(1358,1900515974949599613742773091010037331873130457550806908934),(1359,3791284592382594385815173918031028758736060420),(1360,1441214007528095776),(1361,1657386792460812336),(1362,31434469634434311722893320),(1363,254445244022389112030207800331686753618449095201144840),(1364,8296198800007641901093642259603464),(1365,10330559517484392849427),(1366,12544308438262912557124),(1367,1012719580079057849254595002393),(1368,8276094666465102655044034683748384),(1369,1967819317934101810479602367250545669991319485990035521561),(1370,1724931989905834016),(1371,38387748641265069089865760),(1372,102762974748767777804927044),(1373,11437512784544503373843),(1374,11879620740),(1375,12987079838376621940768),(1376,1153061709319487647),(1377,7464560635915423406074285655719984),(1378,10330559504839942021139),(1379,4482726994239425510841811009273876),(1380,2352987320682783589940046306942996),(1381,1072112900213184258227134734343),(1382,7221379674952900495229144015593526),(1383,1153060607593251003),(1384,39553203945805696402493936773330157510510319443976),(1385,115457101777677044089806879),(1386,315067327256852653474887604145373727857243860028899353),(1387,589437018681936730496299197303338532356121),(1388,555401974442465664872297803321388801851424),(1389,119860593524800),(1390,7464738912274266009543832045486105),(1391,12101532533449325879321),(1392,108203546859990918779166790),(1393,12987016787981905797152),(1394,1914076572554461189),(1395,1261025489930362887),(1396,77380587498732848476881044),(1397,846777897297813541),(1398,1711506404651393084),(1399,982950083301382103002163232772),(1400,1711436585663029340),(1401,14020088509750529499195),(1402,14093884496544902029359),(1403,1531287651155091523),(1404,10920940886889431367685),(1405,307042983687519092713074475052),(1406,53331951362073),(1407,307042983687532610109160570929),(1408,1333156206390591496),(1409,115463853326544813659922479),(1410,6378295564759170524643146294240703568225527235567668852686873),(1411,2271892346101135253292025345753104),(1412,13429788193594314162225),(1413,1148557009375576286),(1414,67102098170976479759614006),(1415,2515296122367639808584604935618594),(1416,1720444884563615838),(1417,180324806451225),(1418,1603345246199808036),(1419,1148557009375445182),(1420,162734700519432),(1421,14020088509750529368109),(1422,126035128903318256405356621),(1423,108203214755541699262603271),(1424,13208400238713585934383),(1425,1261054627055607813),(1426,56494542842844044950830524687294971908),(1427,108203214755541699263193167),(1428,25577215388046444828933156747118192059022684766212),(1429,8296198794264616987560854262325254),(1430,1153061709118161055),(1431,1153061709319430303),(1432,1135029710100594718),(1433,13429788193594314203185),(1434,13134604257418583793732),(1435,7971680240605636835935839081005060),(1436,1900382778988316658852078864689425907000961149788678651908),(1437,86441664311034065799340054),(1438,107598678058755340722872388),(1439,11806479192865621934111),(1440,1441255788969967648),(1441,12101532530700077023257),(1442,157164769771299518176256378457004260257390956311574367332932534304),(1443,11806488233050628382752),(1444,1333122667527741445),(1445,1824013929413140486),(1446,1265568673117290504),(1447,31433842359558615108583432),(1448,9408924972660920205478),(1449,945892580172161091300896661536),(1450,98531217871277013462474758),(1451,855784546461073567),(1452,126034796807875136565420109),(1453,115457101795695840645996606),(1454,11806208967541325561887),(1455,1603345246199808068),(1456,14093884494345342009403),(1457,93696104699460626340372505),(1458,9445881522748665536685),(1459,328068926057238663410414414112857380757576),(1460,1085494517682135185),(1461,1148557009375428796),(1462,1393954483540653810144475278700650138725244953),(1463,15053047628335000698926),(1464,1393940870750534630119095431683794483800170521),(1465,1589788262325731336),(1466,631425893486019173395218210978),(1467,14905446628855839596578),(1468,8892375605650314944687),(1469,257520848090832965900827885576),(1470,1265547233580253216),(1471,178135310200690553959087316041860834466206262099194838556665389064),(1472,1186289493025996661600797355933899574871853666544818010100358432686105),(1473,381127218177750612827306099645015216144388),(1474,38388006981251042357239840),(1475,31434469665959508510507016),(1476,778601280548268835945705585343345420782421944007682949145),(1477,1445673074249859080),(1478,38387453479834795660148768),(1479,2150098845719447346880044364513284),(1480,723417222310143066411011807161061752217554948801219993609),(1481,1616862092597116990),(1482,1950076232515371016),(1483,1612349146718330935),(1484,12101532526851584491525),(1485,4427144409264065411420679851260323648378167304),(1486,35062686155499726359003144),(1487,1616849443381084168),(1488,15237582629114894598206),(1489,10920940922625841201160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750638,get4 s2750638 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750638 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea046c91d094d 0x1e41b7818f173e 0x69424d80e301d2 0xa442f98a908637) (w 0x43432c88eb12f2 0xc6a2ffc1a50b52 0xc6e50983910db6 0x2c0c0f885f31539)) (q (w 0x240c53781cd1522 0x1c74506868712f2 0x16a424b87250e32 0x17fc07480e3034a) (w 0x2a441e384ba83e3 0x6942d5849b09ae 0x96c18b86a28c8f 0x39c5b1829104b2))) (q (q (w 0x7240fa84a894df 0x2d8c53785750312 0x1cd4506868711ce 0x6245044a6f8e7a) (w 0x73412c83170a5a 0x9d45b182911522 0x196432f88eb12f2 0xc5e0d285ab01ce)) (q (w 0x1042504ca730e35 0x1b7c1b74b0387fa 0x25e455786470976 0x126c392871905ce) (w 0x1cd425d4b63834a 0x1684583836f16b2 0x1bec1c586df0936 0x196c4918b248717)))) (q (q (q (w 0xe2c03c8aaf0182 0x43447682788717 0x131c11581ec8df7 0x143c2c685c70996) (w 0x1bea5acc5ef0bd6 0xb9c31a46fb81ce 0x2240828aa6973f 0x23c4491859b163a)) (q (w 0x2e9e5b68b70974b 0x11941dc4ba988e2 0x2404184fb0aae 0x277c26380db0066) (w 0x164c203840506a6 0x6c40f6842907fa 0xab419080bb0042 0x2da44e882270136))) (q (q (w 0x112c5d4843701fa 0x227444f85a10b6e 0x1abc30a86131122 0x225c4058a1109ce) (w 0x1c44388899101a 0x29aa019c2b304ba 0x2c9438386cd167e 0xa040cc80bb03de)) (q (w 0x225c4058a2112aa 0x20e2d082b304ba 0x289c17983290d9d 0x248c58e86548773) (w 0xd141dc86c5143a 0x11bc3098083059e 0x2db45d48b71113e 0x202c02f80670896))))) (q (q (q (q (w 0x21c444c880d112e 0x17ba203c0710b42 0x66410580bb158e 0x97451089550502) (w 0x18dc08444658566 0x287406f86c7018e 0xb3c17b8a4f067e 0x227c238831108ca)) (q (w 0x101c44e86150742 0x2264406885f086e 0x101e03885a10566 0x3740b9808510fd) (w 0x7b400580050496 0x26c1568321036a 0x101c07e89d1044e 0xcc44a84d71122))) (q (q (w 0x2264406885f1422 0xce159825d00e2 0x89c53f8b65136d 0x227430a842513a2) (w 0x202c42f8437174e 0x119c438880d112e 0xacc01988910b42 0x2872203c0711132)) (q (w 0x92c226809f010a 0x53405d81ed11ca 0x227c17f8321028a 0x24844e882270136) (w 0x22442d0840701fa 0x974159803308ce 0x22644068a1100b6 0x266c52d403380e2)))) (q (q (q (w 0x28bc28385d6829b 0x26ec47588f11426 0x30436186c50c26 0xd0c235846f113e) (w 0x2db45d38ba91592 0x21c444b880b0896 0x2a42203c0e70b42 0x126c2d581a514de)) (q (w 0x1464298889509ae 0x21c444b880b139e 0x21fe00986f48cab 0x14342e2837706e6) (w 0x20342f785eb16b2 0x6ec13c499b9132 0x9e63668a0d0686 0x2b4c22483c1160d))) (q (q (w 0x1c943c28493092a 0x16a42388ab704f2 0x227430a8655113e 0x151421b8877080e) (w 0x225c036805f00ce 0x101e038884910e2 0x23c420884a30bad 0x250436285891246)) (q (w 0x16840e281bf0686 0x237a0dfc5b70616 0xc2c0df8027156a 0x131a0dfc44b0b52) (w 0x18142c685c9131a 0x139c26285310496 0x16841c544a38c26 0xe2e0d285ab09ae)))))) (q (q (q (q (q (w 0xe2c262c3bf0925 0x135c2d58b63092e 0x6fc44f84a3112a 0x17c03385450896) (w 0x225c4058a1100da 0x1c44388899101a 0x273c116891a837f 0x2aea251cb6514fa)) (q (w 0x26ec557865591da 0x1bd24c6ca130722 0x2e41538009001e 0x8a459249df9132) (w 0x17c03380c71722 0xe2c24b42298b42 0x2da444a84d716c6 0x11241148a1d13be))) (q (q (w 0x11b4234898d073e 0x1b402f80670a8a 0x21c444b880b1422 0x8a618585a900e2) (w 0xeec2f7850d13bd 0x112450e898d05ee 0x17c033843b089a 0x1c443888971016)) (q (w 0x283454683429423 0x124c08187250d9a 0x284655b8a1111ca 0x227c2d4830b0452) (w 0x6fc44e86150946 0x203444885a1080e 0x6fe03888491132 0x10ec226894b1439)))) (q (q (q (w 0x24007887e8453 0x31c50e894b08c2 0x11e423f82291592 0x8a2203c8990b86) (w 0x1e14249892f0b6a 0x101c44f82790e4a 0x16845d3889d0c2a 0x202c21b88771122)) (q (w 0x1c44248871112e 0x2aec5c7422988ce 0x1b345068b470686 0xc2c2d488df0f0a) (w 0x22442d08a1084f3 0xc2c13c889d0c2a 0x8a4241889f0b52 0xcc42481bf08ce))) (q (q (w 0x202c42f805f00ce 0xce0388871112e 0xaa429c80ff0369 0x6fe12e860b11ba) (w 0x1b1c05d8637021d 0xbfc1918343040e 0x22742738b6d037e 0x202c30983a10d5e)) (q (w 0x21c444c880d112e 0x41a114c2b304ba 0x1f2c06f86c70c6e 0xb3c17b8a4f067e) (w 0x2ea444e861508ca 0x8a444f84710622 0x225c405885f0fd2 0x22442d082b310e2))))) (q (q (q (q (w 0x1d9405c86f4820f 0x1abc44a86150362 0x6140e684d109ae 0xcfc1678a2112aa) (w 0x197c31b82750d8e 0xbfc05d819b021e 0x3f44e8809b055a 0xacc12e8899101a)) (q (w 0x170c2e383328453 0x12742cc89d1044e 0x1abc273841d084a 0x119c5d3889d0c2a) (w 0x168411487e9020e 0x212412e82b31122 0x202c44b889910e2 0xccc154410790be))) (q (q (w 0x7ae0bf81e503d6 0x8a63f584711159 0x8d41678aeb1039 0x1b1c59f8343067e) (w 0x43c32d863711ce 0xc8c2cd82070176 0x6fc455849b05fe 0xe84235846f1146)) (q (w 0x20443f5887509ce 0x184c357880f114e 0x8a6159825d0452 0x1c143b2c0bb14cd) (w 0x73456f8185090e 0x43432f8275146e 0x237415480df0336 0xd7427182b304ba)))) (q (q (q (w 0xcfc13d86c490ff 0x299c05d8281059e 0x11c446a4a118896 0x184c5088a2f8fee) (w 0x29ae159825d0c2a 0x12b4537ca3f021d 0x288414081850176 0x232c46083b90936)) (q (w 0x29fe12e87d91046 0xe8433782f70f81 0x29fc4e784f50aaa 0xbdc0cc8a208f83) (w 0x11c43ed4a7f87ee 0x26dc5178a7f0f7e 0x1abc2738a110f82 0x29a443f82ff14d6))) (q (q (w 0x97411485a106ba 0x2d02114c4e30566 0x1bdc31b89550d8e 0x37c07f80f7021a) (w 0x293c0f08332945f 0x28bc4e8822714b2 0x1fac0f0c8ad0622 0x97430981eb114e)) (q (w 0x2bac0e641eb8566 0x197c06e82750772 0x6d4087800b000a 0x81c15680bb0336) (w 0xbfc1948323145e 0x2044453825d037e 0x78435784e70566 0x7ac45388110fd6))))))) (q (q (q (q (q (q (w 0x1c340ec40058566 0x8d411d843d0896 0x2c640e78b130926 0x9d451b871d16be) (w 0x197c31b88e71206 0x66c086865b0cb2 0x97446e82a901be 0xf8c1ee85a10566)) (q (w 0x376271835d16f6 0xacc51089550331 0x109c29a84cc83c3 0x37c37341eb89ce) (w 0x7841678a4f067e 0x37417f8333936e 0xee615985450c26 0x6fc3e082ff1421))) (q (q (w 0x6fe53485a104ba 0x112c2f2870d11a9 0xf8c2498567087a 0x166411d83db07ba) (w 0x2c640e78adf1626 0x1c740f0849d16be 0x239c4818275146e 0x7a4109822b0446)) (q (w 0x196432f863703be 0x66c08681b50cb6 0xaa406f80ff0842 0x9742a282ff11ba) (w 0xacc1ae85a109c6 0x782210c6af09ce 0x18dc0ef86c71682 0x37c07f810d036a)))) (q (q (q (w 0x1abc27388dd0552 0x2222f2c25d0566 0xccc2f247c189f6 0x1abc27381bf0842) (w 0x8a4002835d0772 0xd0a002c2b309c6 0xb3c38041bf9716 0x1b1c0e6833f030a)) (q (w 0x43c32f863704ea 0x229c271809b0176 0xab40cd89d105fe 0x732114c25d0566) (w 0x2ec0c2810f06ae 0x289c04d8a210667 0x66c11387d91196 0x17a2535c25d055a))) (q (q (w 0x2a360f682ef0a1e 0x2a340f18a7f0fa9 0x6d402b84290b1e 0x29ac30a86af09ce) (w 0x16841ae8a691422 0xacc156822709c6 0x274419082ff04ba 0x3f43f380fd0452)) (q (w 0x2162002c2b3000a 0x185430988571752 0x2a3642888450ffe 0x11ac23783e30d61) (w 0x112c5d3898312a2 0x29f4367885703de 0xbfc42e8303061a 0x214442288010ffe))))) (q (q (q (q (w 0x1b2c4868b80956b 0xd0c235846f07c6 0x112c5b68ba712a2 0x3c0098352958f) (w 0x117c23085990012 0x2dd424e825f0a6e 0x12c441785c3139e 0x17c45638b0d10ae)) (q (w 0x200442987ff0a8a 0x29a43e28851108a 0x1f842d08a8d156a 0xe12564c00509c6) (w 0x1b6438e8371138a 0x2b9c5918b3713ae 0x1464119863095a7 0x240c36385fb0686))) (q (q (w 0x139c56986590c6e 0xf8c1ee83db0962 0x26ea569c47116f6 0x2b9e5738ac51646) (w 0x129c1a18aff0925 0x18dc47386c70e3a 0x2adc5098ae70cb6 0x213c575c49b0b4e)) (q (w 0x215c1ee83e315a6 0x21642388ba916f6 0x16845468ab51592 0x15143f0884b142e) (w 0x138c42888450ffe 0x2a360198107000a 0x62417085090bbd 0xffc4f68abe956b)))) (q (q (q (w 0xf741f18ab5128a 0x16dc182830f12a2 0x184c42b88590896 0x214442287ff0c2a) (w 0x1c8a4f6c5a109c6 0x5cc05480a5008e 0x1e2c01781950402 0x2ec1ed83eb050a)) (q (w 0x16442258a6712a2 0x1b3c304885705e6 0x2e440088530946 0x1c62017ca690f8a) (w 0xffc55f81110dda 0x260c4a2866908d2 0x2ad406083dd07c6 0x112c2db8a6712a2))) (q (q (w 0x2dfa023ca6909c6 0x2b7c4a886eb0892 0x247c208419589c6 0x62413087070e62) (w 0x121c1f189450476 0x25c2100c5a109c6 0x8044a881950876 0x11c271846d08d2)) (q (w 0x624257420185ee 0x17bc4a2873109f6 0x168421d843d16fe 0xb9c5658b8292e3) (w 0x124c06080cb0e4a 0x1c6a4b8c97114ce 0x10ec27d84930112 0x25c42c8894b0bd2)))))) (q (q (q (q (q (w 0x8045bd83dd07c6 0xc3c023885705ee 0x27b40178859060a 0x214442287ff05fe) (w 0x1f142d0813b09c6 0x524052420194d2 0x92c04281310293 0xf6c1f5878b02e6)) (q (w 0x246c53389510176 0x215c196844b144e 0x214c30984a3005e 0xbe53487c51002) (w 0x1c1c39885af14e1 0x84c11a8a2704c2 0x215c2258b85008e 0x200442987ff0c2a))) (q (q (w 0x16842718851108a 0x73a538ca690f8a 0x10444ee8913033e 0x9841a187070d8e) (w 0x11c1ee83e3046a 0x299c5c289510196 0x67e2d084e30896 0x138c5bd846d0329)) (q (w 0x7543c2870c832b 0x121c1ee897116fe 0x143c0f68213032a 0x252c2f785910b8e) (w 0x151421d843d0892 0x1c4a386c2f709c6 0x2941b681a70466 0x245b48093109e)))) (q (q (q (w 0x1c8c040813908c2 0x5cc1538853006e 0x43408f841092e3 0x1e2c4b880f11226) (w 0xf6c1f583dd07c6 0x254405d80c10196 0x215c17b870d14ce 0xbc42c8a71033e)) (q (w 0x29a43e280b90402 0x4ec4258a170b42 0x211442884e3151a 0x143ff88531002) (w 0x1c12002c033020e 0x197c06d82751602 0x3dc0cd810d0e12 0x237415480df01fe))) (q (q (w 0x2672017c2b304ba 0xc8c43784710b6e 0x2ec1408207059e 0x21a4402844b14ce) (w 0x26dc53f411f84ba 0x1f8c08f886d0742 0x1f1c2d08869100a 0x66c199420194d2)) (q (w 0xb24156809b1442 0xbc100832701fa 0x21844798a690f8e 0x210c271825d0566) (w 0x41c002880510d2 0x109446e40058066 0x1662100c2b305fe 0x109424e89d10c02))))) (q (q (q (q (w 0x184c35784e7083a 0x26dc0f0433384ba 0x18064e883a1949e 0x21841598201145e) (w 0x8a2100c8a70666 0x2184408820101fa 0x13dc20e85988403 0x8a612e833309f2)) (q (w 0x10842f284250741 0x80415984670772 0x289c4ac43338452 0xe863ed88cf1536) (w 0x119417782f70fa9 0x139c0da800b0742 0x29a453586150d5e 0x138c2d0835d1422))) (q (q (w 0x97415982ad044e 0x12043f389d105fe 0x119c19980fd08f6 0x2e11482010566) (w 0x26dc08f8a7f10d9 0x29a43e385a10fc6 0x299c21d8134823f 0xb240f680bb0116)) (q (w 0x5140a5809b15b6 0x11ec24083270642 0x1f1c017811f01fa 0x21a447984e314d2) (w 0x804114800b100a 0xfba005c1070566 0x11e423f8b6b08c2 0x2baa017c2f710a6)))) (q (q (q (w 0x2dec42783dd07c6 0xbc42c885d15a6 0x119c2a28ba710ae 0x138c42888450ffe) (w 0xbe53487c50b42 0x18544f6819f10ad 0x22e42888450ffe 0x67c5c2830f008d)) (q (w 0x2e52023c5a10896 0x32c392897101e2 0x299c24980bb0182 0x11c42b870d05ee) (w 0xf6c1f5878b0116 0x1f8435a80b916f6 0x285c53487c5005e 0x211442884e31096))) (q (q (w 0x210c3ff88531002 0x41c00284670016 0x163426440058066 0x139c30985310c0a) (w 0x16a423888fe8017 0x694451800b115a 0x23ac48182910336 0xc24073810d0cb2)) (q (w 0x27345cd810c805f 0x2a4439e873b05ce 0x7bc451868d0b56 0x1b3c28c85310b1e) (w 0xc04183860b0c12 0x2294407881105fe 0x131a045c4e310ea 0x14c401086050b1a)))))))) (q (q (q (q (q (q (q (w 0x41e30984e70016 0x47e1498a0d0e79 0x166428c825114a6 0x2ca209ac5ab0c0a) (w 0x23ac3308abb0c6a 0x21d4407867d0d0a 0x52e19686ce828b 0xa140cfc2f3144e)) (q (w 0x4840a281cd030a 0x806453881104ca 0xcce22982e3120d 0xdc4758abb1539) (w 0x8ec08786f70cb2 0x73c05d80db046a 0xd841ad81450402 0x21d4452880f04ca))) (q (q (w 0x10a2100c7cd09c6 0x196407d89791486 0x2ec06d810f0dee 0x2e740c2819f050a) (w 0xccc3e680b90402 0x138c09a85910b6a 0x229c25188ab0b36 0x16ac24d808b1022)) (q (w 0x8d454e4135834a 0x1a1c1a18abb0c6a 0x7bc3668a0d05ce 0x14e4529891b0e7a) (w 0x69409a88fd0a32 0x41c451849d0b56 0x203c40886130116 0x138c43a88a5114e)))) (q (q (q (w 0xcfa017c02f0fd6 0x11a4358408b9372 0x2e7c3c2413588da 0x4d4100c5f904f2) (w 0x129404582d516ee 0xd6c0a281cf039a 0x21d4452880f06c2 0x16dc19985a909c6)) (q (w 0x9a0a2c59b0616 0xe121d0c4e31712 0x27145bb86351696 0xf7412c82e715a2) (w 0x28ec4ea87850efe 0x203c0a283a10bf2 0x16a42718875114a 0x166c18585b70666))) (q (q (w 0x17dc4e98aba8667 0x1d2c1c8852b00f2 0x9e409a846d08d2 0xc2c2d4836106b6) (w 0x175424943b98b6e 0x239c486833f095e 0x1df43c1818f0d9a 0xe842fc82790f0a)) (q (w 0xccc0ce81a30772 0x138c43a88a5101e 0x16dc2cd830b0b52 0xe840c782008667) (w 0xccc0d28145173a 0x2294407859b0b6e 0xc2c2d484e310ea 0x18d459581cc828b))))) (q (q (q (q (w 0x806173868715ae 0xa42199c2351549 0x284a1d0c10d11da 0xa2a1dcc46d08d2) (w 0x964173868716ee 0x1e143be85750b12 0x284c2de897d13aa 0x189c1dc8a3b07ba)) (q (w 0x138c1b0835b1502 0xe8407480e30b52 0x1e142fb428b8616 0xe443a582010a56) (w 0x11a423685a9026a 0x1a1c11d8a9c87df 0x11443758ad1141a 0x16a41f186210712))) (q (q (w 0x3a407184e30666 0x1086145830b0742 0x15d428581fd132d 0xdc424d8b9d0956) (w 0x63c3758731070a 0x1d0c36d8a810402 0x108409a83b90722 0x16a4271846d08d2)) (q (w 0xa2c18583a101d2 0x12b40c48a9c8403 0x161c506868711ce 0x27543c2877d0aea) (w 0x2512210c5a90bf2 0x16f44cb894103e6 0xf8c21085830b7e 0xa2c1008a3b07ba)))) (q (q (q (w 0xc2c1d080e301d2 0x432100c4e30666 0xa2e54089bb0caa 0x2aec08781231651) (w 0x2834173890d067e 0x48e3c287830d9a 0x284c1e383dd1395 0xee4091897d0bf6)) (q (w 0x138c1b0835b0516 0x2dda091c30b0b52 0x1b8456b890316c2 0x14ac1b889f70dd6) (w 0xee41c8874b0db6 0xc2c2d484e3026a 0x12aa1e3c46908da 0x239c0db8a990ae2))) (q (q (w 0xeb437586e315a2 0xf8c310838908a2 0x16a42368469078e 0x48c0d284e30666) (w 0x1ae2255c2010346 0xadc48689450882 0x14d42fd81ed0f06 0x15ac2b4850f0a32)) (q (w 0xcfc1a181f30466 0x124c58280bc856f 0x1b2c481890d12fa 0xf741f182b70d86) (w 0x48c2558b7b07b6 0x6940d188a309ce 0x22ac30a83330402 0x22b42d4830b028a)))))) (q (q (q (q (q (w 0x229443a84e3005e 0x2244408880f114e 0xcc430854504ca 0xcd407a402f800a) (w 0x112c52986b30e7a 0x227428c85b503de 0x29f430586090d9e 0x225c40582ff060e)) (q (w 0x16ac26b8871101a 0xd945ce40bd834a 0x2e1c120838b031e 0x112c2498497077e) (w 0x1fa45b184a3113a 0x2f41d080e701d2 0x225426b85ab034a 0x16842a28613020e))) (q (q (w 0x226440688971016 0x9644ea40bd90e2 0xee434684ab8b7e 0x16a41b283630516) (w 0x9a295c3a101d2 0x16fc1f740278896 0xe842d489450636 0xe2c0f8431b88da)) (q (w 0x2da40658591112a 0x2d9c4ef8a670bd6 0xbdc18d839f0892 0x9c44e8615054e) (w 0x16a455b854508da 0x2e411983a101d2 0x14ac53487cb02e6 0x225c43883330476)))) (q (q (q (w 0x1e3c37d87e91016 0x7c61858b870482 0xc6e2df86b9132d 0x7c421085830b6e) (w 0x2e1c11d852b14d2 0x225c40582650666 0xe8407480e310e2 0xd8c4c641f18616)) (q (w 0x141c4c6438b86ca 0x299c2e685d70196 0xe2c2d0844b0b6e 0x16a455b83a101d2) (w 0x266c21d8a668ae3 0x1afa00bc0170196 0x26322e6c53306e6 0xbdc4ef8017073e))) (q (q (w 0x22743e58615002f 0x202c1c5857114d2 0x16a455b8871112e 0xe8407486fb0fd2) (w 0x96413c86b88ae3 0xcfc1498b2314d2 0x1b3450682e70a56 0x2e343c282350476)) (q (w 0x11b451d83c10bf6 0x135c44a85cd0ae2 0x37c07481f109a2 0x225c40582650742) (w 0x227c18585a910e2 0xdcc26641f1817a 0x32c13c452b8a66 0x112c013827991ca))))) (q (q (q (q (w 0x1f2a013c30b0b42 0x1fa41c58a69002e 0x225c405847108da 0x50a00bc5a910e2) (w 0x18dc339871d13d6 0xe2e073810d0cb2 0x15c617b895913bd 0x173622680c711c9)) (q (w 0xfc31b824111f1 0xe2e073838b021a 0x17343e585710fd2 0x16842a28615002e) (w 0x139c2d4830b156e 0x24345a285da802f 0x1b14365890311e2 0x2e140de83430d86))) (q (q (w 0x227422585b7004e 0x2254273852b002e 0x66c0d2819d0346 0x227c2d4830b03e2) (w 0x202c44b8871017a 0x16e455a40178b42 0x189c03c89830722 0xf741f180c10196)) (q (w 0x138c225895114ce 0x2a0408640bd86ba 0x1cf434682e703e3 0x2e74529818f0312) (w 0x182c46085190b56 0x279a2eac10714fa 0x2d6412083eb0876 0x139c5b483730f32)))) (q (q (q (w 0x1796467882709c6 0x434060840102b1 0x6243468a811376 0x17944618b9d031e) (w 0x2e415389591536 0x23543ed87f905ee 0x99405e81d90baa 0x29a427185a10a8a)) (q (w 0xc0418582ff06ba 0x2ae20acc3070612 0xf8c35885d587fe 0x73c56f8b7707ba) (w 0x197c4918275146e 0xd7427185a10cb6 0x195431a81588cab 0xcd457641598602))) (q (q (w 0x184c53e80f50ee6 0x2d7c46687310e5a 0x205a35ac30b05fe 0x5d44128b9d020e) (w 0x21f428c84b88d7f 0x184c083860b12f2 0xd3c589888d0dc2 0x1ad435f81590696)) (q (w 0x138c2d082ff0616 0x16ec359415986ba 0xccc22580bd05aa 0x128c3f744b989c6) (w 0x1ace46088bd1032 0x28dc2538b3315bd 0xa4c35386ab11ce 0xa2c3a0868d04b2))))))) (q (q (q (q (q (q (w 0x126c2d58b9d031e 0x3a41ae84e30b42 0x41c35946bf8742 0x17944ac8a9a8d67) (w 0x230c15382f70172 0x1acc46a87db0ff2 0x8ec25c86bf03b2 0x15141328333170e)) (q (w 0x39c1ae8a6909c6 0x19f22f2c3a101d2 0x73c12c870d926e 0xa2c0c486bf0d1a) (w 0xd742718b9d031e 0x16ac1d080e90b42 0x73c4d2833a8d7f 0x1afc0eb823505d6))) (q (q (w 0x63c0c4828b0d6e 0x138c2d085ab173a 0x75e1d080e906ba 0xfbc22483e30c41) (w 0x38c1ae84e30842 0xc6a145c3a101d2 0x75c11d828b0b06 0x17940138333170e)) (q (w 0x29a4271854504ca 0x5641d080e906ba 0x222430a8528804f 0x2ec0c2843b0896) (w 0x248c08781cd15ee 0x1bac37182e70d0e 0x138c2d08b130f92 0x294a145c35d14d2)))) (q (q (q (w 0xe1436f83710b56 0xb9c4bc89cd1552 0x2d7c39887270e5e 0x1684013838f09da) (w 0xe84074835d09c6 0x12b2013c28b02b2 0x5d40bd8b191406 0x2ddc0c481d082b3)) (q (w 0xdc436c86dd0c66 0x28dc56f838507ba 0xa34086865f04ea 0x138c1ae81590602) (w 0x68c0ce81a50b42 0x2f40ea84b882eb 0x1684271835d02b2 0x19bc3e0865a817b))) (q (q (w 0x2dd417b810d0876 0x22f440c87d101ce 0x184c08386b31182 0x2c120bdca690b42) (w 0x11241e38b7b07ba 0x1684271835d02b2 0x32c4c642eb817a 0x254453383dd07c6)) (q (w 0x2b5218dc5a9156e 0x2dec36186c707ba 0x112417583c70686 0x5642d48ab70636) (w 0xbae2d084e306ba 0xdcc2e280131535 0x233c4138b591296 0x27e219dc2f712b2))))) (q (q (q (q (w 0x244c36c841106e2 0xf8c06080cb0c3a 0x10ec4a88a6707ba 0x1f6c46184e70676) (w 0x5ec17581d911aa 0x6945348545017a 0x9c0ba81a3033a 0x1684271835d02b2)) (q (w 0xd0c0db84ac82f7 0x1bac37186cd11ce 0x5ec19dc34f1626 0x16840ac802702ea) (w 0x17da0bdc4e306ba 0x240c466838f8b52 0x1ad445d87270016 0x5ec27884ed16be))) (q (q (w 0x564013819b034a 0x168400b84e306ba 0x5e07383a08017 0x1c62013c5930851) (w 0x1d94142417b8bfa 0x21b42c882f30896 0x201453e86090d9e 0x1bf21e3ca690f8e)) (q (w 0x10442dc82510eba 0x2ec489898d050a 0x254453383dd07c6 0x128c0cf886d0896) (w 0xe8407380e90fc6 0x6140c783c705fe 0x219424d85ab173a 0x216c4018613020e)))) (q (q (q (w 0x1684434880510ce 0xf1e53487c709c6 0xee437e81110dd9 0x26ec20886670722) (w 0xe489800300f2 0x1424088cb39039d 0x197c04488eb04ea 0xc31a865b0cb2)) (q (w 0xf741f180c10196 0x16dc4a88a6707d6 0x29a427185a10896 0xc6418986fb0b52) (w 0xfbe21d89508007 0xdcc3c68b5907d6 0x21a440284e716d2 0xfac08844f18c2a))) (q (q (w 0x197c5bd88eb04ea 0x2a0408685ff0cb2 0x2e740c781890d1a 0x256456d84f110ca) (w 0x21b430a82f7054e 0x151418983190006 0x1684433885b1006 0x16a453487c709c6)) (q (w 0x1082001c6fb0fc6 0x6540f684870426 0x143c2c885b50b8e 0x185417b85ef1296) (w 0xc6c21d844b10da 0xe8455b80e301d2 0xf1c43785a90006 0x2014433885b1006)))))) (q (q (q (q (q (w 0x29a43e384e310d2 0x18cc0c484ac8007 0xdc426586d90932 0x2b7c1c283dd06d2) (w 0x196c32f88e7146e 0x1684189828d021a 0x6740d2819b09c6 0xdcc56d41118346)) (q (w 0x252c4ac8b590b8a 0x112c436861505ee 0x139c43488050876 0x21bc088831b032b) (w 0x68c43284e7020e 0x29a43e38003034a 0x219c42f88f309c6 0xbc005880310b6))) (q (q (w 0x1faa001c0050066 0xc24005c8ad0906 0x120c44f402f8616 0x240c02e411190ee) (w 0x80202ec5a911d6 0x224440788a5028a 0xe84073800b10ea 0x8062a28265005e)) (q (w 0xa3644f84830fd1 0x228c273842316a1 0x14642fd431b915a 0x108c36184cd1206) (w 0xf6c1ee83e3056e 0x139c4558b7b0c2a 0x228c0a284e30246 0x204445388a510ea)))) (q (q (q (w 0x68c18d82651122 0xbc0bb819b033a 0x15142338201034a 0x48e48188de805f) (w 0x14019802f10c1 0x239c5af402f8006 0x27dc5bb86e3028b 0x189c36f83710e26)) (q (w 0x18d45558b231552 0x16841ae84e302b2 0x196c0a286548403 0xd7427181590402) (w 0x2644fb41458b42 0xe441b88b09087a 0xd742d086df0e8a 0x2b9432f409989c6))) (q (q (w 0x1914554807900fa 0x38c07484b90132 0x76c18083a1170e 0x564534814503aa) (w 0x1f62d0835d09c6 0x51646684830fe1 0x56432a81f10d19 0x7562d0835d09c6)) (q (w 0xe840eb80e90179 0x6240a281d50602 0xf8c03e8b9d031e 0xccc0ac83eb07ba) (w 0xa2c2718a6916f6 0x1514132828d06ba 0x5a03ec5a108ce 0x1f603e80178612))))) (q (q (q (q (w 0x10f41a189270925 0x2f4554898d0132 0xd745bd83e307ba 0x1f9204ccb2309c6) (w 0x2620edc88d0906 0x6940bb810d051e 0x2660ba81a3033a 0x6dc21e8aff095d)) (q (w 0x1b1c38e83430926 0x26432d863711ce 0x2dec1ee81db017a 0x5141ae84e302ea) (w 0x6742d08467051a 0x2c5435c40998346 0x6dc15e844b089a 0xcfc249823b037a))) (q (q (w 0x1b1c38e813f0686 0x196431b88e70ce6 0xc24073810d0cb6 0x1f40bb819d0132) (w 0x119c2a282650b42 0x26613a81cc80fb 0x1f2c24086150ae1 0x263209fc7e9113a)) (q (w 0xa2c271815916be 0x4fc1ee83a101d2 0x1034207844b0892 0x43c5918493018e) (w 0x17432c87190e4e 0xe2c2d48ab71476 0x5162a284670616 0x21c409f844b04f1)))) (q (q (q (w 0x119c18585cd112e 0x566271833a827f 0xbac5af86f11621 0x4fc1ae84e302b2) (w 0xc2c1c585a90b42 0x6940bb854508ce 0x1f40a281a3033a 0x6543e0856080fb)) (q (w 0xc5c43284e70a62 0xe141c483bd07b6 0x43432d865f146e 0x21bc327861301ce) (w 0x168443388030a8a 0x4fe53487c709c6 0x51630a82f712b1 0xb9c4918635153d))) (q (q (w 0x299c392871b0196 0x514436844b0926 0x1f8c23d848115b6 0xfac1ee83e3007e) (w 0x200c233854516f6 0x29a43e3886710b6 0x11ec2408ada807f 0x138c01f813e82b3)) (q (w 0x1f442f88f30b42 0xcc0028003005e 0x1607e89208007 0xb3c3368733130d) (w 0xbe2708871112e 0x20a019c60f0cdd 0x22742258ba708de 0x28840f0820b0066))))))))) (q (q (q (q (q (q (q (q (w 0x19c0028437005e 0x21c444b880b00be 0x1684159825d0486 0x1c02017c0711122) (w 0x724531818505e6 0x27744e2890d14ee 0x1b1c36589230c6e 0x66c1a181ed0d8a)) (q (w 0x89c15682ff0642 0x90c27080fd13a2 0x275a01fc2b304ba 0x1b1c3658637121a) (w 0xc445c683430a42 0x227c01f843708e2 0x90c4488a6d005e 0x2264438884909c2))) (q (q (w 0x226c4058897101a 0x432017c07110be 0x1f60e7803f86ae 0xaa446e819b01be) (w 0x66c156408384ba 0x20c17f8a2f170e 0x212c121825d0566 0x4fe44884e31152)) (q (w 0x66c31b82670559 0xbfc1a18b870d8e 0x138412e82b30106 0x20e44d88490486) (w 0x5de12e82b30009 0x65642a88d30fea 0x239c1a282cf1599 0x1b8c36682611246)))) (q (q (q (w 0xfa42d08adf0dd6 0x138c0ca81bd8486 0x197c0c28098832b 0xbbc0cd810f1442) (w 0x29ac11382ad0176 0x3f404d8a69008e 0x1fd41ae825d0566 0x207c463882110aa)) (q (w 0x6542718885118a 0x2882023c4e3037a 0x29443378a7f0416 0x208446381d911a2) (w 0x21fa04cc2b311a6 0x2645638ba705fe 0xd742d08a690fae 0x2214462881f10aa))) (q (q (w 0x4f4086409989c6 0x1bac36682e70686 0x90c1ae8adf16f6 0x266271809907d2) (w 0xbdc4db80dd08c9 0x29a446887d714fe 0xd742d08ba90566 0x2214462881f10aa)) (q (w 0xc4423885f10276 0x90c1f4895281bb 0x264238831101ba 0xbc09f8083008e) (w 0xb2414040478006 0x43c06f80bb044e 0x29a437582e7021a 0xacc43088f315be))))) (q (q (q (q (w 0x210c27183e904ba 0xbc023886b10be 0x183c53e402f8006 0x20e0388890808f) (w 0xb843468aef1255 0x11c44e844b14ea 0x19c17f8301060e 0x21c444b880b00be)) (q (w 0xbdc019409980e2 0x223c2a7889d09f6 0x6940ce81b90a5e 0x10f459281030522) (w 0x1d3456c8a1d071a 0x1d544868aaf14ee 0x1b2c47589230c6e 0x1b0c36286c70d92))) (q (q (w 0x19c44f80990686 0x21c444b880b00be 0x138453685a100e2 0x2acc50540998486) (w 0x202c14485a90616 0x217c1218871112e 0x101a06ec89b09c2 0xa345b8889d0c1e)) (q (w 0x227c04c84670222 0x90c04185a101ba 0x226c405889710e2 0x20e144807110be) (w 0x112c53a82e1057d 0x1c943bb889d09fa 0x202c17f80f5008e 0xccc1218871112e)))) (q (q (q (w 0x153a04cc5a109c2 0xe3421e8aa70a5e 0x2434554874d15b2 0x248c31b89dd0eaa) (w 0x1b1c36486cb034a 0x2641a18b870d8a 0x224453680dd113e 0x90c43888971016)) (q (w 0x217c44d84e10666 0x39c37340998106 0xa24088828d0686 0x44406e88908223) (w 0x217c44d82430132 0x18d405e40998106 0x5d4023865511a2 0x231444282ff0602))) (q (q (w 0xf6c0a440dd903e 0x10ec10789510262 0xcb42f585e91236 0x5cc53e85c305ee) (w 0x2ec3fa81d911a2 0x18d408780e7017a 0x231c4628885021a 0xd7453487d71042)) (q (w 0x1e5411988d30666 0x40d181d48223 0x168422580bd15e6 0x13ec21d80888003) (w 0x4fe2e180330bd6 0xb3c00081d911a2 0x18dc47886c7067e 0x221411d81110cb6)))))) (q (q (q (q (q (w 0xccc2d0835d118a 0x1b7c5aa400191a6 0x27145548adf070a 0x1b1c0d281a30c6e) (w 0x3740008343170e 0xd7440f888511a6 0x6940eb40018666 0xd7453480bd05d6)) (q (w 0x68c1d040bd8616 0x2f618580bd01d2 0x221413283330002 0x138c454881f118a) (w 0x1d6c4d788aa8003 0x37617f80f5008e 0x27744e2875515b9 0x22b2088c6c70d92))) (q (q (w 0x4441a1830b01ba 0xd0a06ec3e90486 0x444375814981ea 0x3741f4824315be) (w 0x259a000c4e30002 0x112c437886d1222 0x216c4a88ab10876 0xe2451b871f10ce)) (q (w 0x1bac1738aa907d2 0xfa453483890f8e 0x216c435886111e6 0x138c04180011006) (w 0x6001802f0132 0x1c744a5843b0925 0x23440ec86370b86 0xc240738ac7021a)))) (q (q (q (w 0x119c46984830fea 0x1f5c40f88c5110a 0x99419980bd14d2 0xd7440f88c5110a) (w 0x20c43588a90b42 0xc017809909c6 0x1b340a440bd8002 0x37612184950e4a)) (q (w 0x374430835d16f5 0x423380bd07d2 0xbc041809909c6 0x112c24940018006) (w 0x13e430288ce8007 0x1b641b8402f89ea 0x37c1b484288107 0x43c46c84948133))) (q (q (w 0x3762258856817b 0x283417386871749 0x11b41c486eb0dc6 0x5b40b781670916) (w 0x16a4225807109c6 0x5264e3848e8223 0x3f411382c914e5 0x4441c488430dc6)) (q (w 0x200c0b382650916 0x5bc3f1886710b6 0x112c03884e302c2 0x28840c2899e82eb) (w 0x26c164819b0176 0x97407e8227055a 0x177a0cac869100a 0x1a540c4850903e6))))) (q (q (q (q (w 0x17e41898319150a 0x16dc32d867f0efa 0xb3c13d41bd8b52 0x65442181bd14e6) (w 0x200c0b6816702ea 0x5bc3f1886710b6 0x168403884e302c2 0xba44ea41758896)) (q (w 0x244c1c881a30d76 0x1424065858907fe 0x2241ee84130822 0x16bc0ba41d584f6) (w 0x1854309886d10de 0x2220bac16f0a8a 0x75e2d0844b09fa 0xacc421854b151d))) (q (q (w 0x104453984ff0af6 0x219c42d88030112 0x28342d0816d0f1a 0x21b417b88e71246) (w 0x76e2f1816f03ae 0x17d42538a970959 0x16042c28401006e 0x36c20b87090af6)) (q (w 0x122421e8a890176 0x244417b81db0876 0x1c7c3a981d710da 0x271449188e71206) (w 0x1bac37186e1146e 0x5d443583e90712 0x2e443088f30b42 0x1f8c3c684e300e2)))) (q (q (q (w 0x200c42d886710be 0x5840b7815b0bc6 0x73a0bac00102da 0x248c4788089020a) (w 0x1b8c50682e70d0e 0x91a082c5a10dd6 0x1dc40e78a910436 0x24b4506868712f2)) (q (w 0x244c20887070dfa 0x27dc1ee83e306da 0x5bc0b3810515be 0x6942d5844b02da) (w 0x138c5ce8189031e 0x4162d0835d00e2 0x73c548821b1671 0x1b84506868712f2))) (q (q (w 0x5dc42141f18dd6 0x128c432886d020a 0x994437864f020e 0x2014433885b1006) (w 0x5840b787e310d2 0x2c740ea41058a8a 0x4440de81491246 0x5bc0b3844b0b6e)) (q (w 0x16841ae84e302da 0x239c253411180e2 0x112456f8afb0dc6 0xd74271848d087a) (w 0x6940f841498b42 0x104437f8a9082ef 0xdb41ec89130a32 0x2b7c4fb83e306d2))))))) (q (q (q (q (q (q (w 0x63c0c4814902ee 0x2da4432849b173a 0x2b6c1dd809307e6 0x21b4153814502b2) (w 0x178c13285a90222 0x1f8c433885b1006 0x5b40b7878d02c2 0x1c42d0835d09c6)) (q (w 0xc443641118a8a 0x654164843b0896 0xc615980fd044e 0x4fa082c1110209) (w 0x2b0c0ed41118b42 0xbdc088886f0a96 0x240c38f875310da 0x283449188e703ae))) (q (q (w 0x1b8c3708a37138a 0x21ac1f48adf0dd6 0x1c40188843020a 0x1e3443084e306ba) (w 0x216c433885f0fc6 0x5bc0b385e31006 0x40ba816d02c2 0x4c00787168003)) (q (w 0x23ac14a4031918e 0x16e42eb41058d86 0x14144ca8344827f 0x26641a2414985c2) (w 0x131c11581b282b3 0x18dc47c41758996 0x65627b849c82ef 0x172a0dec8d7039d)))) (q (q (q (w 0x249420a41d5834a 0x240c2fb41db8926 0x806116854083e3 0xca107ca7d139e) (w 0x24342494247876e 0x124c48b85f484c3 0x9e62db85f484cf 0xa2e12480910149)) (q (w 0xa3629c832d0c0d 0xa3e1598a5103c1 0x1c0215bc3271465 0x294414785e90416) (w 0xa3e159860f0b86 0xaf623883111719 0x125215fc6df06e1 0xb261ee8381078a))) (q (q (w 0x166c1ad8507094d 0xbae1b8838085d3 0xdba18bcb270929 0xd8c471431b808a) (w 0x23c4491859b0a0e 0xcee26284968667 0x16ac18381a90525 0x2a040d5829686af)) (q (w 0xe2e4c1868d0c4e 0xe361e083bd0969 0xe044384317862e 0x2921dbc34b0692) (w 0x1252014c0a70052 0x32c20943c188de 0x16ac1c543c586ca 0x131c32084c88717))))) (q (q (q (q (w 0xb742ec43c78be2 0x5b41f58494880f 0x103e01082ac82db 0x125a210c51b0bf5) (w 0x25ba21bc5511452 0x81c0cc446586ba 0x214054449d8506 0x131627385b28973)) (q (w 0x1322278c3fd14f1 0x192a294c4c70042 0x88c04f452f8b42 0x15c60d9854b8122) (w 0x172e12e8a6113a1 0x124a2e6c35d1291 0x7ec57d43b5876a 0x178e2d389b08bbf))) (q (q (w 0x17da1c9c39308c5 0xd742094463927a 0x126c26984a88bcb 0xb8458d83448bfb) (w 0x188616e877a8bff 0x29a2320ca371625 0x2994084464582ce 0x19560b781088c97)) (q (w 0x199e063844d0825 0xb8c336c4590299 0x1ace067826e8cdf 0x1ad629b84850c15) (w 0x2761a783490139 0xca35bc8f70e61 0x441646bb8a1e 0x1b763b386e28d7f)))) (q (q (q (w 0x1cc2146c5c30519 0x41419f46ed8c2e 0x1bee0b184928de3 0x24ba37fc2410685) (w 0x1b3439847098b6e 0xc240b183428e27 0x174e2e984a68e67 0x1cee25388e90a99)) (q (w 0xd342d280cd082d 0x80430447418692 0xdd421447458c0a 0x1d362c785ea8e97) (w 0xcfa3b2c1610925 0x8942b3478b82be 0x1e3617089c28acf 0x2723cac9c50d8d))) (q (q (w 0x90c2a8409d8b46 0xedc37484b48f33 0xd3c1a5851b09b2 0x24642fd43b790e2) (w 0xfd404380a88f83 0x1d043208702810f 0x1ea443c88750d7e 0x1844146464190e2)) (q (w 0x128e30884a2851b 0xac235fc169067d 0x18542d94741929e 0x6b23e3c4e70f8b) (w 0xb7419f46798cf2 0x2400986f68f93 0x2a523f0c8a7001e 0x186451387e5864a)))))) (q (q (q (q (q (w 0x1f9e125824903da 0x1fd618983191289 0x167422585b711e9 0x112c2db82668ff3) (w 0x20060b789b28fff 0x205e06180d100f1 0x170c196860f1659 0x2096225827a903f)) (q (w 0x2400780130ead 0xc8c34848458f6e 0x83416281ec90a3 0xc2106c5eb0bce) (w 0x1782018c8c70012 0xf5c2a0485583f6 0x2154136422f845e 0x2156478895705ca))) (q (q (w 0x216622982e31339 0x217640980010f3d 0xe9a43bcb7d0211 0x9040df487f87d2) (w 0x4bc05141bf80da 0xd7425640a7814e 0x2236036810e825f 0x1a42447c2ff1581)) (q (w 0x12fc21448c38a62 0xfa43cc48cd8b32 0x23b65c984b691af 0x23ce306858f0851) (w 0x125a47ac36914f1 0x37c21448f787d6 0xf1e29883c691f3 0x2b8a47ec2cf12ed)))) (q (q (q (w 0x5e43cf48ff8892 0x241e1d1845c82f3 0xf1a488c6130989 0x5bc51143c789ce) (w 0x204c3cf880b019a 0x1a84330885d0ff6 0x203c42e87fb02f2 0x112c4f041799006)) (q (w 0x1fee28785ee8f3f 0x172a401c4fb0ac1 0x184446145cb8566 0x203e58987a89017) (w 0xcca409c4d315c1 0x170c123433388aa 0xede2d383b6848f 0x2b7a42ec5a51301))) (q (q (w 0x167413d48c389c6 0x176185805c84f7 0x2c72044c5a10111 0x58c15e49178b3a) (w 0x6fe0b581be857b 0x268a3b1c5a30ec5 0x166c34b491982ce 0x248626b8b9c8d2f)) (q (w 0x18020a4c23f0291 0x5cc09646018566 0x4463078110825b 0x204a495c4d7172d) (w 0x183c12348138b4e 0x245e22a8916926f 0xe42476c5a711d9 0x12b249ec43d0892))))) (q (q (q (q (w 0x250624d818d0b46 0xae40558b1f0d45 0x724138826d042e 0x1a1c30b89f5052e) (w 0x6942d58253141a 0x7cc13646a382f2 0x1a1c30b86a30392 0x722351c1a504a6)) (q (w 0x135c59082210e1a 0x88649581a50b56 0x9458f80ab0c4d 0x23ac13884ad052e) (w 0x19fc33e895711ce 0x126c32082530b46 0x69426b818d0b56 0x6c138470d82f2))) (q (q (w 0x190412986170d46 0x16e4200858a8d47 0x1524584862706ce 0x207400f837d0756) (w 0x1a8c39884ad0952 0x1c340e681c9007a 0x260c31286d50e7e 0x12ec32386410b46)) (q (w 0x126c2d581a509ae 0x13b40c682530442 0x162a110c1791256 0x162a201c5c10806) (w 0x1b4c2dd83671226 0x5e41d58a1315f6 0xa941ff86d08c4b 0x18942e084030b16)))) (q (q (q (w 0xeac2a481f50442 0x1cc425684a906fa 0x191c32085a30d46 0xf40e4892b09da) (w 0x69426b84bb039a 0xdf60bc849b0b56 0x10420c9c19304e1 0x17c0e643ab93b2)) (q (w 0x92c2b54403834e 0x257413545498a1e 0x17a421d82cf082a 0x117c4a5456b8bce) (w 0x1bb4256458b8b8a 0xa4a2e0c5a304e2 0x12da15dc2b90576 0x170c2cc46259432))) (q (q (w 0x143c17a85ee8c8f 0x1b4e27f84a68da3 0x1b562c2857306b6 0x1042376c4050851) (w 0x23c449184551436 0x129c0fd850a8e1b 0x142e2c28573095a 0x15422b9c60f139d)) (q (w 0x1d8a39fc215043e 0x41419e481d91ce 0xa4c02080ee820b 0x1de42fd4949852a) (w 0x12541d184928ef3 0x25760bc8a0e9297 0x29ea3b4c1790ed1 0x5e4152496782f2)))))))) (q (q (q (q (w 0x18760bc861c854b 0x1e2489c1791225 0x5e44dd407982f2 0x189e0bc862692e3) (w 0x1a4a4c0c1791305 0x5e4346469382f2 0x18ce0bc86328d1b 0x2c920eec17903b9)) (q (w 0x5e4078498382f2 0x25160bc894481e3 0x1a524c3c17916ed 0x5e435c469582f2) (w 0x26360bc8ae68d73 0x2c3a06bc17901ad 0x5e4540499582f2 0xe2e0bc838a9333))) (q (q (w 0x205a3fac1790fe9 0xf744a2417982f2 0x1e2e188878a902f 0x22a201ac57d0069) (w 0x1c3a2bec8ab0c2a 0x241e483899b8d1e 0x18ea4cfc6271301 0x268e01a8163031a)) (q (w 0xc4423885f90ade 0x11c418889a29363 0xcfa2b6c9b10ada 0xc442b687850d9a) (w 0x134c476456d82c6 0x18f2476c49b0a36 0x634138463d854a 0x26c61f487789347)))) (q (q (q (w 0x1d7a4d9c3e90aa1 0x22cc0098009001e 0x26ee03c83909373 0x270e230845f1089) (w 0xcfc1a28301130d 0x272e06287cc938f 0x150c25349d3819a 0x77c0f382fa8a87)) (q (w 0x169416d86b293af 0x26ee1ac89ba8d67 0x133a4efc44b0df5 0x6340e849e18336) (w 0x132402c84c693cf 0x27d24f5c4f709ea 0x39c14849ed834a 0x13e42f449f9834a))) (q (q (w 0x3340854a0b89e6 0x14162828944941f 0x9b418981fd0441 0x255c2d3825313da) (w 0x12a433e897911d6 0x126c0c6867f11ce 0x1adc2544a1189ae 0x72650881c88d6f)) (w 0x285e27984f90bcd 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12147499033),(1,12987070831177568526368),(2,1148519072331612319),(4,1053962173398220933),(5,122604002902046),(7,1053962173398220935),(9,1053962173398220947),(10,810728206269186100),(11,19647073881740212246355976),(16,127006949040225),(19,124809469542550),(20,7674638256168252850309),(21,15237542059880044871702),(23,140753260757118),(24,1080983771162443888),(25,140204713017532),(26,1720444882952634419),(31,1337586683192983560),(35,140204712902846),(43,896317493198864519),(46,15237582613718174720038),(50,846777897163399315),(58,11074084998),(59,38385793097212930845515784),(60,1842008532686258180),(62,31433842368565814363340808),(63,13134604257418583629892),(65,1765467134257324038),(67,72845344589573134576918664),(68,15385071003414301417540),(69,309521886338974364513270726688),(70,14056941461104061333572),(74,113260906021007),(75,4169256923773343604756),(76,122059884126231),(77,579411555725583813176189960340),(78,195720049614901),(80,15348200022818853298246),(83,62870636581021727692275848),(86,10404224882845128286229),(88,102762974726246477106176019),(90,292173496603584993958035767328),(91,62870636653085369849487502),(92,99516473909395),(94,29319919473846178935898120),(107,207993875794555024665588318212),(110,9297978721614351212598),(120,19949268407121976427069444),(122,1072087508416986776078519574536),(130,292173496603584993957834522646),(131,1148550411634589793),(136,126039925673816750132207684),(139,8762315419703491873508791253598240),(142,10330415389651463372805),(143,13245293703768039637030),(145,15237582630764162039870),(147,14020088509750529458227),(148,11437512780696078565398),(150,40047740004103236510477773172806656135),(151,107598678058755340185968676),(154,122408425186410819356295234),(155,126035128903311657187844116),(159,14020088509751603462235),(162,1139543210634682525),(164,37783212016539602115731488),(165,633902378027445672222330732703),(166,314474553190408538990710325280),(168,72845418376549429549342860),(169,67102393593621030745907350),(172,1715907196182986784),(182,12986944728737324933137),(186,8560329705973257519238),(187,1265547233580154912),(188,15089819494550180372486),(189,1589840494832894014),(201,11363716796102272516101),(202,1884387),(203,1333127616471146534),(204,11544076420),(207,42540468476324068396086329359436341405),(214,10847144912193109417990),(217,100067236438150),(218,126455515504774),(222,1589827846287966216),(223,292768062317428753),(225,29319919527907518889558048),(227,1873533183140954144),(228,2576153253188747939051740005187620),(234,31132238211059700178616342),(235,126035128889807457858789444),(236,141295700902000),(237,287231409033736142291944603668),(238,1806001728584532012),(240,103366375415980),(245,1085494515534708887),(248,15237582629114894729278),(252,6752111882051602849816),(256,1080995317645164735),(259,828761849185280148),(260,1144052860663316666),(262,633901773896631326170330546338),(263,77380661434356521609445582),(272,13208332659427186745388),(275,828762948898250902),(276,1148550411097399477),(279,131957436235919),(280,71937838568131166416920721),(290,34154847844941710762385428),(291,1153061709319610556),(295,563012080190791712),(304,1932097572764876832),(307,314473646569911886701293961248),(309,1387141674136010772),(313,19275672069133640936976286897315938316),(314,3481897),(315,102762974748764479068676164),(316,14093884498194169970782),(317,15385147558010427047996),(318,34155733401264831691169812),(325,72845455265533977341075596),(326,1148557009375060127),(327,9408979016952738914466),(328,1396149973036613654),(332,10367592619970448998420),(333,1333105625433161736),(335,72845455256526777146785932),(338,1751936540138848260),(339,139102919057565),(343,70730683699002957085638806),(347,8523224525002509770911),(349,11437512783995016241190),(350,4685968444011913281567),(351,1837524728295251974),(353,124826092160020613624643610),(355,628940642055360348704992313486),(356,871608923411475773052359835680),(357,138546787295301),(358,75564874335441879278280861),(371,3547417),(372,13134644787615804006473),(373,6653437518339196773096183984324614),(375,9335106447525834768546),(376,9335106447525364908189),(382,1135012122142802076),(394,115457101795695840444506143),(395,7261974183562103984810181383544864),(397,1468216364308684839),(399,120897230824728158263427102),(401,9408893424920318804130),(408,4169256927623043760166),(409,229256563695693),(413,1585320401323024416),(416,15975173135897138167840),(419,80273342496835),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(427,11437445232199360462895),(435,11953868503918762827780),(439,1468216364308684806),(440,1468229558850871302),(444,126457663250566),(446,886454532439260765690788085764),(449,12101573072442572193800),(453,3456759802610970293228846808983953707041439748),(454,108203214755541699263078479),(455,14093884496544365264951),(456,15053020595190753755202),(457,121510666297500),(458,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,119860593524899),(464,18740379517029239962648584),(467,257520848017045989606123896840),(469,2353017033360195295243216618029064),(473,633901471333153051284107296940),(474,314473646569853338256736239648),(475,572019281995890755),(476,119688342092277903713206338),(480,12986944721041146249247),(482,1531274456545304581),(483,140203907670242),(488,1144046262788087982),(503,547200933014476740270535999496),(507,9334881264245931221125),(509,15975263202941212065817),(513,10920940922624566042631),(515,114852565098911132446892085),(516,711649014467035166),(517,12415590453),(519,69822808715649119937544289),(521,1531274456545656852),(524,19275672131039408277628379748389519372),(525,287231408701640696420439924756),(528,14093884491596093440062),(535,126035018123768025208995866),(537,1589788262325714952),(538,1603335348313161781),(539,279807698175895011507852148768),(540,1139534965237235890),(544,12987079838376621506589),(561,13245334269154263154750),(562,287231408959917638050331754516),(590,828761849185075332),(591,12101573072442572193817),(592,12986944727088862855199),(593,631425893486019173392600809631),(597,4685896367176019271718),(604,62870636653085369849487496),(606,1333105625433161753),(610,140753663484088),(632,108861718257747),(642,20771479616327491572077834781940203566),(645,901327947572999532741520883780),(650,131957301805228),(651,1445708812874547232),(660,1071984270166999137),(661,1085495069048955046),(662,13503584177088541343790),(663,1531274456545771593),(672,1080995317645164718),(673,287234733948701978996255522824),(676,77380587593332631719485585),(677,52896666541324006669254792),(686,11363577185613537116185),(691,77380144857966262831538351),(693,42540427933788382351613961306892435476),(694,4685909879624235917343),(696,450660652856521586483122995334),(697,140204713033950),(702,141295566585940),(709,1153060607526084765),(736,31435687178092720689545236),(741,104465887043719),(742,12544200348022356549657),(743,1053947328648847525),(745,881451091441475229760392560701),(746,12544308441011691626564),(751,307042983687519092713074475045),(753,14093884496544566927454),(754,1531274456545697812),(765,1720444884026638398),(766,13134604260167631298596),(767,940931148534666665823371108384),(768,1144014922814046358),(779,3547445),(780,1148555905367113890),(781,287229897544375165541547163668),(782,1769950938648330244),(783,29319845686888028522807328),(784,68727060570165),(785,2941225),(786,7261870196599025378302320429162534),(787,1823994134176776196),(788,12544222866021097578525),(789,2531609),(790,1261048029985841174),(791,2548009),(792,9335137999664684073136),(793,1769972931565568044),(794,1261038134381191175),(795,3449113),(796,2629913),(797,287221736446443471758726299680),(798,1193490186344906756),(799,3252489),(800,67),(802,3579051193653321211912),(803,1148557008368713906),(804,1441214007528112160),(805,27808430103891370167156756),(807,122604002738206),(809,3252503),(810,10330613566177009647636),(811,3350807),(814,1445673074249875476),(816,3514649),(817,810733700538114069),(819,12544222866020157857817),(820,3318043),(821,3350811),(822,2576175539735568496994867050971165),(823,314474553190377013793318502429),(824,3514653),(825,3383583),(826,3547423),(828,14647174191377277050886),(832,14020088513050675388508),(833,19647332181193240051105812),(835,3547433),(836,14352044320389790793794),(837,14499618272979467206722),(838,1783483730447679532),(839,14794766178158820032578),(840,1153061709319880894),(841,1842030525603495980),(842,277330607695589446404865884176),(843,114861087508179586826928188),(845,12950091770787864870978),(846,4612100396326712680473),(849,589428544812898782451671315876476170305545),(850,311992929939422357805041467422),(852,12544308438262509764659),(855,140753059111093),(856,14942340130748496445506),(857,11363577191111095369757),(858,9445881516149314142367),(859,35062833733972407867457572),(860,307041168527758110209454997532),(861,1148557009375166637),(863,11806353092076257116189),(864,80273342496875),(870,3547457),(871,77380661380303427791585442),(872,9445872508950931742893),(873,107598678099291036239634500),(874,13134590744419268927561),(877,3252551),(878,1481741456573431861),(882,3023177),(883,1445673074249875464),(884,2941257),(886,122060489146518),(887,126035018231867610875183154),(888,292173496603584993957834391574),(889,3318109),(890,80273342496840),(891,80273342496852),(892,12433582936723997425730),(893,12986944728738600329247),(895,1441187619047473169),(896,103366375415972),(898,100617461989524),(900,14093884498192558989367),(901,1134987379439861884),(902,126035128930346450769559629),(904,1143994578694602878),(905,2924865),(907,1080944183911415920),(912,314474552304843223513463832608),(913,819735405523927094),(916,29319845686869884097691656),(917,3449189),(918,3481957),(921,11806353092075787255839),(923,3449191),(924,3481959),(925,287236245327382479207821606980),(927,13577312602188096593959),(928,792336940066679315466660741152),(930,77380661420845722727334094),(932,1035908187637710950),(933,999914579889930375),(934,1153060607593439420),(938,3481969),(939,80273342496792),(942,124826092412252981700476978),(943,80273342496864),(944,7748667831708851914846762539794462),(945,13135468948547038519316),(946,12986944728738600050713),(947,1878058223782035509),(948,51177630859696522518938014279056654342),(950,1661885440325894152),(951,828761849185075337),(956,314470926191642825358326612016),(957,68727060529205),(965,11806488200064943775769),(966,114852565098911132782436397),(970,2695489),(972,13577312605488242360385),(975,4612122914324513988628),(981,9445872513900076564684),(992,38387453493361538668937248),(994,139104396050616),(995,139104396042424),(996,11806479192865823432736),(1008,119860593524820),(1010,77078245219249011094184093),(1011,5172611206758950477435745191829649),(1018,2576128490155799620174094440783916),(1020,38388006945224996063715360),(1021,9445872508950931800237),(1023,314474553264276597673174933536),(1024,86867928686625),(1025,9445818464106941382765),(1028,631420148985217471730276384918),(1029,1148557009375518910),(1031,22012305475),(1033,1612358493171146822),(1035,17614238560735380151456110419145769004),(1038,15385971725539603816468),(1039,140204712517791),(1042,126035128903314407644758076),(1047,77380661434346623051677854),(1058,119860593524760),(1059,8855473082259450224692),(1064,633902378470239620021729198242),(1066,126035128903311656718057517),(1068,309521886338924840860489351197),(1070,15384967400829514850324),(1081,810733703222796349),(1083,19647332235236435579551764),(1085,11400610314489885900836),(1087,279805884528888644087987830792),(1089,1445712658212110372),(1091,51511398377854841122684939789886758933),(1093,106389641527147772022104089),(1094,1261025489527668753),(1095,1153061709319233599),(1121,1477227412391010329),(1126,75566682310035130392395926),(1131,111225344864159682557190209),(1132,2892057),(1133,29319919527889374464344072),(1134,855785096552554646),(1135,14093884498194169839678),(1136,14093884498192760234015),(1137,940937193163764747767149928516),(1138,2576153251072795879983591515750420),(1139,3416421),(1140,3023205),(1141,3383607),(1142,4685981958111276548134),(1143,292179541232660548004851425302),(1144,3416445),(1145,9408911456362265297046),(1146,115458788024391),(1147,12986944727637813362705),(1148,122059885166615),(1149,14093884496544566927422),(1150,1153060607592603709),(1151,12987016787981436035104),(1152,140204713017564),(1153,3383679),(1154,3137917),(1155,20605184100368234344513846969725632540),(1156,2535603292889062664220725840937040),(1157,8707854093673433104436),(1158,3514721),(1159,19647258394216945212899348),(1160,140203907670200),(1161,262468981064678267941168398340),(1162,1153061709319733436),(1163,1878069771070251085),(1164,35062427820024499074736153),(1165,633902377769191254640641196191),(1166,3121509),(1167,13134604255218150965284),(1168,4280108533249321762824),(1169,3416405),(1170,2892117),(1171,2892097),(1172,1445708813008764960),(1173,196819964190775),(1174,3449173),(1175,14093884496543291547703),(1176,3137857),(1177,115154538245347964873359430),(1178,2629943),(1179,140204712763580),(1180,500954135271504611083693451522241779335200),(1181,99136086640987943144554504),(1182,123314344747336099095494722),(1183,3023207),(1184,1603338648861311029),(1185,13171484234767120597040),(1186,262470492037476332793191841836),(1187,287221736446443471758726266900),(1188,6288235307459459825478661759500306),(1189,1585320401457225760),(1190,633901773306272447823716139170),(1191,1441256888481480736),(1192,257520848017045989605989679112),(1193,29319919473864323361013792),(1194,103366375415941),(1195,3416373),(1196,9445872508949925167261),(1197,10920940906132697038873),(1198,314470321470415540720478142508),(1199,25692699239112873404039188),(1200,12581201935207297204292),(1201,287233524801462893635078225940),(1202,1535780805421957152),(1203,262474420603587145679784525828),(1204,9334881264245931221140),(1205,1724914395571945504),(1206,4169256927623043612692),(1207,287231408959917638049996210196),(1208,1787965337157812228),(1209,3514709),(1210,1134960438653132824),(1211,1153060607593250925),(1212,3383655),(1213,2941285),(1214,14093884494344469831742),(1215,12987016787981905764384),(1216,1819512527466643500),(1217,6896306499370610955911928343478276),(1218,10920981438529343373337),(1219,1819512527936503857),(1220,3121493),(1221,2576175539735826751410799137669158),(1222,119996218156275477296439321),(1223,101708449873944),(1224,1333122667863474214),(1225,108203214782563847118676038),(1226,307042983687456031321362907180),(1227,38385793119740276106379296),(1228,14647012062339038109700),(1229,12876304794493026664514),(1230,309521886338924840862301519904),(1231,262463237744553761983627837444),(1232,11363577184513824161817),(1233,1387172460461703188),(1234,2629929),(1235,62870636662092569238446216),(1236,11363716812595618291732),(1237,9445818464106941382829),(1238,1391629878721413128),(1239,13577366650333038247984),(1240,2576145827361938038853907807453232),(1241,111225344864159682557190192),(1242,2271904730338006202848682145497134),(1243,139650795937950),(1244,119860593524832),(1245,17614096571487847391846150224063021060),(1246,12101573065845972213830),(1247,11806488200064138477599),(1248,11806488217657465503775),(1249,1139532215585316888),(1250,3449161),(1251,122113314174702019414515744),(1252,108203214755541699262988295),(1253,702607724915138581),(1254,3514697),(1255,1153061709319880926),(1256,104465887043734),(1257,85765463941141),(1258,38387896201690914952200230),(1259,103915929854108),(1260,12581147876616525348872),(1261,2695465),(1262,3449129),(1263,106390084249006641368277023),(1264,1071983720075411495),(1265,309521886338924839761984585760),(1266,11363716799950899028004),(1267,1333122667863474184),(1268,2793801),(1269,129208187412615),(1270,11437512807084961751093),(1271,34155733401264833905868808),(1272,4612100396326712680468),(1273,11806488200064608370720),(1274,11437512784544503603238),(1275,1477220814650114073),(1276,11437445230550092865561),(1277,107606942200093214433902612),(1278,1873515038850056200),(1279,12544308438262509625364),(1280,11437553318590417354790),(1281,2924841),(1282,98961751318580),(1283,257520848017045989606124191776),(1284,874042494038217389488441303108),(1285,140754468823228),(1286,3547447),(1287,10330559516384411435016),(1288,10957938000714736787509),(1289,14610298737421724516418),(1290,1040455769877504071),(1291,140754468823260),(1295,11843318661460032880688),(1296,846777897297813668),(1298,1535767607255441428),(1299,8633927506343123763357),(1300,3023201),(1301,279807093712985204193264795680),(1302,314474553190377023139033096212),(1304,1531270608053633044),(1305,8523251547150365376687),(1306,2393604140929220610521119093817382),(1307,3481929),(1308,13171484235866900856880),(1310,108203399286036679835312198),(1311,2924825),(1312,1040455766186188839),(1314,1080990362929848404),(1315,1153061708313157822),(1316,12101532530700077006865),(1317,8523224525002509566087),(1318,67102393539577835217404049),(1320,5192928284428055190603983178080418),(1321,13208400242012188368934),(1322,111225861386506744800010288),(1323,11437535333329435811878),(1324,628944268906646712829074391188),(1325,14020097521899197399100),(1326,6494006103054195196039),(1327,10470203527),(1331,27808430103891370167140360),(1335,1607802660835196936),(1337,1032498819066746064675529203780),(1342,1153061709319749822),(1345,123314603042287727034376258),(1347,115758115495227372037423126),(1349,12987070831176964505632),(1353,12986944727639021322271),(1360,1441214007528095776),(1361,1657386792460812336),(1366,12544308438262912557124),(1370,37783433336936090185506861),(1371,38387748641265069089865760),(1373,11437512784544503373843),(1374,11879620740),(1375,12987079838376621940768),(1376,1153061709319487647),(1378,10330559504839942021139),(1383,1153060607593251003),(1389,119860593524800),(1396,77380587498732848476881044),(1398,1711506404651393084),(1400,1711436585663029340),(1401,14020088509750529499195),(1402,14093884496544902029359),(1404,10920940886889431367685),(1405,307042983687519092713074475052),(1406,53331951362073),(1409,12544736293421719396420),(1413,1148557009375576286),(1419,1148557009375445182),(1423,108203214755541699262603271),(1425,1261054627055607813),(1431,1153061709319430303),(1432,1135029710100594718),(1434,13134604257418583793732),(1437,86441664311034065799340054),(1438,107598678058755340722872388),(1439,11806479192865621934111),(1440,1441255788969967648),(1441,12101532530700077023257),(1443,11806488233050628382752),(1444,1333122667527741445),(1446,1265568673117290504),(1447,31433842359558615108583432),(1449,945892580172161091300896661536),(1451,855784546461073567),(1452,42540427911504861461869535566367260834),(1453,115457101795695840645996606),(1454,11806208967541325561887),(1456,14093884494345342009403),(1460,1085494517682135185),(1463,15053047628335000698926),(1465,1589788262325731336),(1468,8892375605650314944687),(1469,257520848090832965900827885576),(1475,31434469665959508510507016),(1477,1445673074249859080),(1478,38387453479834795660148768),(1484,12101532526851584491525),(1488,15237582629114894598206),(1489,10920940922625841201160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750638 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca50cc0550365 0x9342738a1b8a52 0x13dc0f484f503c6 0x288e0b787b6943b) (w 0x7de0fb81fd0951 0x28be16882d90d25 0x72250bca171195 0x135c0d2818d0b46)) (q (w 0x95412b89668393 0x290e4b883b89477 0x12541ad8b1f017e 0x12b4086810f023a) (w 0x239c4bc8661121a 0x74433f867d0d0a 0x1c424d818d0b46 0xacc3db883b02de))) (q (q (w 0x169c119888109d2 0x287445e84dd10d2 0x5bc0388b86949f 0x214c0d2830b0f6e) (w 0x22cc44c84dd149e 0x13d42d7856107b6 0x22f4434823309e6 0x7a40f1824d143a)) (q (w 0x20ec16e86dc949f 0x446588c306ba 0x137443487c5114e 0x1edc44c8a1d117a) (w 0x112c34e883a8dbb 0x1f1646588a70002 0x1b741ed85610c2a 0x1edc52784f309ea)))) (q (q (q (w 0x21a40f481e3049a 0x1e436f46dd9166 0x293e1708944943b 0x1ca530c35d1281) (w 0x112c50b463d8c7a 0x5bc4a94a178876 0xbfc23383db0f6e 0x184c30386050ac2)) (q (w 0x93436e88cf1166 0x7a427a84f903c6 0x1b76434823309e6 0x175a4a9c16f0685) (w 0x299a531c5b90886 0x4038883b019a 0x285c3db835d02de 0x22642af88a7142f))) (q (q (w 0x1b740f481e3049a 0x7420f1c8b310d2 0x1641bc424d80e2 0x1b7628f89448abf) (w 0x1a72134c2690689 0x188c529469d8896 0x169c28d86239322 0x66c41d88bd09b6)) (q (w 0xa8430388cf1436 0x90c35784f709f2 0x78c2b188c710d2 0x2262150c4f309ea) (w 0x2504409855106f6 0x1a1c47389790eb6 0x136c121867f0cfa 0x78c2b188c70a36))))) (q (q (q (q (w 0x2262409c4f309ea 0x90c40981d100e2 0x78c2b188c709b6 0x204e0c684f309ea) (w 0x93c465841d0c8d 0xcac14e87f302be 0x204c467802f0c0e 0x78c2b188c709f2)) (q (w 0x1abc41d886909e6 0xa8426488bd0f6e 0x70a017c4f509ee 0xbfc45988691446) (w 0x13d42b9860708ce 0x179c21d8a0b059e 0x6ca127c4f909e6 0x226214ec4c913d6))) (q (q (w 0x78c2b188c712fe 0x243445984f309ea 0x282c167833f0d96 0x13e427985e70876) (w 0xbc42988690616 0x93e465824f119e 0x93c3db816f1165 0x25ec110424f90d2)) (q (w 0xa72110c18d0bfa 0x7a627b81e909ea 0x1dec17282d70441 0x24aa110c59f09fa) (w 0x88441d429d92f2 0x1edc00088b28443 0x93c0f488bd0442 0x13d40f18563118e)))) (q (q (q (w 0x16cc017885309e6 0x78e12181c8805f 0x17b421d8a0912fd 0xd7427984f905ee) (w 0xc3c11f894483d3 0xcfc1a282c9060a 0x217436286e30e36 0x11242f6843d059e)) (q (w 0x20ec066896f0876 0xd7448c87d503d2 0x22641f484d90b42 0x13cc27484f9114e) (w 0x231c30788cf1102 0x13d429488bd0c2a 0x21a43db816f09ee 0xbc2d7802f1166))) (q (q (w 0x1edc3e28868805f 0x2172017c8b3005e 0x285c44c41e9819a 0x16b445988a710d2) (w 0x13fc4a2402f805e 0x262429742218a02 0x154a150c5d7049f 0x168c136441d87ca)) (q (w 0x1b144ab84e9831a 0xd144d281d089e7 0x10ce219897e89eb 0xcf2029c05306f1) (w 0x266434644f389e6 0x13e6071810889ef 0xa4a2d6c25504d9 0x14942fa477b84b2)))))) (q (q (q (q (q (w 0x9406b45f588da 0xd742218aac804b 0x62411d81d081af 0xef437c83f08f6f) (w 0x63c1b284ac87e3 0xe241d484968df3 0x2cf424b47c587c6 0x2d821adc3e306b6)) (q (w 0x1c41c447d5860a 0x1a340d189708fe7 0x20ee121833c9027 0x1f22429c5b70bc5) (w 0x112424b485d82de 0x22061d1855290d3 0x226618783051301 0x2bea453ca3d11f5))) (q (q (w 0x15fc25b48b3957e 0x27d40db826c917b 0x1b345068617067a 0x232e1af8412918f) (w 0x63424d86a30399 0x233e1ae8a728d47 0x1bfa48cc35d123d 0x3444b846ff82e2)) (q (w 0xf241df8550923f 0xd8c59e841092f7 0x1a3c387845a9313 0x1c3e28485d888b7) (w 0x7340e882150359 0x17662dd85d8934b 0x65a4f5c54d1189 0xb6c1354a0992ce)))) (q (q (q (w 0x6441354a0b831a 0xb843874a1785b2 0x286e16a85d88e1f 0x2be2511c1b10995) (w 0x8c0e84a3d8036 0x19dc4d24a658036 0xc562df8314934b 0xae62df82b90bf1)) (q (w 0x8f611e82370d19 0x29a622a84431425 0x1a322d6c2d70b59 0x1d72535c303061a) (w 0x6d2160c2930582 0xeb4440475d80a2 0x22064bd842b08b6 0x29b60c0817f0551))) (q (q (w 0xaba0f6c02f03d9 0xbc04d42af805e 0xece01783b28137 0x289a178c02f05e1) (w 0xbc2e74a27805e 0xc8e01783228b9f 0x246a177c02f05dd 0xbc52c491b805e)) (q (w 0x29460178a5094b3 0x22404c02f1011 0xbc4a64009805e 0x3e017800e929b) (w 0x128a009c02f0025 0xbc5ac44a3805e 0x4b6017812c94e3 0xa3a0cfc02f033d))))) (q (q (q (q (w 0xbc106428f805e 0x21460178850841b 0xb02017c02f0fcd 0x2400a42c184b2) (w 0x29d612185528fcf 0x8c253bc3071301 0x8c60d782490a6a 0x14ba53cc58d0c09)) (q (w 0x3c3f34a7b9246 0x126c25447e78026 0x2a0619681ec94ff 0x1f7a542c25f105d) (w 0x2602544c79d019a 0xa0a546c2d105b2 0x12b20bec18102fa 0x33441e4a8f8936))) (q (q (w 0x33c3d14a918f72 0x12ba54ac6630f36 0x4640f64a9789fa 0xbc409c8133010a) (w 0x4e618689448267 0x2a66193832103d9 0x1e6c06c80db0ead 0x10be2dc842e9537)) (q (w 0x26ea54ec51f0aa1 0x3e43af49bb86be 0x32c03c4a9f81e6 0x148c2fb4aa58182) (w 0x248c24d8988954f 0x54c0f6498991ce 0x28a42a841539532 0x1f3c06387b09453)))) (q (q (q (w 0x245630789149553 0x1f92555c5350991 0x23da30cc1ed0c32 0xfa44b247e582e2) (w 0x8940ab48f78a5e 0x93e12785da92cb 0x23da556c5350a51 0x1d6a47bc44d02d2)) (q (w 0x14642644aaf8d9a 0x249429744c98bee 0x141628185049563 0xd0a4b0c9610821) (w 0x14fc3064ab3955e 0x52e0a5891a8a7f 0x183248dc35d12c1 0x422306c157045e))) (q (q (w 0xd424b0c26b0c56 0x110c4a2405780ae 0x25c45354ab988aa 0x2b1e19382b09587) (w 0x23ba564cb8b067d 0xcf2565c15f0612 0xc1c4cf4a1f943e 0x5e449e4acd8602)) (q (w 0x29de1808a7695a3 0x16541318aab03d9 0x116a131ca990562 0x25e41be4aab87ca) (w 0x2ac6558848e95a7 0x2b4a524c3eb1491 0x12a439887270d0e 0x12a6129849b031a))))))) (q (q (q (q (q (q (w 0x29f2160c8eb0581 0xf562e1860707aa 0x26ca4a6c43b1299 0xd244dd4a7d8eaa) (w 0x185c39687629377 0x1d8a569c7070e06 0x132a3b1c26b11fa 0x5e436f48fd80aa)) (q (w 0x2b5638d848e82f3 0x9d439c86f906f9 0x168435386ab11ce 0x2b5e129818d0936) (w 0x4c004800f0de9 0x2b76315826a95b3 0x158a56fc50f03d9 0x269a570c50f0406))) (q (q (w 0x88c2b149a78492 0x135c56b89ec8447 0x14e44284ad78616 0x29fa571c2f105f2) (w 0x2b963968a7f89ae 0xd2111c22b0445 0xc2c4cb833f1262 0x8ae2aa8850806b)) (q (w 0x8aa2aac1650f9d 0xc94540422b8a1e 0x24c654c8156864b 0x2146428853d05e1) (w 0x2142540c7510a9d 0x1504348485185f2 0x28e651c85fc8a83 0x2d3a157ca99055d)))) (q (q (q (w 0x27d2573c06d02d6 0xc1c0ce81970c5e 0x5bc03880bc95d7 0x9f60b7827c95df) (w 0xbea1eac3d50a81 0x6bc56342fb858a 0x1ace12986b28a83 0x29d2563c0630705)) (q (w 0x8e454648e991d2 0x276e4ed893a95ef 0xc24186867914d5 0x1b7628e86dc8cf3) (w 0x25b257cc9290689 0x11e43764aff82ca 0x250626b89409603 0x244a36ac4df0da9))) (q (q (w 0x120c2514913869a 0x26560fa89948947 0x29820c9c5a30325 0x16ac4f64a6189c6) (w 0x18f63d4863c93db 0x17d237cc5a10df1 0x168406b45f58b4e 0x2a5e2cd8a9681af)) (q (w 0x101a30cca270c31 0x166c34044078b3e 0x2b8e3088ae28d03 0x26a115c55b0455) (w 0x1674412409b82fa 0x20962cf88548ab7 0x2a12386c59d0e19 0x13ac282485584ba))))) (q (q (q (q (w 0x88627582208a0b 0x1b72542c0e71595 0x5f452c46dd89da 0x258e2d0896294b3) (w 0x12a2311c4d70c45 0x134c51c44a989ae 0x260e2d089829473 0x22021bec18d06f9)) (q (w 0x16942b548819546 0x2b2e17b80648ad7 0x12a2508c5a31421 0xd7451844a98b46) (w 0x98623382609463 0x2c1627284dd117d 0x17ac2f785c715bd 0x2b9434f4adf85e2))) (q (q (w 0x25e413a837c95cb 0x16462c882b0960f 0x54e54c8a4d02a5 0x4223a0c19b0e81) (w 0xac32c4a4d82ca 0x5a40b7879a8057 0x276e4ed81d09613 0x14fe242832d0a7d)) (q (w 0x2e32197c2c5065d 0x25941634b0d8a46 0x259611084a6858f 0x8e611f82390d25) (w 0xc8c2878ae10bd1 0x170c308880b0a62 0x2c3e2ca82aa9017 0x2c463cd8a9b12d1)))) (q (q (q (w 0x2b3e1778acf03d9 0x1d8a589c58d0bd5 0x1d8e0c6895711ce 0xb6444c8b0d1301) (w 0x285c3b44b0d85a2 0x2bdc58647698b46 0x20764ab881c942f 0x6b2540c4e11502)) (q (w 0x87431986770076 0x125233bc2d105b2 0xfa405e4a299452 0x5fc15640bd80e2) (w 0x2bdc1a14b0d8302 0x2c5644c8af7867e 0xc7a157cb0d055d 0x8940f641dd83ba))) (q (q (w 0xc7e11f8898844b 0x26023b4ca8d0ed1 0xd12586c2d305be 0x2a3218fc33f063e) (w 0xc7e58a831f03a6 0x185c4d1c5a31345 0x16342da84c8962b 0x2c6612081d08993)) (q (w 0x2c6e0bf81af15bd 0x43458ec0610c4d 0x269630e89a49643 0x226a134c26903a1) (w 0x261a592c4e309c2 0x2c9e1a2833f060a 0x9a2594cae312b1 0x352134c6cd0d0e)))))) (q (q (q (q (q (w 0x3563d482a50c9a 0x27d2099c1730265 0x2be2152c319033a 0x189a18cc3e90486) (w 0x1a4c5b74af980c6 0x2cb616784e89657 0x268a599c5370ae5 0x1cc43438617147a)) (q (w 0x135c0c684a914fe 0x12a60d282530b46 0x31451ecadd021d 0xa6432a4add85b6) (w 0xa6612982db018a 0x20660c183c71031 0x138c0c783610959 0x5940c68adc966f))) (q (q (w 0x226c26d889495bb 0x1b445674b05960a 0x1a1c0d286a2959f 0xf8c1ee83908d47) (w 0x271e58689c69673 0x11461f18451092d 0xc1c59ec2350685 0x2c624e3c9c7060f)) (q (w 0xc3c59e4b1980de 0x2cf612481ec861f 0x24ea4cdc99b08b9 0x4725a2c06b06c2) (w 0x16242744b4b80ce 0xb7c11d834496a3 0x2d560d884cc85bf 0x1da218ec31d0bf5)))) (q (q (q (w 0x27aa1abc62706ae 0x17f24f5c4eb09da 0x4ca474c4d711d2 0x12940e842318462) (w 0xfa4121893b14ea 0x12963aa8a3704ea 0x26441c08a411365 0xfa433f86e30ea2)) (q (w 0x71e3b381c69323 0x9d436587411309 0x1d06121865f0cc2 0x1d9e2df83130bf1) (w 0x75e26f835d03ad 0x27ae46283e913d5 0xd742e0858912c5 0x225c520c18d09c6))) (q (q (w 0x13be27788a5019a 0x24dc105822b0a29 0x1abc52887010066 0x13bc00088388417) (w 0x1052115c7b51162 0x33408445159352 0x204e0ce881294a3 0x1ea5acc4e51365)) (q (w 0x13842a7407b875e 0x138425743af89fa 0x6040c18598895f 0xa6c10a81d096bf) (w 0x2cd210ac18d00e2 0x21ec4d14b6186ba 0x105c27d807e90f7 0x2d8e49188e70bde))))) (q (q (q (q (w 0x17762ee856f0bc1 0x2d9623685210bf5 0x32c087801f0825 0x1c6c491872505ce) (w 0x8ec17084f496cf 0x29dc08244f582de 0x2a8e55188c4820b 0x125c4bd842b0d49)) (q (w 0xe44c146a5892a 0xf161e28109021e 0x244a4c1c43f0721 0x104c20a8039003e) (w 0x293a5b5c109021e 0x1674478827b15e6 0x2db622586f6949f 0x15b25b7cba10d85))) (q (q (w 0x18844554b7185b6 0x37c05d809a96eb 0x1fca04dc10d021e 0x20cc502883109c6) (w 0x29042c28a3096ef 0x5fc0c184ca96fb 0x11fc23c87e68997 0x2e06310882096ff)) (q (w 0x11d25c1c60f07a9 0x1a6e06b84758d36 0xe025c2c0631225 0xe361c68b8986d6) (w 0xe7623c847f0739 0x23ca5c5c52508e9 0xf5e0ab83d307ae 0x10a2479c0c3123d)))) (q (q (q (w 0x182c2c7853706f2 0xf2c1bc460b8c12 0xf2e237848e86f3 0x26ca48fc04501e1) (w 0x1e541a149b39566 0x1e560b78243093e 0x1364559c2431365 0x2aca5c7c7a102de)) (q (w 0x15cc28c87a102de 0x1d2426c8467104e 0x2e4600680070022 0x1d245c8851b171d) (w 0x2e3e0068011000e 0x5fc26783690f29 0x2aca0c1c7a10306 0x1e563d0816f09a2))) (q (q (w 0x107e2e1841f16bd 0x14643ca84cb07a2 0x7942a28b8f0306 0x132c20f882687a3) (w 0x60c28c87950bf6 0x179c21d852e8307 0x136428c854d09f6 0x3400380110e92)) (q (w 0x2d0449b441f9022 0xff420f8573073a 0x209c2e1860f16be 0x1d540c187490842) (w 0x1c7c36689231206 0x1254392871b0e32 0x34003801107a2 0x60e3d0816f07d2)))))))) (q (q (q (q (q (q (q (w 0x1e841cec24312a5 0x25fa1e8c7250d9a 0x60c41183d116da 0x5bc00680070022) (w 0x43fe41838f42 0x1f721e8c7a11702 0xc2c188872316ae 0x3400381810022)) (q (w 0x19e220fc2ff02fe 0x9145a780450322 0x1c412184e504fa 0x3f400a8409019a) (w 0x4453682b10566 0x5fc00680070302 0xbfc3d0816f1036 0x208a0bfc1831022))) (q (q (w 0x1f74241804707a2 0x209c0bf87230612 0x1c0088545083e 0x5fe0c182ff001a) (w 0x1e840c0c69d0ded 0x107c4138b831046 0xbfc0068011000e 0x5fc25885450306)) (q (w 0x1f1435241e583ca 0x3d437587250eb6 0x201c18480710486 0x1e840b783e91036) (w 0x60c20f817f09b2 0x1c8c1598a6c81eb 0xbfc0f287fd01ea 0x3400380110306)))) (q (q (q (w 0x112c0eb8ad481eb 0x3345be417f87d2 0xd6428188e28307 0x3d607a880483cb) (w 0x12d215ec51b0579 0x4fa18dc4b70636 0x90c5a7413f887e 0x2c1c34f43d182de)) (q (w 0x203220fc2530d32 0x17243a240f581ea 0x3d607a8814896b 0x1bd233cc16b1119) (w 0x25dc25346a580e2 0x1e5607e81528e8b 0x1d260cd84cf0e91 0xe6c4dc816f1089))) (q (q (w 0x1f7607a8395072e 0x1922402c4430bb5 0x10ec3d546498fba 0x26e43ab86f51116) (w 0x15141cd8395072e 0x24342e180f50c1e 0x1bc2324c6490d96 0x1c6a3d5c25305ba)) (q (w 0x1bdc403c97f03ae 0x1c2c5b687dd0dea 0xe6c1cb86491372 0x1d5a324c0f5072a) (w 0x30458e41818302 0xb9c53b8655021a 0x16745b387250292 0x1b0437a86f712fe))))) (q (q (q (q (w 0xe5c4dc87dd068e 0x1d5c06f839b072a 0xd4c1a884830852 0x1924184840901ea) (w 0xe541cb89b916da 0x1c2a32ac0f50736 0x10242418655008e 0x195632482ff0612)) (q (w 0x2c82323c25d0c8d 0xc341738981158a 0x1c945b381490606 0x1d5c4bf859d0812) (w 0x1bd437b800501be 0xd1c36082b313a2 0x97432482ff0fba 0x1c8c323870b16da))) (q (q (w 0x26e41aa83530caa 0x3d41cd8395072e 0xe5c0c089b88293 0x5407a839b072a) (w 0xbfc02341818292 0x10940c0870b0c92 0xfa40668aee8303 0x10a423386f50dee)) (q (w 0x26e41a983510302 0x3d41cd8395072e 0x563ab8149002a 0x125438e89c51185) (w 0x11c437a86f707d2 0x5438884090fba 0xe541cb839b1372 0x30448f414981ea)))) (q (q (q (w 0x139424f895b021a 0x90c5918071017a 0x1c741738687138a 0x1bdc1f484950e4a) (w 0x10a423389b90dea 0xa240a4813b01fa 0xe5c1a8839b068e 0x1f7407a8353072a)) (q (w 0x108428c8748817b 0xd441aa8b8d00ba 0xd0c361890301ea 0x1a9408641498616) (w 0x524233842901be 0x90c1a186c70c6e 0x1f7407a835306a2 0x1c8c00a87110616))) (q (q (w 0x11540f24015817a 0xe6c00a8844817b 0x5607a8395072e 0x52606080cb0c4d) (w 0x2b6a0c0c071141d 0xe541cd8397002a 0x1674150401581ea 0xfa40eb80a083cb)) (q (w 0x434012810e8143 0x15fc2b7891a804b 0xd1e2eb82a18b02 0xc601880090029) (w 0xd4636288f10bb9 0x255c478812709d1 0x126c26b8316824f 0x239c48c841086a7)))))) (q (q (q (q (q (w 0x125a1cac5a11246 0x1ada1cbc3e3089e 0x4a21cdc1a50936 0xb7431d4129834a) (w 0xac08644098b3e 0x2e8a0d5c0610356 0x104086442180e2 0x23f40ba442580c2)) (q (w 0x1c401f829a82eb 0x63424d85c0807f 0xb3c2c28744893f 0x248c47381e9082e) (w 0xf7c55541e98b4a 0x174e2bf85d28c77 0x1a34535823512a5 0x23c459f85ff131a))) (q (q (w 0x1c9438d86cd05ce 0x119c24180030fbe 0x112c0b78839105a 0x25144c38b5c8c8f) (w 0x12841f183dd0d62 0x1c9457985ff092e 0x198417388f10d96 0x1926225859d0cb6)) (q (w 0xf8c1ee80d71425 0x29ac1a146559246 0x125c39286cd0bfe 0x23c457989870caa) (w 0x2ce232ac44b0b3a 0x195438d84970942 0x18b4072862700f2 0x19244c68ac51646)))) (q (q (q (w 0x2602324c44b02de 0x18b232ac30f026a 0x24aa352c49511b2 0x2ae2231c5a708c6) (w 0x120c19746b785c2 0xcbe30785730d22 0x1f9a2d9c2b50b65 0x118422f8b7f1666)) (q (w 0x1c2e1f488308d83 0x20fc2b98519086e 0xb3c1a04711907a 0x2dfc24989370e4a) (w 0xbfc41f871108ce 0x58c41e824309c2 0x20d4415832b0fbe 0x180c19789368683))) (q (q (w 0x5bc4d9432f96fe 0x15cc28c88310f46 0x13841218341065e 0x20d441582ff107a) (w 0x1ff42e1820d0876 0x14ba197c83f0c1e 0x1c432243418b12 0x20c450287c30f46)) (q (w 0x1ff4106832f0d82 0x20fc419860f0b86 0x1c2c50f432f906a 0x13ec286883d0486) (w 0xb3c4eb84611216 0x16cc5bf84d1126e 0x79c40f8329105e 0x17c44158835065e))))) (q (q (q (q (w 0x79e17f883f0c1e 0x299a194c45f0fcd 0x20ac0b1835d00e2 0x11343078ac10fbe) (w 0x20cc41f81e7106a 0x1f0c41987a3152a 0x11c5bf893705e2 0x20fc0f388310ffa)) (q (w 0x2a84557854e865f 0x134c48584fb0486 0x275c41e883708c2 0x58c19785390a7a) (w 0x20d449b82cf1056 0x2b045bf85190fbe 0x183c0f380470d22 0x178a023c83f0be2))) (q (q (w 0x1b6c34583b90b7a 0xfb43cc41e78db2 0x16a452b8462865f 0x24ac39e8a0d034a) (w 0xa2e1fa828a87db 0x199a231ca251061 0x2a540b38463140a 0x235a231c8330f86)) (q (w 0x20dc26e883d108e 0x178e5c2893a8a7b 0x14ba231c4630f45 0x2d1441c8a050bc6) (w 0x271427f883309ca 0x1c6c38e85211246 0x210424b84371456 0x20f41f484e5008e)))) (q (q (q (w 0x5bc3d145e39062 0x20f412185e30c8b 0x122624483428bc7 0x256c20684250049) (w 0x1c40b787f3021e 0xfa4272882d0f46 0x1d6c34382e70486 0x1e64012c753138a)) (q (w 0xfa427284630242 0x18c1b846679062 0xfa427289bd1276 0x12542f983428d83) (w 0x1bac51b86cd0e3e 0x1a2c36c86c08e17 0x10f42248a050e23 0x1c2c4198839105a))) (q (q (w 0x178c33385210c8a 0xfa425880471082 0x178e41e82431062 0x66c2538a03039d) (w 0x133427d84990466 0x139c2b085290ad2 0x2b7c23083288c8b 0xca63fe85330a6a)) (q (w 0x13341ed83ef1635 0xfbe27386150c8a 0xbfc3668b410bd1 0x150c15886eb09f6) (w 0xda4213802113ee 0x138c50285a107de 0x5bc03888330b66 0x12642ca858d0f46))))))) (q (q (q (q (q (q (w 0x139c30a83290a52 0x20fc41884630bc6 0x1cdc31242b19056 0x9421b4329941a) (w 0xfa4121851b0a7a 0x5bc41b84dd0a8a 0x210441e882b0f46 0x20c42318121008e)) (q (w 0xd6c57d40258562 0x1edc2ea8b6106a6 0x248c47389790e3e 0x1b8c3708a370d0e) (w 0x168424d84dd0dd6 0x239c2858a3086a7 0x2a94087865b1246 0xfbe35883910e86))) (q (q (w 0xfbc55f89250ba9 0x27dc1ee83e306da 0x20ac0b7835316ee 0x1e8c50285a100e2) (w 0x169c41c882d1066 0x20dc26e80471082 0x942a288310562 0x12ec37489f6804b)) (q (w 0x2d3a023c49b09ba 0x20d2158c18f0196 0x1b9453a4025804a 0xfbe0af89be86a7) (w 0x1bf2231c36d0709 0x5fc01241f183e2 0x14f652385288a17 0x18d407481a30055)))) (q (q (q (w 0x7922f1c57b0b12 0xca43bf46258542 0xca62d485f70f0a 0x20ca322c92301ad) (w 0x79c18d450b8a16 0xc6e4bc890303cf 0x4c2046c5850119 0x3f421441198232)) (q (w 0x1a403089708ccf 0xdb41b589ba8dcb 0xe3e185838e8dd3 0x146c4bc8903114d) (w 0x14dc23f8b0a8e17 0x9de1ac82768a6f 0xe041c4803d06e1 0x1c760b98794807b))) (q (q (w 0x1c8e23683dd091d 0x1cde06589130821 0x25123a1c9bb0821 0x24fc2a6474588d6) (w 0x5cc439882a8e93 0x56c24984710fbe 0x1d9623887648f2b 0x273a1e1c3c31289)) (q (w 0x170c304820d045a 0x8b61ee83c0841b 0x18a21e0c30b0dfd 0x1c9430b80cf1352) (w 0x1a5a067c71b1246 0x28c2314c8e711e2 0x248c1ae84fd00fe 0xf7c4a2407f91ce))))) (q (q (q (q (w 0x26143f9854f043e 0x80c11246978486 0x5a442c4203858a 0x4fe2cd813e844b) (w 0xb1607080e51585 0x1bfe07080e512e1 0x105c2c485850b81 0x5600a87168fbb)) (q (w 0x20821bbc3771445 0x101421c40f581ea 0x1c5e3738aa08873 0x1efa3a0c741021d) (w 0x3fc52547bf82be 0x81c4048a588fe7 0x36c00a480984ba 0x57c373481b81b2))) (q (q (w 0x1c43a046e787de 0x207e0b189b28e83 0x10be1ff8443085d 0x178410b83a51289) (w 0x17fc5798345067e 0x125421f88168bc3 0x105a2ffc94b0926 0x1b7c3458aa507fe)) (q (w 0x1cdc20948178db2 0x206640c80f48e6f 0x1d9a03dc1ff00f5 0x167453141ff8b52) (w 0x20862d08b608ecf 0xf5a105c60f0415 0x168409743d7890a 0x174e2b785d2825f)))) (q (q (q (w 0xdf2276c4ed1655 0x16844c4437d84a6 0x54e0b981529047 0xe52210c4dd0841) (w 0x135c24f439586ba 0x1c2e2d3870a893f 0x2b9a0bec17d1011 0x16ac56b48098482)) (q (w 0xe8e1d18906904f 0xe6a093c59b024d 0x132c538439b89ae 0x1a8e26b86a28997) (w 0xac20d5c0e90355 0x16841a342b180ce 0x129627184a4868f 0x17820f4c0cd03d1))) (q (q (w 0x13844c845e195e2 0xc8e19186ce905f 0x1b3e2dc842b0bb5 0x43c08680e91549) (w 0x211e1f18868907f 0x18403c8aa509f1 0x9ba030c83f00d2 0x1a02137c2530b3e)) (q (w 0x6c2e044f98b6e 0x27940e6841f003e 0x126c12981a51422 0x1b94231401b831a) (w 0x10041c68a131226 0x279a231c57b07fe 0xd4c46145c189c6 0x19fc473812e86a7)))))) (q (q (q (q (q (w 0x96440987b70312 0x138c14a82910b0e 0x2d243db8812852b 0xfb241fc24309c2) (w 0x1f242cc30b0a36 0xdc203ec06d02d6 0x18bc1484817902e 0x3241be462f930a)) (q (w 0x9d435389571346 0xfea1bec6ab0e72 0x60c52087070b0e 0x27ea0c1c0cd031a) (w 0x258a1fdc92311ce 0x2952355c95f0b0e 0x2bac546473989b6 0xd961b2841e90d3))) (q (q (w 0x2e1a1cdc1890735 0x169430d441f8482 0x229e0a48986911b 0x14f630985310a79) (w 0x4ba46bc18b00f1 0x248c396882f0932 0x23661ae818d0e06 0x11ec214866702e9)) (q (w 0x10044dd48fd880a 0x241e209841507fe 0x271a485c25d0559 0x1c9403186cd0c4e) (w 0x1d9a48cc49712a2 0x1b644b9868b0eea 0x12cc48983711462 0x27dc1f283df0082)))) (q (q (q (w 0x256c2a7810b1692 0x19fc37187510aa6 0x1fc27e82430cb6 0x1c41ae85a109c6) (w 0xef437c89128a9f 0x230c4fb85850bc6 0x248c4738a371462 0x299c32d865f08ae)) (q (w 0xd742718165021e 0x176434b45e380e2 0x138c2d084fd017a 0x239c3a889cd06ba) (w 0x25cc06b872d0ee6 0x204c4ad40bd8e5e 0x2a9415f45d9930e 0x1a5e2c2852e857f))) (q (q (w 0xe443fa86571291 0x195e2c483ff0802 0x236a3b9c6270bb1 0xd441a247f580e2) (w 0xd4611d82e10a12 0x154c3a881d71069 0x75e01284fd09c2 0x25cc16a8ab90821)) (q (w 0x1264253872f017a 0x146410f84cf1226 0xebc0cd8369008a 0x2d244ad87b713ee) (w 0x138433f86e30ea2 0x1c412184fd0b36 0x75c1f48834817b 0x2a2a0ebc2431062))))) (q (q (q (q (w 0x263453544cf82de 0x20ac0eb883291b7 0x94225883283af 0x147c0d084b69237) (w 0x1c4e3898aa0896f 0x13f41f2894305d1 0x248c55c873685d3 0x142437181a70342)) (q (w 0x150c4fb80470a0e 0x126c038859b09c6 0x141c22a81e48a13 0x12644f081cc8a87) (w 0x247e2718b37031e 0x249616a82590de1 0x240c2b085190fa9 0xcfc04586c309f6))) (q (q (w 0x1f5618282d50b6e 0x28b249fc24b1679 0x943e18873152a 0x11c41da47c39056) (w 0x246c41a494382c6 0x250e18889429237 0x24761a3891d1041 0xffc21780ad03b5)) (q (w 0xb8444c895d0cd2 0xed43ff871b05aa 0x16dc249899d044a 0x1c3a056c5a70b3a) (w 0x166c170823b02b2 0x9e42bd852e82b3 0x248c48185290a32 0x20f438d871909ce)))) (q (q (q (w 0x20d40b7850b0006 0x89601288331056 0x1c3413cc71b108d 0x20cc48d8a7a885f) (w 0xb3c03a82108a17 0x25cc27d877514b6 0x214054852f03ca 0xddc38e81730496)) (q (w 0xf6c1f584e70f12 0x1c6c44584cf107a 0x16a43e188290a16 0x167441587fd0af6) (w 0x119c01285b71066 0x246c11284710fbe 0x1d641a88310f46 0xb9c19980610721))) (q (q (w 0x20a41c787850efa 0x20d40b7882d1072 0x79601285b71056 0x1e1416a86cd0ca9) (w 0x4d444c85f7029a 0x1c41a8895107c6 0x139c294851909c6 0x20e4403835d107a)) (q (w 0x1674415816f105a 0x89401285b71066 0x1d441a87a31236 0x20f203ac8311082) (w 0x20cc03a83c7100e 0x5bc41880251236 0x1d641588350f46 0x9448d88071065))))))))) (q (q (q (q (q (q (q (q (w 0x896415883502de 0x20ac0128647020d 0x142a1bbc833106a 0xc1da871b0af6) (w 0x246c415883502de 0x191e01285b71066 0x240c1a1857b15e9 0x1b34199850b149e)) (q (w 0x20e4392871b0e32 0x20cc48d882b105a 0x16ca285c0250b6e 0x16ce3fe89ab1532) (w 0x146425f866703c9 0x133c1ed85b3097f 0x11b423487df0a16 0xbfc323846708e2))) (q (q (w 0x164c415883502de 0xddc420883309ce 0x15a22d9c0250b36 0xfac3c4893f097e) (w 0x142c16684cf07b6 0x11c423684690fbe 0x191c167887308ce 0x20d40b787fd029a)) (q (w 0x139c2c985951056 0xddc42088331236 0x12fe2c680250b36 0x119c1ed88030ff1) (w 0x1304038842912a2 0x3f45ab84e30042 0xc2c18888290fbe 0x20d40b785b3097e)))) (q (q (q (w 0x139c2c985951056 0xddc42088331236 0x2c3a25fc0250b36 0xc4441487df01fa) (w 0x14442b245b38616 0x46c0a387e7119a 0x16c53380bb0262 0x7b404280a9014a)) (q (w 0x84c5b48795127e 0xf6c1f589450f12 0x142c16684cf108e 0x11c423684690fbe) (w 0x21cc16a82e108ce 0x16cc0a68647059e 0x5bc41688390ffa 0x164c2ca882b106a))) (q (q (w 0x2104419891b09ce 0x1634012859b06ee 0x198436589f2814b 0x20a40f280610436) (w 0x20ac41a816f105a 0x3f420786668153 0x211c1c889450152 0x11b423487df0a16)) (q (w 0xb54170846708e2 0x29417f814d0c8e 0x20b441c84bf0b5e 0x1654415883502de) (w 0x2104419891b0b26 0x2814012859b06ee 0x1d40eb883d1066 0x157a03ac7a31062))))) (q (q (q (q (w 0x163c10486670732 0x14bc4ae81f0814b 0x112c2d385b7085e 0x51c1fe8598828f) (w 0x5340f782d5014a 0xab417f8a990642 0x166c2e880fd0556 0x9e2052c44b0be2)) (q (w 0x196c03041478666 0x2940548829149e 0x119c23684690722 0x250c3ef8147015a) (w 0x20e43fe844b140a 0x1e8c0b78831105a 0x16dc0ca882b106a 0x1d441b85a7004a))) (q (q (w 0xdb428440619066 0x299c1ed8aa50faa 0x13542cd807112a2 0x2b423684690722) (w 0x169c4a1816f028e 0x20cc41e8a050b6e 0x16c42d7891b044a 0x94416883900c2)) (q (w 0x20c441588350f46 0x281a030c075106e 0x3c2052c3dd06d6 0x27dc53380ab06da) (w 0x19241448b230c5a 0xad41738a3700e2 0x20e406b87070e06 0x1e8c0b78025105a)))) (q (q (q (w 0x25ba054c82b106a 0xdb45528a6706fe 0x28dc38f80028157 0x2ac32489f708ee) (w 0x2a41c8868f0e2a 0x20cc5028147014a 0x5bc41688391236 0x166c41588350f46)) (q (w 0x20dc41884d5004a 0x118c297400380ea 0x32c4918979146e 0x192c32d86590cbe) (w 0x2a626a849b0c5a 0x1bf416086870bb1 0x1cdc48981490e0e 0x69407180e90196))) (q (q (w 0x20a40548a670b56 0x19241a887df000a 0x28140a380a500e2 0x2104001891b1066) (w 0x5bc416883900c2 0x166c41588350f46 0x20c426a849b004a 0x124a001c075106e)) (q (w 0x28dc38d89f711ea 0x11a030c7031246 0x1cdc2bd836d0082 0x2a406f80610a5e) (w 0x51c0b784d5014a 0x20e448d8833140a 0x20d43d1816f105a 0x20c4012859b1056)))))) (q (q (q (q (q (w 0xc2cb8075106e 0x96042829e8007 0xe2436f83bd06e1 0x1060818aa5070a) (w 0x247a030c06b1731 0x186030806b06d2 0x125203ac2350d19 0x195c29740a987ba)) (q (w 0xa5c04c84ba8157 0x2662c483fd0b0a 0x12d2056c0690711 0xf4c02941038732) (w 0x5d60ba842880a7 0x8420ebc44d1155 0x5940bb41e5830a 0x28542a84177949a))) (q (q (w 0x11e408141f18702 0x268c1b2849e8207 0x1b434a420984a6 0x86e066879e8423) (w 0x7d415282bb0421 0xdf400d81cd09d6 0x135c25481c91422 0x69412985a7031a)) (q (w 0x94c1be89ec8037 0x7d64cc83b88393 0x268c21d85891119 0x294432d89570ec6) (w 0xcec1e24211819a 0x3fc07b8014844b 0xc33189ca81ef 0x112c22987cc84f3)))) (q (q (q (w 0x99413c8960853f 0x1c40af8b868557 0xb0634e87a48577 0x2c9a166c9e90825) (w 0x22a219dc30f151a 0xd963dc88d10d3a 0x18921bbc65d12a5 0x13c21bec4fd09be)) (q (w 0x4d418f437f86d2 0x196c21d8b62863f 0xe662d0810f14ce 0x60c00180011099) (w 0xf163d2884b1092 0xdf21a9c4e106a5 0xb8434943d38896 0x103e0c2870485c3))) (q (q (w 0x239c03f8a970176 0x78203fc35d0b42 0x292c07c89b705fa 0x78612e82b30b96) (w 0xbf60c18aff10bd 0xbf617e8aff10c1 0x10be430818310bd 0x1164063816514cd)) (q (w 0x5407c8a4a88a7 0xadc513895500ca 0x5612e82b301ea 0x1963dc80011169) (w 0x1cb42258697025d 0xade35089730d3e 0x22a444d81830f71 0x2a02032c0650006))))) (q (q (q (q (w 0x19dc0e8445989f6 0x19fc5508343032e 0x90c270818d0d8a 0x12a606187ae88ef) (w 0x1eb225ac0d10f5d 0x13840e384bb86ba 0xee45c644bf8486 0xcc3de88990a46)) (q (w 0x133e3d484fb09fe 0x2a3426784bb095d 0x1ebc25f82cf05b2 0x168c3d4862712e2) (w 0x12d42548243031a 0x1eba25fc6210f76 0x18c4ed44bb8976 0x90c0c684e10f5a))) (q (q (w 0x239c25f84bb099f 0xc11584b108ee 0xf1403287a70566 0x13cc10e81ac89d7) (w 0x1df210ec2430662 0x2a9c3d6843b072a 0xcc10987bd0266 0x8741678337151a)) (q (w 0x12c431380d50cf6 0x6343d4822b01ea 0x12d425480bb09c2 0xc03286210f76) (w 0x200458481690566 0x1e9c27581710f0e 0x15fc2bc8587078a 0x87c5ac863c81ab)))) (q (q (q (w 0x1d440cb81d1035a 0x12b439888e70d0e 0x133c31380d50cf6 0x168c3d484b10976) (w 0x12a412184e1031a 0xacc0018065096a 0xf143d384eb02e2 0xdcc240842881ab)) (q (w 0x164c2a081331386 0xfa431e41ad8b2a 0x65c0e88a750076 0x1cc447386870ea2) (w 0x35427d84bb095e 0x12a425a84eb02e2 0x90c270818d0b46 0xacc00187a700ca))) (q (q (w 0x23645be403b878a 0x1ebc06ac4e10f5a 0x1943d382430076 0xee1e282b30006) (w 0x189c4b883b9142d 0x227c15883d100be 0x13840c682431122 0xf420e8c16f12da)) (q (w 0xcc12b81d100e2 0x268c04e84fb09fe 0x255c473881d059e 0x634270847712da) (w 0xf1415980030962 0xec0b780650456 0x11fc29d86048427 0xacc2178002843b))))))) (q (q (q (q (q (q (w 0x254a10fc03b078a 0x9a425281170d92 0x90c0b783e900e2 0x22b4448811789c2) (w 0x8743f04331819a 0x214449b85eb08be 0x334198860f0b86 0xacc00180f50426)) (q (w 0xec10f8065078a 0xb3c27d80328427 0x138423b896d103a 0xcc60c187ca843b) (w 0xbf619882db05f9 0x9e417e80970f99 0x19410f816f0426 0xec1e282b30006))) (q (q (w 0x84e310889c812f 0x10bc109818316e9 0xacc00180650427 0xee1e280970076) (w 0x58c23889291381 0x18c47384be812f 0x2dec23b80d5043f 0x1ef430084710006)) (q (w 0x2c9409d822b0962 0x1eb41f487af06ba 0x58c0328243078a 0xb3c08842fd8f4e) (w 0xa3c0018477038e 0x1e9c121816305fa 0x2c9411580f50962 0x1943d687af06ba)))) (q (q (q (w 0xdfc1e942fd878a 0xbf43dd817f0142 0x28603287af0f5a 0xd1c1e9835d0119) (w 0x166c27e844b0f5a 0x12fa046c4e10f5e 0x87c4ed417f80c6 0x90c0b1847701aa)) (q (w 0x138411584b10f4e 0x1943d687af06ba 0x16044a1421f831a 0x11c455887a70af6) (w 0xa3c58887bd089a 0xfa43d7821f0006 0x3fc04687bb0f5a 0x1941e280f50142))) (q (q (w 0xd7420d40a18076 0x2c2405d87af0b42 0xfa40be87a70f36 0x1e743d680fd002a) (w 0x3540bf89da802b 0x1eb40c684e106ba 0x11dc47387af0486 0xc11584b10f4e)) (q (w 0xf14032803b002a 0xe5441740ff8142 0x2ec09981ad0876 0x1e1c3d7835d01aa) (w 0x1eec07f8b0902e2 0x3d43d382430c42 0x54001818d09c2 0x1eb415781df00ca))))) (q (q (q (q (w 0xf14050879d01fa 0x26b44d140158076 0x197c08b810e8077 0x40b784a50006) (w 0x2860388861115a 0x74206ac0010005 0x255c27f89a104ae 0x33423b821d103a)) (q (w 0x5bc0018213031a 0x8ac42f88710002 0x45e0c180d481ff 0x5403284b101fe) (w 0x214449c40ff964a 0x1f3430785c30eb6 0x2b7410986870e3e 0x28400185c1094a))) (q (q (w 0x5bc12183e900e2 0x3fc43088910002 0x1941e280f5164a 0x5843f44015802a) (w 0x13ca07fc1830422 0x4ce12a82d1060a 0x5fe52085850d55 0x5da0d6c39515a9)) (q (w 0x37c17f87b11552 0x1f3c1138a330486 0x25541fb82ef10c6 0x5de450825d01ea) (w 0x1f3c43181650e81 0x292c05d87b11036 0x9740bb80f7093a 0xf9405e41779126)))) (q (q (q (w 0x13841a9807f07be 0x218c3d884fd06ba 0x224c4508177116e 0x1ec203fc8b110f2) (w 0xc0bbc8930306 0x1941e288a100fe 0x60c4494065802a 0x1ec4108c8a100ff)) (q (w 0x19415980030427 0x1e4a00ac3c5002a 0x13340df8557014e 0x6c40f08049009e) (w 0x1d7c02b87b10622 0x2a7c05d80b30fda 0x1f1c12e8815093a 0x218c15989111172))) (q (q (w 0x84c00184e70d5e 0x1fb2024c015109a 0x21dc188804f81fa 0x2282032c16501be) (w 0x1f3c3d88065018e 0xb3c43189111172 0x6bc0f540658566 0x1244aa8065144e)) (q (w 0x21341098003102a 0x5943364049802a 0xb3c3d887cf1142 0x19ba053c95501b6) (w 0x1ec43e788a102ca 0xbfc053875f01b2 0xacc46e817d1496 0x2d52053c86304ba)))))) (q (q (q (q (q (w 0x1274059875f00ae 0x19202bc25d102a 0x25541018a33144e 0x29c024855900ae) (w 0x244445b88b90b36 0xacc12e86af0f8e 0x205442682130006 0x1e9a024c01509ce)) (q (w 0x60c3de4057885e 0x14c45234065913e 0x60c3f440a7878e 0x1dc439584348167) (w 0x45e08b87a482fb 0x18c51b86db05d5 0xeac381846d0772 0x166c2a184111562))) (q (q (w 0x112c2db835d09c6 0x12408b884a8363 0x1f1409a41179092 0x13d419d830f0bfe) (w 0x22aa0f0c07102de 0x80e3dd81eb8306 0x8c4167856d0f39 0x250c3ce421d8bd6)) (q (w 0x14bc5b4857b0b02 0x1e1c10e843b1386 0x1cbc4e689731492 0x290421a80bb152a) (w 0x138c001858d0932 0x6340bf421d86ba 0x2b7a0bfc35d09c6 0x14cc0bf8a951386)))) (q (q (q (w 0x19410e852916f2 0x1240c187a11016 0x45c357800300ae 0x1f8210ec01509ce) (w 0x1faa10fc45f08c2 0xb3c213856d0a82 0x14d42ca8b13099a 0x204458d8adf16f2)) (q (w 0x10a413086848463 0x164c0cd82a30536 0x14cc1b98529099a 0x1f34118843b043e) (w 0x5bc03888ad15ba 0x87440887af1016 0x131402b80490406 0x139c08b86af0006))) (q (q (w 0x2534472421d802a 0x18c42b68311059e 0x119c24083cd0166 0x6bc15185930852) (w 0x14cc1b9852b0a52 0x1eb40b780cd0b4a 0x2244406880b00ca 0x1abc00184c500ae)) (q (w 0x12400a84e7022e 0x162458a8724835f 0x8c62d281db0926 0x143c2f488cd15c1) (w 0x164c333802104c6 0x54273858d0b2a 0x98608b80fd0092 0x33c33089730449))))) (q (q (q (q (w 0xbc413587cb0d42 0x33e06685a5059e 0xec40df85490f1d 0x17142c88ad905fe) (w 0x98c28780cf0bd2 0x5bc21d818d101a 0x15aa067c0fd019a 0x163c1fe8ad90a1a)) (q (w 0x33c010866711fa 0x11c43f4826116f2 0x8ac21d823108ce 0x6343d6816f019a) (w 0x2244406880b00ca 0x45c357800300ae 0x6bc024801509ce 0x3c44b980b0819f))) (q (q (w 0xaac01c80670d42 0x2b742268b711416 0x169443887cb05b6 0x6340b78891019a) (w 0x15b42a087e8835f 0x2c4c26682cf084e 0x2b7c5bc85350b2a 0x19406781af1636)) (q (w 0x224444e87ad1016 0x12402b821d101a 0x5427386af0006 0x9241d940cf822e) (w 0x11bc0ee41af83be 0x21740f089450bfe 0x16b4227843f042a 0x9d451b86cb0e4a)))) (q (q (q (w 0x19841738957024e 0xb742cf865b0cbe 0x138c03884f502de 0xa6c21289a4824f) (w 0x7720dfc07109c6 0xd140f08217058a 0x243436485ad10ba 0x1a1413a8957139a)) (q (w 0x49c31681bf0cfe 0x13d451e80bf0192 0x22440c684e300e2 0xb7434e816f10ea) (w 0x167c02484b100ae 0x45c3578003019e 0x776115801509ce 0x160c2c3817d0bb5))) (q (q (w 0x138c1ae82b709d2 0x63422582dd0f5a 0x1240ee87af0f4e 0x1abc00180cf0b3e) (w 0x33e00a84e7022e 0x1e9c024805701a9 0x77634e80d482fb 0x1dc4136892d0681)) (q (w 0xb740c685db056e 0x138c2ce844b0006 0x2ec20784ac83bf 0x1cac29785e50b0a) (w 0x7e42ed8771125a 0x77c159825d0fe6 0x112c08b84e303ba 0x5f41ae859d0092)))))))) (q (q (q (q (q (q (w 0x7743d641178b6e 0x45e0be8049022e 0x203c0df41df9122 0x63432d867f0dc6) (w 0x243436481e083f3 0x6fc3428275139a 0x239c2d6809d024e 0x2fc06481f912ae)) (q (w 0x5bc271818d147a 0xc16e859f00e2 0x5f411584b10002 0x77c08b87af0092) (w 0x40f58002813b 0x33c30a889d0f76 0x604e8049002a 0x1242a281dd03b1))) (q (q (w 0x184c00087bd10de 0x44568015019e 0x600a80cf0c26 0x18ba00ac243075d) (w 0x1ac48c404994ee 0x113447b89510802 0x2761f4864102d2 0x1ef445c806501a9)) (q (w 0xc0449240cf915a 0x44c2dd82c2822f 0x5f62ce824e8227 0x233a0dfc3090de1) (w 0x187404141d989be 0x1d3c481838e8107 0x77e39d854d0afe 0x16f4291852112c9)))) (q (q (q (w 0x24bc2fd81ff0afe 0x239c36189030c82 0xd7431441e18d8a 0x94c46341eb89fa) (w 0x26d411a84f283f3 0x17dc21583ad0792 0x88420e42158e12 0x148c29081f7128a)) (q (w 0x17ec2b7857f0b7a 0x16a432081ff0bf2 0x2bb410a840683ef 0x7e43bb878514b6) (w 0x94c32085a90b6e 0x2cb20fcc59f05ba 0x5e436041ff84a6 0x270c49d83bb00c6))) (q (q (w 0x5fc1ca8a950dc6 0x13943208265031a 0x250a0bcc43b06ba 0x63420442158b6e) (w 0x14f4067421784a6 0x1ec400082ff0616 0x1ec210ec4e70f4e 0x1eba046c7b9011a)) (q (w 0xc3c27642218896 0x100450e4225968e 0x6c4031806b06e2 0x89424583890702) (w 0x237c2fb8b5b156a 0x138c32085a90b6e 0x1ae3be86e306ba 0x119c24186fb0f39))))) (q (q (q (q (w 0x1ac0d8c0cf020e 0x43d384b10e36 0x8843da821d0a8a 0x33a035c7b1011a) (w 0xf1c344890d0e46 0xa4c2ca864d0d5a 0x1004409828501a6 0xb8c05d85890af6)) (q (w 0x1c3c0c28023059e 0x14bc06b85d315e6 0xe542ad83330bca 0x1ac49188e711e2) (w 0x432084e306ba 0x9942cd821d0f4e 0x1ec404682210f6a 0x138c0e7406b8f5a))) (q (q (w 0x96c07780390f5a 0xee414982910ca6 0x13b42838235033a 0x17dc5ad85d70e1e) (w 0x16a42db88e111be 0x151400086410962 0x240c47587b5043a 0x2bcc36389dd0d86)) (q (w 0x1e9c2cd86c511e2 0x6c43d8808d0442 0x1e9c03586cb121a 0x1ebc3d8808d0442) (w 0xa2415a89108073 0x33a035c08d0002 0xe4001806b03f2 0x1e9c2e880010962)))) (q (q (q (w 0xe6046821d0a8a 0xd0c362895703fd 0x21a2035c30902c6 0x276c06180d115f2) (w 0x94c0c6817f09e6 0x23618585a90c82 0x232069c60f0419 0x1d4453a408d86ba)) (q (w 0x676019811109f6 0x11b41dc86db0d81 0x1b1c0f084ff138a 0x138c320833d143e) (w 0xfa4121835d0b42 0x12240ec41b18616 0x1b0437586e30d9a 0xd7423683b90db6))) (q (q (w 0x126437741e18486 0x27143aa81f10cae 0x1dfc3c0819b141a 0xae44ea87850efa) (w 0x148435c82590b7e 0x13fc0f089b10a46 0xc2d086410a02 0x16a4271835d013a)) (q (w 0xfa412180970616 0x1c420d8c4b10362 0x7644e285d50892 0x1d443a985211246) (w 0x12c40d88a7503be 0xd742d084e30c82 0x129a0d8c3e90006 0x146447385290932)))))) (q (q (q (q (q (w 0x453a81df0ea2 0x1e9c1ae85a109c6 0x7663d687b107d2 0x163c1b9848102e9) (w 0x17bc2f489c30b1a 0x16bc2d881d909f6 0x1ed404e879b0512 0x67406780970f3a)) (q (w 0x1eec27187af06ba 0x1eb41f482430072 0xbdc3d887a70002 0x1ebc1ae809d0f36) (w 0x1eb43d884e30f4e 0xe43dd80010f6a 0xbdc0ce80cf0362 0x1e9c1f4809d0f36))) (q (q (w 0x1ec427187b50002 0x1eec3d787ad06ba 0x1e1a04ec0030072 0x1e743628b690782) (w 0x16a415089430112 0x14dc26580cf0876 0x138c3d3800106e6 0x1eb43d7835d0f62)) (q (w 0xe43dd861509ce 0xc3c169894482eb 0x2c2435f82df108e 0x14a458989c30f36) (w 0xa8439185f70a32 0x1eb427187b50c82 0x1eec30a84e70f5e 0x1c6c36281750072)))) (q (q (q (w 0x42d4877d12fa 0x6c63d8821d0f4e 0x132c2f580210991 0x139c3be81b10876) (w 0xe43dd8615043a 0x863d880010b52 0x10ec24c8aad159d 0x1e844738089094e)) (q (w 0xd742d087b109c6 0x139c00187ad0f5e 0x1eec04e87b90c2a 0x11e442241b18072) (w 0x840678937020e 0xe43dd87b102ea 0xbdc35f879a8043 0x6c43628021059e))) (q (q (w 0x87400187b10f4e 0xe43dd809d0f72 0x179c1d883f88043 0x158c295858d0492) (w 0x14d411185290ac2 0x2aa083c61509ce 0x248c4e2890d0592 0x1e0c584839f141a)) (q (w 0x21143c2877d0efe 0x14cc0f785f71386 0x250c29481ed0a32 0x16d42e285c70b52) (w 0x17a421d80cf0b1a 0x41c1778acf0066 0x87430a802109f6 0xc04e87b909ce))))) (q (q (q (q (w 0x43d387a10c82 0xd743d884e30f6a 0xe43dd87af0f5a 0x120c035879c8043) (w 0x33c307819d041a 0x90c1f48179011a 0x99415a87c70f72 0x12c43d7835d0042)) (q (w 0x1e9c3d087b10512 0xe43dd87b50002 0x552010c7ad09c6 0x1862019c091065a) (w 0xe60198131010a 0xc2035c14914ed 0x220415c4031801e 0x2aec4ad8165107e))) (q (q (w 0x1d443be883b13e6 0x190436286a70cfe 0xc2c12180710b52 0x20ec44081f6811b) (w 0x273436689030eb2 0x90c32086eb0dc2 0x161c4ea409d8616 0x129c2de842b0346)) (q (w 0x27dc2a3863b057e 0x1904063809d1186 0x239c18585a106ba 0x116a055c521011a) (w 0x105c2f183ff0daa 0xd7432085210156 0x23447389230b42 0x40450682948157)))) (q (q (q (w 0x2e343c280cb0182 0xffc21585f71462 0x1c42d486410b7a 0x18ec46140c18616) (w 0x2344738641013a 0x40606385e2813b 0x248c05580c1013a 0x22d44318243011a)) (q (w 0x23645088b11126 0x27dc0d183df057d 0x28dc085895b1186 0x1c1c38182e70d0e) (w 0x90c038835d0c82 0xc60098030813b 0x43431a8041021d 0x1c4320865b0dc6))) (q (w 0x174c3c680488083 0x239c47881eb0346 0xe4435880bd154a 0xd4c06b83e507be) (w 0x13f404e854f0486 0x22d4431835d09c2 0x190425888a11162 0x498b36))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1892406),(1,1474612),(2,1148519072331612319),(4,119860593524869),(5,122604002902046),(7,119860593524871),(9,119860593524883),(10,1657393389933281345),(11,19647073881740212246355976),(13,314471832959789992531066265625),(16,1892376),(18,72845455256526777952116878),(19,124809469542550),(20,7674638256168252850309),(21,10367601624420723245078),(23,631422264494694302494345109649),(24,131956026753228),(25,77077212143019243320066193),(26,38386863053417298511839264),(28,347124904149781452896249896242654462771345),(29,1955580069388444925960),(30,812187197062890231090842771524),(31,2693463346434713788438),(32,8437739917478010930924970016243737),(35,35667112036712005090197529),(36,594281038935183680913899986966),(39,100615448166430),(41,15436669071),(43,524341),(46,15237582613718174720038),(48,7221349997035058222442492535054341),(50,139646433140789),(53,17613995112394178262737888533689835526),(58,14610298723676486770732),(59,38385793097212930845515784),(60,1842008532686258180),(61,1207024624592855044),(62,31434469602903615296684049),(63,52782262820889),(65,30830486412040401280090116),(67,72845344589573134576918664),(68,15385071003414301417540),(69,309521886338974364513270726688),(70,4868092779126917178577945480323097),(74,113260906021007),(75,4685909887870908629023),(76,7261870228031391836187859733635110),(77,693302039339838796809118097416),(78,56660635490139610637317243248058769430),(80,9371454949534296776729),(82,257522661590296898781246423072),(83,1153061708514517182),(84,12986944728737727979552),(86,99135754491495030840303621),(88,102762974726246477106176019),(89,711615473925734425),(90,292173496603584993958035767328),(91,62870636653085369849487502),(92,99516473909395),(103,2080894),(105,1148557008100360354),(106,6509985817),(107,1531292598890307657),(110,9297978721614351212598),(120,19949268407121976427069444),(122,1966243),(123,131953677492356),(127,5192923303951113265390675929800726),(128,32039670495078714370662425),(129,1153061708447400155),(130,67128407373934418065678652638176313366),(136,126039925673816750132207684),(137,562193327975765808330108961174509393772562),(139,37783285587324972227100694),(140,56826413324834500674486412),(142,10330415389651463372805),(143,13245293703768039637030),(145,15237582630764162039870),(147,382498151756744572663377080398741665775641),(148,11437512807084491972630),(150,4888607949871400943553112620277895),(151,13134550208724221894692),(153,571992890763812912),(154,122408425186410819356295234),(155,126035128903311657187844116),(156,17614096554156082120668585983861948447),(159,1711436585126076507),(162,1139543210634682525),(163,4612122914325655003168),(164,14942245541958624911366),(165,77380661380303426583543967),(166,314474553190408538990710325280),(168,72845418376549429549342860),(169,549700692145365843257385468049),(172,563017027993051168),(182,12986944728737324933137),(187,6443147317),(189,1589840494832894014),(190,37783433282889047305953340),(191,46734143561748),(192,10330559527381406785558),(193,46734143561753),(201,1387137825643855877),(202,1884387),(203,1333127616471146534),(204,11544076420),(207,5192928280800835009900675947815069),(213,292184981804677181808480296967),(214,257520848090887015694231740452),(215,77380550699847784445894801),(217,100067236438150),(218,126455515504774),(222,1589827846287966216),(223,292173496529775496914872295446),(225,29319919527907518889558048),(227,31434580359941347726458912),(228,463904850171043865),(232,2832348465457475929230860265349313456567910418),(234,31132238211059700178616342),(235,1134975282328608797),(237,287231409033736142291944603668),(238,563003285440045081),(241,4685981958109330333749),(242,8707709976289488240677),(243,2341921085449179524859513423507037690847414703379729416258),(244,8458398706495535807925574695297049),(250,21103644608692608973194863281422131204),(256,1080995317645164735),(257,138546787196981),(259,828761849185280148),(260,463917494554763284),(261,9408978989464948220066),(262,9445881522747390787746),(263,77380661434356521609445582),(264,6442885145),(265,786485),(266,38388006990260992203038751),(267,4611978786491718869024),(269,4612122914324513988633),(271,1139532215585316948),(275,828762948898250902),(276,1148550411097399477),(277,107),(278,12986944720490987782175),(279,131957436235919),(284,15089945617330784911409),(286,1783487581959700529),(290,34154847844941710762385428),(291,1153061709319610556),(294,10920940906132697022489),(307,314473646569911886701293961248),(308,1072087508490764745174103007240),(309,1387141674136010772),(311,11363757332347545362452),(313,19275672069133640936976286897315938316),(314,3481897),(315,102762974748764479068676169),(316,98966515687445),(317,15385147558010427047996),(318,34155733401264833905762324),(325,72845344585069535083765900),(326,1148557009375060127),(328,1396149973036613654),(332,287231407963658335234835030038),(334,227056533954615),(335,85770296369245),(338,11437553347727475515439),(339,139102919057565),(344,3837305599690339983365),(349,257513593465923043311424364569),(350,38387564200849226951163935),(352,55010736915379952298672181),(354,2150098845719631791801134525636612),(355,628940642055373859503874424974),(356,871608923411475773052359835680),(357,138546787295301),(358,1481734860644581396),(368,123617277219031559224901678),(371,3547417),(372,37783101295546062552506416),(375,1139514621721690274),(376,1139514621251829917),(381,860291444757594268),(387,1441187618577834016),(391,1441221704109383712),(394,14093884494344268242975),(395,7261974183562103984810181383544864),(396,34155733495842075348271136),(397,309054892208587514135781786254548807814835743595495490),(398,14093884489946221633567),(399,435582533445409076593525453312685498605600),(401,77380661380303427321823394),(402,1148522919883980959),(404,314473646274736963220564008998),(407,111225344864159682557124625),(408,702608274670977049),(409,229256563695693),(413,122113314269300151913193504),(419,114852565035854139520360521),(424,563000535318634528),(425,34156139283683149139681305),(426,124804368744580),(427,28320028682343656479883812105629388600673973616644),(429,7221409363750337711636423058726944),(434,9298239938639344181301),(435,11953868503918762827780),(439,1468216364308684806),(443,240180014953544966570481205268),(444,126457864577158),(446,4612194975768520573001),(449,12101573072442572193800),(453,3456759802610970293228846808983953707041439748),(454,7261914762440218286556985017573444),(455,14093884496544365289527),(456,15053020595190753755202),(457,121510666297500),(458,15385052982418252308516),(459,12987070831176427577376),(460,42540427780243921784404803203308355592),(461,4280131070488912199725),(462,11806425167262682431513),(464,18740379517029239962648584),(465,2515281262251981731508037960089628),(467,257520848017045989606123896840),(474,314473646569853338256736239648),(475,572019281995890755),(476,119688342092277903713206338),(481,2150158271677700482952799449350159),(482,1490998),(483,140203907670242),(485,12986944727638283509791),(490,77380661434356521609183406),(491,9408771827179080376470),(502,572017632728301623),(503,11806488200064138469401),(504,2271892347914856037618094694744080),(507,9334881264245931221125),(509,15385052978569156001812),(513,10920940922624566042631),(516,37781330218939061262123040),(517,12415590453),(521,1531274456545656852),(524,19275672131039408277628379748389519372),(527,31434469665954010549592072),(528,10920936402533539414041),(537,279803768724151286813908172808),(539,279807698175895011507852148768),(540,139103389311154),(544,12987079838376621506589),(552,12986944719391476154397),(553,37782068115730203068801032),(556,8744265658172917022740),(561,267917366081851534907446259885672749303423917843750916),(562,287231408959917638050331754516),(570,262472306053458110236139733022),(591,463908148571684884),(592,12986944727088862855199),(593,9408979020800895238303),(597,4685896367176019271718),(603,108203214796074646000910383),(604,62870636653085369849487496),(606,1333105625433161753),(613,633901773564580931693564182716),(631,7181082649),(634,309516445471616158100183261192),(635,2150098843603716468584700197396484),(636,1711437685778686044),(642,309519165997544756919495245870),(650,841892318282227916377462054932),(651,1445708812874547232),(660,1071984270166999137),(661,1085495069048955046),(662,13503584177088541343790),(663,1531274456545771593),(667,140204713058511),(671,1148555357825917087),(677,52896666541324006669254792),(679,2535581006945007794014798410358804),(682,702614322790277145),(686,11363577185613537116185),(687,126457663250599),(691,77380144857966262831538351),(694,4685909879624235917343),(696,450660652856521586483122995334),(697,140204713033950),(702,141295566585940),(709,1153060607526084765),(712,1130507972356915350),(726,11363757363134139375652),(741,104465887043719),(742,12544200348022356549657),(743,105015844151461),(746,12544308441011691626564),(750,1711436585126035516),(751,307042983687519092713074475045),(752,4237577169922017619586524747367021285474795552),(754,1531274456545697812),(762,14093884496543895789647),(765,1720444884026638398),(766,13134604260167631298596),(767,479138343962291102634094280808997119688736),(773,633902378027481726859080810630),(774,5172633491494854327299237135769750),(779,3547445),(780,77075699505508196780597405),(781,287229897544375165541547163668),(782,1769950938648330244),(783,29319845686888028522807328),(785,4353927053982870929446),(787,1823994134176776196),(789,2531609),(790,1261048029985841174),(791,279796514062347898619959648278),(793,1769972931565568044),(794,1261038134381191175),(795,3449113),(796,2629913),(799,3252489),(800,67),(802,1878069770197835849),(805,27808430103891370167156756),(807,122604002738206),(816,3514649),(819,999914579286220959),(821,3350811),(824,3514653),(825,3383583),(826,3547423),(828,1261043631469527057),(832,1711436586065731676),(833,19647332181193240051105812),(835,3547433),(837,14499618272979467206722),(838,1783483730447679532),(840,1153061709319880894),(841,1842030525603495980),(845,462804790350083580810447959706241715421214),(846,4612122914324849532953),(849,130879428364516222004813877),(850,29319919473868719394070550),(852,12544308438262509764659),(853,31435207625805445562925076),(855,140753059111093),(856,14942340130748496445506),(857,11363577191111229612061),(858,9445881516149314142367),(859,20771337599839837449923814539034837038),(860,307041168527758110209454997532),(861,1148557009375166637),(870,3547457),(871,14020088509750731038780),(872,9445872508950931742893),(873,107598678099291036239634500),(877,3252551),(878,279808000370424893023302664236),(882,14647043593583743614985),(883,38385793065683884760547336),(884,262474421489152474352848510994),(886,122060489146518),(889,3318109),(890,80273342496840),(891,80273342496852),(892,1603338648525905925),(895,14647012049144898576388),(896,103366375415972),(898,100617461989524),(900,14093884498192558989367),(901,124826276857169123924820030),(903,14020088513050674995245),(905,1607847193740804128),(907,34154552751076427933335560),(910,67102135271651103913255057),(912,314474552304843223513463832608),(913,12987079838376689000521),(916,29319845686869884097691656),(918,3481957),(921,11806353092075787255839),(924,13577375657532561612848),(925,287236245327382479207821606980),(927,13577312602188096593959),(929,462803294968578417748619403378311259373574),(930,17614238573113873849913672600012554271),(932,13245271212161739063376),(933,999914579889930375),(934,1153060607593439420),(938,3481969),(939,80273342496792),(942,126455515504783),(943,80273342496864),(944,7748667831708851914846762539794462),(945,126039962567322489737093140),(946,12987079838376688607257),(947,1711436585126027349),(948,8194856082978444128292546094989318),(950,1661885440325894152),(951,828761849185075337),(953,27038962371686821293166592533994842006450465718276),(956,314470926191642825358326612016),(957,11437512784544772055078),(965,11806488200064943775769),(972,13577312605488242360385),(981,309520675531379683284700364822),(987,1333122668668755976),(991,5829873724570430832665),(992,38387453493361538668937248),(995,139104396042424),(996,11806479192865823432736),(1006,841834289400133021864336588820),(1008,119860593524820),(1010,12986944727637813633041),(1018,29319919527911914922516500),(1021,9445872508950931800237),(1024,86867928686625),(1026,114852565098911131306205244),(1028,3837215521100253003793),(1031,22012305475),(1033,262463237744594294381683556356),(1035,3791284592382797209911210434748780131790299142),(1036,17114095718),(1038,1878060425221152788),(1039,2292184663456931848695686485114911),(1040,13134568226422474317897),(1041,15385052988465566335053),(1042,15385147558008279416877),(1043,4685936912217451978805),(1058,119860593524760),(1065,14093884498193834369118),(1066,77380661434346622716108958),(1068,572019281995767863),(1070,96718677692073663508422681),(1083,19647332235236435579551764),(1085,287234733948701967999796805652),(1087,279805884528888644087987830792),(1089,1445712658212110372),(1091,51511398377854841122684939789886758933),(1093,106389641527147772022104089),(1095,1153061709319233599),(1107,2150145887743429941191823212060678),(1113,3925104038989091344091778979019548262719127584),(1118,108203399286036679835312166),(1121,1477227412391010329),(1125,12544200348022356475909),(1131,15089733919009360986118),(1133,46525129998359798981596954182851747865),(1135,14093884498194169839678),(1137,940937193163764747767149928516),(1139,3416421),(1140,35063018219430294399229988),(1141,3383607),(1142,4685981958111276548134),(1143,292179541232660548004851425302),(1144,3416445),(1145,14647097636781151133702),(1148,122059885166615),(1149,14093884496544566927422),(1151,12987016787981436035104),(1152,140204713017564),(1153,3383679),(1154,3137917),(1155,6896306499370610955911931900362758),(1156,2535603292889062664220725840937040),(1157,828762948898177174),(1158,3514721),(1159,19647258394216945212899348),(1161,32039670540121858879045636),(1162,140204712886460),(1163,1878069771070251085),(1166,37782916828108075242790985),(1168,4280108533249321762824),(1169,3416405),(1171,2892097),(1173,196819964190775),(1174,3449173),(1176,549700692145365843807275499662),(1177,115154538245347964873359430),(1178,2629943),(1179,140204712763580),(1181,99136086640987943144554504),(1182,123314344747336099095494722),(1183,1085469776657268881),(1184,195719982514229),(1185,38387896309796549945729055),(1186,262470492037476332793191841836),(1187,287221736446443471758726266900),(1191,1441256888481480736),(1195,3416373),(1196,9445872508949925167261),(1197,10920940906132697038873),(1198,314470321470415540720478142508),(1201,31435687254669858481405972),(1203,262474420603587145679784525828),(1204,9334881264245931221140),(1205,1724914395571945504),(1206,4169256927623043612692),(1207,287231408959917638049996210196),(1208,1787965337157812228),(1209,3514709),(1210,1134960438653132824),(1212,3383655),(1213,13577312602189103489072),(1214,14093884494344469831742),(1215,12987016787981905764384),(1216,1819512527466643500),(1217,1010196854899879905402200621122),(1219,1819512527936503857),(1221,2576175539735826751410799137669158),(1222,119996218156275477296439321),(1223,101708449873944),(1225,108203214782563847118676038),(1226,37480832969660160073408558),(1227,38385793119740276106379296),(1228,14647012062339038109700),(1229,2515281262251981731506388558430236),(1230,309521886338924840862301519904),(1231,262463237744553761983627837444),(1232,11363577184513824161817),(1233,169328347856916),(1235,72845455265533977341075592),(1239,13577366650333038247984),(1244,119860593524832),(1245,262470492295739760873408970758),(1249,1139532215585316888),(1250,3449161),(1251,122113314174702019078783005),(1252,108203214755541699262988295),(1254,3514697),(1255,1153061709319880926),(1256,104465887043734),(1257,85765463941141),(1258,38387896201690914952200230),(1259,103915929854108),(1260,12581147876616525348872),(1262,3449129),(1263,106390084249006641368277023),(1265,309521886338924839761984585760),(1269,13577884560991651110985),(1270,1396172513494884405),(1271,34155733401264833905868808),(1272,4612100396326712680468),(1273,11806488200064608370720),(1274,11437512784544503603238),(1275,1477220814650114073),(1276,11437445230550092865561),(1278,1873515038850056200),(1279,12544308438262509625364),(1280,11437553318590417354790),(1284,402913099930022056262184516357859901063172),(1285,1387144422915022868),(1286,3547447),(1289,14610298737421724516418),(1292,100067236438167),(1293,14020088509751603241019),(1296,846777897297813668),(1299,851279847053607069),(1300,279807698175895012607363776544),(1303,15089914069593136472110),(1304,1531270608053674004),(1306,2393604140929220610521119093817382),(1307,3481929),(1308,35063018228440243976405028),(1309,262474420603564631530274086916),(1310,18135842811238431282331656),(1311,2924825),(1313,2576128492272046993798198600974340),(1314,1080990362929848404),(1316,12101532540045925842961),(1320,10330559516384881221654),(1321,13208400242012188368934),(1324,9371774752393350267028),(1325,14020097521899197399100),(1326,6494006103054195196039),(1327,10470203527),(1328,1603338097897578549),(1330,1333122667527708677),(1331,27808430103891370167140360),(1332,119688268305299409180672066),(1335,1607802660835196936),(1337,1032498819066746064675529203780),(1339,14905446628856175190060),(1340,1153061708313157854),(1341,1878051627853299785),(1342,128452537793668148296753200),(1343,1603345246266908708),(1345,123314603042287727034376258),(1346,35666447917888307183476761),(1347,115758115495227372037423126),(1348,810734800049782805),(1350,14905446628856040955950),(1351,13134604255219493142564),(1352,1080962874132307989),(1353,12986944727639021322271),(1354,98966516178965),(1356,860288145685758111),(1357,815233455163146264),(1358,111225344837137533896097839),(1359,824246153117728864),(1360,1441214007528095776),(1361,1657456611449176112),(1362,15089819494548301324294),(1364,85768350113813),(1370,37783433336936090185506861),(1371,38387748641265069089865760),(1372,2535563671855448907461402672087084),(1373,11437512784544503373843),(1374,11879620740),(1375,12987079838376621940768),(1376,1153061709319487647),(1379,12101573072442572193799),(1380,19647332235236435579535368),(1381,1139511872942481555),(1382,2150098845719631841347876782391300),(1384,2150175606465360032561456377667590),(1385,1535786853540995092),(1388,119860593524808),(1390,292763114783580168),(1393,77078356138405333248000157),(1394,1391676063780495396),(1396,77380587498732848476881044),(1401,14020088509750529499195),(1403,1000352269977598010409617891360),(1405,307042983687519092713074475052),(1406,53331951362073),(1408,140202431004822),(1409,12544736293421719396420),(1410,16108011625),(1412,85768417058849),(1414,14905446628856040898589),(1418,238047824592916),(1419,1148557009375445182),(1420,10920940906133837873169),(1423,108203214755541699262603271),(1425,1261054627055607813),(1426,1966185),(1428,633902378470253114877692625053),(1431,1153061709319430303),(1432,1135029710100594718),(1434,13134604257418583793732),(1437,86441664311034065799340054),(1439,11806479192865621934111),(1441,12101532530700077023257),(1443,11806488233050628382752),(1444,1333122667527741445),(1445,1261037034869563397),(1446,1265568673117290504),(1447,31433842359558615108583432),(1448,169330361204789),(1449,945892580172161091300896661536),(1454,11806208967541325561887),(1458,14093884491595690663998),(1460,1085494517682135185),(1461,462830544345350767486093518102030509613076),(1463,11843381719552337100862),(1465,1589788262325731336),(1469,257520848090832965900827885576),(1475,31434469665959508510507016),(1476,99135754595081671299113028),(1477,21103746043025966528323443806664409118),(1478,38387453479834795660148768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750638 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2344f988870825 0x33c0c285a90616 0x1a1c4918111049a 0x1bac37186cd141a) (w 0x137c2e8835d0962 0x1f3c17b88b50486 0x444988630202 0xc45888a10042)) (q (w 0x3a45a48082811b 0x1c1c04e868701c6 0x20e12184df0c82 0x19fc1858111019d) (w 0x3a40d181cf0c5e 0xef41f28083102e 0xbdc04689f71186 0x1c408082430f9e))) (q (q (w 0x22c400186410962 0x218c450835d0b42 0x22d426f80210002 0x5ac02040839126) (w 0x13ec5b480890f26 0x163403b85e90fda 0x131c0cd80cf0876 0x14cc29585370996)) (q (w 0x5142c589b906e6 0x1c408087cf05ee 0x20c273861509c6 0xd7445880030962) (w 0x443188931142 0x1843b940838042 0x1c9c12d82590e1e 0x27543b5867d0dc2)))) (q (q (q (w 0xdc214846700ba 0x13040d781b31432 0xa24320819b0986 0x164c18585b709c6) (w 0x27dc1f888c280bb 0x248c48b89c501ae 0x138c1ae877d0efe 0x2043b7857080c3)) (q (w 0x16bc07d835501b6 0x16542c9805d0852 0x414484cd098e 0xc05c84e70042) (w 0x248c48b869a80bb 0x1741b483850dc6 0xe3c23385190792 0xd742d085b70e12))) (q (q (w 0x4043e7807109c6 0x1e4c0af87ed02b6 0x22dc2a2816b00c2 0x190401088931162) (w 0x120c53c405d8002 0x33c30983c70a62 0x840af87ed00ba 0x66c11982ba80bb)) (q (w 0x13ec26687ed0ac6 0x181425384230906 0x29c2c6849905fe 0x8430983c70a62) (w 0x18644984e309ce 0x66c2c988f90741 0x267a046c4cd098e 0xc3c55d86351646))))) (q (q (q (q (w 0x1b3450682e7168e 0x27618585a90c82 0xda423385190119 0x1e144fb8709071e) (w 0xc2c0ac809d0dd6 0x239c03080cf0b6e 0x138c038805d0082 0xd742d088b10962)) (q (w 0x22dc01080011126 0x29a41be404189ce 0xf941ef89711226 0xd4c07180e90196) (w 0x22d427e80490a9e 0x218c04188b70082 0x190444988a11162 0x33a020c0210002))) (q (q (w 0x417f830b014e 0x14ec23f89ce8093 0x8406a804080bb 0x1862c48a008083) (w 0x3fa041c17b0925 0xe72046c0b301ce 0x234560805705fe 0x2c944d189570d8a)) (q (w 0x42a280cd04a6 0x84020860f1122 0x10c4018408d819e 0x170c30789370bd6) (w 0x226c15a87c6814f 0x9940008289011a 0x14a2046c8930082 0xdcc2998481004e)))) (q (q (q (w 0x1f2c153895915b2 0x1fa406f82cf05b6 0x12454288ef128e 0x139c30a885f02de) (w 0x22442d280cd04a6 0x2342d480410042 0x742013c8930002 0x17c406688970c82)) (q (w 0xc2c47780e31136 0x16a4449885f02de 0x401088910082 0x13840c687dd06c6) (w 0x8444885a5019a 0x9c44d808d0082 0x9c58a8706804f 0x2244066800104a6))) (q (q (w 0x241a013c0410042 0x118401840499246 0x284454408d88be 0x22842f880270042) (w 0x10420580008143 0x64a050c0a10f8e 0x2ae034811d0c56 0x8402081830141)) (q (w 0x60c01340a1804e 0xea059c0410042 0x1f340b3803b80e2 0x94c132821f04f2) (w 0x17401380210002 0x228405080cf0c1e 0x22a205ec0410166 0x5bc3f0850d0632)))))) (q (q (q (q (q (w 0x21842338479059e 0x2f4480820d0bd6 0x170c02e80b31142 0x28406788190c1e) (w 0x9e01084b1004e 0xfa02ec0c90155 0x251a01fc0e90346 0x60c44e40a185a2)) (q (w 0x10401388ab0042 0x8434e8056804f 0x2184055c0270082 0x2fc27a8acc8167) (w 0xec0c68217007e 0x174320807109c6 0x1b9201fc25302de 0x224205ec10d017e))) (q (q (w 0x8400088a5007e 0x9c05580b30082 0x10403f80208003 0x432000c0011142) (w 0x18ac13740218dca 0xc2c3d540278212 0x94c18589468083 0x1dac1f3831a80ff)) (q (w 0x13f426986811212 0x16dc24d85a70a36 0x121c3a481e68157 0x214c2fa80ab089e) (w 0x16dc269849b0b4e 0x28e2055c51b09fa 0x2ce11f85010322 0x13e2014c93f0051)))) (q (q (q (w 0x2ae2cd80ab120a 0xde2060c58104cd 0x21405b809f009a 0x1b3c2f0404d80a6) (w 0x14e42b3860680a7 0x3fe241814a813f 0x472080c59f026d 0x48c36141078dca)) (q (w 0x4464e880028217 0x9da08ec5a70429 0x184c35a41239246 0x4de17980028263) (w 0xa0a5c27f0005 0xa0400141558506 0x5d6159800282cf 0xa0bcc2850005))) (q (q (w 0x36c001417b850e 0x36606c800281b7 0xa0c9c25d0005 0xbb4001419d84be) (w 0x6be17b80028347 0xa0d8c2f50005 0x288400141b392d2 0x766380800283a3)) (q (w 0xa0efc3f70005 0x1c1400141e1944e 0x7ae357800283cf 0xa0f6c2070005) (w 0x89c00141f185de 0x2e605c800283ef 0xa0fcca730005 0x51400141ff8946))))) (q (q (q (q (w 0x81e1148002828b 0xa0cfc19f0005 0x172c001420d95d2 0xbe0178002842b) (w 0xa10bc6d10005 0x9944eb421d8b16 0x88e52c80028443 0xa112c2651511)) (q (w 0x99454a422790aa 0x8c654d80028453 0x2a42119c6190005 0x2b2c001423f84ca) (w 0x93e13282fa8493 0xa04dc09b0005 0x242c001420b8416 0xe01c800284b3))) (q (q (w 0x7420b85891341 0x44514039803e 0x237c1e4847484bb 0x13da12fc5b70bee) (w 0xc4c1298297054a 0x62e0c5818713ea 0x9860ce81a302f1 0xb82131c5771179)) (q (w 0xcc0f0426585aa 0x69439040038006 0x99e1d483668067 0x1812136c4471715) (w 0xe52137c5c908f2 0x248c28a427789c6 0x247213cc5a512ae 0xbc213fc4d909fa)))) (q (q (q (w 0x179c2f4808d0a7e 0x112c13f408d8b86 0xa0e3968a8e8503 0x2ae22582810155) (w 0x1e6205ac2dd0169 0x8dc54e42858a36 0x6e451d8270850f 0x82e0ba820a8373)) (q (w 0xf2138c4710629 0xb74029403d8db2 0x1a2c01e4053877e 0x3fc17886ba807b) (w 0xe4c0694289851a 0x43078103041e 0x274c11487ae8207 0x1a422b8462841f))) (q (q (w 0x25cc08785cd1462 0x1cbc1738979139a 0x126c26a87310e4e 0x17aa034c0c706ba) (w 0x31e2e183d50442 0xd7426a82830e05 0xcea110c5a10bca 0x2a82141cb4b0c4e)) (q (w 0x1e9c3dc87bb05ba 0x240c13188fa851b 0x2012147c51b12f2 0x8b43a242938b72) (w 0x1bc20f42958bfe 0xa6e26a8820852f 0x1f6206ec0dd1095 0x21aa0ebc29f03ae))))))) (q (q (q (q (q (q (w 0x23c4471429f86ca 0x162430d42a19246 0x19c51e42a38aea 0x100c14140678192) (w 0xa9636682e70d0e 0x6ec224895d14a5 0x2c4182823b038a 0xa0c19f8345157e)) (q (w 0x25e451e805f0b4e 0x1b1448689730d32 0x1a84330810912ae 0x2c62d2816f04d6) (w 0x2daa060c0c103b5 0x1b1436389230c6e 0xf9c1f080c1063e 0x29f432f40c1886e))) (q (q (w 0x9f4122810f0966 0x5bc12184db00e2 0x11602283848377 0x1f2a0e2ca870bf1) (w 0x8ca13ec891089a 0xaae4d3802f0972 0xabe240847b1371 0xace2e184830c09)) (q (w 0xd14182823b0d25 0xad61878a2f067e 0x8cc040802d0a95 0x3cc0f381ed0eae) (w 0x85408882a90462 0x2c24195819302ea 0x5a40b888010f0e 0x79e3d887a102b6)))) (q (q (q (w 0x442119c0910eb9 0x57c0b787ed0656 0x5bc0af804f03ce 0x5743ce404f83ce) (w 0x1efc3cd415d82ca 0x57c3d8415d82ba 0x1ec20f3c8010fda 0x1e4a15bcb090aaa)) (q (w 0x1ec215cc78702de 0x29720b5c16b02e2 0x2143af81d90b9e 0xc8406d80d903c2) (w 0x88c15681f71532 0xaee0c988150222 0x21452e8abd03b1 0x2a6406d823103c2))) (q (q (w 0x44411182ad03ee 0x64c15d816f0f42 0x79c090804f02b6 0xaa215dc16b0572) (w 0x2a640f0802d0a96 0x7b40b381550102 0x1e841188757005b 0xb20aac1210326)) (q (w 0x5bc40a8a9f01b6 0xaec07c80f302aa 0x64c0f3816b0572 0x3f43ce402d82b6) (w 0x13c52f822281e7 0x13e016815d01f2 0x64c15681f70369 0x574027800101fa))))) (q (q (q (q (w 0xc2016c175005a 0x1d7a018c47908fe 0x10ec0f4404f81aa 0x334528864b0cb6) (w 0x1bd207cc16f06ba 0x5563ab86f70306 0x13e0aa804f0ead 0x16b20aac16b0571)) (q (w 0x1674149415d8b3e 0x78626d84b682d7 0xa1a014c0070051 0x137c17441e989b6) (w 0x2ce2d180b28463 0x6aa143c59d0541 0x5cc00141ab8b56 0x23607a808c8007))) (q (q (w 0xe207ac16f06ed 0x94c08240398196 0x2662bd80988197 0x1062082c43f1525) (w 0x7c00c82730b12 0x21ea00cc5a5003a 0x2b4c20a85890b0a 0x73200fc18d0b4a)) (q (w 0x1b8c33f8063008a 0x125459d83c2808b 0x9ce0a184a10d06 0x4e2149c6111651) (w 0x19cc24a827307c2 0xb9c39284a10cb2 0x13a09cc1610212 0x26009800f0012)))) (q (q (q (w 0x3e00d830b0391 0x17da009c24303a9 0x235c1c8401b92d6 0x576282850302ba) (w 0x8ec4c38a770ef5 0x7c41d8809e84e7 0x170c28682470bce 0x2a3c1c685de813f)) (q (w 0xc8a0f8c49b0536 0xcac30642478ff6 0x27ac44b42a18906 0x8e611c83908553) (w 0x1e44dd801d1275 0x1e9200ec43d127a 0xf2a03cc16f005a 0x143400442ad87ba))) (q (q (w 0x11e428783228573 0x14dc4e180090bde 0x1eec1498ae30c22 0x117c12342bb8f4a) (w 0xa4c571800908f2 0x1b4a123c6110a6e 0x140c2ee429386c6 0x5ae534816b1426)) (q (w 0x213215fc4790011 0x9bc00442c18582 0x9be29b8611013e 0x2b1a0cec19d0295) (w 0x8cc04a42c386da 0xa841eb81570b22 0x1e9a04ac32b01fa 0x2520abc64f02c2)))))) (q (q (q (q (q (w 0x2994465423382e6 0xb4e1cb82948543 0xe23e811b0005 0x2c5c29b809f057d) (w 0x18c4dd411b8c22 0xa561818294857f 0x10a216fc0fb0e95 0x13a02ac55f00aa)) (q (w 0x1e0088007001a 0xf2006c04d0ccd 0x2bc08a40118592 0x2201ec1430282) (w 0xfa414240af87e6 0x4ac1458008822b 0x24438e814f0902 0x3f417882f9064e))) (q (q (w 0x24600382a702e6 0x24c01284811261 0x1c0b980fd07e6 0x122c15a8390804b) (w 0xe1a095c46907c6 0x2c0a0a0c381057e 0x6341ca41439376 0x257418e8944829f)) (q (w 0x18c0d381cc850b 0xdb40a18428839b 0x954050414386d2 0x9561db887c8143) (w 0x248c31b8039021d 0x1b1436386ff12ae 0x284c11c8af701ea 0x3340b780a10d62)))) (q (q (q (w 0x255c3b440398b4a 0xd1448786c501ca 0x2a0c3588239145e 0x2860b780cd07c2) (w 0x1e1410c86750079 0x74c2938285171a 0xf7429287c0807b 0x2d4c18b40f588da)) (q (w 0x169c392873d0f0a 0x1c24180d283a7 0x34c23c82b88433 0x8e600385371202) (w 0xc40638513049d 0x240406989150c1e 0x31e11c80070002 0x21da0dfc0e7037d))) (q (q (w 0x41c37f40bd817a 0x8b450980bd01c2 0x1b1c3658637121a 0x2f60b782dd10ba) (w 0x7d2083c10b10b9 0x1fc02081070192 0x167c16e830b0b52 0x16ac0df404182de)) (q (w 0x1994089407f84a6 0x6a447589990716 0x251c36180e30046 0x1f243d58409016a) (w 0x1fc2d582530b3e 0xe7c004402385ba 0x1cfc05f815c80ff 0x43c2a9897b0086))))) (q (q (q (q (w 0x18dc3aa838312b6 0x1b244ab89c513ba 0x2a8418c86c50d8e 0x139412183e90e2e) (w 0x10e0b7807105ba 0xb9c3528b4b0589 0x251439283dd08de 0xc0c186816f052a)) (q (w 0x61c27a40b5817a 0x1fac26e8071016a 0x97445288751122 0x163c02a8590816b) (w 0x3f409886090c16 0x15630980010656 0x2c02a803f01b9 0x10c1b2813b115a))) (q (q (w 0x112c45288751122 0x2c7a01fc43f0ba2 0x2fc07882a50e7a 0x49c51e80670c5a) (w 0x1042d3818d0936 0x224426e8071007e 0x4ec12e88a510ea 0x113c21f82dd016a)) (q (w 0x112c3d7816f0896 0x1061348724807f 0xf743798987012d 0x2dea021c99b08ba) (w 0x10e02183a30752 0x19e36682e70505 0x7143c280e501c2 0x10c2de842d12fa)))) (q (q (q (w 0x15b418882d101ea 0x169c26e807102de 0x2a34487404388e2 0x1ac401c830d027a) (w 0x25e066816f08de 0xb1451483e10071 0xb6416881390dba 0x3340b7896d0562)) (q (w 0x282205ac4db0486 0x1cc416c82d10d0e 0x136c1218941038e 0x17b436e845881bb) (w 0x25b416782d905a2 0x3343d941078486 0x225412e817f0002 0x1c4c2fe410b8002))) (q (q (w 0xb3c0b1818d0b46 0x34c48a84fb0016 0x1c45488ad1202 0x2cc4b386228017) (w 0x146c2d382430266 0x2c3d780c9017e 0x22ac4548875114a 0x2e085803f0876)) (q (w 0x22a43d781bb1121 0x1542005c10b0016 0x23cc2468a130a3a 0x65c55181a701ba) (w 0x1cc447386870ea2 0x30c224843d1282 0x3343d4840d01a2 0x3343dc84db0486)))))))) (q (q (q (q (q (q (q (w 0x90c04b80b481a7 0x1fdc5988232812f 0x136c4048797012e 0x2354444822b031a) (w 0x43dd820910ae 0x25e0698449087a 0x25b41678915113d 0x41a05ac17f02de)) (q (w 0x1ef42e1821903ce 0x10ec04b80b50f52 0x25e0698449087a 0xe418683030141) (w 0x2b94135403987c2 0x245427d82cf031a 0x25c46888d31202 0x25e06985a50876))) (q (q (w 0x185c48187611345 0x1de43cc875b0e9e 0x28612181351506 0x2841a6834912c5) (w 0x260434986330d7a 0x4cc05986230342 0x136c2d3818d0936 0x28612182bd0a36)) (q (w 0x34c224843d0456 0x74c4a240b3812e 0x188c0dc81a10c2e 0x169c2d282b1169e) (w 0x2d64ae84d7031a 0x4d440e877d0bf5 0x8d44c38995066a 0xb64168895d016a)))) (q (q (q (w 0x135c0c6816f0162 0x112421e87b90163 0x2314442809701a6 0x2843ed40978166) (w 0x75c3e987d7018e 0x113422480d3012e 0xfc21d800b087a 0x8e4456400b8216)) (q (w 0x2443c840979156 0x13ec23485ef02da 0x74c1ad8a7f1336 0x212c3f587250e62) (w 0x2fc0078043054a 0x151421d87af02de 0x22ac43a88a50242 0x168c0c6889109ba))) (q (q (w 0x15142be80970936 0x99c24f400f8876 0x2d2c087825700e2 0x100c15a86d70506) (w 0x196c362818d02de 0x135c3b1822b0cfe 0x25c00788ab0c2a 0x10ec01f810b0016)) (q (w 0x10c40788708087 0x18543b186e30f5e 0x2c007843b1156 0x3e08584d7007e) (w 0x1f3413e807115b9 0x152007c00f0f5e 0x21c405840438906 0x2b4202ac17f0f5a))))) (q (q (q (q (w 0x25e44e68045071a 0x2504393872f11ce 0x33420687a90f5a 0x10f42d3822b00aa) (w 0x126c26b818d0892 0x151421d823900ca 0x127c2c486aa808b 0x227202ac4d7031a)) (q (w 0x2c00780450406 0x2284005c03f0216 0xfe2d58a84801f 0x2e0058177001d) (w 0x101423d800d0e39 0xcfa006c00702e6 0x15a007c31116de 0x724425400b8016))) (q (q (w 0x2242022c7af04ba 0xaa40c5855d0842 0x1eba032c1a50b4e 0x1c4537409792ea) (w 0xd7c05640a19282 0x10041ff86e8815b 0xb5c172868c8167 0x124c0298496816b)) (q (w 0xb9c47886cb0e4a 0x14e2cf865b0cc2 0x2f4509813d0041 0x124c1cb82ad020a) (w 0x268a010c16f00a6 0x16944ab892313fe 0x5845b98764817b 0xf74366812a818f)))) (q (q (q (w 0x296c4f1899d0eee 0x34e16e859f0b6e 0x31c39280e500cd 0x2b2033c16f0eca) (w 0x7fa056c35f059a 0x1c0cf40c7800e 0xbe003802e81bb 0x54a082c0071531)) (q (w 0x1c1054107800e 0x44e00383248217 0x24fa093c0070645 0x1c07f4131800e) (w 0x40e003810281ff 0xaaa099c0070511 0x1c04f4139800e 0x4ee0038246813f))) (q (q (w 0x9ba09ec0070575 0x1c0014153800e 0x1e003811a8007 0x1c6c1f188b31669) (w 0x248c4b780a50e5a 0xd7426a81910e06 0x46e2d282210bca 0x25120aec3dd1711)) (q (w 0x160438d85270246 0x20c16c82d101ea 0xc444a18ab70926 0x169c0b184710ada) (w 0x9a402440838b4a 0x1c9438d836d06d6 0x9040b887e5074e 0x13742d2806f07d6)))))) (q (q (q (q (q (w 0x228c0dd88608093 0x9c407841238002 0x25c43168065047a 0x1a1c30b89030eaa) (w 0x1c7c1b68a0d05ce 0x10dc43f87250e32 0xfa42d3807112fe 0x48c57e80c9017e)) (q (w 0x229443a88a3160a 0x22a44488001148a 0x8dc0d0876c80cb 0x1943d740f183d2) (w 0x1192091c18300cb 0xd64489416d87d2 0x105419b8b650586 0x240c4e282a10826))) (q (q (w 0x1d4c343892304f2 0x4543ad87510e9e 0x5b43da87a70486 0x2c142d280010f66) (w 0x5020b6c00100ca 0x123c23384690286 0x248c4e2890d0e46 0x1d443a9875901fa)) (q (w 0x78c08a879d0f4a 0x1ed41f485a50106 0x2c140b680c30f4e 0x1ecc1f4825500ca) (w 0x30208ac0010246 0x3342d2816f0486 0x225428d85a710be 0x4543d68871112e)))) (q (q (q (w 0x3060328001160a 0x290a08ac6390255 0x2d0c248840106da 0x248c51b8725082a) (w 0xd6432d865f05ce 0x2b40388a67021e 0x241c2c289c88247 0xf744918979082a)) (q (w 0x48c1bd865b0cb2 0x169c0388a67021e 0x48c0b7886a8247 0x2214462889b047e) (w 0x169406087b9117e 0x1960008b0500ca 0x1052060c9d90825 0x196449189791326))) (q (q (w 0x299c087837b0cb6 0x19603282128247 0x28dc20a80b31685 0x30432d865f1246) (w 0x60c45640b380e2 0x1943de812b913e 0x90c02040658016 0x2bf4430888b0376)) (q (w 0x1c445188a90083 0x22fc0b784328283 0x48c059414390ca 0xc44e785190456) (w 0x1054167857b126e 0x43c32d892304f2 0x3342d280710c1e 0xc40b780568063))))) (q (q (q (q (w 0x1c40a080cd0286 0x1a42018c001160a 0x1c9428c86cd129e 0x2da091c497086e) (w 0x80411783cf040a 0x2b04159808d0226 0x83c091815b1002 0x90c024878702fe)) (q (w 0x1ee43d787a707d2 0x183c01887b50f66 0x228a018c001160a 0x210a020c0710082) (w 0x60405a80951332 0x584059821b0fc6 0x219c0ab886d02b6 0x2b439480f110b6))) (q (q (w 0x169406681430376 0xfa42f880710082 0x145c1464041853e 0x23cc478816a8093) (w 0x73c1b6836b0cfe 0x2b612182dd13de 0x32c09488250d4d 0x1874313865101de)) (q (w 0x16ac0d280ad00c6 0x120c04a82c104a6 0x1240ad81631002 0x90c4f880c301a2) (w 0x1ebc3d387bb05ba 0x1043d487b50f66 0x2c14018829f07d2 0x33410440318002)))) (q (q (q (w 0x11ac1ff81da8083 0x212459787e90072 0x90c09183e70082 0x2c14307885f02de) (w 0x444a889710e2 0xe606685a51136 0xe444e869d10bd 0x84c01887ad1122)) (q (w 0x1fb2018c00b00ca 0xe606f80fd0dce 0xb6c0b2827913f9 0x2afc0584041819a) (w 0x9d425e40498e36 0xd840f9865f1476 0x28f45a7810f0076 0xee038818d0142))) (q (q (w 0xea031c707120d 0x60c425403b82c2 0x21d401d87ea80cb 0x454087403b89ba) (w 0xf74038816f0fea 0x26742f98932812b 0x53452d834b069e 0x13742d380d30b6e)) (q (w 0x1ca2050c2dd0b3e 0x228c0668095812a 0x2b6038816f10fa 0x256038816f0129) (w 0x28444488ab019a 0x41a050c16f015a 0x3623d800d0496 0x22ec45280cd0235))))))) (q (q (q (q (q (q (w 0x212c16088568163 0x2d623489448167 0x2de448869d1139 0xc2c04a80cd0089) (w 0x2c32080650162 0x5bc01885450002 0x87c2f740b18ba2 0x1e4427d8091004a)) (q (w 0x1c9439887e514fe 0x6342d187eb054a 0x3344e980bf00ce 0x1374038816f012a) (w 0x19c0c1887480cf 0x405884ef015a 0xc430a80570016 0x2f41b1804880cf))) (q (q (w 0x225444880cd00aa 0x17440338871112e 0x2c01885450002 0x282024c05702de) (w 0x402480b70456 0x844095800b00ae 0x3403f8a128093 0x89447980f3004a)) (q (w 0x20c0ae85d50452 0x1ecc3da87a90442 0x1eb43d7835d0b46 0x2c640e687870f62) (w 0x1cbc34389cd12e6 0x209c53087a50e62 0x1ef426e818d0f5e 0x2c02487b30f5a)))) (q (q (q (w 0x3602b80310002 0x96451869d1181 0x22ac3f582dd037d 0x1f42024c25302de) (w 0x185c3f786b30266 0x1794325870701ce 0x213c45180cd06ba 0xa6202ac16f112a)) (q (w 0x87c3e685a301ce 0xd5a033c84b0fd6 0x1c1c0718a0d0c2e 0x179402e80f900ff) (w 0x1fa43f881ab09aa 0x3340b78253007e 0x1ee03d8124807f 0x9c4a380e31599))) (q (q (w 0x1b3a013c2dd04a6 0x70c01186c511e2 0x2fc3138a7710ba 0x17416e8027018a) (w 0x6ac45288ab0b46 0x192a011c16f04a6 0xb2c2f2805d00fe 0x6ac066869d1192)) (q (w 0x3fa013c16f04a6 0x9c024802303de 0x2dc32080b30b56 0x1c6c07080208047) (w 0x14c16e81010212 0x2cfc4c3402782de 0x1c9431386cd04d2 0x2fc316802101ca))))) (q (q (q (q (w 0x1fac01380530192 0x1c40b788751156 0x11444780668043 0xc411c85370c26) (w 0x1a9c4f68848804f 0xb3c020827900e2 0x2b0435d833105fe 0x11606680ff0266)) (q (w 0x11401f80651091 0x43208055004e 0xc402b800d0c26 0xec45140278016) (w 0x19c403d403b9122 0x282c4c686a10c86 0x22543f484d7003e 0x1b4038865b10e2))) (q (q (w 0xb6c020801904f2 0x8ac107803b0662 0x401380430276 0xc402b800d02de) (w 0x229401040198016 0x137401181dd0086 0x6405b80250406 0x15c00686130002)) (q (w 0x66108800b0062 0x4f429782dd16a1 0x1cd430b86a312e6 0x53c11487310e5e) (w 0x1ed426e817f14c2 0x16943d680010f66 0x15c00680190f5e 0x22005c0310016)))) (q (q (q (w 0x120416f400d87ea 0x4d405486b08033 0x7e0b484510882 0x260a010c15f16b9) (w 0x220c3994023889e 0x3e238800e804b 0xb54335803d04c9 0x3c227843f0046)) (q (w 0x16dc23883111286 0x2c7c3a1400f8b4e 0x25f42c3858904b6 0x240c4968a010522) (w 0x1dac3b88a0d12f2 0x8e18585a90eee 0x1f92013c171052d 0xc60378241037a))) (q (q (w 0xee00581730271 0xaa01ec2870d4d 0x672015c1090546 0x125a01fc00b0346) (w 0x3ac4e2890d003a 0x147436386cb01da 0x207c39980250026 0x6941f482430612)) (q (w 0x7600581368027 0x59a012c00b0295 0x2c0bc40418016 0x116005817a8087) (w 0x6ba024c00b0325 0x2c0d840538016 0x15e00581b280ab 0x76202ec00b03a1)))))) (q (q (q (q (q (w 0x2c08840658016 0x1be005898e80cf 0x7aa03dc00b03bd 0x2c0f6407f8016) (w 0x24600581f68107 0x7e204ac00b0171 0x2c06340a18016 0x2b600581448153)) (q (w 0x81a058c00b0d71 0x2c06e40b38016 0x2e6005820c816f 0x85205ec00b01a9) (w 0x2c01740bf8016 0x30e0058216805f 0x88a062c00b0439 0x2c11340c78016))) (q (q (w 0x32e00582488193 0x42a04dc00b0135 0x2c12c40cd8016 0x34e00580d881a3) (w 0x36a06ac00b02e9 0x2c13040d98016 0xb6005802c81b7 0x1e204fc00b013d)) (q (w 0x2c00340798016 0x3760058152800f 0x2bca001c00b0005 0x9cc4c386a711e2) (w 0x1e2c49a89f88017 0x9cc19e40e18616 0x97c3c286cd141a 0x1ac41c8826501c2)))) (q (q (q (w 0x6942d585270a4a 0x38e22a84430616 0x75408b805f114d 0x39c0af80770056) (w 0xae18581a50b56 0x5e3f681e7002d 0x18a02fc0d9009d 0x2c074809d0292)) (q (w 0x16a45c383a10476 0x2e038859d0616 0xca42c1811f04c5 0x2d3433c40638b52) (w 0x9341b7407780da 0x251450981fb0db6 0x69c39c8551074a 0x1c2c4ee875503c2))) (q (q (w 0x16fc2398979051e 0x1b1c364857f0b7a 0xfbc00d8b8d0d86 0x136c2d382430622) (w 0x1d41a1401b8a36 0x1d646d898d167e 0x3605183f30019 0x97a04ec18500c9)) (q (w 0x28e49180d70666 0xe6a050c2cf0141 0x12ac058823b03fa 0x3d42938035001e) (w 0x11c418583ed034a 0x1c6c2c08a7a801f 0x1c6c41186b08163 0xed42498b0d0b02))))) (q (q (q (q (w 0x11341858ab7006a 0x208c506806081b3 0x7c09a87250e36 0x265c49186a8803f) (w 0x7c4e38b0d0d8a 0x69407a852701b2 0xd742d0830b07da 0x2c4249401f889a)) (q (w 0x204c4ea4061876a 0x2bcc0c785890802 0x248c47882770822 0x168418587090efa) (w 0x13a058c5b706ba 0x17a065c0cb00f6 0x13fc044405f81a6 0x13540f8408986c6))) (q (q (w 0x4ba069c979146e 0x17c02040d9947e 0x267417f82cf017e 0x10602485b7076a) (w 0x182050c0a104f5 0x1eb2030c4710622 0x141c05a40e5817a 0x2ad41a38af30162)) (q (w 0x25c3dd80230b6e 0x149c1ae85a10f6a 0x135c0d280630a4a 0x3c3ce40238616) (w 0xa2007c7b503ce 0x17c02780810232 0xf641ba802982e6 0x3c04a84810126)))) (q (q (q (w 0x2b4062884507e6 0x18c28c812100a6 0xc2c0d280270f0e 0x2f400087b309ae) (w 0x2c2400f400f8c2a 0x135c011800f0f36 0x1ed43d985a90b42 0x1e943d787b90f4e)) (q (w 0x406a80bd0c82 0x3c011402781ca 0x168400087b30f52 0x32007c0bd0f5e) (w 0x1e1c09880850dda 0x6d4025805900a2 0x2445248321020a 0x1b8c233806701a2))) (q (q (w 0x284020879d01e6 0x168404b87bb023a 0x169c3d7835d09ae 0x30a006c0010f66) (w 0x6140cc82210876 0x15c03d805d0176 0x1e9400680530c2a 0x1ee43d9800f00f2)) (q (w 0x9c00080bd0f5e 0x2f43d3400d81ca 0x7a006c00d001f 0x6d200fc5a709ae) (w 0x344063809114be 0x1e94030802381e6 0x1e6c2d3844d003e 0x1ea43d787b50f66))))))))) (q (q (q (q (q (q (w 0x3c2f880bd1612 0x40728027001a 0x554036841e801b 0xf200fc7b10f26) (w 0x9442b18a0109f6 0x9e06d80430262 0x23c1ed82c70ad1 0x2ec02f80c101f6)) (q (w 0x3542f885b1004e 0x16240be402782e6 0xf62db85a11316 0xf416785af004d) (w 0x2ad40c280b108ce 0x224c038835d1242 0x38c01587ed003e 0x21e42db80630a32))) (q (q (w 0x168426b88b51162 0x218c18587b11142 0x22bc06a884d034a 0x17a013c001001a) (w 0x14c3a680b90032 0x10a42cb80428033 0x1f41cc80df0176 0x1ec43c981550482)) (q (w 0x3ec163812c8057 0x5cc1f980930052 0xabc1b480190056 0x5c0238185012a) (w 0x24038835d1242 0x185406280ad1126 0x69401388b700a6 0x22d42f880d5109a)))) (q (q (q (w 0x445785a709ae 0x218c3d888a10b42 0x19fc4ad4027801a 0x2c01e80a10672) (w 0x1494071889306ba 0x135c458887900c6 0x69418587b11142 0x2e000800d115e)) (q (w 0xac098812d00bd 0xda401f8019008a 0x5c0238185055e 0x24038835d1242) (w 0x185406280ad1126 0x69400588b700a6 0x22bc2d384d7116a 0x1ec445085a10002))) (q (q (w 0x6dc06c400b801a 0x34406f8039021a 0x66038802d0336 0xe4416a8aa51591) (w 0xa622a84431572 0x284362865b00e9 0xc445c382350052 0x28a014c5b702b2)) (q (w 0x196c32c82ff1206 0x1fb407e809b00ce 0x11c1b5836d0052 0x126c45888790032) (w 0x445785a709ae 0x661ae8071005a 0x185402b80bb0731 0xd7400c88b700a6))))) (q (q (q (q (w 0x2134016889300e2 0x22843d880270016 0x445784d7116a 0x9b2005c00d10c6) (w 0x38403180350a0e 0x166c171808b0066 0x69418584d70b6e 0x115c1b58afa804f)) (q (w 0x11c14d8189088a 0xd74034892114ce 0x22c443c85a11552 0x1ec403881a50f9e) (w 0x21e401388931142 0x445785a71162 0x1ec400582b70f9e 0x34a013c00d10c6))) (q (q (w 0x196432f844508ae 0x1c400c810f14ce 0x1684554835d00d2 0x213406a88a11126) (w 0x1f3c3d882b7004e 0x22c443c88630016 0x400688af0b4e 0x1e9c42c87b28017)) (q (w 0x66005800d8002 0x4bc197863f00e5 0x1d3c1dc81cb0df2 0xa3c476867d0e4e) (w 0xbfc51c819b09fe 0xdc05f818501a2 0x1ec065802501ee 0x2ac2d087bb00a6)))) (q (q (q (w 0x135c28d80490f5e 0x1ecc3d282430936 0x64115806f0f4e 0x2c2a280010f52) (w 0x90c15e4019817a 0x17c43d387a50046 0x3403780190002 0x2f400087b30016)) (q (w 0x2ec1228892801b 0x3f406880c70336 0x3543d8801b0fda 0x90c42c884d005a) (w 0x22c443c800b0be2 0x218c000800d115e 0x32421c400b801a 0x14dc04f86030012))) (q (q (w 0x2a406e80070c22 0xb54180833e800f 0x23fc044871a801b 0x21c05740198892) (w 0x6e0b9802f0076 0x8e45080bd0f5d 0x12140898055014d 0x183c2e185730c0e)) (q (w 0x286c09f8944804b 0x624478851d0a3e 0x23a43a88231146a 0x26bc24d81a50b56) (w 0x1e943d984fd0b36 0x1ea412184e10f6a 0x191438d402787d2 0x2cfc18382d3128a)))))) (q (q (q (q (q (w 0x8c225816306a2 0x6b40e08b7a8053 0x1ccc014846f07ba 0x58c0a384e306ba) (w 0x243400840298046 0x1b1c365843d138a 0x1ccc00980190c3e 0x138c1ae81630612)) (q (w 0x4601183e90486 0x1d9c3db86dd0029 0x27743aa82931436 0x1b1c36488e711e2) (w 0x13f427085a10d8a 0x2a82009c0230936 0x9fc0108b3f0d6e 0xf7c03882430026))) (q (q (w 0x4e01184fd06a6 0x224a00ac00b019d 0x264297401981ca 0x1b1447589791246) (w 0x8c0d284e30d86 0x14b414e86fc8043 0x18cc4a2874701ae 0x51c052800d060e)) (q (w 0x8c00584e306ba 0x14440f289208017 0x168400d800900b6 0x5cc017808502a2) (w 0x3ec02f40098046 0x13400480031602 0x3fc05b8173005e 0x7bc0058b090007)))) (q (q (q (w 0x84014879d01fe 0x138c0d280310f0e 0x1eec3d2809706ba 0x15143d887b50f66) (w 0x2601180190c82 0x7c120806b00ed 0x6241b680030f26 0x248402380170f9e)) (q (w 0x138c2d581a508a6 0x213445b85a106ba 0x2f403888b1115e 0x6432080010012) (w 0x277a001c0230c26 0x1e7404b8029124e 0x1ec43da87bb0f4a 0x5a004c0230c82))) (q (q (w 0x1c4457884d034a 0x119c2418009017a 0xe00c80010006 0x19425082cf0bc1) (w 0x614362871b0eea 0x294050896f12e6 0x16841ae85e50442 0x1eb43dd879d012e)) (q (w 0x43d487b10f66 0x2601180d5005a 0x1f3c1fd801d0139 0x1c408784530cb6) (w 0x2f444988b706ba 0x20c05d802d0012 0x1344011804901aa 0x14059807f024e))))) (q (q (q (w 0x1c001804901aa 0x5400081950c26 0x23427d873a8007 0x9430781030a32) (w 0x9c24d879d0f76 0x16841ae801107d2 0x2f43da87b90f66 0x138c1e286410002)) (q (w 0x151c46140078046 0x25e44e6829b1256 0x19fc33e868511ce 0x90c03881a5039e) (w 0x138c45a87b1115e 0x443ce40098046 0x1ed432080070906 0xf1400480bd0f72))) (q (q (w 0xc00a80190002 0x1ecc14087ac800f 0x405e87bb0f72 0x224a004c023019a) (w 0x22bc45b87ed0026 0x2443c88b50f62 0x14066802d0002 0x1c115804901aa)) (q (w 0x218a000c0150006 0x1001e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h28 h50 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3986,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3253⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,(R Z1337 u122 122),(R u107 Z2426 107),Z3510⟩,⟨Z566,Z1554,(R u50 Z2766 50),Z3710⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1839 u44 44),(R u57 Z2924 57),Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),(R u108 (R u107 Z2200 107) 108),Z3321⟩,⟨⟨Z401,(R (R Z4115 u106 106) u112 112),Z401,Z401⟩,Z1372,(R u50 Z2551 50),Z3569⟩,⟨Z671,Z1591,Z2814,Z3762⟩,⟨(R u20 Z943 20),(R u37 Z1906 37),(R u57 (R u50 Z2954 50) 57),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z1199 20),Z2333,Z3372⟩,⟨⟨Z463,Z4152,Z463,Z463⟩,(R u21 Z1462 21),Z2633,Z3613⟩,⟨Z748,(R Z1630 u64 64),Z2855,Z3813⟩,⟨(R u20 Z1001 20),(R u37 Z1961 37),(R u57 Z3124 57),Z3942⟩⟩,⟨⟨⟨Z150,(R (R Z4068 u96 96) u106 106),Z150,Z150⟩,(R u121 Z1271 121),Z2375,Z3437⟩,⟨Z513,Z1515,(R u50 (R u20 Z2660 20) 50),Z3652⟩,⟨Z784,(R u50 Z1728 50),Z2906,Z3841⟩,⟨(R u85 Z1062 85),Z2019,(R Z3184 u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u121 Z2109 121),(R Z3260 u123 123)⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,Z1341,Z2439,Z3517⟩,⟨(R (R Z588 u28 28) u44 44),Z1559,(R u50 Z2771 50),Z3733⟩,⟨(R u50 (R u20 Z896 20) 50),(R Z1844 u44 44),(R u57 Z2928 57),Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R (R u107 Z2222 107) u123 123),Z3326⟩,⟨⟨Z405,(R Z4120 u106 106),Z405,Z405⟩,(R Z1389 u123 123),(R u50 Z2563 50),Z3575⟩,⟨Z699,Z1597,Z2826,Z3776⟩,⟨Z954,(R u37 Z1910 37),(R u57 Z3012 57),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4053 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2340,Z3394⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,(R u85 Z1488 85),(R Z2642 u123 123),Z3617⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2863,Z3823⟩,⟨(R (R u20 Z1011 20) u28 28),(R u37 Z1972 37),(R u121 Z3143 121),Z3947⟩⟩,⟨⟨⟨Z156,(R Z4074 u96 96),Z156,Z156⟩,Z1305,Z2385,Z3447⟩,⟨Z520,Z1521,Z2700,Z3658⟩,⟨Z793,Z1765,Z2910,Z3868⟩,⟨(R u85 Z1068 85),Z2028,(R Z3206 u122 122),(R Z3969 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3996 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R Z2138 u44 44),Z3292⟩,⟨⟨Z334,(R (R Z4103 u100 100) u106 106),Z334,Z334⟩,(R Z1362 u28 28),(R Z2457 u44 44),Z3524⟩,⟨(R Z639 u5 5),Z1563,Z2795,Z3747⟩,⟨(R u50 Z901 50),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4038 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R u101 Z2304 101),Z3333⟩,⟨⟨(R u1 Z421 1),(R Z4135 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1393 u123 123),Z2594,Z3589⟩,⟨Z718,(R Z1601 u96 96),Z2837,Z3783⟩,⟨Z982,(R u101 Z1933 101),(R u124 (R u108 Z3098 108) 124),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2344,Z3424⟩,⟨⟨Z479,Z4163,Z479,Z479⟩,Z1501,Z2647,Z3632⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),(R Z2884 u64 64),Z3827⟩,⟨(R (R u20 Z1015 20) u28 28),(R u101 Z1996 101),Z3158,Z3954⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4079 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1312 u28 28),Z2392,Z3456⟩,⟨(R Z538 u43 43),Z1536,(R u37 (R u21 Z2720 21) 37),Z3665⟩,⟨Z797,(R Z1791 u43 43),(R u57 Z2916 57),Z3876⟩,⟨(R u21 Z1077 21),Z2035,Z3211,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4004,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1132 21),Z2142,Z3317⟩,⟨⟨Z379,(R Z4109 u100 100),Z379,Z379⟩,(R Z1366 u28 28),Z2488,Z3563⟩,⟨Z647,Z1571,Z2806,Z3758⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3917⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1191,Z2325,Z3339⟩,⟨⟨Z455,(R Z4140 u112 112),Z455,Z455⟩,(R u21 Z1449 21),Z2617,Z3602⟩,⟨Z723,Z1620,Z2841,Z3789⟩,⟨(R u20 Z992 20),Z1957,(R u57 Z3111 57),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),Z2348,Z3432⟩,⟨Z491,Z1511,Z2653,Z3644⟩,⟨Z776,Z1723,Z2894,Z3831⟩,⟨(R u21 Z1052 21),Z2009,(R Z3180 u64 64),Z3959⟩⟩,⟨⟨⟨Z247,(R Z4085 u112 112),Z247,Z247⟩,Z1316,(R u107 Z2420 107),Z3501⟩,⟨Z555,Z1546,(R u101 (R u85 Z2746 85) 101),Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),(R u57 Z2920 57),Z3880⟩,⟨(R u21 Z1082 21),(R (R Z2059 u100 100) u112 112),(R Z3234 u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3987 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u57 Z2083 57),Z3257⟩,⟨⟨Z285,Z4093,Z285,Z285⟩,(R Z1338 u122 122),(R u107 Z2427 107),Z3512⟩,⟨Z567,Z1556,Z2767,Z3712⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1840 u44 44),(R u57 Z2925 57),Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R u108 (R u107 Z2201 107) 108),Z3322⟩,⟨⟨Z402,(R Z4117 u106 106),Z402,Z402⟩,Z1375,(R u50 Z2553 50),Z3570⟩,⟨Z690,Z1592,Z2815,Z3763⟩,⟨(R u20 Z944 20),(R u37 Z1907 37),(R u57 (R u50 Z2955 50) 57),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4050 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z1200 20),Z2335,Z3375⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,Z1470,Z2636,Z3614⟩,⟨Z749,(R (R Z1631 u28 28) u64 64),Z2856,Z3816⟩,⟨(R u20 Z1005 20),(R u37 Z1962 37),(R u121 Z3132 121),Z3944⟩⟩,⟨⟨⟨(R u20 Z151 20),(R (R Z4070 u96 96) u112 112),(R u20 Z151 20),(R u20 Z151 20)⟩,(R u121 Z1274 121),(R (R Z2377 u106 106) u112 112),Z3439⟩,⟨Z515,Z1516,(R u50 (R u20 Z2663 20) 50),Z3653⟩,⟨Z787,(R u50 Z1729 50),Z2907,Z3854⟩,⟨(R u85 Z1064 85),Z2022,Z3188,(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3993 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),Z2122,(R Z3262 u123 123)⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,Z1355,Z2444,Z3519⟩,⟨(R (R Z589 u28 28) u44 44),Z1560,Z2777,Z3735⟩,⟨(R u20 Z897 20),(R u37 Z1875 37),(R u57 Z2929 57),Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4035 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u37 Z2278 37),Z3327⟩,⟨⟨(R u1 Z408 1),(R Z4122 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1390 u123 123),(R u50 Z2564 50),Z3577⟩,⟨Z705,Z1598,Z2829,Z3778⟩,⟨Z956,(R u37 Z1911 37),(R u57 Z3014 57),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,Z2341,Z3395⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,(R u85 Z1493 85),(R Z2644 u123 123),Z3618⟩,⟨Z766,(R u37 (R u1 Z1672 1) 37),Z2869,Z3824⟩,⟨(R u20 Z1012 20),(R u101 Z1985 101),(R u121 Z3144 121),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4075 u96 96),(R u20 Z157 20),(R u20 Z157 20)⟩,(R Z1309 u28 28),Z2386,Z3449⟩,⟨Z524,Z1525,(R u37 (R u21 Z2710 21) 37),Z3660⟩,⟨Z794,Z1771,Z2911,Z3873⟩,⟨(R u85 Z1069 85),Z2029,(R Z3207 u122 122),(R Z3970 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3999 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R Z2139 u44 44),(R u124 Z3295 124)⟩,⟨⟨Z335,(R (R Z4105 u100 100) u112 112),Z335,Z335⟩,(R Z1363 u28 28),(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨(R Z640 u5 5),Z1566,Z2799,Z3752⟩,⟨(R u50 Z903 50),(R u101 Z1889 101),(R u121 Z2942 121),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R u101 Z2310 101),Z3334⟩,⟨⟨(R u65 Z434 65),(R Z4136 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 Z1424 124),Z2613,Z3598⟩,⟨Z720,(R Z1603 u96 96),Z2838,Z3784⟩,⟨(R Z983 u84 84),(R u101 Z1934 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1239 57),Z2345,Z3425⟩,⟨⟨Z480,Z4164,Z480,Z480⟩,Z1503,(R u50 Z2648 50),Z3635⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),(R Z2885 u64 64),Z3828⟩,⟨(R u21 Z1044 21),(R u101 Z1997 101),Z3167,Z3955⟩⟩,⟨⟨⟨Z163,(R Z4080 u100 100),Z163,Z163⟩,Z1313,Z2402,Z3460⟩,⟨Z550,Z1543,(R u101 (R u85 Z2736 85) 101),Z3666⟩,⟨Z805,(R u107 Z1808 107),(R u57 Z2917 57),Z3877⟩,⟨(R u21 Z1078 21),Z2047,Z3231,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R Z2143 u44 44),Z3318⟩,⟨⟨Z388,(R Z4110 u100 100),Z388,Z388⟩,Z1367,(R u57 (R u50 Z2490 50) 57),Z3564⟩,⟨Z648,Z1572,Z2811,Z3759⟩,⟨Z936,(R u101 Z1898 101),(R u57 (R u50 Z2951 50) 57),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u20 Z1193 20),Z2329,Z3341⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,(R u21 Z1452 21),Z2618,Z3604⟩,⟨Z724,(R Z1627 u28 28),Z2849,Z3791⟩,⟨(R u20 Z995 20),Z1958,(R u57 Z3112 57),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4065 u96 96),Z141,Z141⟩,(R u57 Z1251 57),Z2353,Z3433⟩,⟨Z502,Z1512,(R u20 Z2654 20),Z3645⟩,⟨Z777,(R u50 Z1724 50),Z2896,Z3832⟩,⟨(R u21 Z1057 21),Z2011,(R Z3181 u64 64),Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4086 u112 112),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1319,(R u107 Z2421 107),Z3505⟩,⟨(R u107 Z556 107),(R Z1547 u96 96),Z2753,Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),Z1819,(R u57 Z2921 57),Z3881⟩,⟨(R u21 Z1083 21),(R (R Z2062 u100 100) u112 112),(R Z3235 u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u121 (R u107 Z2102 107) 121),(R Z3258 u123 123)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,(R Z1339 u122 122),Z2428,Z3514⟩,⟨Z570,Z1557,Z2768,Z3713⟩,⟨Z883,(R Z1842 u44 44),(R u57 Z2926 57),Z3886⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R u108 (R u107 Z2203 107) 108),Z3323⟩,⟨⟨Z403,(R Z4118 u106 106),Z403,Z403⟩,Z1378,(R u50 Z2560 50),Z3572⟩,⟨Z697,Z1595,Z2823,Z3764⟩,⟨(R u20 Z945 20),(R u37 Z1908 37),(R u57 Z2956 57),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2336,Z3380⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R u85 Z1475 85),Z2639,Z3615⟩,⟨Z760,(R (R Z1632 u28 28) u64 64),Z2859,Z3817⟩,⟨(R u20 Z1008 20),(R u37 Z1969 37),(R u121 Z3137 121),Z3945⟩⟩,⟨⟨⟨Z154,(R Z4072 u96 96),Z154,Z154⟩,Z1288,(R (R Z2378 u106 106) u112 112),Z3445⟩,⟨Z517,Z1518,(R u20 Z2666 20),Z3654⟩,⟨Z789,(R u50 Z1732 50),Z2908,Z3861⟩,⟨(R u85 Z1065 85),Z2023,Z3193,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3994 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),Z2135,(R Z3263 u123 123)⟩,⟨⟨(R Z323 u5 5),Z4101,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1358,Z2450,Z3521⟩,⟨(R (R Z590 u28 28) u44 44),Z1561,Z2793,Z3742⟩,⟨(R u50 (R u20 Z898 20) 50),(R u37 Z1879 37),(R u121 Z2939 121),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R u37 Z2285 37),Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4123 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1391 u123 123),(R u50 Z2565 50),Z3578⟩,⟨Z706,Z1599,Z2830,Z3780⟩,⟨Z962,(R u37 Z1913 37),(R u124 (R u108 Z3095 108) 124),(R (R Z3928 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4056 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1230 u84 84) u96 96),Z2342,Z3412⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,Z1496,(R Z2645 u123 123),Z3619⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R Z2880 u64 64),Z3825⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z1986 101),(R u121 Z3150 121),(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4077 u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1310 u28 28),Z2390,Z3452⟩,⟨Z529,Z1532,(R u37 (R u21 Z2716 21) 37),Z3661⟩,⟨Z795,Z1775,(R u57 Z2914 57),Z3874⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,(R Z3209 u122 122),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4000 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R Z2140 u44 44),(R u124 Z3301 124)⟩,⟨⟨(R Z349 u69 69),(R Z4107 u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1364 u28 28),(R (R Z2460 u44 44) u64 64),Z3545⟩,⟨(R Z643 u5 5),Z1569,(R Z2802 u114 114),Z3754⟩,⟨Z926,(R u101 Z1890 101),(R u121 Z2943 121),Z3914⟩⟩,⟨⟨⟨Z87,(R Z4041 u112 112),Z87,Z87⟩,(R u20 Z1187 20),(R u101 Z2311 101),Z3335⟩,⟨⟨(R u65 Z437 65),(R Z4137 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1441 u76 76) u84 84) u96 96),Z2615,Z3599⟩,⟨Z721,Z1608,Z2839,Z3786⟩,⟨(R Z985 u84 84),(R u101 Z1935 101),Z3105,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),Z2346,Z3427⟩,⟨⟨Z481,Z4167,Z481,Z481⟩,Z1504,(R u50 Z2650 50),Z3639⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),Z2886,Z3829⟩,⟨(R u21 Z1046 21),(R u101 Z1998 101),Z3178,Z3956⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4081 u106 106),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R Z1314 u28 28),(R Z2404 u43 43),Z3467⟩,⟨(R u107 Z551 107),Z1544,(R u101 (R u85 Z2742 85) 101),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),(R u107 Z1809 107),(R u57 Z2918 57),Z3878⟩,⟨(R u21 Z1080 21),Z2053,(R Z3232 u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u108 (R u107 Z2197 107) 108),Z3319⟩,⟨⟨Z389,(R Z4112 u100 100),Z389,Z389⟩,Z1368,(R Z2537 u114 114),Z3566⟩,⟨Z651,Z1573,Z2812,Z3760⟩,⟨(R u20 Z941 20),(R u101 (R Z1904 u69 69) 101),(R u57 Z2952 57),(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z1195 20),Z2330,Z3351⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,(R u21 Z1455 21),Z2630,Z3608⟩,⟨Z743,(R (R Z1628 u28 28) u64 64),Z2850,Z3792⟩,⟨(R u20 Z996 20),(R u37 Z1959 37),(R u57 Z3117 57),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z148,(R Z4066 u96 96),Z148,Z148⟩,(R u121 Z1265 121),Z2354,Z3434⟩,⟨(R (R Z507 u76 76) u106 106),Z1513,(R u20 Z2657 20),Z3649⟩,⟨Z780,(R u50 Z1726 50),Z2900,Z3833⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2016,(R Z3182 u64 64),Z3962⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4089,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1325,Z2424,Z3508⟩,⟨(R u107 Z557 107),(R Z1550 u96 96),(R u50 Z2764 50),Z3707⟩,⟨(R u85 (R u65 Z862 65) 85),Z1822,(R u57 Z2922 57),Z3882⟩,⟨(R u21 Z1085 21),Z2064,(R Z3236 u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u121 (R u107 Z2106 107) 121),(R Z3259 u123 123)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,(R Z1340 u122 122),Z2437,Z3515⟩,⟨(R Z586 u28 28),Z1558,(R u50 Z2770 50),Z3715⟩,⟨(R u20 Z894 20),(R Z1843 u44 44),(R u57 Z2927 57),(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z61,Z4016,Z61,Z61⟩,(R u85 Z1166 85),(R u108 (R u107 Z2205 107) 108),Z3325⟩,⟨⟨Z404,(R Z4119 u106 106),Z404,Z404⟩,Z1381,(R u50 Z2562 50),Z3574⟩,⟨Z698,Z1596,Z2824,Z3775⟩,⟨(R u20 Z946 20),(R u37 Z1909 37),(R u57 Z3010 57),(R (R Z3925 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1206,Z2339,Z3388⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R u85 Z1487 85),(R Z2641 u123 123),Z3616⟩,⟨Z761,Z1659,Z2862,Z3820⟩,⟨(R (R u20 Z1010 20) u28 28),(R u37 Z1970 37),(R u121 Z3138 121),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4073 u96 96),(R u20 Z155 20),(R u20 Z155 20)⟩,Z1296,Z2382,Z3446⟩,⟨Z518,Z1519,(R u124 Z2678 124),Z3656⟩,⟨Z790,Z1734,Z2909,Z3866⟩,⟨(R u85 Z1066 85),Z2025,(R Z3205 u122 122),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3995 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),Z2136,(R u124 Z3291 124)⟩,⟨⟨Z331,Z4102,Z331,Z331⟩,Z1361,(R (R Z2456 u44 44) u64 64),Z3522⟩,⟨(R (R Z591 u28 28) u44 44),Z1562,Z2794,Z3746⟩,⟨(R u50 (R u20 Z899 20) 50),(R u37 Z1880 37),(R u121 Z2940 121),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),Z2299,Z3331⟩,⟨⟨(R u1 Z417 1),(R Z4134 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1392 u123 123),(R u50 Z2567 50),Z3579⟩,⟨Z708,(R Z1600 u96 96),Z2832,Z3782⟩,⟨Z980,(R u37 Z1915 37),(R u124 (R u108 Z3097 108) 124),(R (R Z3929 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1233 u84 84) u96 96),Z2343,Z3417⟩,⟨⟨Z478,Z4161,Z478,Z478⟩,Z1500,(R Z2646 u123 123),Z3620⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),(R Z2881 u64 64),Z3826⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z1987 101),Z3155,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4078 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1311 u28 28),Z2391,Z3454⟩,⟨(R Z534 u43 43),Z1533,(R u37 (R u21 Z2719 21) 37),Z3663⟩,⟨Z796,(R Z1787 u43 43),(R u57 Z2915 57),Z3875⟩,⟨Z1076,Z2034,(R Z3210 u122 122),Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u21 Z1131 21),(R Z2141 u44 44),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z352 u69 69),(R Z4108 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1365 u28 28),(R (R Z2461 u44 44) u64 64),Z3546⟩,⟨Z645,Z1570,(R Z2804 u114 114),Z3756⟩,⟨(R (R Z931 u84 84) u114 114),(R u101 Z1894 101),(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u20 Z1189 20),(R u101 Z2322 101),Z3337⟩,⟨⟨(R u65 Z443 65),(R Z4139 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2616,Z3601⟩,⟨Z722,Z1609,Z2840,Z3787⟩,⟨(R u20 Z990 20),(R u101 Z1939 101),(R u57 Z3106 57),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),Z2347,Z3430⟩,⟨Z484,Z1507,(R u50 (R u20 Z2651 20) 50),Z3641⟩,⟨Z775,Z1712,Z2893,Z3830⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R Z3179 u64 64),Z3957⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4082 u106 106),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,Z1315,(R Z2408 u43 43),Z3500⟩,⟨(R u107 Z554 107),Z1545,(R u101 (R u85 Z2745 85) 101),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),(R u107 Z1811 107),(R u57 Z2919 57),Z3879⟩,⟨(R u21 Z1081 21),(R (R Z2058 u100 100) u112 112),(R Z3233 u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u108 (R u107 Z2198 107) 108),Z3320⟩,⟨⟨Z400,(R Z4113 u100 100),Z400,Z400⟩,Z1369,(R u50 Z2548 50),Z3568⟩,⟨Z657,Z1579,Z2813,Z3761⟩,⟨(R u20 Z942 20),Z1905,(R u57 Z2953 57),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1197,Z2332,Z3353⟩,⟨⟨Z462,Z4150,Z462,Z462⟩,(R u21 Z1456 21),Z2632,Z3610⟩,⟨Z747,(R (R Z1629 u28 28) u64 64),Z2852,Z3810⟩,⟨(R u20 Z999 20),(R u37 Z1960 37),(R u57 Z3118 57),Z3940⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4067 u96 96) u100 100),(R u20 Z149 20),(R u20 Z149 20)⟩,(R u121 Z1268 121),Z2365,Z3436⟩,⟨Z512,Z1514,(R u50 Z2659 50),Z3651⟩,⟨Z783,Z1727,Z2903,Z3835⟩,⟨(R u85 Z1060 85),Z2017,Z3183,Z3964⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4090,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1336 u122 122),(R u107 Z2425 107),Z3509⟩,⟨(R u107 Z558 107),Z1553,(R u50 Z2765 50),Z3708⟩,⟨(R u85 (R u65 Z868 65) 85),Z1825,(R u57 Z2923 57),Z3883⟩,⟨(R u21 Z1086 21),(R u57 Z2070 57),Z3237,Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
