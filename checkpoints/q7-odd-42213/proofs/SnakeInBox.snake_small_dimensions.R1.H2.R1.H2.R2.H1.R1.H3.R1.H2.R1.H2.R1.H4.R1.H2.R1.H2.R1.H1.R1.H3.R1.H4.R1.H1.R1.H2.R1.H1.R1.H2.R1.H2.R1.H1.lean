import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2731181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (lf 1035923583015338118) (lf 1794253) (lf 16712016103)) (node (node (lf 15944059559941) (lf 125354526933016) (lf 15944059559941) (lf 15944059559941)) (lf 11879702673) (lf 8043744303020015894674) (lf 1007735)) (node (node (lf 84023517438318590189256710) (lf 123156577386536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311925) (lf 9150593986187843141784) (lf 17114816731)) (node (node (lf 8191210140627843072142) (lf 16644735060) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55530236715013) (lf 8265145767599913156766) (lf 3326241))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 13758931085) (lf 9150634525732254580904)) (node (node (lf 113810124972175) (lf 126454307012636) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 103367511432038939215151174) (lf 2023651)) (node (node (lf 119307280507017) (lf 12080472116) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971885) (lf 51133398294557) (lf 14093884496544902529086)) (node (node (lf 87045020344130017658339344) (lf 138553498501216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1630279) (lf 6913040483) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 14966972615) (lf 139104127590573)) (node (node (lf 7674638256168252833928) (lf 16644292638) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 516119) (lf 9076798001593970114710) (lf 16712114405)) (node (node (lf 102815008776339) (lf 138551351017536) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117023) (lf 123709890928797) (lf 2072769)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 127008023109831) (lf 9003074085041039229124) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 16644177936) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 14027432081) (lf 1958125)) (node (node (lf 46730922074117) (lf 15033720928) (lf 46730922074117) (lf 46730922074117)) (lf 4228358203) (lf 123709622509721) (lf 17114800375)) (node (node (lf 990879889489084556) (lf 17047249022) (lf 990879889489084556) (lf 990879889489084556)) (lf 12953559201) (lf 53332689936415) (lf 3514795)) (node (lf 125906229502117) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 1925327) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 16644243480) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 102762974726248130400632852) (lf 1007699)) (node (node (lf 118208171548823) (lf 16644374568) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810909) (lf 14832853203) (lf 2072701)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 117111747322053) (lf 53332555800609) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 1695823) (lf 1007723)) (node (node (lf 927837191354310790) (lf 10940039198) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661834773) (lf 103367511432038939215052822) (lf 2056371)) (node (node (lf 118757524684936) (lf 139650057355316) (lf 118757524684936) (lf 118757524684936)) (lf 4362592315) (lf 53332555767837) (lf 17114816735)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 47833655336967) (lf 1876069) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 16040714383) (lf 69826438291503)) (node (node (lf 1812127763) (lf 11275624488) (lf 1812127763) (lf 1812127763)) (lf 3422871575) (lf 48934106603545) (lf 16980549845)) (node (node (lf 981886983818403986) (lf 14227767363) (lf 981886983818403986) (lf 981886983818403986)) (lf 1144019871287689374) (lf 9298167940976811344076) (lf 1144052860462039232)) (node (lf 1351843) (lf 7896134315035445444742) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 1728595) (lf 16040730801)) (node (node (lf 83417800140907063963435012) (lf 2031779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12685107355) (lf 123709622493385) (lf 17114783959)) (node (node (lf 990895282853224588) (lf 125357748158536) (lf 990895282853224588) (lf 990895282853224588)) (lf 581699) (lf 69825364418639) (lf 3326223)) (node (lf 1368103) (lf 128107668906181) (lf 9076870068535266164902) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 5436448837) (lf 15638241449)) (node (node (lf 918828892453732493) (lf 92369446043676) (lf 918828892453732493) (lf 918828892453732493)) (lf 12953460905) (lf 119311307530437) (lf 679987)) (node (node (lf 963857191810515078) (lf 12080144436) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115557187741) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 53330676293663) (lf 16644751446) (lf 53330676293663) (lf 53330676293663)) (lf 117111478853765) (lf 12986944728738600452128) (lf 3309867))) (node (node (node (lf 882795696314450053) (lf 3219847) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288703013) (lf 5436465167) (lf 2056427)) (node (node (lf 82209907429036952849072136) (lf 13087522846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025196665124454420) (lf 135804653084887) (lf 9224480056518695862450)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 8523358271) (lf 68725718556749) (lf 2089209)) (node (node (lf 106113677910161) (lf 16644882534) (lf 106113677910161) (lf 106113677910161)) (lf 98531217785703672605851654) (lf 107598678076773038304280644) (lf 3227973))) (node (node (node (lf 40133315338247) (lf 10939924496) (lf 40133315338247) (lf 40133315338247)) (lf 4228259887) (lf 53331750395977) (lf 16040911055)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (lf 434201) (lf 53332287332377) (lf 16443416757)) (node (node (lf 33537319477269) (lf 15033172035) (lf 33537319477269) (lf 33537319477269)) (lf 4362592317) (lf 1826911) (lf 3219847)) (node (lf 1351717) (lf 44535120453701) (lf 61029942616103) (lf 3391829))) (node (node (node (lf 110512261111941) (lf 98966247473176) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 6107619411) (lf 15906513073)) (node (node (lf 47830433718291) (lf 17046986878) (lf 47830433718291) (lf 47830433718291)) (lf 16845889723) (lf 119311307448473) (lf 16712114393)) (node (node (lf 86441664369572614550765582) (lf 138551887888456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1630403) (lf 140202699612375) (lf 3326229)) (node (lf 6912532487) (lf 7969930299079227113608) (lf 57731273498665) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 14027432133) (lf 16712016073)) (node (node (lf 9961593105863934074886) (lf 116558702215196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187603) (lf 1098997070630109380) (lf 2007267)) (node (node (lf 2214797333) (lf 117659824472116) (lf 2214797333) (lf 2214797333)) (lf 106115557138589) (lf 53332555817045) (lf 16980353213)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 125908377182341) (lf 123709890961617) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 7449731087) (lf 13429720636300764741676)) (node (node (lf 7674566190327676371080) (lf 123155906297886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 134153036538034) (lf 8191327264458147414166) (lf 8389566517)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 8523341871) (lf 123709890978005) (lf 2089153)) (node (node (lf 106113677893777) (lf 2031851) (lf 106113677893777) (lf 106113677893777)) (lf 113812943986823) (lf 107598678076773038304034852) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 14027448521) (lf 140203773452495)) (node (node (lf 46730922074131) (lf 14228414548) (lf 46730922074131) (lf 46730922074131)) (lf 4362510377) (lf 136903762043093) (lf 1040503)) (node (node (lf 121506840682651) (lf 2031811) (lf 121506840682651) (lf 121506840682651)) (lf 11806208975238779502624) (lf 53332690001999) (lf 3326211)) (node (lf 99517413531813) (lf 99135754527527676485877828) (lf 108203214782563297027211302) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 14295916691) (lf 974965)) (node (node (lf 5838675991) (lf 13087604776) (lf 5838675991) (lf 5838675991)) (lf 1548349) (lf 136904298930329) (lf 8389615675)) (node (node (lf 7010483411371519295630) (lf 125358553464916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 46734412161093) (lf 122609976598687) (lf 3326235)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 15638257893) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1925325) (lf 15638257865)) (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 1744981) (lf 974931)) (node (node (lf 87421443301523) (lf 125355600674856) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311917) (lf 9150593986187708924056) (lf 17114816699)) (node (node (lf 8191210140077751713934) (lf 138552693194836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55531042086981) (lf 9371954918371161129118) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 15906611405) (lf 893035)) (node (node (lf 96217938911367) (lf 16644276252) (lf 96217938911367) (lf 96217938911367)) (lf 12550824083) (lf 103366625961301253300994070) (lf 2023635)) (node (node (lf 119307817394313) (lf 15772057652) (lf 119307817394313) (lf 119307817394313)) (lf 139100905971869) (lf 68725718605853) (lf 14093884496544902398014)) (node (node (lf 88521357631641) (lf 139653010145376) (lf 88521357631641) (lf 88521357631641)) (lf 47834058006599) (lf 106993846205060452603936802) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 138549069316126) (lf 1204243) (lf 1204243)) (lf 319511) (lf 1777753) (lf 16712114389)) (node (node (lf 120407194820755) (lf 139650862661696) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866527) (lf 139103053717709) (lf 2040033)) (node (node (lf 319523) (lf 16913465468) (lf 319523) (lf 319523)) (lf 118211393151111) (lf 9003074085041039229092) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 15101206729) (lf 16040960177)) (node (node (lf 46732801155093) (lf 15436374118) (lf 46732801155093) (lf 46732801155093)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 16712130791)) (node (node (lf 990895282853224602) (lf 116561655005256) (lf 990895282853224602) (lf 990895282853224602)) (lf 12953460897) (lf 69825498701855) (lf 3547567)) (node (lf 125906229436549) (lf 119310502125765) (lf 9076870068535266394278) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 1794243) (lf 128108608430249)) (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 12953460909) (lf 102762974708232082422267924) (lf 1007667)) (node (node (lf 118207768879239) (lf 138549740404776) (lf 118207768879239) (lf 118207768879239)) (lf 68723570745373) (lf 16846135515) (lf 68727732019293)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (lf 125907840344261) (lf 12986944728738600517712) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 5436465223) (lf 1941739)) (node (node (lf 1187857) (lf 92369580261406) (lf 1187857) (lf 1187857)) (lf 29140480991253) (lf 103367511432038389123694614) (lf 1859795)) (node (node (lf 972865490711134344) (lf 12885450816) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956091) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 88521357598865) (lf 139653278580836) (lf 88521357598865) (lf 88521357598865)) (lf 56629748359175) (lf 59930162520133) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 83572547584016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1712209) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 12080021539) (lf 10403111059) (lf 10403111059)) (lf 11437512784544167936022) (lf 53332287348809) (lf 16980549813)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 1144019871287591070) (lf 9298167940976811344028) (lf 3162371)) (node (lf 1368227) (lf 8486430125394151096454) (lf 9003074085041038983332) (lf 3178833))) (node (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 5839167571) (lf 1941737)) (node (node (lf 83418980732527781374738436) (lf 16912449571) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16845873339) (lf 136904298930389) (lf 16577781975)) (node (node (lf 1302559) (lf 13422649416) (lf 1302559) (lf 1302559)) (lf 680003) (lf 69825364418591) (lf 3522833)) (node (lf 6912548903) (lf 119310502109321) (lf 9076870067985174806694) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 6241787981) (lf 136904835899593)) (node (node (lf 918828892453707908) (lf 98966515908636) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879653521) (lf 9003002018649834406084) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 13087703092) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 16846119067) (lf 14020088513050138345532)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 125907571875973) (lf 12986944728738332016672) (lf 3326251))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 6375989319) (lf 1941613)) (node (node (lf 114908697059469) (lf 109961766567966) (lf 114908697059469) (lf 114908697059469)) (lf 103915996995749) (lf 119311441649815) (lf 2007157)) (node (node (lf 50029859676187) (lf 117660629778496) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956063) (lf 51132995575837) (lf 17114800353)) (node (node (lf 88521223381137) (lf 138553901154406) (lf 88521223381137) (lf 88521223381137)) (lf 98531217821735768159698950) (lf 107598678076773038304280612) (lf 3211591))) (node (node (node (lf 40133852209157) (lf 92368640737296) (lf 40133852209157) (lf 40133852209157)) (lf 3288719375) (lf 53331750395921) (lf 16040911023)) (node (node (lf 14161240211) (lf 1597603) (lf 14161240211) (lf 14161240211)) (lf 532521) (lf 48933972287513) (lf 2023543)) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356260897) (lf 53332690034775) (lf 3227907)) (node (lf 55528357437477) (lf 57729259987013) (lf 108203214782563847118798918) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 5839151123) (lf 1908945)) (node (node (lf 2080579607) (lf 98967321215016) (lf 2080579607) (lf 2080579607)) (lf 12550824091) (lf 136903762026649) (lf 1121531563521933528)) (node (node (lf 105014166282391) (lf 139651399532616) (lf 105014166282391) (lf 105014166282391)) (lf 1728707) (lf 122610245099679) (lf 3211543)) (node (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 57731273269289) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 14832771277) (lf 16712016041)) (node (node (lf 87420906365063) (lf 117658213859356) (lf 87420906365063) (lf 87420906365063)) (lf 483379) (lf 1098999269653364932) (lf 2007251)) (node (node (lf 84628054144109948558278664) (lf 123157382692916) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472885) (lf 68725987057755) (lf 9335178535360133824700)) (node (node (lf 53328528744465) (lf 15033262176) (lf 53328528744465) (lf 53328528744465)) (lf 7822338331541218279556) (lf 15101305041) (lf 3522869))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 14027448519) (lf 16980484325)) (node (node (lf 7674638247921714299016) (lf 125354929586206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 134152566751396) (lf 9076798002144061571222) (lf 7852564565)) (node (node (lf 102815008792731) (lf 12885778496) (lf 102815008792731) (lf 102815008792731)) (lf 8523341855) (lf 139103053766869) (lf 2072825)) (node (node (lf 106113677861009) (lf 16912449643) (lf 106113677861009) (lf 106113677861009)) (lf 127008023060679) (lf 128108474425509) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 109960827043856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449600047) (lf 114912858284177) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 14362001443) (lf 46731190509587) (lf 46731190509587)) (lf 4362510361) (lf 119311441764505) (lf 7986798679)) (node (node (lf 121508719763613) (lf 16912449603) (lf 121508719763613) (lf 121508719763613)) (lf 12953575585) (lf 69825498701911) (lf 3350935)) (node (lf 99517145063557) (lf 99135164195684672269221896) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 7379382255801213173892) (lf 116558433779736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702697) (lf 14698602707) (lf 1007733)) (node (node (lf 5838659603) (lf 109962437656616) (lf 5838659603) (lf 5838659603)) (lf 68723839311931) (lf 136903761928345) (lf 8523833435)) (node (node (lf 8191075032088930599054) (lf 126458065109076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55530505183301) (lf 140202699579551) (lf 3440925)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 136904835916005) (lf 3228003))))) (node (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 1695939) (lf 15638257833)) (node (node (lf 42333143965709) (lf 10201423896) (lf 42333143965709) (lf 42333143965709)) (lf 97318390276241) (lf 102762974726248130400632900) (lf 974899)) (node (node (lf 118207768879251) (lf 126455112319016) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311901) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 1843297) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 14832738445) (lf 909419)) (node (node (lf 113810124955783) (lf 138548935098396) (lf 113810124955783) (lf 113810124955783)) (lf 837768498751226002) (lf 103367511432038939215151126) (lf 2023603)) (node (node (lf 87971199107208) (lf 16644472884) (lf 87971199107208) (lf 87971199107208)) (lf 9298023808194401632412) (lf 53332555767885) (lf 14093884496544365527102)) (node (node (lf 88521357631633) (lf 15301697636) (lf 88521357631633) (lf 88521357631633)) (lf 56630151028807) (lf 15504023779) (lf 3178813))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 13893165199) (lf 1957999)) (node (node (lf 1543675923) (lf 139648580960286) (lf 1543675923) (lf 1543675923)) (lf 4228276263) (lf 53332287348821) (lf 16712114357)) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (lf 140200551768223) (lf 121510330736797) (lf 2040001)) (node (node (lf 417827) (lf 17047683198) (lf 417827) (lf 417827)) (lf 127008023044231) (lf 8707908163813707907236) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 14027399313) (lf 1958121)) (node (node (lf 46731190509573) (lf 1925283) (lf 46731190509573) (lf 46731190509573)) (lf 12819341499) (lf 119311441666201) (lf 16712130775)) (node (node (lf 8117414157133615939724) (lf 117661166649416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 869299194305052832) (lf 69825364451415) (lf 3383707)) (node (lf 6641602578041397330052) (lf 110514274869385) (lf 8781695141208057757862) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 1925339) (lf 16712016101)) (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 102762974726246480931749908) (lf 811091)) (node (node (lf 118208171532435) (lf 139649252048936) (lf 118208171532435) (lf 118208171532435)) (lf 95507501207548606221221916) (lf 14832853147) (lf 14020088513050675347548)) (node (node (lf 53328528793625) (lf 14362173526) (lf 53328528793625) (lf 53328528793625)) (lf 112713432342661) (lf 106389051217826615441096736) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 6376005711) (lf 1958123)) (node (node (lf 44531361882121) (lf 98966650126366) (lf 44531361882121) (lf 44531361882121)) (lf 4094074901) (lf 119311441748167) (lf 1859763)) (node (node (lf 118757994471560) (lf 13087801408) (lf 118757994471560) (lf 118757994471560)) (lf 4362592303) (lf 53332555702301) (lf 17114833145)) (node (node (lf 106113677910169) (lf 15435915366) (lf 106113677910169) (lf 106113677910169)) (lf 56630687948871) (lf 59930162520101) (lf 3522881))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 53331750412361) (lf 13503584176538449985582)) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (lf 532533) (lf 53332287348761) (lf 16443547861)) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (lf 1144019321196232862) (lf 9298167940976811278492) (lf 3187075)) (node (lf 1466531) (lf 8486466157489704943750) (lf 1892455) (lf 3211601))) (node (node (node (lf 92919001325701) (lf 10939990040) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 6107603027) (lf 1941713)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (lf 12819325107) (lf 123709622493337) (lf 1144050661371723990)) (node (node (lf 34636696870935) (lf 15772221512) (lf 34636696870935) (lf 34636696870935)) (lf 811075) (lf 69825364353055) (lf 3178773)) (node (lf 3154436103) (lf 128106595131529) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 7315529805) (lf 136904835899561)) (node (node (lf 25840603766799) (lf 105563585773596) (lf 25840603766799) (lf 25840603766799)) (lf 12953460881) (lf 990910679573217476) (lf 2023669)) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 9224371956933029675162) (lf 114852565098911132447113276)) (node (node (lf 53328528777241) (lf 139652339056726) (lf 53328528777241) (lf 53328528777241)) (lf 125908377247941) (lf 12986944727638820388896) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 7449731143) (lf 68726792429645)) (node (node (lf 114908697059465) (lf 116558836432926) (lf 114908697059465) (lf 114908697059465)) (lf 103366241173668) (lf 122609976533143) (lf 8389566565)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341883) (lf 68725718556701) (lf 17114800321)) (node (node (lf 106113677893785) (lf 139653412798566) (lf 106113677893785) (lf 106113677893785)) (lf 118211393167559) (lf 107598678058756990325784612) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 98965710602256) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 53331750363153) (lf 17114718383)) (node (node (lf 945853788618670227) (lf 13423108168) (lf 945853788618670227) (lf 945853788618670227)) (lf 532505) (lf 53332287234073) (lf 8523800679)) (node (node (lf 85837127663781805736230924) (lf 15436636262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4362592289) (lf 69825498701915) (lf 3252619)) (node (lf 55528088969221) (lf 57729796874311) (lf 108203214782563847118798886) (lf 3473749))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 14430150867) (lf 1712305)) (node (node (lf 1677910023) (lf 105564391079976) (lf 1677910023) (lf 1677910023)) (lf 16845856923) (lf 136904298930377) (lf 8523849851)) (node (node (lf 122606352326799) (lf 117661971955796) (lf 122606352326799) (lf 122606352326799)) (lf 1859779) (lf 140202699612319) (lf 3408153)) (node (lf 96218610196615) (lf 8560262138234951729288) (lf 57731139051561) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 14832738501) (lf 15638012073)) (node (node (lf 113809185431687) (lf 123155772080156) (lf 113809185431687) (lf 113809185431687)) (lf 417811) (lf 1098999269854716100) (lf 2007219)) (node (node (lf 88520954929289) (lf 125356405981236) (lf 88520954929289) (lf 88520954929289)) (lf 106115557073053) (lf 53332555816989) (lf 2089087)) (node (node (lf 53330676293657) (lf 15772418144) (lf 53330676293657) (lf 53330676293657)) (lf 8412634141899923931268) (lf 15101304993) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14966989007) (lf 15906676941)) (node (node (lf 7674638256168252850316) (lf 126454441230366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 134153036538020) (lf 9076770979996205891734) (lf 7852433461)) (node (node (lf 120407194837147) (lf 15772155968) (lf 120407194837147) (lf 120407194837147)) (lf 106115691405471) (lf 121510733455517) (lf 16980582593)) (node (node (lf 123708011454617) (lf 16913358972) (lf 123708011454617) (lf 123708011454617)) (lf 118210990497927) (lf 128108474179749) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 117657408552976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 7449468943) (lf 14027448465) (lf 140203773255855)) (node (node (lf 15944596496389) (lf 14362632278) (lf 15944596496389) (lf 15944596496389)) (lf 3557105689) (lf 123709622509769) (lf 974951)) (node (node (lf 121508719730829) (lf 16913031292) (lf 121508719730829) (lf 121508719730829)) (lf 106115557105825) (lf 53332690001951) (lf 3416479)) (node (lf 125906229469349) (lf 99135754527523827993837576) (lf 127008828350631) (lf 3408215))) (node (node (node (lf 7379454313395251101828) (lf 117657945423896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783057) (lf 14430134419) (lf 958563)) (node (node (lf 5838725143) (lf 116559507521576) (lf 5838725143) (lf 5838725143)) (lf 68723570860085) (lf 9150593986187843240136) (lf 8523833403)) (node (node (lf 8191210140627843104918) (lf 14227955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 140202699514015) (lf 3522845)) (node (lf 783718705347707014) (lf 1695949) (lf 128108608659657) (lf 3342691))))) (node (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 1794255) (lf 136904835915977)) (node (node (lf 86321394720901) (lf 15771828248) (lf 86321394720901) (lf 86321394720901)) (lf 11879686313) (lf 102762089264516544363790356) (lf 1007715)) (node (node (lf 87421443301511) (lf 15771959336) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810925) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 18144022470673) (lf 123159664394326) (lf 18144022470673) (lf 18144022470673)) (lf 97926681115943859833552900) (lf 53332689952801) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 15906480269) (lf 876643)) (node (node (lf 927837190414786694) (lf 139648446742556) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 103367511405016791359471638) (lf 2056419)) (node (node (lf 118757994471574) (lf 138550545711156) (lf 118757994471574) (lf 118757994471574)) (lf 1564735) (lf 68725987057749) (lf 14093884494345342271550)) (node (node (lf 106113677910173) (lf 16644866148) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 8634112179769926238370) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 14966972559) (lf 69826438291535)) (node (node (lf 1812111379) (lf 11274616867) (lf 1812111379) (lf 1812111379)) (lf 4228276247) (lf 48934106603593) (lf 16980549861)) (node (node (lf 981886983952629915) (lf 13423370312) (lf 981886983952629915) (lf 981886983952629915)) (lf 1144019871287689390) (lf 139103053717661) (lf 1843393)) (node (node (lf 811043) (lf 139654889193596) (lf 811043) (lf 811043)) (lf 8486466157489772093634) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 85772107743256) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 8265082710607389065360) (lf 1958097)) (node (node (lf 46732801187861) (lf 2031651) (lf 46732801187861) (lf 46732801187861)) (lf 12685107379) (lf 136903762043033) (lf 17114783975)) (node (node (lf 990895282651873420) (lf 123158724870216) (lf 990895282651873420) (lf 990895282651873420)) (lf 565315) (lf 69825364451359) (lf 3211529)) (node (lf 8412490009117514285188) (lf 128106595147913) (lf 9076843046387410583718) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 1053962173398220994) (lf 15638241481)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 102762974726248130400518164) (lf 811059)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 106115557187765) (lf 16846151899) (lf 14020088513050675347516)) (node (node (lf 53328528793617) (lf 15772336214) (lf 53328528793617) (lf 53328528793617)) (lf 125908377215173) (lf 12986944728738600517664) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 7449747535) (lf 1925347)) (node (node (lf 82209907429036952849072140) (lf 105563719991326) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661720085) (lf 122610110881991) (lf 1728691)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 4362592287) (lf 68725987057693) (lf 2089213)) (node (node (lf 123705863954585) (lf 15772467302) (lf 123705863954585) (lf 123705863954585)) (lf 56630687883271) (lf 59930430971973) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 86871082516496) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 53331750412305) (lf 17114718439)) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (lf 434217) (lf 53332287332425) (lf 16443547829)) (node (node (lf 33537051025429) (lf 14362894422) (lf 33537051025429) (lf 33537051025429)) (lf 1581121) (lf 9298167940976408625308) (lf 3195139)) (node (lf 1859747) (lf 1646665) (lf 61029942616163) (lf 3375445))) (node (node (node (lf 110511187370117) (lf 92369177608216) (lf 110511187370117) (lf 110511187370117)) (lf 8781505959783715618958) (lf 5704933395) (lf 1941681)) (node (node (lf 1677910035) (lf 17046683683) (lf 1677910035) (lf 1677910035)) (lf 12819325083) (lf 136903762026697) (lf 16712130777)) (node (node (lf 86441664369572614550798358) (lf 16644636744) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 105785658228184424664121374) (lf 3227925)) (node (lf 6912598055) (lf 8560262142083443769540) (lf 57731273498697) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 7315628109) (lf 128108474212521)) (node (node (lf 43432789811215) (lf 109961632350236) (lf 43432789811215) (lf 43432789811215)) (lf 434227) (lf 1098999269854716114) (lf 2056437)) (node (node (lf 1677910037) (lf 116560312827956) (lf 1677910037) (lf 1677910037)) (lf 106115557138605) (lf 1810525) (lf 14020088509751603462204)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 125907840311429) (lf 15101321433) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 5302181903) (lf 68726792429613)) (node (node (lf 6493974569610265067656) (lf 117658348077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098981675319574692) (lf 9076798002144061571270) (lf 8389566549)) (node (node (lf 10404369013426366930962) (lf 125357211287616) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823216705567) (lf 68725718491165) (lf 2089185)) (node (node (lf 123705863938201) (lf 2031723) (lf 123705863938201) (lf 123705863938201)) (lf 127007486189767) (lf 107598678076771388835266596) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 105562780467216) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 12396576851988690042896) (lf 16040714415)) (node (node (lf 15944596496403) (lf 14227767331) (lf 15944596496403) (lf 15944596496403)) (lf 335897) (lf 119311441764553) (lf 8523800663)) (node (node (lf 103914654638235) (lf 2031683) (lf 103914654638235) (lf 103914654638235)) (lf 4362575905) (lf 53332690034719) (lf 3293443)) (node (lf 88253503491431971867082756) (lf 57729796874309) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 11215841098488869093392) (lf 14698586323) (lf 1071986469257216176)) (node (node (lf 47830433718279) (lf 11274838056) (lf 47830433718279) (lf 47830433718279)) (lf 9224227824150620029082) (lf 123709622395033) (lf 8389615707)) (node (node (lf 105014032031895) (lf 123159530176596) (lf 105014032031895) (lf 105014032031895)) (lf 1613893) (lf 140202699579599) (lf 3522841)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1621353597059530792) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 15906480325) (lf 136904835670185)) (node (node (lf 96217938927759) (lf 125354795368476) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 1761367) (lf 2056439)) (node (node (lf 119307817394327) (lf 126455917625396) (lf 119307817394327) (lf 119307817394327)) (lf 103915996946589) (lf 68725718605909) (lf 14093884496544902529118)) (node (node (lf 53330676293649) (lf 16644833376) (lf 53330676293649) (lf 53330676293649)) (lf 8412670172895966150788) (lf 1859683) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 14027448463) (lf 15906676909)) (node (node (lf 7674638256168252850312) (lf 15771877406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 417815) (lf 9076798002144061472918) (lf 16980582645)) (node (node (lf 102814874558611) (lf 16644571200) (lf 102814874558611) (lf 102814874558611)) (lf 106115691307167) (lf 123709890928845) (lf 2072801)) (node (node (lf 8265006124671624773776) (lf 17046683755) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127007083520135) (lf 130307497435301) (lf 3490121))) (node (node (node (lf 84122371432583) (lf 15771762704) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (lf 4362412057) (lf 136904298930391) (lf 974935)) (node (node (lf 846764701413228684) (lf 17046683715) (lf 846764701413228684) (lf 846764701413228684)) (lf 12953559217) (lf 69825498701903) (lf 3449251)) (node (lf 99517413499013) (lf 99135754527527676485877768) (lf 131407143297191) (lf 3424599))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 14698569875) (lf 958547)) (node (node (lf 5838659591) (lf 117659019165736) (lf 5838659591) (lf 5838659591)) (lf 68723570860061) (lf 8265118743802991411352) (lf 17114833147)) (node (node (lf 8191210140627843104910) (lf 15772319828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 46734143692805) (lf 9371954918371161194702) (lf 3522847)) (node (lf 1035923583082487970) (lf 1679555) (lf 128108608659625) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27261d384cb0941 0x272e07d80ff0005 0xad615a869d0579 0x1bd439149cd83b6) (w 0x274636c833b139f 0x57a4e9c46b0949 0x12124eac2410486 0x1c8a4ebc70d0d12)) (q (w 0xfca4ecc6830d12 0x20dc40049db8c16 0x12a434184a293bb 0x12a6210808e8947) (w 0x1f6a4efc3190571 0x278e3db89e19082 0xe9c2f983dd0946 0x279e2b189d093cb))) (q (q (w 0x1fc44f4c8371069 0x163c4f6c70d13d7 0x27c631a852b13df 0x17162e286990b95) (w 0x103c049809d0175 0x1a1434884a4813b 0x127434d84948b97 0x12ec37583ca892b)) (q (w 0x210441f449d8972 0x1c8c4f9c8330d0b 0x1bd436b856b0e22 0x27de09c815e93eb) (w 0x27e60818107002d 0x1b7c26380fd094d 0x1a8c25f49fb88d6 0x1a5415c44b98972)))) (q (q (q (w 0x27f61c88498897f 0x8b24ffc1af0255 0x4aa500c33d067e 0x16842e94a03835a) (w 0x24bc2778930940b 0x13ec4b14a07927e 0x13c44c04a0989e6 0x21ea504ca0912de)) (q (w 0x2824444887909de 0x13ec27c89669417 0x267c27b896e941b 0x13d443f4a0d941a) (w 0x13d6506888910f2 0x28363ed88410f9d 0x2502507c8370f51 0x250a396c7350e5a))) (q (q (w 0x1cb639689c70e7a 0x1fba508c8310f85 0x285641f8a139082 0x28342454a178b26) (w 0x1a4a50dc4a11433 0x1bca411c7651046 0xef40254a1d8dc6 0x203c41087e0943f)) (q (w 0x288e34685b49443 0x1fc4512c8370fa1 0x284e50987da944f 0x284c2504a298b1a) (w 0x28b63fb87f49457 0x1eae1ac85930f56 0x1f4a517c3bb0979 0x12343bd8a31905a))))) (q (q (q (q (w 0x1a2438f477b82aa 0x28d60ee85c69467 0x125a51bc83b0e21 0xef425c4a398da2) (w 0x28f619887229477 0x8b251fc1b5111d 0x68c0924a4183b2 0x2916141822c9487)) (q (w 0x291e48a84fb1249 0x2652524c1a302f5 0x249a525c6e10dca 0x1f1a526c6c50d7e) (w 0x87c1fd87910fda 0x18b432a822c949f 0x294615082b88cab 0x5a529c61f0de5))) (q (q (w 0x76415a4a55877a 0x121c33f848e94af 0x87c3ad8792890f 0x296623a84968f27) (w 0x271252dc7f10b29 0x28544e84a5d8dae 0x10641fb4a5f8b22 0x256400b4a6187ea)) (q (w 0x1b542ec495991d2 0x139427d89908bb3 0x25bc273896494c7 0x20843ea4a6394c6) (w 0x16d42458a65900a 0x29a6513859494cf 0x1252535c3bd0979 0x123a536c3890a8a)))) (q (q (q (w 0x1fdc3eb4a6994d2 0x29c6293888a94df 0x86a52ac37114a9 0x68c45c4a738522) (w 0x72c10b4a75836e 0x21044044a778392 0x1c8a53cc7ff1013 0x1e4410f4a7b8df6)) (q (w 0x29f64ec84a48f23 0x5a53fc1b50259 0x414454c8a91162 0x22da458c1090216) (w 0x22c446e894f13f2 0x1874148821893f3 0x2a0e41688389503 0x2652542c6c30de5))) (q (q (w 0x14bc3884a878e62 0x2a2e32186769513 0x130c50ec5db1439 0x1c4437a8a86951b) (w 0x614026812c950f 0x2a463a28932951f 0x1b1448c8a93859a 0x1c42546c3bb151a)) (q (w 0x18cc33b4a958a2e 0x143c3948706952f 0x245a287c229044e 0x2612394c915099e) (w 0x1cc44464a998e62 0x21e4267887a9537 0x2a7e3a28930953b 0x24ba550c7110a4e)))))) (q (q (q (q (q (w 0x97c1b24aa38e8a 0x130c5424aa584c6 0x23f2553c6e30bb6 0x20d2554c8fb099e) (w 0xb345514a0f941e 0xb3454f4aab899e 0x1b143948aab155b 0x2a342618aa70de6)) (q (w 0x245a546c6e30bb6 0x2a3426286c5155a 0x1b8c2ed84c30de6 0x1104288857e951b) (w 0x171a553c18102f2 0x1c143584aab871e 0x1c443b1883c955f 0xe2422f83f89563))) (q (q (w 0x130c5428a8c9567 0x2a6a546c5db0dc6 0x13bc3794ab58dea 0x2ada55cc6c3156f) (w 0x2ade36185db0dc6 0x222a55acab50e21 0x284440c4abb8e76 0x1f7a508c64b07f6)) (q (w 0x2afe4228abd905a 0x1eea50ec6c31439 0x2b063f987bb905a 0x1e3c561c82b0ea5) (w 0x17044404ac58006 0x2b2638386b0958f 0xc5618a83210459 0xfec0018ac30f89)))) (q (q (q (w 0x2b2e169886e9587 0x1ac406a82f50e0d 0x14ac1fd4acd8542 0xbe43aa87110f8a) (w 0x76c4e582b50ea6 0x3b456680170032 0x128c234867f08e2 0x1d7c41987df0942)) (q (w 0x21c441f88450eca 0x1bd456582cd147a 0x1d1439d88731116 0x72c38e86d70ab6) (w 0x21d4442886b110e 0xdc41e48429080e 0x2adc50e84d910fa 0xe8402485dd151a))) (q (q (w 0x1c424e5c6c30dc6 0x1c4250ec75d106a 0x2b3e2ca8acb93d6 0x2a6a520ca410575) (w 0x156c25049cb9396 0x2234569c6d715a3 0x2ad418088730e6a 0x1d943af87db1072)) (q (w 0xdf424287cf0fa6 0x222c43888810a4e 0x1acc35f86c50d82 0x18cc5634ab588d6) (w 0x1214386837706fa 0x1f6c3b287cf1066 0x1b5c2ad86f50942 0x2b1e29386b708d6))))) (q (q (q (q (w 0x2b563e888370f71 0x2ad44458ac71535 0x176c39d83a110f6 0x2ad64e58a8d0bba) (w 0x1c8a563c29f0459 0x158c2c98ad7942a 0xbbc1a34ad98666 0x1d621a3c18102f6)) (q (w 0xa8406a47598eb6 0xdf451a88808eb7 0x19bc10d4a3586ee 0x21ca56dc1dd0b86) (w 0x21c456ec745059a 0x8b43828acc95bf 0x1ac444381cb03b2 0xbac15b47058542))) (q (q (w 0xa1c116829f0d62 0x1c1400b4acd8436 0x12b42598acd03b6 0x1cc456e88710de6) (w 0x221c02481cb06e2 0xbe415e8ade8e0b 0x20d424286890e22 0xf6c3dc875d0fa2)) (q (w 0xe84382804d0412 0x21ec44585270d6e 0x1c163628ade857b 0x1c1415e8a3515bd) (w 0x1a342d842bd90f6 0x1d743e88801090a 0x3a418283588e0b 0x404325800104aa)))) (q (q (q (w 0x1d443b687731032 0xb2c3e087c30e9a 0x161c348846f07f6 0x1c8424284870aaa) (w 0x1ea43e989e7139e 0x1d743af879d107e 0x20cc41a88390eca 0x1b1451a86330e1a)) (q (w 0x19dc19886f50db2 0xa4c439888d10e2 0x212c3a2873115ba 0x112c228844d08aa) (w 0x1b8c2e681f7057a 0x17742ef85db03d2 0x21f443a8885151a 0x21ec44585270d6e))) (q (q (w 0x72c0fe40019396 0x21ca15ec0490203 0x21bc3a2858785a6 0x655a873b0002) (w 0x211c3a8ca2d0b15 0x1e764f385630ee7 0x5a51ac7f70fc5 0x273a55ac9cd14a2)) (q (w 0x21142c7871106a6 0x1d943af87ef1066 0xd4e25087db0fbe 0x156c37a86b70a4e) (w 0x21cc446888b0dae 0x11ac3a287310e76 0x443c83bb10fa 0x272c43d8a8d0742))))))) (q (q (q (q (q (q (w 0x11ac36b83528003 0xd4e29386b70dea 0x1af429480e70911 0x2b8637a87109397) (w 0x1c424f5c9eb0b29 0x28ac2c74ae39066 0x24dc1be892e9457 0x11ac36f84a095cb)) (q (w 0x2ba6565858e95cf 0x8b2575ca130b1d 0x1fdc3df4aed8e06 0x1dde3b187768f7f) (w 0x1652577c37d0909 0x28c441c4af18896 0xddc386848715e7 0x1adc2e185c70c66))) (q (q (w 0x1c44344848895eb 0x1d8441c87d715ef 0x1d863cb87990ebe 0x1d4e3aa87530005) (w 0x17023aac6b70ec1 0x283456847618d82 0x1e5e23586d70912 0x163a3ccc5f507b9)) (q (w 0x1f6c3b287ef0232 0x1b5c2ad879715a2 0x1643cc47d788d6 0x24541be891c8f33) (w 0x2be63c9881e95a3 0x1654386844b152d 0x1d743af87f11072 0x149c35b87d10fa6)))) (q (q (q (w 0x2bf6225867695f7 0x1ac257fc45510a9 0x1d8c3d042f185e2 0x81c1058acc9603) (w 0x7dc11642078396 0x2b3616a80008417 0x23d2581c745121d 0x4ec0b24b058e8a)) (q (w 0x2c1e1688b0282cb 0x87a3b1c7630f35 0x2c1c000479b958a 0x107c1cd4ac5959a) (w 0x2b6c2e185c70052 0x7f2583c6c503ba 0x10043588707044e 0x5c1cd847d0542))) (q (q (w 0xdc43b085c3005e 0x2c2636080490396 0x215c132825f0175 0xa4016874503fa) (w 0xf6c1cd844b08aa 0xe841b88377083e 0x80c24180490396 0x20d43ae87b900b2)) (q (w 0x1adc29386330e1a 0x4340c14b0b8dea 0x144c3a289e7115e 0x994131850f0e0e) (w 0x1c240e581fd044e 0x11f415086b10e3a 0x1b8c2e381e3002e 0x23d2287c6c10396))))) (q (q (q (q (w 0x143c3a2892f1616 0x1c344198765107e 0xdc43158633160e 0x2a342ee85db0092) (w 0x1adc1dd84830002 0x2b1456686f50a4e 0xe6c2018b088a1f 0x1d842e1802f03ba)) (q (w 0xdc438e8ac50a1e 0x120c2ee85db0dc6 0x143e36087090776 0x250a289cac10b29) (w 0x1cc4486874505be 0x2c261b88b071583 0x250a585c7451285 0x2c3e16d8b0d8e62))) (q (q (w 0x2c3c588c7311251 0x176c2878b090e8a 0xeec24180010bba 0x2c263a28b0c8a1f) (w 0x87a587c2a71589 0x2bcc244478f8f1e 0x2c2258ac70d1627 0x27dc00b4b1785aa)) (q (w 0x225442b80b3139a 0x6140ca819b068e 0x22bc103867715f6 0x279c25784b3095a) (w 0x1b8c1b881f70de6 0x177c2ed80490396 0x1b1438e8a8d0bba 0x1f3c3b2883f127a)))) (q (q (q (w 0x1d7c41c870d0c66 0x1bd435b85270fa6 0x2cc3cc88f48167 0x1ee441c8aa105f2) (w 0x1f443e9875d0ebe 0x24dc572892f091e 0x120c54683a10e8a 0x1bd429386b70776)) (q (w 0x81e3e283fa8167 0x8b2257c3191569 0x2cc562475f861e 0x143c0008b17159a) (w 0x16d40e882b48167 0x2a8434682f90f8b 0x1f444008835090a 0x1641ee87b90eba))) (q (q (w 0x120c1d088f50bea 0x2b9449b85270d6e 0x8b24fbc745125e 0x2ad418fc31f0626) (w 0x27dc58bc1f715f7 0x1b143a2893d112a 0xdc437a8acd158a 0xeec54680490396)) (q (w 0x405980df0a1e 0x2b1639889c093ef 0x2b1418f8731114d 0x1aa41758a40958b) (w 0x2b1455a4a418c62 0x1240e5837103ee 0x1a243884ac58d8a 0x1f4441a84851633)))))) (q (q (q (q (q (w 0xf743dc8b1b8eba 0x24341be85f500b2 0x1cc435b89731356 0x2c7629383a105f2) (w 0x1f16242868d0f89 0x1ee43ae87d11002 0xdf42fa805907ba 0x1cc44b989ab121a)) (q (w 0x2a341d08ac5163a 0x37c29386b70776 0x2c3c05989f71622 0x271a059c0010a1e) (w 0x1452287c7310e76 0x14563808575027a 0x1ee23aec63b0b85 0x90415c480193ba))) (q (q (w 0xb54168890e93ef 0x1ef641087bc958b 0x170a068c0d10549 0x65444a46418c82) (w 0x1d2c0014b0f833a 0xb44526474b8e9a 0x2c763a289408e9b 0x2cc58fc73b05aa)) (q (w 0x2a940fe40b38002 0x229418c84af1643 0x6140ce81951282 0x14a42c74b238396) (w 0x1cb4257855b114a 0x72c59182d51282 0x163a591c2d1124e 0xb5c4854b25832a)))) (q (q (q (w 0xb543964b239646 0x1fbc3b287db15a6 0x1241d083711646 0x264c2358001151a) (w 0x1cb6000874d0166 0x2bb21a9c55b06a5 0x15d4395474d8c62 0x2bec0fe47018e02)) (q (w 0x1adc5434aed8396 0xb545484a87906a 0x12ba059c0010166 0x122406f88a70d8a) (w 0x210416887cf1252 0x1b7c07c84a70fb6 0x11ac1d083710e6a 0x37c5768894895f))) (q (q (w 0x1f6c3b287cf0912 0x24f436f80f9094e 0x11ac02483a106e2 0x12bc56282d50d8a) (w 0x1adc02481cb03ee 0xb5416b88f4895f 0x1f5c2578ac08ecb 0x1cb435b85270166)) (q (w 0x2ce0008a8d0742 0x12be2ad8aeb15a5 0x2b4a059c73b0165 0xcac57c472d88d6) (w 0x1c7c391825b0c96 0x126c01480168657 0xaec10d86af0542 0x1f5e55a81d9047e))))) (q (q (q (q (w 0x1ac40ed8479002d 0x15343eb8ac70576 0xff4203840915da 0x290426c84ef0792) (w 0x1b8c0fb8ab50de6 0x12436285dd0bb6 0x24323ebc3710396 0xe642e34a418e62)) (q (w 0xa8400b8a8b1583 0xf2421d83fd0576 0x2a2a563c6c506e2 0x11e4545c01703c6) (w 0xf2421d83fd0d62 0x2b1c15986c506e2 0x884114825f156e 0x176c2ef85dd0e76))) (q (q (w 0x2b1e37181cb0092 0x1cec56387310e0d 0xdc41e48407044e 0x2b1e0248229156e) (w 0x2b1c576c4d90de5 0x2b1e36285db0dc6 0x1b142ed86e315d9 0xad41508a8a95f7)) (q (w 0x176c545c6c50572 0x88439d81cb0bbe 0x10ec1fe8ac704be 0x2adc1b88afb0792) (w 0x1f5c0fe80490452 0x1cec02481cb0b0a 0x1f5e55887ac8453 0x2ac636281cb162d)))) (q (q (q (w 0x2cc1148acd153d 0x8a609c81628167 0x2ade2518a130b25 0xe6424a4ac78aba) (w 0x1c1c1118642959b 0x2bee31887310cee 0x2c5e47f855b1219 0x1fdc18188470655)) (q (w 0x163c33f87f515d2 0x1b5c2ad86f5095e 0x2c8e09c80d48657 0x2c0a593c3430e55) (w 0x2cc0008b2985aa 0x249a000c00105a2 0x34c24040b38e76 0x664257850e9657))) (q (q (w 0x242c55888a50a52 0x102454683a105a6 0x2cc02483710792 0x13cc4c1846b09f6) (w 0x1bcc273873b1326 0x452685db0dc6 0x2e2287c73b163a 0x6442574ab180d2)) (q (w 0x260a596c9731166 0x13cc5424b2f8e76 0x2cc627386f2950b 0x125a599c073017d) (w 0x4f40b14b358a8e 0x1d141668940966f 0x143e39d850f1673 0x25ca59dc1ab0255)))))))) (q (q (q (q (q (q (q (w 0x1c4437a8b0500f2 0x122424282ad06fa 0x2cf635c88330f9e 0x21043ed872d1615) (w 0xb342358527167a 0x280c4624b3d859e 0x1cb407680fd1286 0x2cfe23586df094e)) (q (w 0xab438886f51615 0x210441987cf0912 0xb3459e8b3f0fb6 0x11ac29386f10d72) (w 0x2cfe0d18126967b 0xab442088331541 0x1bd439687970fb6 0xe841668b3d1356))) (q (q (w 0x149c36186c10d72 0x143c0008a8d1526 0x2ab2549c6c3155a 0x2bcc2474aad8d86) (w 0x225418480e71542 0x1b0c36086b915ca 0x2cfc3a282cd0a4e 0xb34584448f8de2)) (q (w 0x2ab4084848f0dea 0x2a861668b0a891f 0x61459ec0ed024d 0x1fbc3d0858f0596) (w 0x20fc42488410f5e 0x7a42b189e70676 0x1bc636c82970de2 0x1bc441fc745115d)))) (q (q (q (w 0x123c16685271612 0x2a3454983bb155a 0x1ac2247c50f0002 0xbbc06887071656) (w 0x3461b88aa702f6 0x6b4378c2cd1265 0xf24203844501a2 0x72c27384fb131e)) (q (w 0x1c242c2804906e2 0x2a4e3798483054e 0x156c5498b31116d 0x17742ed86e30aa2) (w 0x2a9e287848f0002 0xf24556c4fb0de5 0x2a4c5a0c4411657 0x1241b88b31116e))) (q (q (w 0x192c0e38af89527 0xaa4217825b0d26 0x273c311823b05fa 0x1c34388858b0e3e) (w 0x20cc3f788451052 0x1f8c420882d0fee 0x1cb43cb87db0fbe 0x1bd435c86d708d6)) (q (w 0x2a9c54987978a4e 0x176c1d086e30b9a 0x123c0008a8d0bba 0xb3449847e38a1e) (w 0x111406881ad1527 0x139c27d83c9080e 0x2a14379897f116a 0x161402483710396))))) (q (q (q (q (w 0x2cc459540d1854e 0x344220804906e2 0x42ee85db0dc6 0x1f8c287848f0e12) (w 0x176c3718a8481a3 0xa9456447e38002 0x211451e8a9e854b 0x156c25187df105a)) (q (w 0x22d408489750db2 0x1f7e07686f50742 0xbce17a82f30d61 0xbcc0bf82ed05e1) (w 0xa960818481054a 0x22da176c55b0f2d 0x101c22282ed054a 0x139c27d811f0792))) (q (q (w 0x72c3f187df0de6 0xdc41d086e30b9a 0x2a342ee85db0092 0xa9c28787090002) (w 0x2d0208fc0d1091e 0xa960248371096a 0x102445f81091655 0x1b8c06882a5023e)) (q (w 0x42ed804906e2 0x3f454840d1891e 0xb343d787a10596 0x1b644e8833b1092) (w 0x158c28781e9052e 0x11442c540d181a2 0x1b8c59880d0823f 0x2a8424780010bb6)))) (q (q (q (w 0xa960438ab081a3 0x4b2178c703164d 0xbd627d82f380f2 0x342247c3091129) (w 0x1b1437940d18e62 0xc140cc8ae88f2f 0x127459f85511126 0x2764242449d8212)) (q (w 0x1fdc41b88470fa2 0x6442c787f50fe2 0x127445685630666 0x1bcc34d86c115a2) (w 0x1adc293804906e2 0x139c3cb89290dea 0x139c3cb87311606 0x12745428916893b))) (q (q (w 0xeec27383c10f2e 0x454685db0dc6 0x2c4224ec0d10a1e 0x143c54683a106a6) (w 0x176c0008a85122e 0x34424e89190dc6 0x2b92068c0d11606 0xddc55a87611642)) (q (w 0x1c3424282f90c66 0x210441987cf0e22 0x2b4c25787db030a 0xe842358b0b0dea) (w 0x1b141b880490396 0x1adc293879709f6 0x1d7e18b875e8f43 0x2a342ee87a11521)))))) (q (q (q (q (q (w 0x437185db01a2 0xc923d0c50f093a 0x1cc43d047df8482 0x1b8c2ed8a85153e) (w 0xb4c47e47a18002 0xcac54c47e383ee 0xc7c44c852f0332 0xe842e681cb0fc6)) (q (w 0x10a4204850f151a 0x1e8402483710792 0x235c4be849d12ea 0x3443cb84fb150a) (w 0xcae00086e30bb6 0x7f40ef825f1515 0xad415c82a1002e 0x1f8e36281cb156a))) (q (q (w 0x121423582d311fd 0x20e41bb882d0fa6 0x18cc32187170b8e 0xbe438482b30cee) (w 0x78c57d47d38d6e 0x1c2400b84810d62 0x120636282bb150a 0xd4c59689fb1189)) (q (w 0x279c45b47f58a4e 0x1f7442187f5132a 0x34c06788370306 0x1c5c358883508d2) (w 0x1d8439886330e0e 0x1204003839b03ce 0x98c0fb87d30576 0xe84110822704be)))) (q (q (q (w 0x1b145428a8d0bba 0x149c17c8445080e 0x1e843f1832b0d6e 0x10241fe84410876) (w 0x12743cb84fb0792 0x1c2406880010396 0xdc402485db0bbe 0x2cca067c50f0dc6)) (q (w 0x6ac0fe80d38526 0x158c22a88b710ba 0x6643f8858f0b2a 0x298c543889b106e) (w 0x149c3cb81cb132a 0x6ac43242638e62 0x16540768455068e 0x20dc3ee87f1094e))) (q (q (w 0x157424288c50fa2 0x1b7c4d58a2b06fa 0xd4c4b988a70332 0x13ec398826308d6) (w 0x1adc293834f0f2e 0x33c18f81fd160e 0x1e843f182f90656 0xff4220843b088a)) (q (w 0x1e5c27d83c90812 0x72c24e8a8501a2 0x1241b883a10dc6 0x2a342ef85dd0bb6) (w 0x628787090002 0x268a067c4f90f2d 0x2bcc24240d18e86 0x12620fec37d0e2e))))) (q (q (q (q (w 0x21043ff426388ea 0xd1e0d182f48657 0x10262b583330e45 0x1bca240c6c315d9) (w 0x27c05f449d8c32 0x176e29a84888a1f 0x17760988133149d 0xf822efc82d1089)) (q (w 0x2a0c40147a195aa 0x1f4e076811a8fa3 0x1f8e4e98a0d0911 0x1fd618d89bd0ebd) (w 0xc46188831d0459 0x1c4241ac6bb0915 0x2a0e29a88419626 0xf72543ca21094d))) (q (q (w 0x192452748019002 0x1a342eb4a8b8c8e 0x2a4623183f8951b 0xaea4f1c9e307b9) (w 0x274254cc12d004e 0x2bcc38a49d18ad6 0x20b4401448d891a 0x1c543e885b29007)) (q (w 0x74e35a863703a6 0x2032532ca650b61 0x208440745df8bbe 0x74e18581d2901f) (w 0x1772553c06f0259 0x1f4438a4095812a 0x208440247158b72 0x208636086f2900b)))) (q (q (q (w 0x1f7a558c6e30bf6 0x1f7e15d82b905ca 0x274a55ac13b05ed 0x9c15a4ac9957e) (w 0x16d419587da95ab 0x16841d3837d094e 0x15ac56489d08657 0x143a3edc6df01fa)) (q (w 0x2bcc3864ac986be 0x1a6435682b695db 0x1a6435682ba95f3 0x2c0e368826295f7) (w 0x178a3acc7590005 0x15c1f04b078dce 0x2c4e04d80be80af 0xc92590c33313e9))) (q (q (w 0xb4c49f4b27844e 0x2cb62d085d49657 0x4424fbc9f70575 0x2c82599c007000a) (w 0x2cfe18285350d6e 0x4b23ebc7d706b1 0x1ebc3d64b418b3a 0x2d0e42483590f5b)) (q (w 0x2d163a387431655 0x175a5a3c02b02d1 0x12925a4c3a70b42 0x1bd42b58409157e) (w 0x1b6c5a44abf8dae 0x12641c781e69693 0xb5c4444b4b8576 0x2036416880c969b))))))) (q (q (q (q (q (q (w 0x2d3e35e80e70bb5 0x1f8a5a8c5a50bc1 0xa424c47e388d6 0x2d561d384a096a7) (w 0xccc37a8b430811 0x1ebc3bf4b578dae 0x2d6616789248eff 0x10225adc6f50e41)) (q (w 0xc1444b44098dea 0x3f44614b5d92e2 0x22f607e88bc96bf 0x2d864b8837d1351) (w 0x79a5b1c2a10221 0x12a2121c02b0486 0x72412144a9805a 0x7fe0e581fe8487))) (q (q (w 0x197a318c6310e0d 0xdc41e6465f8c5a 0xf1e1b883c6879b 0x169a1e5c3710795) (w 0xdc41e445a786ea 0xe7e1b7839e8793 0xe721cdc36f0735 0x72c100439d86de)) (q (w 0x190e31586428403 0x7920f3c1c903cd 0x1b9424041e58392 0x1c1e26d8b028903) (w 0x12fa31cc6230c71 0x70c0f944bf8d4a 0xe1e1b3838683e7 0xec21d9c3690765)))) (q (q (q (w 0x7040eb43b186d2 0x75e312864c8383 0x168a325c6250c95 0x1b3455545a38c4e) (w 0x190636386408c9b 0xa92396c4c50e59 0x1b3456042a58366 0x2b0636884989557)) (q (w 0x2722581c5ef1691 0x1b6451e49c98db6 0x176e35b85da947b 0xd4a204c6d70811) (w 0x1ad44f84353898a 0xbb626282ec93e3 0x1c5258ac6b71629 0x189454547158d6a))) (q (q (w 0x2b6e3628ada9517 0xcaa04ec0110139 0x1d5c001432b8db6 0xe3a780028eaf) (w 0xb8a10fc78d043d 0x1f041fd42e38f46 0x1e363e183fa8e9f 0xfea3d1c7c707f5)) (q (w 0x1f9c28243fb8f92 0x14163f485048f83 0x168a3e1c7fb0b45 0x209434945a38ffa) (w 0x1f2641386928f8f 0xb8a349c8290d25 0x20dc3e042e3906e 0x1f1e41b87c68f83))))) (q (q (q (q (w 0x14123e4c82d0f91 0x1ebc3be45058fee 0x1dae3d7876a8efb 0x1d3a10fc82f043d) (w 0x20c43c1474f905e 0xe41880028f07 0x1dba3c6c8310f19 0x20ac3c2476f9056)) (q (w 0x1ebe41587b08f0b 0x1f0a3d8c82b1025 0x1fb43ab47c39056 0x1e8e3f687a28eaf) (w 0x1e223b4c7a70ed1 0x1e9c3bc47898f4e 0x1e2e3d3878a8ef3 0x1e023b8c7a70ee1))) (q (q (w 0x101400b47818f4e 0xdce1b98016880b 0x5a1b7c36f002d 0xdd400b437186e2) (w 0xffe1ff801686eb 0x5a205c40b002d 0x251c00b47a791f2 0x1fa64a580168fcf)) (q (w 0x5a3f6c92d002d 0x258400b47f792ba 0x1ff64a780168ff7 0x5a409c955002d) (w 0x254c00b482590ee 0x20a64898016904f 0x103a00bc859002d 0x234c2074015802a)))) (q (q (q (w 0x2e005840e9057 0x20aa008c011081d 0x73c2d3440f91ca 0xdd60e783748b4f) (w 0x1f0a2d1c1c70b45 0x23243d347c3838e 0x1f9e46a87e68f4f 0x1fb23f4c8d90fd1)) (q (w 0x23b43fb47ed91a2 0x1fee47887fa8fef 0x204a3fec8dd0ff9 0x21b4412481391c6) (w 0x209e4708826904b 0x5a414c8cd1051 0x64456c401790a2 0x20b630a8ada9057))) (q (q (w 0xcaa04ec0050139 0xe3c1fc432b8bde 0x20c6231882f8c1e 0xaec4fb802703cd) (w 0x4400a8958906f 0xc92428c9b90016 0xaec2e1829f0c7e 0x7743678afb056a)) (q (w 0xc9415c48598c22 0x1c0e354870313ee 0x21de0ee82a10575 0x2346231861d07ed) (w 0x234e48a83a7123d 0x128c23983a90ea5 0x76c15d48d9894a 0x1c0e34b870291c7)))))) (q (q (q (q (q (w 0x239618083051125 0x28e447cc47906dd 0x2043bd4913892a 0x5c23bdc6bb070a) (w 0x5c404b816f012a 0x25e2688980812b 0x5a2496c6450e41 0x2b0a4a3c2b50486)) (q (w 0x121a4a5c46f08da 0x37c534494f81be 0x144c1f049538a52 0x1f1635d87c48a27) (w 0xae24aaca2513ba 0x9f4116495d853e 0x3bc3a949618512 0x2b0e193836481df))) (q (q (w 0x4d253dc55514f5 0x155c2c740c98192 0x2b6614f8ab4826b 0x2b6e23e810d01a9) (w 0x21825a4c1390542 0x2d9647489b912c2 0x29ec5b3ca150b1d 0x163a5b4c5190aaa)) (q (w 0x2db628c8b6b8aaa 0x122209ac5190269 0x1fbc512868513b2 0x2daa5b7c58f0fe2) (w 0x8f40f34b6b8a3a 0x2dce0f585d696e3 0x2dd619d85630e4d 0x21425bbc6cb1669)))) (q (q (q (w 0x1d5a5bcc5790ae6 0x21c06040d781ae 0x2df619b872296f7 0x28ea077c0f501dd) (w 0x1dfc0b740f5821e 0x149c2ca4a3b9092 0xc363d2830c96ff 0x125a3d2c6290e19)) (q (w 0x43c5354b8189ae 0x2e0e2bc84b894d7 0xbfc5c2c6f90e21 0x2e2636889fc970f) (w 0x2e2e086810f12b1 0x2e3612882550e41 0x2e3e1b583670909 0x1d3e22b874f0f95))) (q (q (w 0x1c5a3d2c6230f49 0x1c12119c6370466 0x2e123e5c6350706 0xdc2eb4b9185f6) (w 0x9541278b2c9727 0x121c1c1894a849f 0x2e4a5cacb8f0912 0x16842d84b93806a)) (q (w 0x18a4312871e972f 0x94412981708c53 0x94e20b85b084a3 0x178220bc6d11305) (w 0x193c3018b998776 0x2e4e2d08b929737 0x2e0636884751701 0xf825cec02f06dd))))) (q (q (q (q (w 0x193c3954b9f88aa 0x105e36584169743 0x1fd618d88ed0fe9 0x126a589c1b11625) (w 0x7245ce4ba388ea 0x2e9640d864a973b 0x189e31186270b61 0x2e9e24c841d0a99)) (q (w 0x2ea6050845d0179 0x18e25d5c01506e1 0x192a40bc7a3102e 0xc0c3cd481f903e) (w 0x1a9e353872a8f37 0x1b4415089f71695 0x1a043924bad9712 0xe041ee47258e4e))) (q (q (w 0x1c343e885b08e4f 0x1f4635a86350822 0x2625d7c3390f21 0xfda04cc1710ed2) (w 0x2ec630187698776 0x2ece22c845f10a1 0xe72175c2eb12b9 0x257624b8499083a)) (q (w 0x69405c4bb5800e 0x101c050845d0a9a 0x2ede2d7870c8173 0x2d9c4e74bb9890a) (w 0x2eee32985e896cf 0x1b9430086f30966 0x2ef637a8ae88967 0x15543d14bbf8ac6)))) (q (q (q (w 0x15541034bc18abe 0x1b643904bc38abe 0x11d426c8496978b 0x2f26293858e978f) (w 0x8b25e5c52f0b1d 0xada145c28b04fe 0x179a5e6c1cd0392 0x16325e7c4c10d56)) (q (w 0xbe458d4bd18fe2 0xc6415a4bd392aa 0xed41de8baa97ab 0x2dce36e8b729757) (w 0xfe25ebc4751711 0xe7c1fa438d871a 0x99c0804bd994c2 0x169a080c5e70bc2))) (q (q (w 0xa41f745a78c5e 0x289c2444bdb87ee 0xdca5efc58f17bb 0x285438f4be188fa) (w 0x112c2c84be38b1e 0x2f9e37a871e97cb 0x2fa6140809f0179 0x2e7a5f5c31f0571)) (q (w 0x37c2ed4b9f80aa 0x2fbe0e085b497db 0x1ad41bd86350b61 0x2fce26a896e97e3) (w 0xbc4143827b0459 0x12125fac64f0cee 0x16c4344880714de 0x1f4620886350fa2))))))))) (q (q (q (q (q (q (q (q (w 0x1ad431a838313ad 0x174a5fbc9e9144a 0x2fd2217c42f0856 0x21c3f64bf58c0a) (w 0x2fe605f80c10136 0x2f4a5fdc81903ad 0x9405e4bd38d6a 0x15842c94bfd817e)) (q (w 0x1f4635a87d097ff 0x702600c571096d 0x1ba45cd4c038472 0xe1407084869737) (w 0x301e54c87a6980b 0x152e2a784010a95 0x158c47f86e91219 0x205431c454f8aba))) (q (q (w 0xe3c0f34639843e 0xcec07e8a7c902b 0x302636986e1121a 0x2f405f80250125) (w 0xc0415c88f2804b 0x302e352869505f2 0xd261a482270695 0x24221a5c6c30931)) (q (w 0x20dc0964c0d8e86 0x303e47988fd0da2 0x19fc489851713e9 0x2af44fd84ab11fa) (w 0x27444828845074e 0x20dc47f856b1562 0x40c06681051156 0x3b436288c90f4e)))) (q (q (q (w 0x12324fdc6d90072 0x522246c6870d1a 0xbe454a4c1185d2 0x304e01e83ca952b) (w 0x305648482cd1609 0x2a140d58c091155 0xf7422a85ed10a6 0x3b4094804d07b6)) (q (w 0x1a143dd83a70946 0x1fbc3f9890513c2 0x132c1ce858f1562 0x145c1bb8185079e) (w 0xd2c3618497083a 0x163c50984a4982f 0x306630c88fa9427 0x306e36d83a71455))) (q (q (w 0xe7260ec6730175 0x28744214c1f8c32 0x14bc18489cf0dea 0x308e3448ae89843) (w 0x289435e8b4f0612 0x2d3e293858f0fe2 0x1bca612c0690259 0x18043794c278c1a)) (q (w 0x30ae39d890a9853 0x30b6267858f0a4e 0x30be57486f51481 0x1a1425282c10e45) (w 0x1222618c6df13c2 0x20cc3e78711055a 0x1af429386f51862 0xdca619c4c508d6))))) (q (q (q (q (w 0x184c4104c3580ca 0x275436781e6986f 0x1e9c15080cb13be 0x49c01c8ad5056a) (w 0x27560da8a7f0632 0x305447986c51211 0xdf403288fa9873 0x1fc456a89550f4e)) (q (w 0x1aec617858f05f2 0xf9c25e4c3b8a4e 0x23f42628aa911fe 0x157425d88fe987b) (w 0x30ec6154c3f8aa2 0x1e5c2f68c3d187e 0x1a9435782a11212 0x6140d188371156))) (q (q (w 0x303448081270252 0x30e44818c1511e6 0x2f4c52d4c3b91fa 0x186447d837d08aa) (w 0x1e9a52dc5ed0a4e 0xe441b80690542 0x30ba61ec1b3025a 0x296c379854f1816)) (q (w 0x302e29386bb0322 0x40c08386a5180d 0x296c45586f30346 0x275447a819f1816) (w 0x1b9430c8796980f 0x131455488ff1817 0x23cc47e8c2b180e 0x3106293890a980f)))) (q (q (q (w 0x30f44298c071211 0x24044818c391876 0x301e60a88f3181a 0x2c5c23584c51425) (w 0x30e637286e111fe 0x30e461dc60d0f2d 0xc8c48585271873 0x2ada61ec19f11fa)) (q (w 0x1a9461d4c43874e 0x23d43678c3d0572 0x241436e80ed13aa 0x303448089091562) (w 0x31166038c1511e6 0xae447f80fd1879 0x1b3c35286d30dca 0x22ac61d89d511ea))) (q (q (w 0x311448481270346 0x23cc6038c0d1202 0x31045094c3b982a 0x11ac36f855d0646) (w 0x22ac47f82b90322 0x2aa408181050542 0xe403a80690f4e 0x6cc093812d01da)) (q (w 0x301c3678c3b10a6 0x303448089d511ea 0x275647e8c1511e6 0x14a407686dd1871) (w 0x2ac4482819911fa 0x30fc23e88fe980f 0xf2a2a7c55d0a9e 0x12f461cc4bb0882)))))) (q (q (q (q (q (w 0x306a61dc6e508fa 0x153c61d88ff08d6 0x1a447d8aa90f4e 0x301c094807500be) (w 0x24140cc88fd0a52 0x1a43d3454f9562 0x49c0968103020e 0x153c455c8ab0356)) (q (w 0x301e083812a8a9f 0x290260dc0fd1425 0x30aa616cc2d0ac6 0xdf461687f117a6) (w 0x186447e88fb1552 0x14a437287970bda 0x214c2a789030332 0x305447989d51122))) (q (q (w 0x30b647e8c0d1202 0x30241be8c190f2d 0x28944f08685090a 0x15742c787f10fde) (w 0x30b447f846b098a 0x240c35d81990a52 0x275444888530a9e 0x30344808c1511e6)) (q (w 0x153e42988ab11fa 0x214e47e86b71855 0x2aa44818a5b1215 0x23f430c860d0e76) (w 0x2aa63988b1694b7 0x2c5c48583051779 0x1cc439d86e5121a 0x23fa604c1990de6)))) (q (q (q (w 0x1bcc60486e5098a 0x66447e852914b6 0x224460689010d8a 0x153c60a88f313aa) (w 0x49a2a7c90910a6 0x2c144844853835a 0x1c6415c454f8a9e 0x1b4435186a51472)) (q (w 0x224660a88f30a9e 0x1d040df845b0175 0x4a40968107007e 0x79c1ce823d00ca) (w 0x242201fc02f0486 0xfc11ec5bd150a 0x2e7429d85430022 0xa845608a3916ee))) (q (q (w 0x241c15c82b50d5e 0x23cc2a786d1181a 0x79a01fc891182a 0x1abc15d802f047a) (w 0x1c641908a39092a 0x153c3688891007e 0x79a01fcc1511e6 0x30ba11ec02f0b7a)) (q (w 0x1ad447f84cb1552 0xfc430383cc8643 0xff420d832111f6 0x6140ad80050a9a) (w 0x240c607883703ce 0xbe448584831202 0x125428b847508ee 0x1abc15d89f7047a))))) (q (q (q (q (w 0x8f630688f30da2 0xfc62a7860d1509 0x8fc20380a91839 0x6fc192854d0442) (w 0xaec084815b053e 0xbc0168129025a 0x10741ce80050052 0x1e9c08581289123)) (q (w 0x22445c48bad07da 0x28e456086d11192 0x4b40c283208f4f 0x186447d839d0052) (w 0x10741f889030f4e 0x8f45608a390a2e 0x23cc606890105f2 0x2a1401f890b182a))) (q (q (w 0x307a11ec54f1212 0x28e41f8802f083a 0xae415a86af1582 0x1b444848a85047a) (w 0x8f660a88f30a9e 0xc8609380390259 0x24221f8c3610569 0x8f611e87a78e8a)) (q (w 0xe419d88ab00f9 0x305c093812d13f6 0x1b8447f8b17121a 0x23ec15c82f90dca) (w 0xaec01789f71696 0x1a8c35288c91582 0x1a2450948918da2 0x24224eacae91157)))) (q (q (q (w 0x3034480823d1122 0x242c60a88f30a9e 0x424093403f807e 0x153e1c88814847b) (w 0x1c5a40acafb0b8d 0x27dc0f3489193d6 0x27ee2ae8c1a93d7 0x296e01f84fb1211)) (q (w 0x272258bc6d10571 0x7842e14a8d951a 0x139c47f4b4b8c7e 0x178a5bbc6df1212) (w 0x2422604c5e10002 0x15742c94c0f8e76 0x1aec5774c158322 0x305e4e48a0d15df))) (q (q (w 0x129260cc5a50b85 0xe9c1a94c1b93c2 0x1b8c3708905121a 0xe9c1a98a40983b) (w 0x139c47f8a5b11f6 0x1e9c47a8c0d1202 0x13cc47e8c0f1216 0x24164828909007e)) (q (w 0x2aa2520c0690249 0x2404484803f09ce 0x16943b04aa9981a 0xddc48186330bf6) (w 0x27a458d8aef0e2e 0x243260fc6b7144a 0x273c604822d0cb6 0x240c5bb85fb03c2))))))) (q (q (q (q (q (q (w 0x1a14356829f15de 0x1fbc15c82b5144a 0xd441ab858f0fe2 0x130c464890705f2) (w 0x23f460e852708d6 0xfc27388ff09e6 0x1e9c47a8c0f1216 0x30344808a5b11f6)) (q (w 0x24243628aa9120a 0x196e36b89ce86a3 0x163c1aa8731121a 0xd5660f87f11086) (w 0x149c23584c306a2 0x139c47f84f311fa 0x303c4858909007e 0x296c47d87a711ea))) (q (q (w 0x2aa44828c0d1202 0x23cc180835486a3 0x149c4828aa906a2 0x13cc47f88fd08d6) (w 0x303c485890909ce 0x296c47d87a711ea 0x3034480803f0986 0xd462688bc8807f)) (q (w 0x306a1aac4750979 0x164c41587ef0d12 0xd3c3b247a78dae 0x253a01fc03f10de) (w 0xe9c251482b86fa 0x232617c82b890df 0x302247acad70b1d 0x23ee37185fb0b4a)))) (q (q (q (w 0x23f62518a210ba5 0xfe484803f1609 0x1f8a47fc6190901 0x138c37949038dae) (w 0xdf453349058c26 0x6c44b08364929f 0x177e2ef872094b7 0x121a415c4d31055)) (q (w 0x284a554c4cf06fa 0x146c2a98ad788e2 0x2dde07c84a6960b 0x5ba5e4c6c3092d) (w 0x158c424877f0676 0x1b40964c0d93ce 0x306e0ca8594981f 0x24aa60ec73b12b5))) (q (q (w 0x257a60fc74505aa 0x1adc5c74c2b8e62 0xa845ce4b8f8a4e 0x126c616c2b50572) (w 0x37c2948486985f 0x14a40cc858e987b 0x60261fc4c50ab6 0x62c5094c4184da)) (q (w 0x28e2622c0fd0aba 0x1b9c5d04c4789da 0x31261db85e09743 0xad232cc6e70cb2) (w 0x208c5714c4b83ba 0xdb41b582970602 0x2e663758b9895c7 0x2b825fac6e717e9))))) (q (q (q (q (w 0x1b3c43b4c4d860a 0x313e37584bc90ef 0x4a20f2c24503c9 0x1bac5174c5180f2) (w 0x314e1c78498945f 0x12f262ac6111555 0x12ea62bc4bb0882 0x49262cc6e509b2)) (q (w 0x30f262dc1ab00e6 0x107424c4c3d89a2 0x2e9c24b4c5d892e 0x317e014812c974f) (w 0x163a630c6c50571 0x4240944c638322 0x319e37a8a3c98cb 0x12ea634c74312ad))) (q (q (w 0x12e2635c4b7008e 0x55c60843c38786 0x11d426c8c6a82af 0x1a6c3794c118dca) (w 0x31be08784c098db 0x24aa638c0450979 0x1cec3a2895b18ce 0x156c5698a35108e)) (q (w 0x30ae615836b06d2 0x13345bb4c73929a 0x31d636f836b06d2 0x294a63bc55b18cd) (w 0xb4c4954c7989f6 0x86247bc8f70e8a 0x1b346294c7b80c6 0x2cd63648b3498a7)))) (q (q (q (w 0xfe263eca0106c9 0x32061cf8c7f88b2 0x320e28b81850b1d 0x4b2642c2970f8d) (w 0xe3c24a4c87837a 0xa8423e80d49913 0x9ec1004c8b820a 0x125a646c21b042e)) (q (w 0x42c1e14c8f88f2 0x324623c8c528787 0x2b8a649c5a50b8d 0x1e41fb4c958dea) (w 0x1bac1dd85e8992f 0x31ae23d8c6a9933 0x31d264dc6090de5 0x252443a8b8f141a))) (q (q (w 0x28be23e8a2e971f 0x302a64eca170e49 0x149c5714c0b89c6 0x24ac4ad86d90dea) (w 0x1cc43a2873b12be 0x2b8e35e8c6912a2 0x24ac4af86d91929 0x244264ac7450e62)) (q (w 0x2522571cc0b15c6 0x2b8e30c8ae30902 0x130c27d84ef171d 0x2b8c4a68c6912a2) (w 0x302e03c8836971f 0x4a435186a518a6 0x12ac43a80ed0f2e 0x25244228abd18ea)))))) (q (q (q (q (q (w 0x257c2ad835318ce 0x24443628b8f0e62 0x25441b58369059a 0x253436f861918d2) (w 0x24aa4afcc1d15c6 0x23da4afc95f0e8a 0x1b0c5e348f78c36 0x145c293894915c7)) (q (w 0x1e5c48886b9192a 0x23dc63489510dca 0x30aa47bc73b12b6 0x254447b894d0996) (w 0x23de4af894518d2 0x23dc26184e718e5 0x30247bcc6912a2 0x21d2045c4610116))) (q (q (w 0xfda43ac8f7183e 0x11e43ad48f7876e 0x25261e584b6928b 0x31742a684070a0e) (w 0x21d643a8956929b 0x29624adc4f11911 0x11ec25d495f89b6 0x2e3e35585c094b3)) (q (w 0x1aac2e381e50b81 0x1940954bc78d36 0x307e0db8126983b 0xfe2155c2ab0f8d) (w 0x1b4415d4c2b80f2 0x31ce014812898d3 0x170a63ac4010b05 0x1e409546618cc2)))) (q (q (q (w 0x302e60581289913 0x2b6264ac1b70249 0xf145f04ad98686 0x327e37584b90976) (w 0x32860ee829f056d 0x862522c2791489 0xf72651c1f704f6 0x81658183a7040a)) (q (w 0x329632786e70bd1 0x329e19a8339149d 0x1adc29386f513dd 0x86c12f82169953) (w 0x281c23589329957 0x32b649f83cf09c6 0x32be29386f517c5 0x8b2658c5271635))) (q (q (w 0x11ec6004cb385ca 0xc245444c018dd2 0x1e4c40f4a898dea 0xc1e1838710996b) (w 0x1e465bc4f10259 0x11540c785929973 0xf0422384c09977 0x1d427e4cbd814e)) (q (w 0x23ba65fc125024e 0x6ac0924cc18e62 0xcae235832a9987 0xe9c5818a210945) (w 0x14bc1828ae8998b 0x33261d084a2998f 0x163a543ca870bad 0x13cc5604ccb8ac6))))) (q (q (q (q (w 0x238e36888e2999b 0x16d25ebc4d717ad 0x1a6c06a4ccf86fa 0x334e2788b8899a3) (w 0xaea519ca330949 0x156c6624cd58d5e 0x11d426b8c5299af 0x336e39d88e699b3)) (q (w 0xe6a660c6d91981 0x186c4634cdd883e 0x338630d86f299bf 0xb4c43588c709ce) (w 0x338e37286c505aa 0x338c672c745119d 0x21ae16a886a99c7 0x71435b846b0f8d))) (q (q (w 0xb4c46741c7838e 0x31a266fccdf0e8a 0x1c7a673ca850d4a 0x4a2674c6f50ab6) (w 0xb2c03c8ceb81da 0x21241698b01118e 0x1bd42ad8331147a 0x70c27d873111de)) (q (w 0x338c46d8cc1038a 0x336c475874311be 0x28f20e1cce510d6 0x1bd42ad81c71086) (w 0x236c660873111de 0x237c3a288cf19c6 0x71666d88eb0e86 0xbc46381dd0739)))) (q (q (q (w 0x1a8c62e834b05a6 0x235c54284f319ce 0x70c66f86c5038a 0x233c4358745119e) (w 0x14bc2ca41c38e8a 0x71e22a8594838b 0x32e2435c1f71775 0x11e45d648c7837a)) (q (w 0x235e0d68c7c919f 0x236e367830f1941 0xf220e1c1c311cd 0x2a1246fc5e30886) (w 0xbca475c6e30c02 0x1e427e42f389ee 0x232a477c127024a 0x70e67281c3059a))) (q (q (w 0xe72465c105145d 0x191457e44218842 0x70e0e188e6945f 0x168a3e1c36d0f85) (w 0x11d462c436d86da 0x239e2788c908b47 0x232a4afc6d112bd 0x13a441848cb89ca)) (q (w 0x2bf63688ba29063 0x328a5d1c6e31811 0x1b3c6504bad8c0a 0x21ae302886a9777) (w 0x1c0a5bac6d916e9 0x1b445da46ff8dfe 0x233e00988ce8e07 0x2fda119c6b50465)))))))) (q (q (q (q (q (q (q (w 0x13545cf4bb58a62 0x2fde0068c3a973f 0x2a225bbc6df16ed 0x131c1954a898d72) (w 0x2c6e35b8b1a8657 0x1f2a382c6bb0e09 0x1b445f547cb8d6e 0x123633e848c97d7)) (q (w 0x30ba604c55b1865 0x1bac65e4c2f8da2 0x1dee072877a9867 0x2e24a9c19512a5) (w 0x6945fc40b987fa 0x1f4629887d097f3 0x1e9a519c6d71465 0x1a842f447a78ab6))) (q (q (w 0x11e438145e58bca 0x1c0e36b8ce88bd3 0x1f2a195c6bb0655 0x13444a947cb8a62) (w 0x308635c8c2092a7 0x30ee484806712b1 0x316628c852507f5 0x35e0e180dd01ad)) (q (w 0xb843c78a8b0f85 0x196c38f823b04b6 0x1f0442387a50e1a 0x1f7451a89e90f8e) (w 0xa7407d80c713a6 0x11ac35b86d910ea 0xb843c740dd8386 0x196c38f823b04b6)))) (q (q (q (w 0x27a442387a50e1a 0x3fc25387dd146a 0x1db43b7874b0752 0x1dbe0e186d910ea) (w 0x196c11d82e1175d 0x27a442387a50e1a 0x1f0e0e187dd146a 0x18a4386823b0f1d)) (q (w 0x1f1c41188431066 0x1b6416382e10672 0x53c2824baf8386 0x1e9415483fb01d2) (w 0x210c42389e90f8e 0xe9c1b68baf0e46 0x1d643e184a10746 0x3fc07c87530eae))) (q (q (w 0x70c3b786d910ea 0xb8419c8638829f 0x1e94386865b0476 0x1f7451a89e9108e) (w 0x1b6406e814f13a6 0xdf4263846b0d6e 0x3760e1837906fe 0xb1c3ac836d1045)) (q (w 0x196c1d483a701f6 0x278434284a1094a 0x53e0e186d910ea 0x1f3c38880dd0911) (w 0xdf41bf814f1066 0x37623584c70d6e 0xb8419c823b1969 0x1c3438883a3074e))))) (q (q (q (q (w 0x128432d871f0c52 0x29bc4f086851076 0x1b6406e84850f9e 0x70c23584c70d6e) (w 0xdf43d0848481bb 0x1ac20a7c46b098e 0x8142da42c78b4e 0x1f5440487bd100a)) (q (w 0x131c2358aef0f9e 0xe721b6c6bb0b42 0x3174282c02f0b7a 0x20dc03183728b7b) (w 0x18e60e486af004e 0x174a3b7c6db1361 0x1e862d085d3874e 0x15ba3d2c60307e9))) (q (q (w 0x129a2b7c78d0fd6 0x125a3e1c6db074e 0x1e6a1f1c49b07c6 0x122424287110046) (w 0x1e6e0e189e9144a 0x70c3a5876d01d1 0x1d2e082812681d3 0x1db636889eb18d1)) (q (w 0x291410d861b133d 0xa7c0368009133a 0x25323f5c8e303b6 0x2ccc108875f03ee) (w 0x2e9c0d6835d081a 0x1b4409684970252 0x1a9403680050012 0x76c15a83190636)))) (q (q (q (w 0x20de47186af19a6 0x26421f8c1db07e1 0x253637a8ae90ab6 0x225c44d8cd71141) (w 0x1ad4297894c93d7 0x65c430494d93d6 0x270c4d389eb129a 0x19cc1008be9138a)) (q (w 0x86c39c81e90c0a 0x76c002835f0422 0x130c18c831b05f2 0x28024a6cb3301da) (w 0x253415a49eb9372 0x9940bf494d83b6 0x1034283850d0ebe 0xb424d84250a9a))) (q (q (w 0x1b441af8211129a 0x238c59989eb0d5e 0xad418b831b0632 0xfc4092800903b6) (w 0x136c2798c550fd6 0x2bec3578cd3106e 0x5fe03681db11c6 0xdbc132c54d0935)) (q (w 0x8421f8c3ff0816 0xa841f880450522 0x1b4415d81cd0d5e 0x126a3f5c3190636) (w 0x10042858837873a 0xc6c36887390c62 0x1ce4376494d861e 0x1b44302894d0d62)))))) (q (q (q (q (q (w 0x158c2ae899493d7 0x22dc2ad88c4975f 0xacc4f54baf975e 0x169c5d6875e93d7) (w 0xa4463d89eb0c5e 0x1fac0e484db008a 0x5fc27884f30242 0x2eb437682c693d7)) (q (w 0x2712163c7f50e72 0x62c29786b5177e 0x1bb645189a70e72 0x40c4a682c71182) (w 0x130c36889eb07e2 0xc6418d82f909b6 0x4843f582b30392 0xace0bf84f109e6))) (q (q (w 0xbe446086ed1385 0xdcc08383190636 0x1fac0e482b308f2 0x48427984c302fe) (w 0x1141af82108567 0xaec0e686af07e2 0x484159887703ba 0xc6418d817f0da2)) (q (w 0xb1e1b081248567 0x1abc1afc3f100c6 0x21dc0ee82bb039a 0xc6418d817f0da2) (w 0xa841af46ed8566 0x1b4415d81cd0d5e 0xd7e18c831b02fe 0x126c23c8639058d)))) (q (q (q (w 0x100c206839d0a9a 0xc6418d84f10da2 0x1fae22a879c8807 0xb1a1e3c3c70095) (w 0x143441b42c78566 0x11e44a281470802 0x18e41f847f58da2 0x99231cc1c90da2)) (q (w 0x15fc6204265873a 0x106c41bc7390cee 0x20da4a6c3fd0846 0x253424d841f0832) (w 0x50c500826507fa 0x18e423c89450fea 0xb1c091820f00c6 0x724201875f148a))) (q (q (w 0xc6415986ed06be 0x1b4418b831b061e 0x48e26d84f102fe 0x26e2132c6df1321) (w 0x19cc10c42b389e6 0x2712069c07301a6 0x282443089c30fd6 0x145c163c4c31182)) (q (w 0x13c4241839d0936 0x1b4415c86af1896 0xd7e39c874109e6 0xe9c22a818f156d) (w 0x28244c889b110c2 0x2eb409280ed1182 0x34c1af83ff00c6 0x120c1b28aa504d2))))) (q (q (q (q (w 0xae41508bcd0986 0x2ebc14884f30da2 0x228a069c4db0e72 0x6ec4e182c70a5e) (w 0x1d0439c80d3036a 0x8b4279817f0906 0xacc46b82b9053e 0x2f3415a81d90522)) (q (w 0x29f2069c1230da2 0x48e07e856b0676 0x34e27980d3133d 0x492159c1f50421) (w 0x40c41342c78412 0x31ec31c435f820e 0xc6418d817f0432 0x834096440383ba))) (q (q (w 0x1e42f4435d86ba 0xd740ee82190806 0xacc116435d81a6 0xfc42068063148a) (w 0x73435782a1174e 0xc5c18d830f0632 0x5fc36882b50576 0xd8409642b381a6)) (q (w 0x34c159820907e3 0x30b43838b628807 0x6b402284030572 0x1b44104812d0252) (w 0x2a02201c2b301a6 0x12641b7839d00c6 0xae435782a118ba 0x724069817f0da2)))) (q (q (q (w 0x5fe20182b303ba 0x5fc1ae820f07e1 0x34e06982b30806 0x5fe4278197111d) (w 0x5fc0c5818f1099 0x2c00a801682ff 0x3a2159c85f0022 0xd7607c80fb01fe)) (q (w 0x32ca1f8c3030e21 0x5840b18269048e 0x17a2134c17d1492 0xf425c440390ee) (w 0x1ed41d846398072 0x15942b48a4e8763 0x104c2c746ed8386 0x70c2ee47b58b26))) (q (q (w 0x1fd60e18a8a8bbb 0x252a001c1c30005 0x70c3ac48378386 0x1d4e0e187528eb3) (w 0x1e423abc1c30ead 0x70c04a47918386 0x1e4e0e18792812b 0x87a3c7c1c30f1d)) (q (w 0x70c46c421f8386 0x217e0e18b94909b 0x3ba46cc1c3149d 0x70c65340ef8386) (w 0x160628385808387 0x26424a5c73b1321 0x21f24a6c88909b6 0x25364a684d909e6))))))) (q (q (q (q (q (q (w 0x27ae4ba84e710f5 0x160a527c61b007d 0x183c3264a7d8a0e 0x314063816e9517) (w 0x1d3c13a88d8818f 0x27aa5cac5930f6a 0x1e410d49eb929a 0x11544314bbf8c3e)) (q (w 0x197c33b4be992e2 0x3156039812a9883 0x228c44488610366 0x31f62ad872498f7) (w 0x26d24a7c5a1129d 0x3a2648c6e10dc6 0x31401b87c70552 0x274c01181510b56))) (q (q (w 0x1214388870d0942 0x28944f48abd0912 0x32bc3818843108a 0x1aec23588750dea) (w 0xfea650c6d70ab6 0xdc2158ca38eb2 0x162c0118383018a 0x122424284a113a6)) (q (w 0x211c5128abd145a 0x1aec2358843108a 0xf62653c6d70ab6 0x2f2a659c44d0746) (w 0x18d446c4bcb8332 0x8640138212996b 0x7f635a81fc997b 0x1794105c1cb0415)))) (q (q (q (w 0x335e26489d29983 0x1bac0fc83c50bcd 0x337e06280e899b7 0x338e2ac8553040d) (w 0x24212ac2550c95 0xde4651424b8496 0x317e62f839a86f3 0x1252631c52718c5)) (q (w 0xf22672c39109e2 0x1abc5604ce9807a 0xc8415c8c2d19db 0xf146374cef8da2) (w 0x1bd42ad80dc98df 0xe3c36685c099e3 0x26e2679c62f0c56 0x1b044824cf58e8a))) (q (q (w 0x11d44a449058dca 0x34a4a4c6e51822 0x3e425148c7918e 0xec63ac83b099ef) (w 0x1f1a40fc793103d 0x3ec2524cf988e6 0x33f65a2803e99f7 0x2e8c67fc7431339)) (q (w 0x18be4dc862f0c5a 0x3a42908533040d 0x18044dc45218ea6 0xb3449145338c5e) (w 0xf32680c6c50c5f 0x840e04d03808e 0x8dc11d85b29a0b 0x341e0848124846f))))) (q (q (q (q (w 0x2362684c2a1056d 0x1cc44dc4d0b84b6 0xd4c39d89bc9a1b 0x25fc4c7896d074e) (w 0x26bc54284e709f6 0x14ce67a893d0a66 0x14cc4d7c2d5110d 0x27044dc8cf5127a)) (q (w 0x14ce4dc86ef1a1a 0x14cc4ce84f9135d 0x14ce4dc8cf5127a 0x33d44cec2d51279) (w 0x1c640ad8324935f 0x28e4106812d0572 0x33d4115822519ce 0x2a1435286a30d86))) (q (q (w 0x343e67a893d0c5e 0x340667a8d011279 0x344667a82cd1279 0x4b415c81a30649) (w 0x1f6c45f82bb041a 0x33d41158225137a 0x263c68889230e76 0x340437986a50dca)) (q (w 0x26bc4438d0f12fe 0x34344e089b90a66 0x25fc2628cfe841b 0x1bcc372898f1a1e) (w 0x26e410684c30d8a 0x221c2668cfe844b 0x1bcc372898f044a 0x83426189b90d8a)))) (q (q (q (w 0x8346888922841b 0x896169893c841b 0x8361068cf5120e 0x892115c3a71519) (w 0x186c4dc453399ea 0x8361068533120e 0x31c2299c0490799 0x202411548bf8092)) (q (w 0x13142c7422b93c2 0x17cc1b649238a4e 0x26be3728b3086db 0x125c42385170ea1) (w 0x13cc54286a318ce 0x19dc22589bd127a 0x18b410687450e76 0x26bc4c7855b0c56))) (q (q (w 0x1d4639889c10d8a 0x2a363f7868518cd 0x1d444bf85270b16 0x19dc22589bd127a) (w 0x18b410687450e76 0x26bc4c7855b0c56 0x83639889c10d8a 0x2e9c3b6815b1971)) (q (w 0x33cc6698a3918c2 0x25fc4b686a30d4a 0x130c26284cb0de6 0x1b144d7898f041a) (w 0x18bc2c2873b081a 0x83667f8745127a 0x83444387451339 0x272434685d2841b)))))) (q (q (q (q (q (w 0x1c0c4228abd101a 0x162a206c6d50ab6 0x186c48345d38ab6 0x1d14112420d841a) (w 0x2bcc577420d841a 0xf2a315c70d044b 0xdf4245462d8086 0x1c0e2ad8cf68c5f)) (q (w 0x1d462da8c030b61 0x221e2af86470e3d 0x1d4a02cc05907c1 0x3dc3ac43e188e6) (w 0x14bc59240f181e2 0xdee1bd83d881ef 0x2342483c5250b29 0x3b447748d180f2))) (q (q (w 0x25b60368124927b 0x17524bfc075017d 0x314212bc25704b6 0x6d409345d589ca) (w 0x26761be8a22931f 0x26e24dec1ad06c9 0x3fc3ac420d841a 0xe0c12984849373)) (q (w 0xc0c31b870e84a7 0x288e03287f69383 0x251e0da8319128d 0x2df2579c6031949) (w 0x1bec1fd4b258dfa 0x1bee3928723086a 0x1702598c1af111d 0x8b25bec5a50bf2)))) (q (q (q (w 0x83404e422d841a 0x28061068a00813b 0x1d7a18fc20d063d 0x834188475f841a) (w 0xc5610683148623 0x2582005c20d0015 0x8340084961841a 0x5610680148023)) (q (w 0x2fd25f5c20d17d5 0x8341454bf5841a 0x2eae1068baa8517 0x291252dc20d14b5) (w 0x8341344a45841a 0x235e10688d684d3 0x82a601c20d1981 0xa6c411420b841a))) (q (q (w 0xfec2088594841b 0x21d407487590332 0x40c3fb4c718046 0x83637c820c9983) (w 0x277a679c00b1051 0xcb43c849df8d9e 0x87e10f830c99eb 0xf62186ca2515dd)) (q (w 0x1f0a67bc433085a 0x18745484a0d941a 0x1b3c40a4a9180f2 0x34060ee861119ff) (w 0x33ce00a801119e5 0xe6e1cd806d0435 0x34365008a4506c9 0x8b251fc1ad147d))))) (q (q (q (q (w 0x19543954d0f868a 0x1d6232ac6a9053e 0x185c67f4d1181b6 0x185c40a4cff83ba) (w 0x324e2ff8c92902b 0x2342689c1b705e5 0xea425348d189ee 0xbce0d782f28753)) (q (w 0x34560e681c90575 0x16d2548c4f71521 0x3fc1d44d178b42 0x29d4598889c8753) (w 0xa4c30e82189663 0x1b3c0ee8c929a33 0x32e06581629927 0x346e03c84f70251))) (q (q (w 0x8b268ec09f016d 0x22ba68fc27b050e 0x23ba51fca3f0346 0x4e41344d218346) (w 0x348e127835884d3 0x1f0240ac1dd1029 0x13dc4ff47c18dee 0x2c613980b093ff)) (q (w 0x1ed4078842b07f5 0x454070859316da 0x3432078c3690ab6 0x4ee0b181158276) (w 0xd94212828f011d 0x454500813b02be 0x185c522821a811f 0x49208ac1dd11b6)))) (q (w 0x9a209dc063020e 0x9640f942698206 0xde61bf837883e7 0x9a21bfc06d0fcd) (w 0x1e44ff44258026 0x857 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121523314164293729),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,515044718053547161499015979150),(31,1376296),(43,812120101089506725772176728081),(44,812120101089506725772176728089),(69,7563957791726800871560),(71,3914970570949589667402261145559172),(74,3189150858733424164177580376726053472253952017),(75,1117009262330716185),(76,556749474090244277097970156648469169831942),(78,4422080338314117699579800034803847),(88,673463562285927578486672834568),(89,136901278269492),(92,623989487800123290906336002184),(99,86441664369572614550757395),(100,10404368998033204142103),(101,8117414157133615915155),(103,9187586561774139646105),(104,139654687866976),(105,8265100717857529208985),(107,14942159953224739758086),(110,314474553411778489919564587081),(116,163423802254450952530827460612),(119,1787965337627713540),(120,479138676269290047050190371748420631322645),(122,8191327264457543114887),(123,106390084249006641569308697),(128,74357498236005667501834374),(138,69218419633349396719222920),(143,106389051217826615441072201),(145,115465033918165533286129695),(154,106389051204313617334009887),(157,761196308627398791),(167,2353017036080536666313911580565512),(171,981888633421389970),(178,66497856896837421320347788),(191,711654512695975969),(224,10773132750418941878276),(225,314468809833471633322033012780),(226,106390084249003342497579037),(227,106389051208817216156074001),(233,2535603289261842429467073706270749),(235,1648386740299874350),(242,1067452079008948356),(243,1026915284316102788),(249,10847185470977632165894),(254,2535568626033715987675235796721724),(255,126455515512999),(256,126455515504774),(258,487338849888236706186831970438570788069413),(259,14610298737421724516418),(261,1040433780048076967),(262,124826203092717423957786683),(271,262462633392378466706752110620),(274,115153910974975868154822729),(276,8117414157133750182035),(277,8376927351593283010995480424947750),(278,102266259734690),(281,14020088501504192159789),(283,107598678058756990325727277),(286,972895727750733977),(289,125355601207437),(293,1067465272343003277),(295,108203214755541699464142895),(296,86441664311034065799340054),(297,59157542118927522824365464420080042061),(298,1648378493358686257),(299,108203214755541699262930991),(305,1098997070764351684),(306,16644751479),(308,549711874340253389903805751443),(325,106115355779234),(338,7674552683927042113669),(341,8458066897759923964227587458506773),(345,981897982155816976),(346,12617949348),(350,109413085282471),(355,6235751688772047282326),(369,126035017979635242799349786),(373,138005085380789),(374,314474552673922235021151223861),(376,9408947493956987871391),(377,1013420428419653785),(378,1121506819476553881),(387,114852565098911131373051949),(390,126034243351507530727178313),(392,869298643609600157),(394,1139514621721690274),(399,851279847053607069),(400,118757994471559),(405,31133566489239492302766102),(419,9187383865151862317209),(420,139650863194270),(421,1121515068766961860),(424,106390084249006641368006681),(425,38388006895679902000398401),(426,9076770979996407218326),(430,26296571781038489540403204),(431,8264857501485405077600),(438,255046176864326375480163336233),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(444,2150158272886700121074969509773318),(445,812120101569158104334538973254),(447,60452526669359389095280712),(451,11953940565911115702276),(454,70125667467949770584162437),(461,4706043976286440924873786215661721),(462,1026932878649892996),(463,1026937276964839556),(468,103367511405016791359496199),(472,252563344724350999821138575364),(473,12027736550504854511622),(481,8191327264457945718919),(483,4665484109443757495728421985124487),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(496,14647106653327127003140),(497,9003002017000365564103),(504,114852565098911131373150253),(509,15053020595190753755202),(511,923326993851793540),(513,7969952816526467080339),(514,932334193106534532),(516,14093884498192089227295),(517,986377388634980484),(518,314474552969101674194794111049),(519,119860593524899),(523,134702322122836),(528,1026930679424852100),(530,67103500276667713489936531),(533,8301940149613803806870),(535,108203214755541699263078479),(576,136904768676053),(579,12544200349672429617172),(582,309517654471344368206515503124),(583,7084252354570109820981),(586,120960776315076),(590,1121531563521802441),(593,12617996333166656798742),(596,108313439240333),(599,314466089824209518745889587232),(601,75264635322568359554629783),(604,999917878962077846),(607,16577429685),(634,119303454654488),(642,1049450876786745509),(647,62870636662092569238446216),(649,2109610786955935926285395390889992),(650,9408830389920510238877),(656,144295177574126863061208438789530416365572),(665,1035945575865442471),(677,1135030266232471708),(679,7859218307238809895077),(695,2555846082366163931527589801771038),(704,8265145769249180598430),(707,105563317149720),(721,1121518367436087446),(723,15436906723),(734,604185167070210948325499773093),(738,1062977070777794724),(741,12617996333166656643094),(745,106390158035981836896362576),(746,968384432145899670),(748,108203546823956623799140390),(749,102763306749625409193877524),(750,2150128559605231334346751075393563),(751,13245334269154263154750),(754,1071984270166769830),(756,8412688192242479177875),(787,13134604256868827963460),(788,1720444884563615838),(789,20771662175345689855908208085115224137),(790,1035941177416278159),(791,841834289289466077568756686868),(792,1144052860663316666),(796,999917878961578119),(800,9335097462319832473764),(801,1135037413527748780),(805,1648378493358686254),(806,8560320698775009566884),(810,631423777164660392066855305378),(812,9408884439714182586569),(813,14093884498192559169598),(815,1144045712428351662),(816,9003087595839921340580),(834,3383679),(841,129359564235807841105625138),(851,9408947493957323702462),(886,2576128491667288936085707345477676),(888,117660629778485),(893,67798375979971741657494453086925111358),(895,1148555906575147164),(896,9408947493956786569375),(897,103367843486943064869093401),(898,1032474637598514425730978979908),(899,968391031027835033),(906,2535603290470878943056945564057636),(914,1720444884026638398),(915,812120101569158100485777981445),(916,7822320306140880773172),(918,12618144956902162473030),(933,972895727750684819),(934,1148555905367113890),(935,262470492148165809933201719312),(936,59156568563266547544185103954687098884),(937,1787965337157812228),(938,93394131665628081068408852),(939,1823994134176776196),(940,1842008532686258180),(941,945855437886111891),(942,9335151507164830122148),(943,869298644079460514),(944,9187541525778134745284),(945,3547445),(946,12886278169),(948,70126220906306276918108296),(949,3547409),(950,8412674663849934520452),(951,136354877857879),(952,3350805),(953,14130642861308592717904),(955,3547417),(956,3350811),(957,2048751176628746425861783922286597),(958,3547421),(959,3547423),(960,3350817),(961,3219749),(962,3252517),(964,3350821),(965,3350823),(966,14499618272979467206722),(967,1783483730447679532),(968,1819512527466643500),(969,1842030525603495980),(971,1121531562716496053),(972,812119194395110487953636663321),(973,2556296109414335365693148886053270235960090835175187038214),(974,38388006895682650980876319),(976,886400735498763035597402202185),(977,14942340130748496445506),(978,8523368650087532626056),(979,2576106206630961632929005114220566),(981,1967626490880917485956264448360480),(982,3547457),(983,3252549),(984,3252585),(989,3449161),(990,3481929),(991,3514697),(992,126035128804232467466305562),(993,103366958002694580072947734),(994,59157542297214160414181783057531052100),(995,126035018231867610875183154),(996,127243944051482240049889330),(997,126035128849273411341033549),(1000,309516445619338753120351690829),(1001,84630378686068663586553864),(1003,2535603292888287698282355087507488),(1005,4686035993059998212127),(1007,76171329511625752231428252),(1009,2393611563733162676467502080507924),(1011,900800198816596040),(1012,954843394345042004),(1013,314474552489432276834869043217),(1014,864771401797632064),(1018,314470321470415540720478142508),(1019,1134987379439861884),(1021,1143994578694602878),(1022,963850593599782998),(1024,107900466719729889510457352),(1025,3449189),(1026,3481957),(1028,3383655),(1030,3449191),(1031,3481959),(1033,1035908187637710950),(1034,9003042542799002443945),(1035,269902968788186869195566759980),(1039,33551602663459632861003820),(1040,1121531562716602584),(1041,124826092412252981700476978),(1042,684627416702812184),(1043,1008886589873487968),(1044,810728206269186100),(1045,102762421323924269040902169),(1046,9187509997278986576008),(1047,8449581680390435315848),(1048,1031448024021803144),(1050,102762421305909871135719444),(1051,262468981064678267941168398340),(1055,136899801382942),(1056,2535603292888287801877792377241620),(1062,65969876167093161339265914265216925700),(1064,136354073264332),(1065,972883633055670422),(1068,9298190443029546213532),(1071,462803294968600701273900144005811613515780),(1077,1108012515215138985),(1079,103366958029716727928528918),(1082,67),(1083,125906229469331),(1091,115457101795695841048797263),(1096,2535588435190149223542019976560672),(1108,711649014467035166),(1109,2495028564418346339810553052266518),(1112,968358042658701342),(1118,1035914782559625239),(1119,9076770979996205637767),(1123,7859218305040390627481),(1124,134152566751293),(1125,1040449724912705683),(1127,7969952817076222886035),(1128,1013420430365892761),(1129,8486403092793753395252),(1131,58337607564905675761115289),(1132,262470492037476332793191841836),(1133,1031430430090764457),(1135,4990047236500344315685013342699654),(1137,959366238378991749),(1138,810733703222796349),(1139,1031441426146336915),(1141,136904701550745),(1143,614085967227608355171911016598),(1146,2576168112700238546999185020272672),(1147,70126220906302428560302216),(1148,7859263343234412232836),(1149,1121527164602982497),(1150,19608344260406572436277187413438677014),(1151,136903627808969),(1153,2576153250166027710283027342082068),(1154,136904567349449),(1155,106389051190801168849281056),(1161,66498890031610684440100996),(1169,106390084249006641502658592),(1174,14094388902452215595070),(1182,614085967227608355171911016471),(1186,959366236768223379),(1187,68916889154720540321357977),(1188,616563660990074482535658275016),(1189,16980295766),(1190,119311306506264),(1191,19275915564526236647572706930163220500),(1193,35062427820024499074736153),(1194,8458230324885248585012813404741700),(1196,136349240836228),(1197,1031445275242733721),(1198,73752887684684622807498884),(1199,990910129817165977),(1200,869296994543485073),(1206,761196308224721029),(1215,62871559003799853940744334),(1223,972883632921452694),(1230,881448370657337257603008897060),(1239,1121530463204860057),(1244,15089828501747421822980),(1246,7121298999746992791705),(1248,114852565098911131977130029),(1252,103366958043230825345597513),(1253,102762273731957281459183645),(1254,103366241099909),(1255,14093884498194169839678),(1256,1720444885033213983),(1257,103367511432038939215175702),(1258,170160791926406762045179126039182974386198),(1259,7708157486397560813708492415868996),(1260,1720444882952806462),(1261,69823140833611887920095368),(1262,3416421),(1263,1031430429688086685),(1264,3383639),(1265,103669226351078687398985736),(1266,2089320948503085798949074168365064),(1267,1720444885033295903),(1268,3416445),(1269,1121515609998917656),(1270,13023964333070359560284),(1271,2535603292888878138225496202870816),(1272,309521885785522518650746675232),(1273,3137917),(1274,314474553190408551085338230815),(1275,134152566751405),(1276,689133764974657566),(1277,292183169117072673797705039903),(1278,9002984002601856082053),(1280,869299742987010207),(1281,7969862721992052097160),(1282,108203214782563847118823494),(1283,977386677893398592),(1284,119307279958088),(1285,119302649348120),(1286,103064726547790922779271190),(1287,3121473),(1288,274854729019115366590001463342),(1289,2393564522011669832017055712542742),(1290,3137889),(1291,14130642861308324216864),(1292,103669669072943054303297556),(1293,19608465930100859682899665421626540052),(1294,15385147574505182036028),(1295,64987179143083960426365063),(1296,2941271),(1297,76169742915970285777748092),(1298,3416405),(1299,2892117),(1300,103668968123693699798007840),(1301,2393564522011669832017055712854048),(1302,3514721),(1303,1062977067220328529),(1304,3449173),(1305,945889557857576023181557948438),(1306,3514711),(1307,15790975944126792171580),(1308,990910679573217461),(1309,115758115495227372037423126),(1310,1720444884831944769),(1311,5940558740992907526172),(1312,720660063086321797),(1313,716158662683574408),(1315,977380085454143540),(1316,67101249760377172994998414),(1317,136905774579798),(1318,136905640345652),(1319,16712015912),(1320,134153036538003),(1321,9187586568370605596841),(1322,7933005284632488460420),(1323,103366241132713),(1324,9076798003793396162710),(1325,58337681405932862709162129),(1326,139654620700759),(1327,314474552489441286233616810015),(1328,8560262140434176327816),(1329,119307279974472),(1330,103065206253218178899132484),(1331,19275915559573569796066474858350149652),(1332,2352999702199755993894608833871892),(1333,74356907868128918866485383),(1334,972894631259349149),(1335,3514709),(1336,9297843613625530097688),(1337,1044941227764777096),(1338,725165861937872926),(1339,127554691555464),(1340,2941285),(1341,14093884494344469831742),(1342,9371954918371362455710),(1343,972883632921452680),(1344,905329639316308104),(1345,2535603292888140214412753074626580),(1346,1121531562716471449),(1347,19608222563471558921442954922405707798),(1348,14020097521897922011165),(1349,1031448573777617060),(1350,1589840495839526977),(1351,118757523726345),(1352,1013420430231675033),(1353,116561118134325),(1354,14020520895449146540148),(1355,1071984268623085677),(1356,73752444805181622010978437),(1357,136899399237656),(1358,7822320290747717984280),(1359,136903425425472),(1360,139654687866933),(1361,136902620020800),(1362,869298093920936096),(1363,972888031169290373),(1364,102762421346446116274118676),(1365,8560320698775009263749),(1366,9187586568371679338649),(1367,74357940935341590908985522),(1368,136904701681880),(1369,8560262144832491298952),(1370,75564874335441879278280861),(1371,240188780625143531241661005846),(1372,1121531562716471497),(1373,136899399221272),(1374,3449175),(1375,314474552157368362210888507414),(1376,972894631594852533),(1377,869298093987987519),(1378,12886376473),(1379,240186967199489090452979965974),(1380,515041393987172077984317317256),(1381,13023964333070359429180),(1382,1031445275444158597),(1383,2535603292888472287334577115463712),(1384,8412616116498780954676),(1385,103367843486943064869191750),(1386,103366240837765),(1387,2393564522011669845528404686012438),(1388,77078245219249011094184093),(1389,968371787091099795),(1390,136899398639640),(1391,136901278498840),(1392,14020097521899197399100),(1393,136903963369685),(1394,8412616123095850721344),(1395,12617996333166656921670),(1396,2535603292888472296343975930331168),(1397,12654903335411828588576),(1398,12581242475301330321500),(1399,102762421323925919114084425),(1400,12987449133546133454880),(1401,1148544912062988454),(1402,332154142371945100605128185934290384232468),(1403,7708157486397560741648699153154068),(1404,124807187701924),(1405,15235195044),(1406,990910129817288885),(1407,6641476438213530296372),(1408,3547447),(1409,13208332683068834390054),(1410,309520676712101926535528972310),(1411,9408911461862038323366),(1412,16711139392),(1413,139654687866944),(1414,136902083592256),(1415,864776896871931929),(1416,136901278285876),(1417,62871263855894124295159943),(1418,309521886043754414385807376404),(1419,117110606307506),(1420,14020088509750529646652),(1421,126035128795223068785541180),(1422,138555176222784),(1423,16711122969),(1424,314474553190408551085539557407),(1425,7748434239113395355795),(1426,14093884494344268242975),(1427,9298023808193663434908),(1428,136901277679641),(1429,16644571177),(1430,108203214782563847118823462),(1431,136903425753172),(1432,725163659088871452),(1433,117658348609669),(1434,1139529467276443805),(1435,8117553784115428581533),(1436,138555176222773),(1437,7969709596305985249416),(1438,118757994471447),(1439,38388006850642804872568861),(1440,1013431426689998984),(1441,14130498728526183006240),(1442,1843241),(1443,8117414159882596360325),(1444,968373436358566035),(1445,9003056068993060610221),(1446,16644243497),(1447,309514329740854972839673200669),(1448,9076870068535266418886),(1449,9002984002601855557765),(1450,846786653983331405525146026057),(1451,314474552120375782775898505247),(1452,16644472873),(1453,14093884498194169970750),(1454,9298059818841827450941),(1455,1134993975838171159),(1456,9298185943824139460677),(1457,7896021713497137275014),(1458,1116998822943662096),(1459,2576175540340474259280834415018016),(1460,314472436869243447634991497248),(1461,106390158035981287140098077),(1462,106390158035981287140532256),(1463,21103847432788343848839105142306635796),(1464,1026918033095172228),(1465,13208337187768711561257),(1466,1720444884026662943),(1467,12617969311018801217561),(1468,1117015317564457119),(1469,62870636594536924620849285),(1470,1099008066954502340),(1471,106390084249003342833516576),(1472,990910129817329845),(1473,7969961827575153287318),(1474,14020088509750529458235),(1475,14020088509750529450013),(1476,7969952822025367494789),(1477,1117010915759415428),(1478,14093884496544902029359),(1479,9003074085041039106244),(1480,14020088509750529499195),(1481,108203214755541699463929863),(1482,263407354616386068016471487696054847085822475306909728),(1483,107598678076773038438522948),(1484,8781695141208057897161),(1485,1148544913740849353),(1486,108312969494662),(1487,99135754568056224505602065),(1488,1148555359436914878),(1489,9187550532977523703905),(1490,1783486482179801134),(1491,623995532539951399431013286044),(1492,7637744768021773295756),(1493,65894390187793823386845316),(1494,127005338443912),(1495,1144031963700273247),(1496,8523368657784785150088),(1497,136354073288905),(1498,15385147562958430838861),(1499,940872213290279995358088757317),(1500,517285692445250616277695290870702271012946),(1501,1031427681311695017),(1502,2576175539736011349473519827648544),(1503,9187383869000824160409),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1506,1720444884832075838),(1507,70126147096801536703266948),(1508,1121517267991568594),(1509,106390084249006641569603613),(1510,134153036538019),(1511,609136625549340423124380074134),(1512,125731864331660682236395552),(1513,8458212976799737115084156371116100),(1514,106115020128413),(1515,968391031363379333),(1516,574473094970082794893887996036),(1517,8560262142083443769477),(1518,106691983639995675218427924),(1519,2352999702804366491168061698342932),(1520,968389929234120836),(1521,2576168112700718175857000131002400),(1522,12987449133546267705376),(1523,14093884498194169970782),(1524,9298059812248247607377),(1525,7859128224801036189853),(1526,102763306749625409193877529),(1527,484610609670279557481964371596796982788100),(1528,107599010100150317097787465),(1529,1117002665260949529),(1530,631420755182296878851502129311),(1531,75264118746180302954217619),(1532,4219216619733235869011128433573952),(1533,1765480330611507246),(1534,7674638256168252850309),(1535,106389051190798420002734111),(1536,1148538315999994054),(1537,71939646596761015184359593),(1538,102762421323925919113617413),(1539,7969714103204348756103),(1540,4686035998007800537141),(1541,604183655912882370899107586198),(1542,38388006895649661806395414),(1543,972870438983245957),(1544,1121518367436087431),(1545,1035941177416278153),(1546,106389051190802268360810527),(1547,17115859209289541455071325853751853129),(1548,9003074085041173471396),(1549,106389051208817216625811481),(1550,7969898751338826875015),(1551,1013428673951506582),(1552,314474553264218049226603929629),(1553,2535588431865492539137347690135584),(1554,972865490711093381),(1555,1121531563521908952),(1556,1121531563521925336),(1557,70125667467947571225632921),(1558,1098986623591686278),(1559,8117526774614171492486),(1560,124826276897696022006521938),(1561,571993285661066193087746924678),(1562,63778253305456582278062212),(1563,1121531562515169481),(1564,4990042280206309504225034221305990),(1565,9150490364358582894632),(1566,12544222866020157857817),(1567,106390158035979087915786269),(1568,628944875140655635248625090734),(1569,2089328377956747197197808744792086),(1570,292183169117072673797705031709),(1571,8302025742199402438809),(1572,74357719601440902302261449),(1573,125906699329705),(1574,114852638899398225093468189),(1575,8523368657784919343254),(1576,972888031773270166),(1577,1031443076219551945),(1578,7969754636150751019153),(1579,9076770979996205965462),(1580,123314344747336099095494722),(1581,761195758468907153),(1582,1098997070630109389),(1583,65289816597521516652134553),(1584,136901815607474),(1585,871547570167862407739535269919),(1586,972895727683575944),(1587,1720444885033271361),(1588,117110136520868),(1589,9076798003793396162695),(1590,1121531562716496083),(1591,74357461301979076927676551),(1592,263407354616383345757536120187440408772198413128318982),(1593,972885831676248197),(1594,9371954918370355814558),(1595,14093884498192760496193),(1596,9187586568369598701721),(1597,74961370570737653635022864),(1598,14093884489946423287870),(1599,8560262141533687939208),(1600,4706083593994918282795631124742276),(1601,12987503211926369583192),(1602,126035018231867610875183157),(1603,1013428676367425672),(1604,7969898756287098986646),(1605,968373436022988947),(1606,8560325171035266678918),(1607,1098999269854716051),(1608,136905774579814),(1609,1040457421158785193),(1610,1013396238090027144),(1611,70125667467947571359850649),(1612,8781695141207319584934),(1613,9187586568371612352681),(1614,314470019017617729175188652064),(1615,69823657410009289765077124),(1616,21104030006663333539962590202551771160),(1617,262470492037476332790507159556),(1618,1148545463832068262),(1619,521333689767496322760230690213159968088130),(1620,314474552895283167754157989920),(1621,1044931332160127112),(1622,977391632943571008),(1623,2576175540340953888138649257287712),(1624,1032479775975951629076266516540),(1625,812120101421584155593287475268),(1626,20771398479259925572409333558976823340),(1627,959377232287178888),(1628,959377232891216025),(1629,106389051217824415410806801),(1630,1044931881915957381),(1631,614085967227608350223638904977),(1632,76168193389470842753155196),(1633,716156463458951304),(1634,255046176938117856474140295190),(1635,2535603292888472296341775363342365),(1636,12618469214426132832278),(1637,106390158035981836895911967),(1638,9187437930889862357145),(1639,881448370657337264749968695332),(1640,1103479775576637587),(1641,7859258841835083341957),(1642,134154580041892),(1643,103367511432038389324652566),(1644,125908511531209),(1645,8560329705974398263431),(1646,1067469673342738564),(1647,163423802254450953630540414980),(1648,1121531563521802409),(1649,119687567288493311217205314),(1650,990909029500002437),(1651,9187523500931043066009),(1652,963883583378350217),(1653,118757524570135),(1654,972894630655205555),(1655,7969952809929397239961),(1656,38388006895682650913808457),(1657,981897982156111924),(1658,14905446628856175214636),(1659,99135754559057272326660164),(1660,1032478869355459468289835941907),(1661,103367511432038939215151123),(1662,1843368),(1663,1031434828741255337),(1664,125907236200617),(1665,1035945575865442455),(1666,10773132750418941878293),(1667,968361891486441608),(1668,1098981675319459987),(1669,2251609936497372893390938420232236),(1671,9408699767386824523935),(1672,123615801299341883471872004),(1673,1013420428419637401),(1674,16376045731),(1675,107598678058758090038738980),(1676,905316444975276168),(1677,1013420428419604630),(1678,53199193144132843315757192),(1679,102266461036706),(1680,5030592243528567645567745560617110),(1681,487337520944197132207103449395313206747168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731181,get4 s2731181 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731181 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd623dac13b0fcd 0x19243fa8b95046e 0x128211bc5a10e4a 0x2c0a4f1c3a713c6) (w 0x179a4ffc7c31442 0x37c44448df91be 0x23bc4444a219146 0x26a45b085b4948b)) (q (w 0x274c07884a0972b 0x1b5c2358a35145a 0x343627f8ce081e3 0x96c10fc23b043d) (w 0x2f9c388870d05c2 0x349637a8527139e 0x11ac61f852917b9 0x1bd41828a8297bb))) (q (q (w 0x186c13d8cbc9507 0x322627d8c88997b 0x7a40fb89ff1361 0x1b418f827b0422) (w 0x41c4ac81db139a 0x27fe07688e90206 0x27fc693c2d51111 0x14d41128ae09a53)) (q (w 0x34a44514d2b860a 0x2304235896f1a56 0x1dc68c4d298fb6 0x34666898d2680ef) (w 0xbcc5104d2d9a52 0x34a469688a31506 0xbce3ed88c108d6 0x34a6081810712b1)))) (q (q (q (w 0xbcc696c747127d 0x319c0a88d2485e7 0x28d44f488470e22 0x1f8c4e98a130fba) (w 0x1bd4235855b0a4e 0x273452b808e9a4b 0xbcc4cf408f8632 0x127c13280ed1a4a)) (q (w 0x295e32985e285e7 0x16841d388010b69 0x83c1048a571362 0xae415d831f03a2) (w 0x354351869b0d56 0x1b44ac82a10272 0x23a409d8125009a 0x6a44b7837d1a4e))) (q (q (w 0x6a668c87db1182 0x349407c8d211111 0x99424181a9133e 0xbcc3ed88c1093e) (w 0x28b461f899e8353 0x28844b7883b1a36 0x14d45418d2b0e22 0x11ac0d488a3060a)) (q (w 0x23a0d4c2f30dea 0x6b44774801834e 0x267c69280f91112 0xbcc0d4893f0e8e) (w 0x99424187db1182 0x27fc4b741a9893e 0x27fe39b89c485e7 0x2a0e116874d15b1))))) (q (q (q (q (w 0x349a56cc1a913fd 0x1ce449f42f385e6 0x157446082f31a33 0x99423580ed13a6) (w 0xdf45e987dd093e 0x71a179c52712de 0xb5463d8d1b833e 0x2e7c147886098f7)) (q (w 0xd040d3888906ca 0xa3e18c899f1a42 0x230407e855d13a5 0xbcc63d893f051e) (w 0x2f4c3dc87dd0fe2 0x120c4b784fd06fa 0x149c0a6849f04ca 0x1874655428f933e))) (q (q (w 0x34a40ed89cd063e 0xbce69388e900f2 0x31ee2ae81911425 0x149c23582f31182) (w 0x2a0a179c0ed133e 0x69c1b2828304f2 0x346213cc3190682 0xa3c24f826505e6)) (q (w 0x4e466882b88507 0x7d410c428f8542 0x348469342f384f6 0xd06141849f0906) (w 0x2304668c0fd18f5 0x127c132846b0682 0x29121a0c99f0a4e 0x15745098185031a)))) (q (q (q (w 0x24fc13c88c101fa 0x267c29382830682 0x23a4235848315b2 0x6a44e2849f04ca) (w 0x6bc5538d2884f3 0x25bc2c2888909ea 0xcb469189b08507 0x154c22588d917ea)) (q (w 0x2f2c2ca8b870aa2 0x1fc4405883b1966 0x18dc31a87a90f72 0x7f45e98a6f0c66) (w 0x23a4235837d15de 0xd0618281990a6a 0x31c44ed83af1361 0x12141d080db06ee))) (q (q (w 0x28c451684a70bb6 0x20e441d844b13c2 0xc1438b88911066 0x11ac5098559160a) (w 0x2fba4edc1990a6a 0x1d3c388877b0d0e 0x29bc2ca88051076 0x2f4c24287f10faa)) (q (w 0x291618281990a6a 0x2364196827306b1 0x1fe43f787ad041a 0x112c232859510c2) (w 0x2fbe0f788d8865b 0x27a44078b870bae 0xe8425387dd0fc2 0xcb45fa83f31362)))))) (q (q (q (q (q (w 0x1e1452283770b56 0x18dc31a8ce30c3a 0x15442ac89db0c66 0x80c2358a13160a) (w 0xc140cc853511d2 0xd044b780790226 0x27144518ad9133e 0x21d424f82650352)) (q (w 0x29122d5c2791a4e 0x338c3c28753070a 0x154c23586370c6a 0x31c424249db8ab2) (w 0x20ec5188a2d0bb6 0x15644ed87171072 0xc1429a846b0aa6 0x10dc02e80b08bb7))) (q (q (w 0x112c19687670f22 0xfcc001875710c2 0xddc1c28c5b0c6e 0x27a43e58bd30e2e) (w 0x1bdc37c83a10ed6 0x28ac3fc87f10d0e 0x18742ed892315d2 0x66429a820308d6)) (q (w 0x25bc03c8113060a 0x228c56c899f0682 0x127c13281a9138a 0x3b413c8d2710ea) (w 0xe2d580ff01f6 0x66400189fb1181 0x14d424f826508d6 0x2b644cf82791146)))) (q (q (q (w 0xe0d489c51a32 0x1764b782830855 0x270c058c73f133d 0x9e639f89c28353) (w 0x34a202ec11300b9 0xa0e1918d21139a 0x156c196c72f1389 0x228c294846b1426)) (q (w 0x120c24f85850506 0x161414188a30332 0x25621a0c483093e 0x15d4428443780c6) (w 0x277412986fa8b57 0x1fc43438759144a 0x329c257872301ca 0x2f7461f8b690ab6))) (q (q (w 0x664294846b0662 0x3ec07f832d04a7 0x161414188a30682 0x6a46938483093e) (w 0x270c24f826510ea 0x11ac5068aee8683 0x31c31782368bb7 0x2c9412e81370c96)) (q (w 0xcbc39789c516ea 0x1de43d1881d0322 0x5bc60a843118b2 0x27743f7884702e2) (w 0x14643d6877f144a 0x278451a85290a4a 0x274c50987e50fba 0xcbc0d4855d0322))))) (q (q (q (q (w 0x11ac1a088c101fa 0x270c24f826510ea 0x4de3a0893e818f 0xc063816f9386) (w 0x107c13d839a8007 0x2bec680831f0b86 0x7743678d13056a 0xec4ac40c78c22)) (q (w 0x99c13082108353 0xd144ac872b00da 0x31c42c42118276 0x31e38488e90906) (w 0x26c458d87dd0f85 0x185c2ff837712de 0xc9412485c30b92 0x11ac15d8afb053e))) (q (q (w 0xbe438481dd0d9e 0x269c1a780c6846f 0x2562063c99f1a4e 0x21dc09d812500da) (w 0x21441c5881484c3 0x303c2be857509fa 0x34840d18d290422 0x23a415a831f10ee)) (q (w 0x1b3c15d86a90d4a 0x8dc15a421183ba 0x127c241821103ba 0x31ec4608585069e) (w 0x2714693846b0a4e 0xddc58d42119a4a 0x34843848858846f 0x3f407c88c11112)))) (q (q (q (w 0x31c2c2821101da 0x127c1328483069e 0x2712063c003134e 0x267c69282118e72) (w 0x24fc24f82650e8e 0x6b41304267818e 0x3f407c88c11112 0x31c49f826701da)) (q (w 0x24fa063c003134e 0x18442e1426185aa 0xd0657d82678c76 0x270c4d381dd0d9e) (w 0x1466320822c8737 0xe00180c70735 0x1744608b3f13fd 0x131c4b78d131146))) (q (q (w 0x132444484c5133e 0x31c643893e818f 0x131c4b780790986 0x132444484c5133e) (w 0xc262899f04f2 0x269c0ee83408007 0x2eec57c8518818f 0x85c10d825f062a)) (q (w 0x77403c861704f3 0x270c35980c68683 0xe00186bb0d6e 0xdfa063c2250e21) (w 0x1d0c00142258542 0x1be431b8cb486ff 0x31c0fe824d0dee 0xe6e15a82f9063e))))))) (q (q (q (q (q (q (w 0x1b428cc61b1955 0x22e409d88270a4b 0x11ac063852714ea 0x345415a831f05f2) (w 0x15d636282bb0542 0x1c442ffc9f318cd 0x259c49785270ab6 0xad417c83190aea)) (q (w 0x278a2bac7db0dea 0x145c4cc82690aa2 0x1a8c35580c714ae 0xbe418f804d0412) (w 0x4e414781250eb6 0x22e409d88270206 0xdf40ed846b14ea 0x18be2938cf084d3))) (q (q (w 0x40c092820f04d1 0x29d445c813b104e 0x1f6c37a86df0c5e 0x67c574420f83b6) (w 0xa3c62d82f910b6 0x23c07687e7125e 0x149c2ad8d250276 0x83c45989670346)) (q (w 0x1bd43ed857503b6 0x1b1468a86df06fe 0x1cc44d1408f8006 0xe6c3dc8cb2841f) (w 0xdf410785271962 0x345415a82f908d6 0x1cc44b942698d8a 0xc43a82690737)))) (q (q (q (w 0x186c3298ba284d3 0xa7c1168731136a 0x168406382f90572 0x20142da86870b3e) (w 0x83c2938aef0faa 0x1b1468a846b06fa 0x9a40e881d90736 0x23e1bf8003011e)) (q (w 0x34ac134c7451269 0x15d6235862f113a 0xaec09d82250249 0x3fc1298aa2844b) (w 0x225c4b38d2501f6 0x1b7c00188750aea 0x18c039801684a7 0x53c22a861b0436))) (q (q (w 0x70411f8019003a 0xfec1268789045a 0x18dc31a85b511b2 0x7f434386f70df2) (w 0xbe414f82a1018e 0x80c68a82b50576 0x201400186c510ea 0x32cc2358aef0faa)) (q (w 0xdf42938bd30f72 0x86c03187fa83fb 0x8fe30d87311a3e 0x229c3a283051285) (w 0x16d434380c70e62 0x1f5440281fd03a2 0xdf4107852715de 0x94c1cd800308d6))))) (q (q (q (q (w 0x23e1bf8003011e 0x7f603680630fed 0xaec18f82a10a32 0x94e47686c5056a) (w 0x2d7c2f381a3058d 0x274c2cf83a101da 0x277455e85b515a6 0x250451e8843108a)) (q (w 0x1b7c23586e30e8a 0x15d630d81d10ab6 0x253c4f1801b06b9 0x167e36f846b0656) (w 0x19140d182c70bc9 0x1c9446183a101da 0x1a140918ad313a6 0x2e5419887ff13c2))) (q (q (w 0x15d43a286871282 0x2d8436f846b0c36 0x26cc0e8855b0b52 0x156c12981d10b3e) (w 0x16a45b0897110ea 0x271a129c14d1342 0x94e12982c78e62 0x1fc41638c3f1639)) (q (w 0x22942948aef144a 0x23c4b889a104a6 0x23e001846b06fe 0x2bec413806d1059) (w 0x22e40ee88770276 0x892129c99714ea 0x22cc07681dd0346 0x94c3178d2512d2)))) (q (q (q (w 0x89636f86c50fb6 0xc4c1508525047d 0x345415a82bb063e 0x1cc44d5423f8d8a) (w 0x89411f81dd04a7 0x89604780030e86 0xa7c12487450649 0x312c57d82bb0b86)) (q (w 0x8fe0ee86150d8a 0x9264cb862f04a5 0x94e11f89690e86 0x94a292ccdd0b85) (w 0x896001808f044a 0x8fc129c31f0569 0x7f410d821704be 0x26a430a81dd10ee))) (q (q (w 0x23c112823f91da 0x1aec11f408f8006 0x23e001808f0d6e 0xf34112c3fd1901) (w 0x2f6410c8049047f 0xaec18f81db04f6 0x15d603c8a770572 0x31e42cfc6a50575)) (q (w 0x11c60546418d8a 0x76c5ec8225079a 0x1a94371882d0c82 0x31e403c84fb0d42) (w 0x127c241808f0c3e 0x1482047c0030d8a 0xf745778cf70036 0x27843df8a6f15ce)))))) (q (q (q (q (q (w 0x3ec07f87ff100e 0xe9c4a7832b0b6a 0xdf435d846b0b42 0x1be636f8c448a43) (w 0x23e001873b011d 0x14a461f8a2715dd 0x216e3a189668f97 0x9e244bc73b0005)) (q (w 0x216a13cc1dd14ee 0x1f5a42dc4c7098a 0x1bd429a83050662 0x26844d1889d126a) (w 0x4ac0c286bb0e86 0x2cfc45d47d780f2 0x265c44f89370856 0xd8c3eb89a91356))) (q (q (w 0x11c10c812b04e2 0x2f6411283cd0092 0x20b42ba864103b6 0x1a8435286e10dc6) (w 0x216c30f8c7900f2 0x130c362849f0906 0xc047873b098a 0x120c1bf8d0c811f)) (q (w 0x23c00186c5093e 0xd8e00186c50b3e 0x24e2215c5211105 0x228418c852185aa) (w 0xb2a2bac0df097e 0x70c3c5872103e6 0x159431b863507f6 0x2ddc66b85b90746)))) (q (q (q (w 0x278434288050752 0x1f3c3ea868f1602 0x15d42458a670fb2 0x3e41958c910dea) (w 0x74443a846b0856 0xdf435d86e30da6 0x26cc07c832a83e7 0x1b8c0e881f31116)) (q (w 0xcae16a892e83e7 0x33821d4c2d5126d 0xc362820303e6 0x127c1bf84ff06c6) (w 0xe6a0f9c08f0906 0x259c36f80f91a4a 0x1aec0f9887912e2 0x7ce047837f0006))) (q (q (w 0x7cc4b482491351 0x326a0f9c00306fe 0x225c0f942498dc6 0x1bcc3a184fe83e7) (w 0x7cc30a81dd0b3e 0xc362849f0906 0xe145e941f3811e 0x319c21a88430762)) (q (w 0xd8e2ad852706a6 0xd8c1cdc74510e5 0x149c65080ff01f6 0x27a45c8879a86c7) (w 0xe6c37a8c671086 0x3ec07f83630c92 0x11ac692855b1942 0xc0f983cf10ea))))) (q (q (q (q (w 0x149c44086bb0dbe 0xdfc047887f1116 0x1cec04780031536 0x76411643638006) (w 0xec615c82b5053e 0xb54134442b863e 0x1b5c35b8d248917 0xb542458b1d0aeb)) (q (w 0xd8c1bf800301f2 0x2c2c16a836286ff 0xc398800306fe 0x20b21b1c0030e76) (w 0x77440a8afb07d6 0x1a9430f86c50de6 0x7cc0ee86c50576 0x21fa0f9c3630006))) (q (q (w 0x7cc26484c50e86 0x20a2001c003011e 0x1d0c48d408f8206 0x2c421b1c92503e7) (w 0x245449283630c5e 0x1d0c49243638006 0xd8c493437f8006 0x6bc17a43638006)) (q (w 0x1ccc49487db115a 0x1326675857485eb 0x24922dcca650909 0xbd448d84c91622) (w 0x249c4928a4700f2 0xbd61b183cf0006 0xbd41b1c2d510e1 0x24a439a890f0006)))) (q (q (q (w 0x3e41bf891b0aea 0x249449382f510e2 0xc492873b0006 0xdfe39e8ac485eb) (w 0x249417a84c503e5 0x197439540038006 0x1b4031837483e7 0x21dc308827904ce)) (q (w 0xe2c2e2426783ba 0x15f42d542f58c7a 0x15d616a888c8993 0x295a2d5c37d0b71) (w 0xa2dcc22d0416 0x41c6604641859a 0xfe421d83cc8cbb 0xeb447e468f87ea))) (q (q (w 0x202a2b4c6d70ad2 0x1a842e346d38f8e 0x40c3fd472b8d2a 0x1a045744733820e) (w 0x17fe2ff8ae08e6b 0x177c596473d8ab6 0x1e2e2358c168bbf 0x8023cdc1a312d9)) (q (w 0x34b44cf47c784be 0x9a63a182688faf 0x5dc0b148158fae 0x5de320881482c7) (w 0x2b0a40ac6151041 0x211c38889cf05f2 0x6143ee8a3513d2 0x156c50989d30522)))))))) (q (q (q (q (q (q (q (w 0x1af423586d70dea 0x8444e18527127e 0x190449f800301da 0x120c477482182ee) (w 0x2d3c451485b893e 0x156c42d8185036a 0x1ce44e18585138a 0xc0bb88211112)) (q (w 0xd92410c641127e 0xd4419382f9030a 0x156c4e782910e22 0x1a1449f89c50dea) (w 0x20ec51287f10f9e 0x149c071848914de 0x1ce435e846b1386 0x190449f80031042))) (q (q (w 0x38e24f826502ee 0x25044a18c090005 0x38c39881770c82 0x1f5a071c0e30e8a) (w 0x5de32080e3098a 0x5da410c7431269 0x190407184c504d2 0x5de166893e81c7)) (q (w 0x38c00182cd026d 0x7600e83dc81c7 0x9a61d083771435 0x33d2320c0fd1181) (w 0x41c3f643298652 0x115402b485b8206 0x2a9c42d812680af 0xd9e1b38378912f)))) (q (q (q (w 0x17921bcc6bd1909 0xb3c484489f8ca2 0x22ee03781249143 0x2182477c0650249) (w 0x78c2e34927997e 0x1142f3494f8726 0x1d76363875c92d3 0x227a4b6c73b026d)) (q (w 0x19145f1489f876e 0x143e140850e93b7 0x343a4f1c6511891 0x17e460c43438686) (w 0x283612688d893f7 0x249a50dc6db16a9 0x109c125492781da 0x109e0a68a3e8497))) (q (q (w 0x227a17ac60f05e9 0x1b3c4a7489f8c06 0x278e30189e2929f 0xc1a41bc36b106d) (w 0x21d407443078d72 0x1e8636d87a081d3 0x2f3a4a4c4d91291 0x21d466f4a278dd6)) (q (w 0x1c0e2668702947f 0x2a0a443c6d5110d 0x131c2ed4a45863e 0x10ae68a842a8bb7) (w 0x1e9a1d8cbcd0761 0x1adc65847a78322 0xf8e36883e2948f 0x48a0a7c6bb029d))))) (q (q (q (q (w 0x1b6c11541238dae 0x29962628bdc8457 0x1e2a32ac6a50ca9 0x1a542cf478b898a) (w 0x37637a80dc8b3f 0x334247ec6db11f9 0x1aec42f4a678dbe 0x8162f7820490bf)) (q (w 0x25237dc3690df5 0xc8c5284095830e 0xfa417941878d96 0x125c20f839d07d6) (w 0x79c5e6829f045a 0x16fc6178005048a 0x1aa438d86af0936 0xad436585470572))) (q (q (w 0x17bc3d042458646 0x99e363826687d3 0x19521b6c37d06d9 0x18a437d43eb839a) (w 0x16fe1be88348a8f 0x2492314cb4510fd 0x195639d896d059a 0x11ac46882691521)) (q (w 0x1b1e166896c84d3 0x25b237dc06507ed 0x20d639d87a19a4e 0xd3c468cb2b1211) (w 0x230253ac73b12da 0x2714134805d0ad6 0x256202ec3cf14ba 0x273452883b105e6)))) (q (q (q (w 0x299445182698646 0x187403c805d133e 0x1954365896d14ea 0x1aec41a873b138a) (w 0x269c1a088d080bb 0x20d4474865500ba 0x1764b6834f0e76 0x1a1414181231181)) (q (w 0x29943e788a313c2 0x99c4d386bb0b7e 0x120c24f82d31212 0x1744b7865508d6) (w 0x27144cf883512da 0x176397873f0e76 0x174058c4c50161 0x674433405d8e76))) (q (q (w 0x131c4b341238332 0xd140f94283898a 0x19c1b741f38afa 0x33fc43b82790726) (w 0x8946818bd884f3 0x15f639d8d268683 0x151a134c6cb04d1 0x3fc24287590706)) (q (w 0x12bc5098a250d0a 0x66429487f10fde 0x228c07280db187e 0x15f403c833104d2) (w 0x1cbc4e28a5d0ab6 0x11ac13c89a70d76 0x25b4474895700ba 0x26dc53a80e30bda)))))) (q (q (q (q (q (w 0x195439d896f133e 0x61c4e6843680bb 0x228a134c32304d2 0x99c4d382690f96) (w 0x17b44b6846b0afa 0x267c4db8a7501c6 0x1cec363892500ba 0x2c439f873b065a)) (q (w 0x193c583405d8e76 0x2c60e581cf11e2 0x194c5d68ce91805 0x2c1ba40e3844e) (w 0x23a133c011002a 0x17d448e408f820e 0x11e4591426991e6 0x151e21a8d0a84f3))) (q (q (w 0x24fa2bec08702d1 0x1ac41242db85b6 0xb441bf89248cab 0x1b1e3038ab886ff) (w 0xdfe39d837f1111 0x103c008801506dd 0x2e923e5c399072a 0x128c519884d086a)) (q (w 0x96c4ec48358dae 0x1b5c41a8a33094a 0x129241ac9e10d0a 0x33ea252c56508e2) (w 0x1b421b484d88e6 0x2996166892e886f 0xe3c3078b8f18a5 0x2222364c6c90c76)))) (q (q (q (w 0x1e45404a7785a2 0x8ae0f5822a9507 0x25ba1bdc45106f5 0x242202ac86100aa) (w 0xd32548c88905ae 0x21c2561c2210446 0xb3c01f4ac5958a 0x2be616a894295b3)) (q (w 0x16d2583c1eb1605 0x7562fa81d50702 0x328a305c60b192d 0xb5443f4b1d88e2) (w 0x103e2078372964b 0x9237dc4f10df5 0x8b2012c0bd048e 0xdac25040bd8502))) (q (q (w 0x13c4676424786d2 0x17c09242818572 0x91c42689b886d3 0xdae4ec8a1a848f) (w 0x12860e58a8311a9 0x13c403c861707f1 0x1a141b5484d871e 0x216c094436b93c2)) (q (w 0x23560d6812c90b7 0x26b24dcc4f118a1 0x2fea4d6c62507d2 0xfa4581878d04b2) (w 0x7c1c349d9935a 0x23da00fc3df07b2 0xb44439438788b6 0x185c1c783f287bf))))) (q (q (q (q (w 0x145623b851488b7 0x23de1fc803d07dd 0x2cb63c883af0ead 0x2d3e22c845f0015) (w 0x25ba029c0530e4d 0x21e2393c99f0996 0x1c8a5aac4cb099a 0x15225afc6fd066a)) (q (w 0x57c20d85990a1a 0x2d3a0b4c0c102d2 0xdf431345999802 0x19463288b508c4f) (w 0x2ba25a8cbdb06dd 0x1d0c4d04b618612 0x2dde0cf859296eb 0x12ec25e85790795))) (q (q (w 0xce40f785de971f 0xaf42f045df8db2 0x1f6c46042bd8bc6 0x2e5602e89c3098e) (w 0x2e5a5d2c7431321 0x19ec38b4bbb86fa 0x14f428a47138e26 0xc0c17d86ec8a2b)) (q (w 0x213c08180168ddb 0x2aaa00bc07500de 0xc9203ac1e315f6 0x1f409247178282) (w 0x11c42b28a1a909f 0xff420c8c408acb 0x2aae32186768833 0x2454479826900b1)))) (q (q (q (w 0x179a02cc91715a2 0x1bac1dd81cb039e 0x15c4679426991ba 0x22fc5a845778aee) (w 0x1bac46584e507de 0x7943b048dd8776 0x79630686c10b8e 0x7240e686c50575)) (q (w 0x1d8416688288ec3 0x3c00480130fda 0x1f2c1ce401391d2 0x72c00788de8ec3) (w 0x180c134400f839e 0x7240e68c6884d3 0xe961d283d8839b 0x31741ce442f885e))) (q (q (w 0x10ce21988d891bf 0x2a2a568c46f0911 0xf2a0e7c1cf0392 0x1d144744a8b8876) (w 0x150424a4b518026 0x7245ea8012979b 0x16c61e885b0979f 0x36606c80e10ead)) (q (w 0x294a070c4d90695 0x1b442494a5389c6 0x18ae35b862a97a7 0x2f325eac4f30695) (w 0x1a242534bcd89da 0x1adc4e14bdd8d02 0x19ec2d54bf580ba 0x16ae38686890d0e))))))) (q (q (q (q (q (q (w 0x1a1e031806d0ff9 0xad462e85050695 0xb3449445058d8a 0x1a2c348884097f7) (w 0x1a2e35b87550562 0x1743aac527138d 0x27744ce84849083 0x14124cec6bb144a)) (q (w 0x300e35786f30c32 0x24343a282d31285 0x89c0228200982b 0x1ccc19281bf00ee) (w 0x26e4463859d02b6 0x333462e839d1972 0x1bcc35184bf1472 0x1de36184f30492))) (q (q (w 0x13cc36188df1999 0x76430d8076844f 0x1cec60a81dd03b6 0x2be203bc929130a) (w 0x1dc2cec88d0e8a 0x1b8c3634077938a 0x114429585948d8f 0xf061e08650918f)) (q (w 0x1b0c25f8c030571 0x26d46488c288ca3 0x2be6306848091bf 0x2f1a2dec5bd0931) (w 0x10fc05b4c03871e 0x314a05bc1b90182 0x15cc52c443f9806 0x305e5a783f89807)))) (q (q (q (w 0x310a60ccaa11389 0x113455b4c2f8996 0x11d40704c3f8ab2 0x1de60c807681c3) (w 0x4062fc89690201 0x2b020a5c50d0295 0x10b422b496988f2 0x1092216c5950b1e)) (q (w 0x139c3cb44258346 0x3066148821288af 0x22fe10b88bf1919 0x1d1422b8bfb1285) (w 0x27144ca8a4b0c32 0x292e26784c512e6 0x85c646804907ed 0x22345df80790cea))) (q (q (w 0x265426584cd12e6 0x173403b861b0902 0x130c4c286c311be 0x223246fc9c5182a) (w 0x237e46f84d11496 0x2c72525c53d092d 0x1b44647447388e6 0x125c01488f8963b)) (q (w 0x15045e68321025a 0x101c2a64541836e 0x156c5de48f987fa 0x2dfe2688b7e977b) (w 0x2a5e6c8ab17c5 0x33ca5d5cbab076a 0x10f6283843d0836 0x17fa5fdc517092d))))) (q (q (q (q (w 0x9b405445ff91ca 0x247c1b689148153 0xc47986010c32 0x42c082882884db) (w 0x2396516880686db 0x92260ac2d311e5 0x16c45024c4189ce 0x20cc41c88091006)) (q (w 0x1d1449245b18b42 0x311601d82009887 0x156c35b84c51205 0x46608c8a129893) (w 0x3146293846b1892 0x149c35b846b17bd 0x2b2e565858a98b3 0x1bca634c6b70a4e))) (q (q (w 0x31c63718ba30d32 0x3525a1cb43139d 0x1bac1e04c7b8546 0x320631e8b7c8783) (w 0x30066008c6b0795 0x246a054c4490151 0xdc51f44498b36 0x28fe5ac88f28b37)) (q (w 0x5ea52fc56314bd 0x2a2e54580470136 0x2f12139c2730f25 0xfc440f4b598662) (w 0x1b5421c825d1722 0x5c44e787250cf2 0x1fbc3bf89e90d0a 0xccc2c887f90fe2)))) (q (q (q (w 0x29621f8c6f50ac6 0x10e637284e70212 0x1b9426c8475096d 0x1b8463b89288e4b) (w 0x14f44494bc58166 0x16442628199122e 0x31dc4238a2d0b16 0x33cc58885170ab6)) (q (w 0x2cc224841b0896 0x31ae621890f124a 0x132c63b8a150ba5 0x116439889151252) (w 0x2cc22485170896 0x31ac621890f124a 0x10ec392854898d7 0xd8a2a4c41b080e))) (q (q (w 0xfc44568c858872 0x321e059892101da 0x23ec000821900b1 0x6940bd8a8b016a) (w 0x1fcc3dd86670cea 0x130428684670a96 0x321c25d84e710e2 0x19cc24087290b2a)) (q (w 0x310c48787311252 0x33cc284844b0a2e 0x1c2422485850a92 0x1b9420d843d0166) (w 0x66358919124a 0xfc4199811716dd 0x21c400088ad0ac6 0x248464384bb09ce)))))) (q (q (q (q (q (w 0x1ca428486e50a2e 0x24a424089170d6e 0x152467986730e62 0x243c63589190836) (w 0x1c24225843d1886 0x11242c289250166 0x21c421c88ac8003 0x243a02cc19d0322)) (q (w 0x15246798c43190a 0x11242c28c6b1232 0x10f449280b30e12 0xfc458840b58836) (w 0x296407680b5115a 0x33cc02c800109c6 0x31ac48c86e50a92 0x243c38484490b0a))) (q (q (w 0x106c4928c430166 0x112c4908517087a 0x2d630e8c2a8003 0x33ca08bc5731159) (w 0x20a21f8c5730af2 0x27c012410d821a 0xfd2012c27d0362 0x1bc61a443d973a)) (q (w 0x119e1fe8c748893 0x22b425c80f50219 0xf02086c5510ac6 0x10d41ec43c18bf2) (w 0x12e62af844d0e3e 0x14262af844d0b15 0x4922a4ccb9122d 0xf14627454b8216)))) (q (q (q (w 0x19c1dc845a8af3 0x27241f0820688b7 0x33f21f0c55b0c8e 0x38451f4a8b80c6) (w 0x28fe1b6806d0052 0x317428383e50ec1 0x12f462b8ae301c2 0x1b0c37285a316a6)) (q (w 0x28fc26d8475124a 0x175c31b8bee8ec3 0x20245cb8bf11722 0x1fc43f789dd13d2) (w 0x168435a86dd0bde 0x115452f8b10947f 0x23e422282a510aa 0x23ac384810b0796))) (q (q (w 0x11d45e480010a2e 0x243c0c880b309b6 0x22b43a1891b1886 0x3841c889150212) (w 0x2bfa1e5c36d124a 0x24a42238a5f054a 0x141c2bb85830a9a 0x64448a83cb096e)) (q (w 0x246c1c885170002 0x2f24487870918ba 0x1b0c372874301c2 0x11d44928c430166) (w 0x424456836d09b6 0x1d8426d812881c3 0x145c57140e181c2 0x310c487819d0b1e))))) (q (q (q (q (w 0x246c48a84d50aa2 0x2cc54680e110e2 0x1544621890f0e86 0xa9637286c3093a) (w 0x1e142da87990381 0xbec3c789dd0f76 0x8ec32487f10fe6 0x27bc5f1858f15d2)) (q (w 0x1ad436a819d0dea 0x71a1e5c4d50b42 0x22b405c8855147e 0xb41e585630aaa) (w 0x257426a80190052 0x33cc5d58429122a 0x1c2446689211222 0x1d0c48d819d0166))) (q (q (w 0x310c48780e110e2 0xddc62e83a1123a 0x1b0c24b85170932 0x334414402d88ea) (w 0x142c4a486b10722 0x126424b802d080e 0x247c37286c308ea 0x168c60887250b4e)) (q (w 0x17b4379402d854a 0x309c37286c3005a 0x1b9461486e50d86 0x50456d402d8d86) (w 0xb601689248173 0xb601684d91249 0x9f44b0831102c9 0x310c0708ac4819b)))) (q (q (q (w 0x71e2268bfe82cb 0x1bd429786b916c1 0x232c1dd843c84fb 0x42450142a589ca) (w 0x12f41f38c128797 0x17344ec43e798ae 0x142e0cc8cc6887b 0x38c1fe843b1555)) (q (w 0x2fac21dc27b10d6 0x186c2408ba30d5a 0xf822bbc6e30d8e 0x128c1c084711726) (w 0x20345f885b51436 0x210c42289dd157a 0x168435a855b0daa 0x160e2f7840d074e))) (q (q (w 0x11c41f083810039 0xfa42518bf1006a 0x160c2f78b031436 0x210c4ee855b074e) (w 0x211440687bb157a 0xb243e4401d8b42 0x1bd4505846b13a6 0x1b5c2ad84c30d6a)) (q (w 0xd62d08845157a 0xaa41c2815101d1 0x1f242428711018a 0x274c29383af0912) (w 0x282c2eb846b1246 0x27a451284c30d6a 0x21144068abd1086 0xaa62d08847145a))))))))) (q (q (q (q (q (q (q (q (w 0x282c23585271771 0x1ad437a80350552 0x289436b855b0986 0x7201ac84313d2) (w 0x21d42e68035135a 0xd6422880d0986 0x2d2a154c47f155d 0xe5c2e443818d9e)) (q (w 0x21f21cbc6cf03c6 0x17021f0c87b00ba 0x26421f4c6cd0f96 0x1262238c98100ba) (w 0x147c3e0447f88ee 0xdbc3d2451f88da 0xb8410f458386e2 0xff4200857e843f))) (q (q (w 0x178c0fb831e8803 0x7742cf8c4b10b2 0xda22bfc6050b4a 0x96c5f34369820e) (w 0x14fc42845a38cb6 0x283c57045398a72 0x115e37284568a7f 0x10e22d3c6d114a1)) (q (w 0xa8c05c44398ae6 0x5e01c80168173 0x2d7a2dac6bb0c4d 0x1a5c17545c98db2) (w 0xa06368828085d7 0x333a2f1c6bb1775 0x188c10f46278d76 0x1c96312881e843f)))) (q (q (q (w 0x91a2b4c6470ad1 0x107c20c42478dbe 0x72e0e588dc8833 0x30fa20fc4c518b1) (w 0xdf44ce47618746 0x3360dc80cc8f33 0x16c2071c22101c5 0x131407841b98bde)) (q (w 0x16ae35d85aa81e3 0x77446d820b1831 0x3202105c5a50702 0x77429245b18716) (w 0x14962d286cf1926 0x170c01486630435 0x324c0ee85250afe 0x82e10585a50d9e))) (q (q (w 0x2c9a2bfc52f13e9 0x1b1452946638442 0x114448347a58dca 0x8c166835c88a3) (w 0x284c3f88a25090a 0x1314235892317be 0x8c42d9435d8a4e 0x17f41c985c68f83)) (q (w 0x41408588268bfb 0x1f2e49686768f93 0x1f0a0b9c1730691 0x2dd240fc46b1432) (w 0x131c2df48db8b0a 0x236c4e145bf88d6 0x241e49e89d291bb 0x2502496c7451385))))) (q (q (q (q (w 0x242c496893d85a6 0x26842ad82c6933b 0x31f2163c9c311ba 0x32942f289c70c8a) (w 0x27843428ae70742 0x180446e89a1098a 0x2ab2163c2c71386 0x25c2303c6e30c0e)) (q (w 0x1bc51149ad89f6 0xebc07f8a8693b3 0x2ce44e14a038dbe 0x1cb41ea858c941f) (w 0x1f3c51289e10fe2 0x1cb21eac55b098a 0x12141e983d71452 0x156c262846b07aa))) (q (q (w 0x1fbc16389b287a7 0x67c2c982090bde 0x218c5f482bb1352 0x1cc4b882a110ee) (w 0xcc4445807903fa 0x26ec00184c505aa 0x271c2ad892d1282 0x29344ce80b30e62)) (q (w 0x23744d089c3141e 0x13ec11f8bd8858f 0x26cc4d485ef12e2 0x14645d681dd03b6) (w 0x4a211fc5ed05e6 0x1aec07683d3135a 0x14a40cc89a91426 0x8fc21588a510b2)))) (q (q (q (w 0x156c16382d51116 0x250439889c70dae 0x2cc5268003125a 0x13144e1899d141e) (w 0x120c23588dd1342 0x19da11fc49f1376 0x197c0df84650526 0x32e432188f90cba)) (q (w 0x89c62e8a391816 0x1a8c35281d903b6 0x19445428ce70cc6 0x34c30d873110b2) (w 0x260c279824911b6 0x270c163c23f082e 0x1794021826e87a7 0x16f20fdc5f903f6))) (q (q (w 0x1abc5428ccd07da 0xd8458b84bf056a 0x270c27981270252 0xf5611f84171306) (w 0xfb65a986af1531 0x233c55383210fed 0x4143fb441789e2 0x1abc3b645198216)) (q (w 0x16363638ab1044e 0x7f22dec8dd1341 0x197e65c812d0806 0x27944d9858d1385) (w 0x230c2ae84cb06ee 0x1fdc32e899312d2 0x1341f689710a32 0xc84096841701da)))))) (q (q (q (q (q (w 0x242c2de86d1024e 0x233c4ec43ed8cbe 0x18e220bc1291372 0xa45d3807d0a0e) (w 0x264c4af870708ea 0x1b440dd81b507aa 0x4a41f685bd0b0a 0xf5620b890b127a)) (q (w 0xf5420181fd0251 0x23ac4a441fd882e 0x56c47c8ba70a0e 0x42c28c8391185a) (w 0x1b444af870708ea 0xfb40fe85bd0b0a 0xbcc0ad891287ab 0x1b44215861f0ca2))) (q (q (w 0x25c45f48c2e85e7 0x157416381b305e6 0xf544d989931666 0x4744ce89c30492) (w 0x23b446181fd01da 0xfb40c285bd0da2 0xf4c169890a823b 0x2d4c0138cd483fb)) (q (w 0x68c0fe42c78da2 0xfb408e81ad1282 0x2e9c21c89c283fb 0x68c0fe899308ea) (w 0x161436883ed023a 0x13cc4e1411d8b7a 0x6ac1b4411d823a 0xbce3348b9883fb)))) (q (q (q (w 0x51a1e9c69b19a9 0x186c22b43d58a22 0x260c11f89931386 0x11bc1b3411d823a) (w 0xfb6243848908da 0x100e08584e51839 0x245a08ec11d1339 0x18aa0b2c52702ca)) (q (w 0x21c220bc6350a62 0xa3405e44399652 0xa36038838c817b 0x243c1b6c36d06c5) (w 0x1754438438d9886 0x644288c8f509a2 0x29646018551115a 0xcc448b8527071a))) (q (q (w 0x1cc449486f5005a 0x1d0c48d88cd1756 0x1b94621890f0166 0x14661dd891f0dba) (w 0xd42298c1a31911 0x14c42c6c871033a 0x1c8c2ff8847145a 0x1adc293855108ce)) (q (w 0xcc41c689170976 0x246c49486f5005a 0x310c48780b30e86 0xef4414847d0dca) (w 0x14641dd891f0dba 0x31e42c644678e62 0x12f4423869b145a 0x4341c68a3d122e))))) (q (q (q (q (w 0x1cc449486f5005a 0x2cc3a1891b08ce 0x4363728c43121e 0x12dc52f83f11159) (w 0x2d3c42a847b033e 0x2f6c530844b08ca 0x149c3728c43121e 0x246c059802d122e)) (q (w 0x12d428843f18e86 0xcc436c86f50aa2 0x245c2938c43121e 0x1d0c48d80b3005a) (w 0x297c22580b488cf 0x42445f88ad005e 0x2cc01689170a4e 0x12ec1dd87431236))) (q (q (w 0x187c03883f108ce 0x176205ac6e5021a 0x2d41b141ef83de 0xa3205acc43121e) (w 0x45a146c00b169e 0x11ec05a80590322 0x243c1f883b5051a 0x187c3a1891b1886)) (q (w 0x166588810d00e2 0x2d60c8856311e9 0x31b2086c10906c5 0x43425d41178dca) (w 0x1b94621890f022e 0x22b430d88f50aa2 0x1ca448b8527016a 0x1b641988059005a)))) (q (q (q (w 0x1d0c48d80b30dea 0x1e6a086cc43121e 0x66443888930212 0x2d4456810d033a) (w 0xcc448b87290a4e 0x246c37a802d0db2 0x310c48780b30e86 0x21c2016cb1100b2)) (q (w 0x245439484d501c2 0x246c0b280b281c3 0xccc05a410d8e86 0x5963728ce0822f) (w 0xb4372838d0975 0x2152146c1650d36 0x6740cf887118aa 0x1b6419888f5030a))) (q (q (w 0x12d439889290dea 0x434621890f0166 0x1d0c48d805901c2 0x12f202cc28d0aa2) (w 0x59434d805906da 0x1b94621890f005a 0xb6621890f182a 0x16662182d3121d)) (q (w 0x1aac5e380270c99 0xfe4000849481c3 0x22b2086c613071e 0x142c08b8893068e) (w 0x243c37a86d70ab6 0x1adc59488711886 0x245c26280b30a4e 0x1d0c48d802d1232))))))) (q (q (q (q (q (q (w 0xe142cd41659622 0x2af4242848913a6 0x13142358353144a 0x245c42188450a4e) (w 0x310c48786c318ce 0x246c2ad86d71652 0x1ad401689190e86 0x347c54b428d8166)) (q (w 0x33cc17b870d0886 0x5644f486f507ee 0x1ad4000853d02b6 0x125c421892902e6) (w 0x15244dc891d17f6 0x1a8c3528bc50dc2 0x1b0c536810d0d3e 0x187c0b28a850906))) (q (q (w 0x245402c88f300f2 0x2cc3a1891b119a 0xb448c8c43121e 0x64498b2910e2) (w 0x23ac48f801d18ed 0x243c05989111242 0x246400084cb1886 0x245c3a1891b005a)) (q (w 0x765888b2910e2 0x2f1437985ed04d9 0x11ac57787cf0d0a 0x2cc490801d0a4e) (w 0x42658c43121e 0x1d0c48d802d1232 0xa34588401d923a 0x2c4200ec91d003a)))) (q (q (q (w 0x310c48780b306a6 0x2ac446987431236 0xf3c0168919003a 0x23c09340598002) (w 0x23d41cc88ad030a 0xcc45fd8499016a 0x24a435186f50ab6 0x245c30687310de6)) (q (w 0x2ac448f86db00b2 0x4265801d0d82 0x243c05987431236 0x21c401689191886) (w 0x1ad45de40019652 0x1834398891d1252 0x66401689190de6 0x14bc621890f060a))) (q (q (w 0x1d0c48d80b30002 0x28b42ad8bca803b 0x2f1437088471252 0x246c621890f0166) (w 0x401689190e86 0x1acc5de8b1080b3 0xc140cc801d803a 0x42978c43121e)) (q (w 0x246426580590166 0x23e3a1891b005a 0x2d6047849d1229 0xb448c80590039) (w 0x310c48783050332 0x246c05980010a5e 0x2134479401d8e86 0x1ad4225891d05a6))))) (q (q (q (q (w 0x28b42ad85ff0b22 0x2f1437088471252 0x131448b86c3016a 0x24640478915003a) (w 0x5345948871005a 0x14bc621890f0332 0x1d0c48d80b30002 0x2cc31789148003)) (q (w 0x13cc48b87431236 0x2c4400084e71232 0xb63f88450803b 0xb200ec01d0871) (w 0x203c21e402d976a 0x13ec21c40598fc2 0x27ea000c001003a 0x14bc60d401d8d9a))) (q (q (w 0x2ce34e871a811f 0x14ac2c584150e19 0x2af42e582ca816b 0x43642488451602) (w 0x182a000c0011249 0x111431641658776 0x9b6564875e82e7 0x297a146c2a118c1)) (q (w 0xcec47a434788aa 0x17e415e43638316 0xaf6373864f0b4a 0x21b6c75f0001) (w 0x78415a431b8636 0xe3619f8a010ebe 0xe662d285f90701 0x1bf414d833505c5)))) (q (q (q (w 0xfc6294898285c7 0x33618880cd1a39 0x125c24d84ef0739 0x14f459b439d8d86) (w 0x10e60858578882b 0x2b3a221c6ff0001 0x1adc18489cb0d12 0x149c2ca87f1144a)) (q (w 0x174604823e888b 0x11ee0328c0688cf 0x12664c9823f1305 0x107a244c5270911) (w 0x1a2447a441f8ab6 0xfba25ac55b1426 0x30b413144b78772 0x4142ea45118da2))) (q (q (w 0xa6614c8cf88a33 0x273a211c4230c85 0x47444545318ac6 0x77e0ef82b48a93) (w 0x15e6293852f1131 0x128a154c2a90029 0x1a04455458d95d6 0x9f22cdc52f0a16)) (q (w 0x2af425145bd832e 0x28743ee45cb908a 0x1adc35a89788bab 0x17fe10187648bb3) (w 0x8842bbc6530aed 0x13ec2ce462d8856 0x76c3998c5a8c87 0x219414980730436)))))) (q (q (q (q (q (w 0x231451287f11a36 0x250c4d58a6715de 0x210427f87450416 0x17424188f10b0a) (w 0x190c4b984c308d6 0x3460688609132a 0x344321caa10001 0x3443cb864281a3)) (q (w 0x30a2068c6e30c12 0x2432321c6c50dc6 0x34658580d105a6 0x1adc23584c50911) (w 0x295a328c05d047e 0x1b14124465d83ee 0x34430084568cbf 0x3462ce8aa10002))) (q (q (w 0x149464980291059 0x15d2292c5fb0b4a 0x1b8c4868609150a 0xb4c06889851286) (w 0x1f8a068c7451286 0x3422bac4cd0232 0x1bdc565459d8e62 0x48c0e245fb8a36)) (q (w 0x18b443341c590ce 0x156c37a86b50a16 0x1cc439d80d10a92 0x21b42d4874510e6) (w 0x130c304848110fa 0x1b0c12484eb10fe 0x774330462d90f6 0x2204330c5a511f6)))) (q (q (q (w 0x13ac43f86090c5a 0x2b7c43d86c30492 0x884329843a8c5b 0x156c28588990856) (w 0x176439880d10dea 0x127c26186c50e12 0x197c50583cf13d6 0x443d80cf12ee)) (q (w 0x82c30486e3059a 0x1824384834f0026 0x432f8a0b079e 0x2a1431640cf859a) (w 0x33e30486e3019e 0x18243718a851575 0x33e0678b2f019e 0x2a141cd443b953e))) (q (q (w 0x182437180cf0876 0x31e35b80c6819f 0x32f422084250809 0x4ec0fb80e310d6) (w 0x14d444e8b310856 0x1b1463c86090a2e 0x10aa071c8b90dc6 0xc14376889d049a)) (q (w 0x105c07180dd018e 0x13d410587db132e 0x1b1432f8c790986 0x34437a82cd0002) (w 0x261c49a846b0e62 0x1b8c3a1899b10fe 0x33c241860910ea 0x37638487450026))))) (q (q (q (q (w 0xf844c384f90491 0x3745ba86bf00ba 0x206ec0cf0906 0x4ee32f80e38de2) (w 0xbb41d0860b14c9 0x1cc433380d10c5e 0x435f84990276 0x173432f8c710492)) (q (w 0x1d1406784830c12 0x1cf42ce413b81ba 0x149c35b83010493 0x1adc12442ed819e) (w 0x105e06e80cf0a4e 0x33c21dc62f0b39 0x273452887b48883 0x11044598b5d0346))) (q (q (w 0x4362841705f2 0x13ec2618a6705da 0x37429387090276 0x24ba176c0cf08d6) (w 0x13ec3a282ed0876 0xbb606e80cf0276 0x316a20bc2cd0001 0xa4c10d81db13f2)) (q (w 0x10ee45b860900e6 0xbec2af8a0d0761 0x2da447a82f90606 0x67c22a8acf005a) (w 0xcc408b843b10ba 0x3444c486d90dea 0x38c36287310416 0xbb44c6893314c6)))) (q (q (q (w 0x21d438486b70a4e 0x4c06784830c12 0x13ec26180dd0e8a 0x1cec24c40e38276) (w 0x38e067848301c6 0x156c39e835706b9 0x149c35b86df10ea 0x21cc0a6859d0277)) (q (w 0xf84445887d0e8a 0x374067848301c6 0x219c1828248829b 0x222c35b8527029a) (w 0x38c43983e110fa 0x33c241874501ba 0x16543198a2e81bb 0xd5c3158b590526))) (q (q (w 0x346c57086f51096 0x1a143f8883b01a2 0x1f3c5128a6f0e62 0x220435d887915de) (w 0x149c24187a50a4a 0x197c26f887f019e 0x38e06e860908ae 0xf1408781f9144d)) (q (w 0x2d244e68551104a 0xc141ab886711ea 0x53608b886905f2 0x934225842b0389) (w 0x191450882930cee 0x142468d8b591096 0x53452387f11086 0x18d439880d10662)))))))) (q (q (q (q (q (q (q (w 0x1b1443a85cd0c66 0x1494440837d110a 0x149c3d288790906 0x115c32f84df10fe) (w 0x1a2434180dd0c12 0x53606780e308da 0xa8466d86550435 0x212c15d8afb0526)) (q (w 0x28b42db8d1b03a2 0x1c3441c883b1006 0x38c344868d029a 0x22041be86bb0d8a) (w 0x1e9443c84830a4a 0x137c43f80cf0a4e 0x37430484570cbe 0x37430484571576))) (q (q (w 0x197c20b40e3882e 0xe6c071c0e30986 0x2c6c1568486829b 0x149c3908843144a) (w 0xdf426786f50db2 0x32bc0c2823c838b 0x22bc08484bb0aa2 0x191426781c50676)) (q (w 0x59449741c58db2 0x24dc4a080d1038a 0x1b8c3a287310cce 0x1afc34d8ab1019e) (w 0x31c462084570002 0x182406e814d09ce 0x38c41040cf81c6 0x24d2067c745019e)))) (q (q (q (w 0x38e3a280dd85a6 0x33c67e80cf1202 0x5962888000829b 0x1ee20e2c0cf15b1) (w 0x24ba105c0570f32 0x152449980d10c5e 0x1cec22b87310c0e 0x24c40e280010d8a)) (q (w 0x536300814d11d6 0x20e2c1091705 0x158c1b142498f8a 0x1d140a642ad8db2) (w 0x11dc525414d8736 0xc0e630800085db 0xfa08bc6f5022d 0x534067835785a6))) (q (q (w 0x255417c8a46819f 0x37c58a414d8a4e 0x2c207435d8a6a 0x2c3c09c88ae86c7) (w 0x17921d8c19d031a 0xc1444d43e1878a 0x190c000440f9266 0x134426a8962882f)) (q (w 0x110616a80ce8877 0x24c226fc743126a 0xb9c15d44f985aa 0xe6462581dd0b72) (w 0x1d1426f42e78b4a 0x884173857689bf 0x1b8c304842b001e 0x127c27f82450d8a))))) (q (q (q (q (w 0x137c2c280cf0226 0x3e0008417079e 0xb9e3a280cf0eca 0x14463a28765019d) (w 0x4bc1d880f31819 0xdd404f875b115e 0x12b41e2826f00f6 0x194c5d68cbd0966)) (q (w 0x7dc435865d04f6 0x44c49989410856 0xf3c20b86c5019e 0x1b8c39d82e70e8a) (w 0x182439880d10002 0xf8203dc4df0a22 0x18245d1837503f2 0x137c362866084df))) (q (q (w 0x1ea173c6090002 0x9ba03dc0cf05aa 0x10ac0fb826b197a 0x24cc39883491692) (w 0x1ec3a284df0d8a 0x33c16a8001001e 0x1ee0088362801f 0x1d14067800f0ec9)) (q (w 0x154c28e8ad6801f 0x18cc0e187ca84d7 0x1c4438682930616 0x1fc441d885716d6) (w 0x112c22a844d0d0a 0x29a43e78a2514de 0x37c572802d1056 0x1ad449d83cf10ea)))) (q (q (q (w 0x14bc37a86d9126e 0x27c418581c281bf 0x156c5de826b096a 0x136449980f90ec2) (w 0x1bd429780df1262 0x3444a086b50db2 0xb9c398873b126e 0x1d9449d88950c12)) (q (w 0x1d140078b0f05aa 0x105c26180cf10ea 0xb54503400f89be 0x3c3a28417019e) (w 0x1264271897081a3 0x16742ad857481bf 0x1cec06f85270d6e 0x32b426f80d10906))) (q (q (w 0x138c49980f90dbe 0x1d142208417125e 0x25c2007c0cf001e 0x3a068c0df09de) (w 0xaa2007c0cf05a2 0xb3449a40cf8546 0x9be3a2832a81bf 0x76c112853317b1)) (q (w 0x187c0078bbf0432 0x149c24242a380f2 0x1a3a154c46b098a 0x2f45fe42e78722) (w 0xd8e18c80008657 0xc6414f833d1569 0xcf667780008633 0x133407c81951799)))))) (q (q (q (q (q (w 0x42442943b18ab6 0x7161da81c487c3 0x326220bc51f11b1 0x1b5408b44418c06) (w 0x101c2b88c00822f 0xa861508000880f 0x2ba2256cc231455 0x2242259c6f70a36)) (q (w 0x2bda26fc63508a6 0x144635b87d9107a 0x14d4288877d02a9 0x7660ec800082ab) (w 0x215bc2b70001 0xae400042bb8576 0xc3e18780008573 0x218bc3170001))) (q (q (w 0x1b1400042b5856a 0x149636580008a3f 0x2299c6d10001 0x76c00045718d9e) (w 0xa7e14f800083b7 0x2189c3130001 0x78400041dd83ba 0x78e0f1800083c3)) (q (w 0x2191c3230001 0x20b400045759472 0xc7e18f80008aef 0x22cec7970001) (w 0x2b0400045b795aa 0x180638380008b73 0x2303c9f70001 0xc5400046098fbe)))) (q (q (q (w 0x182e57d8000862b 0x2315cb490001 0x2d8c000462d92aa 0x195643b80008c87) (w 0x232ec8590001 0x17a4000465f95fa 0x198646780008bd3 0x2333cb890001)) (q (w 0x2e04000466997d6 0x1afe62580008d03 0x2362cc2d0001 0x322c00046c7988e) (w 0x1b3e47180008d97 0x2368cc0b0001 0x251400046e38eb6 0x1bc61538bc68ddb))) (q (q (w 0x237ecbd70001 0x257c00046ff99a6 0x12fe25f80008e0f 0x21f1c3e30001) (w 0x34c000471b99ce 0x1ca64a3800081a7 0x21f5c3eb0001 0x454000475b93be)) (q (w 0x1d7e5228000822b 0x2147c28f0001 0x94c00047659002 0x167e2cf800084a7) (w 0x23b6ca510001 0x61c0004245848a 0x1e5e4a78000830f 0xdfa3cdcb170001))))) (q (q (q (q (w 0xa04000437f854e 0x1e9646480008503 0x79203ac0750001 0x73400041e5854e) (w 0x115e22b8000839b 0x2113c2270001 0x2f4c00047b5963a 0x141628280008f8b)) (q (w 0x23e5cccd0001 0x25a400047d9979e 0x169e2d380008fbf 0x2175c2eb0001) (w 0xe040004397872e 0x47608e80008703 0x2070c2a701c1 0xb1c00043d387a6))) (q (q (w 0x15262a48000858f 0x2215c42b0001 0xe34000426d84da 0x20066848000871b) (w 0x20efc1df0001 0xa9c21f428d851a 0xe661cc8000854f 0x20a6c14d0001)) (q (w 0xc6400042a38546 0x2604007897a8003 0x27145ca896e8633 0x16942fe443f9322) (w 0x137626e87688bfb 0x1da614f8313056d 0xdb20a3c50d028d 0x182c2e34025804a)))) (q (q (q (w 0x6b45d4884e8a1b 0x24c192885104fe 0xba409c8143045a 0x25644748d290dc6) (w 0x78c1ca84910127 0x191400e8b7d03f6 0x272438f86331362 0x27a44f086850e26)) (q (w 0x156c2e987f10fde 0xdb439c827f138a 0x23a4069838d062e 0x19fc33d86790d66) (w 0x130c35a89a70e12 0x1ae4505894d0b0a 0x1adc4c0888909e2 0x31dc4e2401d85f2))) (q (q (w 0x17cc5b941fb857a 0x24240fd89b1074e 0x197435a89a70cfa 0x16543f788090d0a) (w 0x7449f86630332 0x269c38488a30a5e 0x26044a684c30d6a 0x7635b86b91416)) (q (w 0x142a0fdc4ed0a81 0x209213fc67f0d12 0xb5469642bd85a2 0x1f02248c889072b) (w 0xe5c0484235846a 0x6d40dd83170496 0xe4c15a80310c16 0x1be0f18aa700de))))))) (q (w 0x92e07e855d1989 0x228a11fc05d047d 0x62c66543938e52 0x18f430785c0872f) (w 0x1a8c1a5438b8716 0x185c0ee85c48a83 0x19760c58a5e8c2f 0x33cc60f182d)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9224241334397867106356),(1,6235476935654773530676),(5,119860593524869),(7,2040039),(8,119860593524871),(9,1573027),(10,119860593524883),(11,7416280251396549492752),(14,41210469620205779879650606122525130776),(15,54504919585414888494128214616442478662),(18,4219246335433220278669468278857780),(22,309515538777355051912716165152),(26,7768700182563646550120300613918744),(31,1376296),(41,812120101569158100485778120709),(42,1117002668414541833),(43,812120101421584147895967621137),(44,56993206157934504951763540400417611842),(46,16979255381),(55,69218973071707001020522548),(58,1044961021926613044),(59,139649050722388),(61,981900731069595794),(69,7563957791726800871560),(71,106390084249003342497554457),(73,23021416366237426343408325263534007406775558504500),(74,389300641935232441916208542080267184160785),(75,1117009262330716185),(76,556749474090244277097970156648469169831942),(78,4422080338314117699579800034803847),(84,131402243891334),(88,127558852305022),(89,9335178530961013309619),(90,7708187196958725059795520710180941),(91,62569032400989367489888392),(92,118210050646163),(94,102266460979345),(99,2535603288354815978322932972199996),(100,10404368998033204142103),(101,8117414157133615915155),(102,36557684857128993526488914619855372424),(103,74357940935334443680751763),(104,1135044009858662472),(105,8265100717856723771444),(107,14942159953224739758086),(108,14942245541958624911366),(110,123158187999273),(111,123158187999285),(112,4706086068968265568331063597539381),(113,136904230830121),(116,15717068780756244143063044),(119,1787965337627713540),(120,8701468188776658409987367395074069),(122,8191327264457543114887),(123,106390084249006641569308697),(128,74357461333510320827990167),(134,948297736872664172590904164374),(138,69218419633342799179481140),(139,314474552710815725917550682143),(140,19608080564319599263883720396680380437),(142,138548733771828),(143,106389051217826615441072201),(145,702645111263600673),(154,106389051204313617334009887),(155,16980574272),(157,38388006895679902000357404),(163,995397782834741403),(165,995397782834733202),(166,8458074321168365901035524510482484),(167,257522056942897136030431387656),(170,309511609325593316669022961676),(171,981888633421389970),(177,66497967581805463205027991),(178,7969961830873016877108),(180,41875083675052245073449619288335941768),(183,16644014144),(185,126457260597391),(187,16644571189),(191,711654512695975969),(195,139098758209588),(212,1116984526607818884),(220,7727890247903465320234632484626505),(224,10773132750418941878276),(225,314468809833471633322033012780),(226,7969961827575354613913),(227,106389051190797869844267039),(229,574474001627545014367587459225),(230,14295523380),(231,125908377215139),(233,2535603289261842429467073706270749),(234,107598678045244540498288645),(235,1648386740299874350),(236,95119098552372),(237,92919806599220),(238,125905424130100),(239,103365703934004),(240,125905692565556),(241,125905155432500),(242,75264081897717704300724277),(243,1026915284316102788),(247,108203546823956623799140399),(249,9408965512752537133215),(253,9003024534995280830617),(254,87421443252359),(255,126455515512999),(256,126455515504774),(258,59489605696771159777096836939048624165),(259,14610298737421724516418),(261,141574248110178724484604095163747841376273),(262,124826203092717423957786683),(263,136904231075936),(264,16644579454),(271,32945590051500394952376348),(274,574473094970082798192624205956),(275,616563056195096252046170423348),(276,8117414157133750182035),(277,1022569908321500267456127115305),(278,102266259734690),(281,14020088501504192159789),(282,107598678058756990325628973),(283,126037785274990669888921660),(286,972895727750733977),(287,8322211925),(289,125355601207437),(290,139102516387892),(291,123625283051928999770120196),(292,59157542297190888481433202407789592628),(293,255046177048798320916397604895),(295,108203214755541699464142895),(296,86441664311034065799340054),(297,783716505988866100),(298,1648378493358686257),(299,108203214755541699262930991),(304,16644571161),(305,1098997070764351684),(306,16644751479),(307,124809201172684),(308,127007083225174),(309,292183169080179185646930468886),(310,4219219099542434047501611014619188),(311,136902620020761),(313,123616576058105324443631633),(316,7859114703555652665491),(318,314474552489441284032781615133),(319,37782510954694210417598493),(320,7859218306690127700020),(321,1008916273667170389),(325,106115355779234),(326,136901815328820),(327,6936691930377273630772),(332,1032478869355459468289835966483),(335,12550823988),(336,12013690932),(337,41376846293049921449946123688104632372),(338,574474001627504458328219648134),(339,574473397201542202148795744309),(340,102763306875732796166021188),(341,8458066897759923964227587458506773),(342,38387896215218208723165213),(345,981897982155816976),(346,12617809972),(347,1098981675118133300),(348,134153036513332),(349,134152365310004),(350,684627416702812213),(355,972894626695389236),(365,136352327180313),(369,1878070867628875802),(371,4706088545755149238312969694134405),(373,16845856820),(374,1098998720098902173),(376,9408947493956987871391),(377,70126220951342273258922161),(378,125907840344228),(385,136901815582772),(387,14020088513049064284205),(390,126034243351507530727178313),(391,106115557187636),(392,869298643609600157),(393,103916399468596),(394,1139514621251829812),(395,106115557072948),(396,14227914836),(397,139101174472756),(399,851275997957562420),(400,118757994471559),(401,139100905775156),(404,1819512527936544812),(405,62871005538427247334113413),(406,16980574334),(414,7969952809927987896372),(416,38552277396537348002961845125104337028),(417,1148522919883980959),(419,314474552489432268585780371473),(420,139650863194270),(421,1121515068766961860),(424,106390084249006641368006681),(425,38388006895679902000398401),(426,9076770979996407218326),(427,1376321),(430,309521886043736398337828691993),(431,8264857501485405077600),(433,106115556941876),(435,262470492295739760873408970758),(436,720663361822531719),(437,1022576859644949537476464681022),(438,869298643609600052),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(444,126035018231857714398117941),(445,812120101569198641129231818822),(447,16979787829),(448,1044961022799355956),(451,70126220906301878401376392),(453,1099004218328064201),(454,8449478085501290537012),(457,614087176374703329742453899292),(458,16644841497),(459,106390158035981836895903773),(460,127008962355252),(461,136899398729752),(462,75264044977217307785396356),(463,1026937276964839556),(466,812120101642945080629511397444),(468,125357211287577),(472,314472437348885817348361265177),(473,12027736550504854511622),(480,127008962699471),(481,8191327264457945718919),(483,4665484109443757495728421985124487),(484,963883583378350214),(485,7969961819875954598024),(486,1035945575865442438),(489,14161313844),(490,1004404982089482395),(495,105563317338165),(496,972895729965326489),(497,8117526774615044055092),(499,609136927743874817037295599753),(500,71335183677961896652873934),(501,9408839381174766108724),(502,56494542842844045061542538519756570630),(504,9298113844446847803421),(509,15053020595190753755202),(511,923326993851793540),(512,1144037465621446861),(513,968384431541919879),(514,932334193106534532),(515,77078097834465200302645448),(516,14093884498192089227295),(517,986377388634980484),(518,314474552969101674194794111049),(519,7896071240446439505981),(522,8080633274370245255325),(523,4649875532691273095368191056345694518378856474),(524,76775349870719781284741294),(527,38388006895679902000087060),(528,1026930679424852100),(529,1135037413527888044),(530,8191345248066774179987),(531,725165861937610782),(533,1098973977932701748),(534,7140240105511633487697038190837776),(535,59489605733910268203474826212166672452),(537,2150170653798176453410861072367660),(539,1116985626589282441),(540,8523368657784918974599),(541,954873078675611673),(542,59485508650031222213458178638443257922),(543,9372062999813207343189),(544,1071983719337238694),(545,1148555906574942260),(546,309514329519480530407497400349),(548,7785431311701242953865),(552,106389051190801168647921696),(555,1121523864993734708),(557,69218862422775455957721223),(563,572010484829167669),(568,139104865665236),(569,262469585527588075255755751428),(573,7969898751339229552775),(575,1098998720098902212),(576,136904768676053),(579,12544200349672429617172),(580,841837009926003066741801500692),(581,136904230830105),(582,309517654471344368206515503124),(583,7084252354570109820981),(584,16644841624),(586,120960776315076),(588,138552828133500),(590,1121531563521802441),(592,869287647755051080),(593,12617996333166656798742),(594,103367843581520306378563606),(596,108313439240333),(598,170160791926406762045179126039183645704224),(599,314466089824209518745889587232),(601,309520072249205631669158510624),(602,2576158202832879216515097276186646),(603,70125667467950870096281735),(604,520005957579189266423322271170029530193988),(607,16577429556),(612,1148554259388268703),(622,70126220946838673564442760),(623,20771540443746541889260902150129844241),(634,119303454654488),(636,116561118134297),(642,616564567463064751074490941492),(644,106390158035981836896297033),(645,309521886338924840862033125405),(646,9003056068991047204916),(647,7674633752569565028488),(648,130568600618777928190623764),(649,2109610786955935926285395390889992),(650,1148538315798208669),(652,968384432145899667),(655,16712114228),(656,126456722931737),(658,16980549684),(664,115457101809206639527968799),(665,16443416628),(668,1117016417478811854),(671,11843381721201470308412),(672,1121532111398543556),(675,2251609936497299083896645445173292),(676,138546787024920),(677,968361891083649159),(679,7859218307238809895077),(690,103367843513966311968006217),(692,314468205850267250514920595478),(695,2555846082366163931527589801771038),(696,16443547700),(698,990910679573217332),(699,9187509997278180999220),(700,954848891298914397),(702,8117414157133615865989),(703,2576175539736011317931827882352669),(704,8265145769249180598430),(705,571993587560425658023180025988),(707,105563317149720),(710,240188780772721991279255486486),(716,77076990962261284754079877),(717,20771540433842114733034686190803197974),(718,1121531562716495924),(719,16577232948),(721,115457101809206639326847023),(723,117110606028852),(725,7707625167042290613445145379119177),(728,1099005318041018569),(730,13134563722822712729673),(731,103363288014900),(732,972894631594852404),(734,314474552489441284032781590545),(735,12544240881519320178708),(738,1062977070777794724),(740,210015244501051),(741,14130629347210840031254),(745,106390158035981836896362576),(746,12655029451596168396860),(748,125358553669749),(749,31133566511758590756855830),(750,2150128559605231334346751075393563),(751,38387896273771601955954735),(753,107598382910852910686052425),(754,1071984270166769830),(756,8412688192242478899252),(765,309520072249205631669158674492),(766,9003051565391755378821),(767,12885237785),(768,968391031027605556),(771,134152365383732),(772,76171329511625752029921332),(773,15235055668),(779,8707894637619649519668),(787,107598235323386772274618404),(788,83569326497816),(789,968361341596360756),(790,8458230301613315836432163663282228),(791,4686035998007800537161),(792,1144052860663316666),(796,999917878961578119),(800,136350045757463),(801,7896012694752540540980),(805,1648378493358686254),(806,8560320698775009566884),(808,1531277205459083284),(810,125905423982644),(812,9408884439714182586569),(813,14093884498192559169598),(814,38388006895682650443603997),(815,990910129817288756),(816,7969952817075350298676),(817,1135012671898640540),(819,7969952822025367101492),(820,7859114711802325475380),(828,69219046926241691201503365),(832,990910129817329716),(834,3383679),(835,7895967656007152246870),(837,309512818362206001125912772628),(839,574473699433001609407595872390),(841,129359564235807841105625138),(851,9408947493957323702462),(863,125906699231284),(866,1098986623591301172),(867,8302025742199402209332),(868,1139536614303375561),(869,968358592548855860),(871,959364588507275316),(872,604183655912882369248162398260),(873,108505593847455487841943602),(886,959351393092788276),(888,70126147096801535897665589),(892,29319845722928921511714845),(893,70125556787483129102409863),(894,968391031362986036),(895,7859258841833204129844),(896,9408947493956786569375),(897,12618144956902162350105),(898,1032474637598514425730978979908),(899,990910129816936500),(905,1711436585126035516),(906,2535603290470878943056945564057636),(907,623979815212817127169307402387),(909,9187523500929902125108),(914,4095636594410358423596),(915,1117015866312695895),(916,68916889154713392757547060),(917,1112516666678870180),(918,12618144956902162473030),(921,9371662145907978174590),(922,2535595865248236584062326535585824),(926,314474553190431071833931915324),(933,972895727750684819),(934,1148555905367113890),(935,262470492148165809933201719312),(936,59156568563266547544185103954687098884),(937,1787965337157812228),(938,9372080965826292457557),(939,1823994134176776196),(940,1842008532686258180),(941,1031430429486587956),(942,1139538264443338916),(943,77075441242078467832651828),(944,29319698144468333557448726),(945,3547445),(946,7121204409860025983028),(948,1098981124422737972),(949,3547409),(950,134153036259380),(951,136354877857879),(952,3350805),(953,14130642861308592717904),(955,3547417),(956,3350811),(957,2048751176628746425861783922286597),(958,3547421),(959,3547423),(960,3350817),(961,3219749),(962,3252517),(964,3350821),(965,255046177048825345263880806473),(966,14499618272979467206722),(967,1783483730447679532),(968,1819512527466643500),(969,1842030525603495980),(971,8560320698774203703348),(972,1032473428561973812063675949092),(973,117110606282804),(974,38388006895682650980876319),(976,16980574360),(977,14942340130748496445506),(978,134152364466228),(979,314466089676631058707153936406),(981,1967626490880917485956264448360480),(982,3547457),(983,3252549),(984,3252585),(986,990910679572701236),(989,3449161),(990,3481929),(991,3514697),(993,103366958002694580072947734),(994,8117540287063797563444),(995,126455716831366),(996,8265109703064537825376),(997,9187437930889862127668),(1000,309516445619338753120351690829),(1001,84630378686068663586553864),(1003,16643784768),(1004,10940031028),(1005,4686035993059998212127),(1007,972894630654926900),(1009,2393611563733162676467502080507924),(1011,900800198816596040),(1012,954843394345042004),(1013,314474552489432276834869043217),(1014,864771401797632064),(1018,314470321470415540720478142508),(1019,1134987379439861884),(1021,1143994578694602878),(1022,963850593599782998),(1024,1098981674178469940),(1025,3449189),(1026,3481957),(1028,3383655),(1030,3449191),(1031,3481959),(1033,1035908187637710950),(1034,1121531562515169449),(1035,269902968788186869195566759980),(1039,2353014556271264705351282738774036),(1041,124826092412252981700476978),(1042,684627416702812184),(1043,1008886589873487968),(1045,102762421323924269040902169),(1047,8449581680390435315848),(1048,1031448024021803144),(1050,68623971400984126718800210929979146244),(1051,32039670540121858879045636),(1055,136899801382942),(1064,136354073264332),(1069,65289078525070742421274688),(1071,56494340006368608151984496294695583748),(1079,103366958029716727928528918),(1082,67),(1091,14093884496543895789647),(1099,65289410715086706730803264),(1103,127007486189734),(1104,16644374581),(1108,711649014467035166),(1112,968358042658701342),(1117,905311496300576901),(1118,1035914782559625239),(1123,106390084249003342296588320),(1125,1040449724912705683),(1128,16644571304),(1130,972883633055670408),(1131,58337607564905675761115289),(1132,262470492037476332793191841836),(1135,139646433239129),(1138,2924897),(1139,1031441426146336915),(1143,905311496300576903),(1146,2576168112700238546999185020272672),(1147,8560262142083443753095),(1148,1135030266232430748),(1150,2231322579063310946033274303594518),(1151,136903627808969),(1153,2576153250166027710283027342082068),(1154,136904567349449),(1155,31242363095281229584210731561270791197593386541141),(1169,106390084249006641502658592),(1171,614085967227608350223637864464),(1188,75264118773201901591314632),(1189,16980295766),(1190,119311306506264),(1193,35062427820024499074736153),(1196,136349240836228),(1197,1031445275242733721),(1198,73752887684684622807498884),(1200,869296994543485073),(1206,2072640),(1215,62871559003799853940744334),(1223,972883632921452694),(1239,1121530463204860057),(1246,7121298999746992791705),(1248,114852565098911131977130029),(1252,103366958043230825345597513),(1253,102762273731957281459183645),(1255,14093884498194169839678),(1256,1720444885033213983),(1257,103367511432038939215175702),(1258,170160791926406762045179126039182974386198),(1259,7708157486397560813708492415868996),(1261,4847810368919319084661649793810464),(1262,3416421),(1264,3383639),(1265,1108012517094449353),(1267,1720444885033295903),(1268,3416445),(1269,1121515609998917656),(1270,13023964333070359560284),(1271,2535603292888878138225496202870816),(1272,309521885785522518650746675232),(1273,3137917),(1274,314474553190408551085338230815),(1276,689133764974657566),(1277,1099008066954502308),(1278,9002984002601856082053),(1279,16644841598),(1280,869299742987010207),(1281,257522661627172376928806289415),(1282,108203214782563847118823494),(1284,119307279958088),(1285,119302649348120),(1288,274854729019115366590001463342),(1289,2393564522011669832017055712542742),(1290,3137889),(1291,14130642861308324216864),(1295,64987179143083960426365063),(1296,1116978479696093205),(1298,3416405),(1301,2393564522011669832017055712854048),(1302,3514721),(1304,3449173),(1305,945889557857576023181557948438),(1306,3514711),(1307,15790975944126792171580),(1309,115758115495227372037423126),(1312,720660063086321797),(1313,716158662683574408),(1315,126035128817741066922393660),(1316,67101249760377172994998414),(1319,16712015912),(1322,7933005284632488460420),(1323,9076843046387410395302),(1325,58337681405932862709162129),(1326,139654620700759),(1327,38388006895682650443612191),(1328,8560262140434176327816),(1329,119307279974472),(1331,29319845722928921511993375),(1332,2352999702199755993894608833871892),(1333,74356907868128918866485383),(1334,972894631259349149),(1335,3514709),(1336,9297843613625530097688),(1337,1044941227764777096),(1338,2072744),(1339,16644243509),(1340,2941285),(1341,14093884494344469831742),(1342,9371954918371362455710),(1343,972883632921452680),(1344,905329639316308104),(1345,905329639316308121),(1346,1121531562716471449),(1348,14020097521897922011165),(1349,123705326903431),(1351,118757523726345),(1352,16644374680),(1353,116561118134325),(1354,14020520895449146540148),(1357,136899399237656),(1358,7822320290747717984280),(1359,136903425425472),(1361,136902620020800),(1362,869298093920936096),(1363,972888031169290373),(1364,102762421346446116274118676),(1369,8560262144832491298952),(1371,240188780625143531241661005846),(1372,1121531562716471497),(1374,3449175),(1375,314474552157368362210888507414),(1377,139650795937950),(1379,240186967199489090452979965974),(1381,2535603292888472296343975930495036),(1382,1031445275444158597),(1383,2535603292888472287334577115463712),(1384,102762974726248130400124947),(1385,103367843486943064869191750),(1389,968371787091099795),(1390,136899398639640),(1392,14020097521899197399100),(1393,136903963369685),(1394,8412616123095850721344),(1395,12617996333166656921670),(1396,2535603292888472296343975930331168),(1398,12581242475301330321500),(1399,102762421323925919114084425),(1400,12987449133546133454880),(1401,1148544912062988454),(1402,332154142371945100605128185934290384232468),(1404,136904567349461),(1408,3547447),(1409,13208332683068834390054),(1410,309520676712101926535528972310),(1411,13208332683068834390057),(1412,16711139392),(1413,139654687866944),(1414,136902083592256),(1415,864776896871931929),(1417,62871263855894124295159943),(1420,14020088509750529646652),(1421,126035128795223068785541180),(1423,16711122969),(1424,314474553190408551085539557407),(1425,7748434239113395355795),(1426,123155503644737),(1429,16644571177),(1430,17614360247762339142214889415664353284),(1432,725163659088871452),(1433,117658348609669),(1434,1139529467276443805),(1437,7969709596305985249416),(1438,118757994471447),(1439,38388006850642804872568861),(1440,1013431426689998984),(1441,2576175540340363448195508410384416),(1442,1843241),(1443,8117414159882596360325),(1446,16644243497),(1448,163),(1450,900803494868099159),(1451,314474552120375782775898505247),(1452,1720444884832075841),(1453,14093884498194169970750),(1458,1116998822943662096),(1459,2576175540340474259280834415018016),(1461,106390158035981287140098077),(1462,106390158035981287140532256),(1464,1026918033095172228),(1465,13208337187768711561257),(1467,106389051217824415880847377),(1468,1117015317564457119),(1469,62870636594536924620849285),(1471,106390084249001693230137369),(1474,14020088509750529458235),(1475,14020088509750529450013),(1477,1117010915759415428),(1478,14093884496544902029359),(1479,4990042280206309504225031536951430),(1482,9150296699125889671241),(1485,1148544913740849353),(1486,108312969494662),(1487,99135754568056224505602065),(1488,1148555359436914878),(1490,15101247574),(1491,623995532539951399431013286044),(1495,1144031963700273247),(1496,8523368657784785150088),(1497,136354073288905),(1498,15385147562958430838861),(1499,940872213290279995358088757317),(1502,2576175539736011340464121482543136),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1512,125731864331660682236395552),(1514,1121513419298078873),(1516,574473094970082794893887996036),(1518,12618126937555850543126),(1519,2352999702804366491168061698342932),(1520,968389929234120836),(1521,2576168112700718175857000131002400),(1522,12987449133546267705376),(1523,14093884498194169970782),(1526,102763306749625409193877529),(1528,107599010100150317097787465),(1529,1117002665260949529),(1530,136347294294101),(1531,75264118746180302954217619),(1532,4219216619733235869011128433573952),(1533,1098997070630109277),(1537,9076784491345179041942),(1538,102762421323925919113617413),(1542,38388006895649661806395414),(1543,972870438983245957),(1551,1013428673951506582),(1552,314474553264218049226603929629),(1554,972865490711093381),(1560,124826276897696022006521938),(1561,571993285661066193087746924678),(1563,1121531562515169481),(1564,4990042280206309504225034221305990),(1565,9150490364358582894632),(1566,12544222866020157857817),(1570,126455515504777),(1572,314474552489432276285918461972),(1574,114852638899398225093468189),(1576,21104030026469165132010580581105737750),(1577,1031443076219551945),(1581,761195758468907153),(1582,1098997070630109389),(1583,65289816597521516652134553),(1585,871547570167862407739535269919),(1586,972895727683575944),(1587,1720444885033271361),(1588,309521885637935051963451965500),(1591,74357461301979076927676551),(1593,972885831676248197),(1595,14093884498192760496193),(1597,945858736420995219),(1599,8560262141533687939208),(1601,12987503211926369583192),(1607,1098999269854716051),(1610,1013396238090027144),(1614,314470019017617729175188652064),(1615,69823657410009289765077124),(1618,1148545463832068262),(1620,314474552895283167754157989920),(1623,2576175540340953888138649257287712),(1627,959377232287178888),(1629,106389051217824415410806801),(1631,614085967227608350223638904977),(1633,716156463458951304),(1634,255046176938117856474140295190),(1636,12618469214426132832278),(1644,125908511531209),(1645,8560329705974398263431),(1650,990909029500002437),(1662,1843368),(1665,1035945575865442455),(1666,10773132750418941878293),(1667,968361891486441608),(1672,123615801299341883471872004),(1675,107598678058758090038738980),(1676,17114792000),(1677,106389051208817216156344337),(1684,1116980129031184516),(1686,16644841536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731181 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3432a86870aed 0x77415d45779322 0x1b042bb86ad059a 0x27e409245779322) (w 0xa4c0d5821b03b6 0x1fc468d885d00e6 0x17bc1be88b7029a 0x16742618a63022e)) (q (w 0x2a144ba8527059a 0x262c30d8ba5130e 0xd6230dc991001e 0x10ac0cf840f0a7e) (w 0x9c4149827b10ba 0x6ac096440f9266 0x346c42e80730857 0x53408b87f1116e))) (q (q (w 0x25942f784cf06fa 0x3c4c584830546 0x186c34a840f0dde 0xcc42bb89890d6a) (w 0x2e944c389911266 0x27e434289e68547 0x89c57086d11066 0xa8c4ba87a50d9e)) (q (w 0x1a8c34a86b5130e 0x262430d86ef0d4a 0x26444998ba50aee 0x2fec29389748547) (w 0x1a8c34a89870546 0x15dc4c4861b0dde 0xb344c88933174a 0x1cc44c842a39266)))) (q (q (q (w 0x14fe23c895c881f 0xa8e151840f1329 0xa8e151894b1325 0xe7a207c73b1325) (w 0x201468b439f8832 0x26443a282a28833 0x15de3a289908547 0xa8c2bb83571265)) (q (w 0x15de19182b88547 0x20ba13cc2a104f1 0x239c0e7844909e2 0x106c22c807a8893) (w 0x256c47384770892 0xfd403c81e48893 0x73c1b8895906ea 0x27f41c785b911ce))) (q (q (w 0x183c36684f10892 0x1b342a086f283cb 0x15061c7860f09e2 0x15044508a8302ed) (w 0x79403283f50092 0x13c4224860f0b72 0x18ec1f441e5871e 0x314a133c54d04ce)) (q (w 0x11641f4c26708ee 0xe3c1f7841b08c6 0x384629441b8c1e 0xf32070c38f00e2) (w 0xb6a1fec3fd0b62 0x106c1e688f90e8e 0xb6e0f2888919b2 0xb6c1db853907d1))))) (q (q (q (q (w 0x1b3420d83fd0c1e 0xb6e0f2837f19b2 0xf343a1873b11f1 0x106c66c82db001e) (w 0xe2c418854c85b7 0x1b2415386ab00ce 0xb6c002847f18a6 0x1254307838f0d9a)) (q (w 0x31fc00842a7871e 0x1bc41b9838b00ce 0x2b3464786ab08ee 0xe3c36681cf0926) (w 0x116422d42db8c1e 0x11e403d86f106e6 0xdfe307838f039e 0xe2e0088459096d))) (q (q (w 0x314a1dbc66d0b81 0xb6c2a2853d06fe 0x38433c437f854e 0xa9c16d853d06fe) (w 0x1012070c60f071e 0x1aac03d838b0f2e 0x73c5368c5305da 0x3843ef860f0d9a)) (q (w 0x118c13342a7871e 0x10141b983ef0f8a 0x183c0e7837107fe 0xa9c1c780e10fbe) (w 0xe2c22f88f684cf 0x1e5c3558666854f 0xe3c153826685b7 0x99e30780e105b6)))) (q (q (q (w 0x862153c1e51521 0x12415386170ce2 0x23dc35086f3007a 0x1f7c0e782db0816) (w 0xe3c30780e104ce 0x19c54842a78d9a 0x1a8437982a707ea 0x99c20581e50d9a)) (q (w 0x3843ef81cf05b6 0x23dc1db838f0c1e 0x1f7c16d82670816 0xe3c36681cf01c2) (w 0x11dc03d40e18c1e 0x1a84353407b88f2 0x1b3435682ba839f 0x2a42133c60f0c9a))) (q (q (w 0x384277826703ba 0x195c33b426783ca 0xf3c1688a0a854f 0x38613380e10906) (w 0x1a144f0855b1465 0xb6e22a8b7684cf 0xecc260803317c1 0x1bac2e6849f0742)) (q (w 0xe2e02f854a86ff 0x8fa1d9cb3f047d 0x184c22b413b8276 0x25bc4378990876f) (w 0x25ac2da89a487d3 0xff616a887c87df 0x29d220dc1bb12fd 0x10643ea444980e6)))))) (q (q (q (q (q (w 0x1aec554837d0bde 0x17d466d803e8833 0x1d1449c445b8bda 0x18bc11f445f801e) (w 0x1ac030895888ff 0x17bc2f14493807e 0x270c2938318896f 0x229229cc5cd001e)) (q (w 0x26521f8c57907e2 0x111202ec98500ba 0x65c2ca4445832e 0x28944f489d68a83) (w 0x13840de8c0e8a97 0xff615183fc8af3 0x1b2a2daca3b0e45 0xdbc1b1830f028e))) (q (q (w 0x1c1c29981cd0d8a 0x73626d83e10c02 0x141c25f831b0a99 0x6f401e863906aa) (w 0x42c1908129131e 0x1c1c300841d09b6 0x141e3a2899e883b 0x33f22dcc21b007d)) (q (w 0x15e615185070af2 0x1d2a2e0c3630569 0x267c273828d06c2 0xa8c2bc8747104e) (w 0xd863a0811c851b 0x15e634c86ad0571 0xfa2f1c291007d 0x2a2c095461783ba)))) (q (q (q (w 0x141c0de84e10216 0xae20dec2a3051a 0xaea146c69b0d5e 0xc5c0ef461b8542) (w 0x9a6134858283bf 0xad22c1c1ad1a0d 0x10740b241e383c6 0x29545ec462f89b6)) (q (w 0x1284539811503b6 0x146427280790c3a 0x1f643b24115879e 0xe2c05480be8943) (w 0x17b4430867700e6 0x534319844b08aa 0x149c421854b0f3a 0x4744f386bb06fa))) (q (q (w 0x1afc3a088c1134e 0xa441b181b50942 0x1d144b78981099e 0x2a62c280d3022a) (w 0x128629484cf0559 0x23a446b81d90569 0x260437a84a11182 0x150228cc58501a6)) (q (w 0x1fc462d886108aa 0xdf428c82f91636 0x12844608529099e 0x161406989810dea) (w 0x184421b821a8a33 0x14620eec65503ba 0x1bd425088c10212 0xd842c280d31302))))) (q (q (q (q (w 0x2a445181dd134e 0x4543a289c512de 0x161406982a30522 0x18b45e840a9837a) (w 0x17d4267845506fa 0x86e1a7896c822b 0x1394201874b12b1 0x21843f588c0886f)) (q (w 0x133c474838b071a 0x149c1ad843712de 0x1db44ac862f1302 0x4a21adc1e30ae2) (w 0x12844b78a6300ca 0x26f40da88c11146 0xae414f828b06ca 0x1db44ac835b0216))) (q (q (w 0x260410d811d0dea 0x6f4151862f03c6 0x269c2b889c511d2 0x38435b898086b7) (w 0x11544f4896f0e22 0x21844f38a5f1086 0x6140d681bb1182 0x10740e6438b8dea)) (q (w 0x19142dd8676839b 0x118431e8be70d62 0x60404985510962 0x18c403e809f12c2) (w 0x1d2c0a182bb024a 0x2564150847d0d96 0xc3c4e286d90ae2 0x10dc18d811d06da)))) (q (q (q (w 0x1f618b88e91402 0x6040bc85730291 0x1a1403e800d0146 0x230445888331402) (w 0x260435b84a10e22 0xc5c21b896f039a 0xe2c37a836d061e 0x4741b188a30a5e)) (q (w 0x271447482f90636 0x115435b8ace801b 0x136c4308981032e 0x160c1f080690986) (w 0x3094430407d8a5e 0x62c52f84c308aa 0x14bc03e88c1055a 0x298c03741498dea))) (q (q (w 0xe2c006814912de 0xd8c08e88a30a5e 0x269c1ad82f90636 0x271405481bd0546) (w 0x1be4f388c0801b 0x1ba0a4c4e507c2 0x1a140a4896f00fa 0x228c29787111066)) (q (w 0x1be37a82f906c6 0xdf40a6884313cd 0x25203ec5f5099e 0x1c44229833b0616) (w 0x27a4516859110c2 0x6ec45180ed0efe 0x21244218847030a 0x5245538a7f0252))))))) (q (q (q (q (q (q (w 0x158c03e896f14c6 0x26042c185271182 0x1ad4037862f0b6e 0x6f415188750dea) (w 0x1be01f8361136e 0x133c1be845514d1 0x42c4ac41498d76 0x14a408a4179820a)) (q (w 0x4a40da8a631146 0x23042b1818f024a 0x260401f81bd0b06 0x21841518179039a) (w 0x3405489c500de 0x145c2948392822b 0x133c1be820a86b7 0xf5425d420b8bea))) (q (q (w 0x11f436584bf07c2 0x10dc03281b512b2 0x454105896f14c6 0xad40e881e70446) (w 0x26041ad8179007e 0xa8c4e2806f039a 0x6f4054800d0b52 0xdf402b411590c2)) (q (w 0x10dc4b785f5099e 0x1eec4f388c1035a 0x1c4441988390d0a 0xbe418d811d0dea) (w 0x1aec01f8861022a 0x1bc0e6898106b6 0x342d482a3138a 0x172208ac1bd0152)))) (q (q (q (w 0x2fc40c088d90aa2 0x280404f84b903a6 0x1a0c346846d1006 0x20e446087b91086) (w 0x1c4403e8a47018e 0x474451824d0dea 0xc6c1b1831706da 0x23a44db887505f2)) (q (w 0x133c2fa81bb0d76 0xa5446b41d386fa 0x28c440182488417 0xf7402685828493) (w 0x5e447489b106fe 0x6ec21b896f099e 0xa8c0e68981037a 0x19dc0d08af086ff))) (q (q (w 0x17343fa8621170e 0x1e343c087b306fe 0x16ac319863507f6 0x273c39085510c8a) (w 0x44c43a811d0dea 0x2ac35d89b7069e 0x20e43f885090f72 0x29ec144822f0492)) (q (w 0x82c1118a5b064e 0x210c0b586d911d2 0x17d40bc81d30c5a 0xdf42d4835b007e) (w 0x6ec21b896f099e 0x7344c081bd022a 0x2a44e2800d00de 0xd82055c7410546))))) (q (q (q (q (w 0x25bc05588c100fa 0x260408a81bb086e 0x2714006806f039a 0x2a401f81bd0546) (w 0x26c2006c7390e8a 0x1be3cc85ef08b6 0x4a401e828d0979 0x1cbc08e407d8216)) (q (w 0xa8c374807c8153 0x318c03787f08157 0x269c0e880a90a4e 0xfc35f82b50af2) (w 0x15442bd88c11656 0x7440374115927e 0x1afc15a8579134e 0x318c3f888d10343))) (q (q (w 0x16a0dec93f0a4e 0xf7468d801b16e6 0x10642d085ef0ece 0x1e343dc87f11016) (w 0xb41be806f1362 0x13044d383a1078a 0x26dc43a869b0ae2 0x344200dc5270066)) (q (w 0xc1403f815501ca 0x6cc05e88a30176 0x346c1fd844b10c2 0x26dc43a84510b2a) (w 0x6841ab405b8a4e 0x49402d806f8fe2 0xa7c260803d0086 0x74400d82b90d5e)))) (q (q (q (w 0xcc08982b50af2 0x15842ab85270216 0x1ba40098191037a 0x346a009c93f0152) (w 0x23040fe886100de 0x24fc05485270026 0x267c26d8981022a 0x2ac2618a6309c2)) (q (w 0x249a009c00d0546 0x107c6248185032e 0x127c29384830b0a 0x10d412d84168037) (w 0x1fc411d833702da 0x28ac5de89f11182 0x32a447a8be31426 0x26dc0c281ad1246))) (q (q (w 0x11ac35b852712ae 0x156c37a8a5d098a 0x2cb43924043938a 0x8ec170843504b6) (w 0x23d45f18a2b177a 0x11ac35b85271952 0x16e2ad86f5098a 0x82c65f801704d9)) (q (w 0x31a4063844b12de 0x65c0a888c110c2 0x26dc021805b0316 0x120c2c2895711d2) (w 0x1314235849f0a4e 0x3942ad86f514ba 0x5e4e2801b01b6 0x2b4c15483d112dd)))))) (q (q (q (q (q (w 0x112c4f08a310836 0x1c4463488331072 0x156c35b846b098a 0x34a40c0406f8dea) (w 0x127c012832b0802 0x27c1878363001a 0x960d688e906da 0x19cc03d80750125)) (q (w 0xda4012845d08c2 0x774037898103ca 0x16144308b65013e 0x280400681ad138a) (w 0x23a41b6830f05f2 0x270c1b188a30a5e 0x2cf4509406f8636 0x11545de867f003a))) (q (q (w 0x44c2c2896f0e4e 0x65c29782f90ab6 0x2a9c4ac401d9146 0x74278866108f6) (w 0x6b42c2898101a6 0xc6c4e18363001a 0x1adc2628bbc803b 0x29740cb801d00ff)) (q (w 0x14bc4e282f9001a 0xc6c4e183631146 0x1ad43938aca803b 0x944d3844b08ca) (w 0x14bc00e886100de 0x270c4518a010dea 0xbe418d8363062e 0x342ad858511d2)))) (q (q (q (w 0x169c4ac401d938a 0x77c6948369197e 0x6b42c2829511ae 0x74474800d093e) (w 0x17ac33285e6804b 0xd401e803b1362 0x25644d38723024a 0x77c0f083271a52)) (q (w 0xa7c14588d706ca 0x23a42d3879b067a 0x12fc15a81ad0226 0x342ad8a5d0af2) (w 0x27143a089c30dea 0x49c03284fc80df 0x34a44ac806f024a 0x3424f81ad133e))) (q (q (w 0x2a608388ee8127 0x228c14582eb0001 0x78c46b89a7002e 0x3415a81c903be) (w 0x1bc4c08741023a 0x39402d4001933e 0xa3c45181970036 0x40498d290186)) (q (w 0x1bc430811d1302 0x27144cf80250e82 0x3443a8a5d136e 0x1a5c35482b88003) (w 0x57c0a58728802f 0x9640a803e8037 0x6d415a82430035 0x16e21f89808037))))) (q (q (q (q (w 0x1be39c87450001 0x24e25183a71361 0x27242f9868d16e5 0x25bc04988bd074e) (w 0x273c4228abd101a 0x24e52e849f175e 0x267c04985f914ad 0x2b0c1a681e7154a)) (q (w 0xa7c1458365064e 0x34c3cd8077007e 0x12fc24f84fd0906 0x1d0408e87390af2) (w 0xad4013806f0392 0x16a013c00d0e4e 0x3424f8027067a 0x79a013c06f0e72))) (q (q (w 0xc9c56180930202 0x267c145804706ca 0xfc14f86431666 0x120c069879b00ee) (w 0x9c092812d09fa 0x47403787450e4e 0x12fc006849f0e82 0x1ce415a81c90af2)) (q (w 0x228c29782ac804f 0x269a02dc6f51182 0x10e4cf89810086 0x1ce44cf805b1389) (w 0x3439381ad036a 0x9e3a28361004e 0x279c19d80fd0219 0x2af4483406f916a)))) (q (q (q (w 0x1c8c5b38845030a 0x24e29386f5093e 0x24c193804306c9 0xa4406981e900de) (w 0x2ebc52e86bf1506 0x44cf800d093e 0x10e39c80270e8a 0x1d4a037c1b500b5)) (q (w 0x87c01b878f01ca 0x188c11d825b05c2 0x1fc2578a13018a 0x2d9c20f8ca9195e) (w 0x22ea03fc52708d6 0x5fc3ad8b711666 0x127c1458295053e 0x3a2049c1c9001a))) (q (q (w 0x3140118151006e 0xaa438889d30e5a 0x28944f48abd0ca2 0xc9c3918843108a) (w 0x1bc03f809306ca 0x21d41a78bf50a4e 0x1bd43a2800d0226 0xa7c00d805a8047)) (q (w 0x26042d3879b03ca 0x297415a80430046 0x1d14000899f175e 0x3424f8739004e) (w 0x6e39c8745138a 0x228c43084530129 0x1dfc5fd822f14be 0x153c0c281b50376)))))))) (q (q (q (q (q (q (q (w 0xa0419e88490d5e 0x3f429980d30f36 0x23044c089d10676 0x2ebc46f84c5136e) (w 0x130c006849f10ea 0xad400d899f0e8a 0x1ce401387450002 0x267a000c74706c2)) (q (w 0x3844d3401b803a 0x15fc39389810d6a 0x8e3a38506803b 0x16c19d84c50039) (w 0x1d144e288c11146 0x4741b182f9001a 0x8c3a380010636 0x1ce400d400d8e72))) (q (q (w 0x1d1400680010e8e 0x36031803e8003 0x139c007810517ed 0x3f42e589d08037) (w 0x8e10d89c2803b 0xfa013c217007d 0x308401140379502 0x232c13440438676)) (q (w 0x21fa031c4e5093e 0x24e000807f85ae 0x2ae2978195159d 0x2ee0cc8191111d) (w 0x1fb205ecb5106dd 0x187401f40c385aa 0x34e39d87f6818b 0x2002080c43b1539)))) (q (q (q (w 0x13940e2410d8a66 0x52e1a9823e822b 0x25220a8c00f17ed 0x6cc520416d801e) (w 0x68620f823e82ff 0x15da0ddc6e9080d 0x1f6c11f41bd8a4a 0x726491823e838b)) (q (w 0x168a0e6c4cb0ec1 0x133c22841d38dae 0x77e35a89c083bb 0xcaa0f0c6b70911) (w 0x14bc1cb40098012 0x82e2b8850c83c7 0x1e9210bc001112d 0x19242ef421b8602))) (q (q (w 0x8be2998bfa843f 0xb211dc4c7103d 0x17cc115402d899e 0x90e0f88a028457) (w 0x205a124c6251421 0x132c125425b8c46 0x3c62ad80f08497 0x332134c6d70969)) (q (w 0x1b5c1d840cd8362 0x12dc38582aa84db 0xc2d086db0bb6 0x203c3de8205007e) (w 0xf3c2d483ef0fc2 0x1f744ee8d170476 0x17bc23584c70f86 0xe1be823f0d6e))))) (q (q (q (q (w 0xfa102c285007d 0x76401f423b850e 0xa0630a803e83b3 0xfa142c61f007d) (w 0x181401f42878c22 0xa2e149803e8513 0xfa13dc27b007d 0x1e401f407380e6)) (q (w 0x1b6036803e80f3 0xfa035c06b007d 0x19c01f406180c2 0x76e0ed803e80cf) (w 0xfa0fac1f5007d 0x7e401f41f783ee 0x1c6038803e83f3 0xfa104c209007d))) (q (q (w 0x86401f42138426 0xfe10a803e8433 0x79a0ffc20303fd 0x34c4ac41e78406) (w 0x15c430b85c681a7 0x85636089ae8407 0xa3603c80c507e9 0x16845818a790c4d)) (q (w 0x80e14382028523 0x1e6452382af1551 0xa4e1be8527144a 0x346c15980730855) (w 0xc04570883b145a 0xa5626785270d6e 0xa5422b847f0ff9 0x133c3fd81171152)))) (q (q (q (w 0x204c14687e70e62 0x10141b887450fda 0x2f543f48527149e 0x102c05e837307fe) (w 0x1d0c413800f16a2 0x1fea069c0d312b2 0x1f9c1d3814b0e62 0x34c27384fb0ffa)) (q (w 0x1d0c4138bd50fd2 0x1d143f68813017a 0x25640078b5106e6 0x1d1416987ec817b) (w 0x178205ec959017a 0xdd432780b106e2 0x2f415e40b18ff6 0xb74527848081a7))) (q (q (w 0x1b9c14480b08297 0x20943a280c28163 0x1fea05ec959017a 0x1e410c40b18162) (w 0xa3623184dc8187 0x224102806b0181 0x36456887568113 0x81639d894081b3)) (q (w 0x8ec2dc42958e8a 0x8ec13d822c8553 0x1427882e68557 0x1e406283f6855b) (w 0xace00680bc855f 0xaf608381030179 0x267a09fc13f18f5 0xa0410a42dd8e62)))))) (q (q (q (q (q (w 0x6242ee8152842b 0xefc0fc85e482a7 0x49c03981be85cf 0xa2c2dc42eb8252) (w 0xc6e2838934862f 0x1bca195cc3906a9 0x2a5415c4337850a 0x1c6a19ec533092e)) (q (w 0x19bc2e1434d8c2e 0xb3418d43538b72 0xd6e0ed82b486af 0x1ad459082bd1171) (w 0x86c09489970a2e 0x268c0f282ad0aea 0x147c007831b05ba 0x1a94351873b1342))) (q (q (w 0x115c4c384c30b3a 0x7964cf8357149e 0xaec30b81db0681 0x147c00781e50252) (w 0x293c22b859d0d4a 0x267c18d82d306ae 0x76c11341e58986 0xa0c4bb834d0e36)) (q (w 0x115c351898703ca 0x130c1698a4f0b3a 0x7961ab899f0636 0xb7643f82d50635) (w 0x147c19b41e583ca 0xd06169831a866f 0xd52195c4750655 0xa4131403d807a)))) (q (q (q (w 0xe601c803c86af 0xd5201ec6c304c5 0x546372815107ca 0xf40a887c905b9) (w 0x1b0c1ab8039104e 0x267c0f284c30dca 0xa8430b82ba8073 0x19a01ec5330bd2)) (q (w 0x21fc269896705be 0xc6c0f2803912ee 0x5441a0800c82a3 0xb4c036415183ca) (w 0xc6c4cf801b017a 0x1e20a8c15103ca 0x5440f2831b05a6 0xcda03fc07f02a3))) (q (q (w 0x134c4b3807f05a2 0x54443f899f0dca 0xe601c89770986 0xa0c4bb86c30a7d) (w 0x1e403688270e4e 0x261c0f284c3001a 0x16a416e83410072 0x25dc166834c80ff)) (q (w 0x1e439382830502 0x79403f899705ba 0xc6c1a08039130e 0x1fe52780268073) (w 0x145ce82cd0b3d 0x1a8c4ae834b000e 0x1d1449a8a4f150a 0x1d1406f40078d86))))) (q (q (q (q (w 0x796140834c82a3 0x1bca003c151000e 0x147c14086170b3e 0xbe429a80c684c7) (w 0x1bd409384bf1662 0xe437986e11346 0x3f4527851f12ee 0x98c4cb800301da)) (q (w 0x8fc4b3800f1332 0x1e003897708d6 0x1a141c06d0259 0x1e3a28935059a) (w 0xb762dc87c7004d 0xe407e8abf041d 0x11ac11f8745126a 0x83e00384f312ee))) (q (q (w 0x22e218dca4f0551 0x3418d420f841e 0x806110800f0402 0x804527823b0425) (w 0x8b40fa80bc8403 0x238415d829f0542 0x1d1449a82cd0a3e 0x3403f42018402)) (q (w 0x80428f861b017a 0x104c2b7407f82a2 0x1bdc1ec842f15de 0x1efc5378ae70dea) (w 0xb244f088091046 0x189c14887ff100e 0x16842f7800306fa 0x25440a88617132e)))) (q (q (q (w 0xe9c36d80391336 0x11ac007899912ce 0x13cc4bb823f0d6e 0x744107816b000e) (w 0xb7203fc07f000f 0x140368007149e 0xb72003c00f00fe 0x127c002868f005e)) (q (w 0x13ec1428079001e 0x19d41fb407f800e 0x9c2dc82dd0092 0x13ec1428079001e) (w 0x24d4166861682a3 0x54600381510e8a 0x8941e680470251 0xa1403c800f17b2))) (q (q (w 0x1ad4590404789f6 0x1c641af89a11172 0x15d409482f90a2e 0x1b844d182cd0f36) (w 0x11c55c86a30d4a 0x1d1449a8151132e 0x1fc27d828500f2 0x38c003c49f000e)) (q (w 0xa2410c4047933e 0x38e2d7871280ff 0x2c920a8c2851571 0x1ac18b416b808e) (w 0x2f9c12b84328403 0x16843fa8721140a 0xb9a107c6f50daa 0x16e211dc0c50c9e))))))) (q (q (q (q (q (q (w 0x7d401d822d03b2 0xa240fb8a5684af 0x4400a80bc850b 0x95c109400b8016) (w 0x3403680d28023 0x34e0ec8252802b 0x442dc806d0179 0xa1c129876904f6)) (q (w 0x94e30b85710c36 0x1d7a050c0a10015 0x76415440d381a6 0xb260db812c8553) (w 0x28944f48b1903c1 0x1e416442e78a4e 0x12416e431789ee 0xa4c4a04049804e))) (q (q (w 0x18a149c92f126e 0x1e427281cb0b32 0x193c220823b0512 0x18e5cd86ab0776) (w 0x72e09681030029 0x8b418dc29f0575 0xe6430b8571050a 0x2c219bcb510b4a)) (q (w 0x862038c06700e2 0xd06144827b03ee 0x196411680cf0161 0x15c42d885fd050a) (w 0x1c742d283990c2e 0x2c611d82890dce 0x33e14e846f1045 0x4d40ee81c70f45)))) (q (q (q (w 0x71e17e8b84826b 0x1c1c38c807d02c9 0x14ec005407d89b6 0x185c143803e83bb) (w 0x73c142874c807f 0x73e5a8864f1742 0x14cc23a84db18b9 0x31403c8ab2853b)) (q (w 0xc06180848e85fb 0x2ec44a818b115d 0x22c05080be8317 0x1cc14580a1834a) (w 0x28422e800a817f 0xd92045c28b0116 0x69404540a1836a 0x11343238c9c8117))) (q (q (w 0x1aa4059434b8abe 0x115405f88608167 0x5fc05e40bf8896 0x97c0ff417f83fa) (w 0xd3603c812c84bf 0x21ca1aac0610179 0xb3454f87450296 0x24d429389408297)) (q (w 0x1cec0a5874506bf 0xd7c498414b859a 0xda6538887a86c3 0x29da1b7c7551309) (w 0x285c443414b8296 0x1ac0664371889a 0x2d440d3857d010e 0xdd63758c6e819b))))) (q (q (q (q (w 0x52e0a5874314ed 0x5ba1bfc06d02f1 0x41400a438b859a 0xb3c0a5812d024e) (w 0x2604451894d036a 0x267c1c585270a5e 0x24fc0a58113093e 0xb34696414b859a)) (q (w 0x1cec1b0414b8296 0x52c3a2851715c6 0x52e0a58743059a 0xe2e2a2853d0015) (w 0x96a1c6cc030015 0x16545b684110abe 0x1fe4243870d06a2 0x1dd43bb8a2513d2))) (q (q (w 0x2d44116425b8dea 0xd465a88a00845b 0xc7a1c9cb510e99 0x2d441b6431f96a2) (w 0xc465a8831086db 0xdca18acb510629 0x2d44334437396a2 0xe665a88c9e872f)) (q (w 0x7ea1a1cb510685 0x2d4452a41fb96a2 0x94e5a882528763 0xaaa069cb5101a5) (w 0x2d4400842ab96a2 0x95e5a882568023 0xf82058cb510161 0xeee24f8113129a)))) (q (q (q (w 0x20cc34289e71182 0x260409b89c31512 0x267c49f88a314ee 0x1cc2228860826f) (w 0xa1c2eb85b907ae 0x1a344d381f10756 0x121c4e58aa907da 0x202c0e88a310a12)) (q (w 0xb9c34588390fe2 0x25b44e183091512 0x29dc4db814b0bc6 0x39c35e86dd127e) (w 0xb3c4cf84cf1146 0x4de4d8896f026e 0x4de09b8d191389 0x5041a88b790305))) (q (q (w 0x18fc31e80a7045a 0xcc0fb8073002a 0x84c2dc83c10b8a 0x11b44d3837706ce) (w 0x121c28481d108de 0x133c34581e11552 0x4241dd898101ce 0x28c451689e71182)) (q (w 0x20cc41c883b0d0a 0x25b44e183091512 0x178c39c8289138a 0x228c53b89b70296) (w 0x4dc167899f127e 0xb3449f874712de 0x4de22683a4814f 0x26c436a80431145)))))) (q (q (q (q (q (w 0xf2c46089c50ac6 0x29dc05384e500f2 0x267c167893f0e72 0x7e41524043859a) (w 0x178c03c85b90432 0x10c49f82cf0c06 0x1d1c1668a77014e 0x5cc524404382ee)) (q (w 0x42423e81390982 0x160c5918014814f 0x50635286a30212 0x49c082801514fd) (w 0x11543b989ce82e7 0x1cc05388610aa2 0x1b542c18141002a 0x10c3a089c30986))) (q (q (w 0x52c4d8896f14ee 0x154422a8c6882ef 0x5403980a710c2 0xd9417c85830282) (w 0x178c0da8177064e 0x1bd426184db1302 0x29dc02187411386 0x21c0bc40a792de)) (q (w 0x218403980c1024a 0x23043ce844b08aa 0x25bc0a584c3014e 0x1d044e185e3036a) (w 0x5ca043ca770086 0x29e53b8043036a 0x24fc05380870421 0x21e4cf82cd059e)))) (q (q (q (w 0xb3c053c0a7127d 0x21e53b808709ca 0x139422c83b5055d 0x21e16680868183) (w 0x13840a0c2cd014d 0x2d14043817394ee 0x2345bc4087810e 0x8b4619815f02f6)) (q (w 0x2b6c35682850622 0x11543ce88c10272 0x1cc23e813f10c2 0x52c0928015001a) (w 0x270c26181b50dd6 0x24fc39c89c50e82 0x29dc0218087014e 0x11540b48860811b))) (q (q (w 0x16e43ce83110056 0x5e409088c10682 0x270c4e2808d0212 0x1d0439c84c309b6) (w 0x24fc05381b50bc6 0x29dc14480430296 0x25bc4cf82cd010e 0xb640b9802b859e)) (q (w 0xae0158747127e 0x29dc01584e50281 0x33c3e7402b859e 0x10e43a80d90ea6) (w 0x21e015874507bd 0x2361098c450b71 0x22ba043c2cd010d 0xa4c42189e718ca))))) (q (q (q (q (w 0x25042f78931099e 0x1cec00a8937150a 0x139c3728215149e 0x3c49c892f0036) (w 0x1d144a182cf0e8a 0x1d0c06f40a7859a 0x1cc405380cf8e8a 0x22bc53582dc814f)) (q (w 0x1a1415889e703a2 0x2a2441e88330ec6 0xa5c44a830101ce 0x23643fa81ee81b3) (w 0xe840e3830708da 0xabc4f48379101a 0x113c2298843108a 0x297c4f388570896))) (q (q (w 0xd340c284270366 0x24ec03c887501b2 0x168449c86d50dea 0x24e44a18931126e) (w 0x8543a2800f052a 0x1bcc359869b02a2 0x1b9427380a70c32 0x1cc406782cf059a)) (q (w 0xae0a5802b010e 0x218402a81930235 0x21e03580bc80ab 0x34a2037c1ad00dd) (w 0x47c12440a7819a 0x128c25281d3086a 0x1a141338a2d07d2 0x2a24419883b13c2)))) (q (q (q (w 0x1c9c4b789570a5e 0x27142ad8a5d0b0a 0xa62066c02b1322 0xac4075801f0b9e) (w 0x18dc11c87710f5e 0x221c0e183fb040e 0x211c387865b17ce 0x28d43b189e90f7a)) (q (w 0xfa43f287dd0fc2 0x44c4db8957074e 0x1c9c4b786b914ee 0xac4c8855b0b0a) (w 0x2d1a00fc2970dea 0xa241a085b90622 0x218422a801f1362 0x145c28d852b014e))) (q (q (w 0x264452e89c512de 0x34a400c84830056 0x1ce406688a3024a 0x7e53b81ad0bc6) (w 0x20cc4f083e91069 0x34a400c801f0e22 0x25bc35c8957024a 0x156c0d685850e4e)) (q (w 0x271437a802b1322 0x12a200cca770e72 0x8a424d8161063a 0x2b2a00fc13908f2) (w 0x115434e801f0a2e 0x40c09c886101aa 0x6400a807308f2 0x1614393896f0d72))))))))) (q (q (q (q (q (q (q (q (w 0xac4c8855b035a 0x33445189c50dea 0x260200cca770e72 0x271400c80a788fe) (w 0x25bc01589910e72 0x33639c80cc8033 0x36651a884713cd 0xc440fc80cb12b1)) (q (w 0xa241a082191666 0x178c06c83e91362 0x23042ae85850e4e 0x32e4c881b5024a) (w 0x2184050815d016d 0x2ef44fa818f064e 0x178c06585170716 0x23042c289910e4e))) (q (q (w 0x99c0e982488143 0x1fbc29583a70d0a 0x17ec56781cd156e 0x157422a818f1976) (w 0x28405340b78dea 0x271405b886100e6 0x230406688a30e72 0x255c4b787270032)) (q (w 0x161453b802b1322 0x282446a40198d72 0x149c2ea89d28143 0x1bd405080a7898a) (w 0x1ce44e28a5d0ab6 0x228c19d8c208143 0x264452e89c50aba 0x29c4c040b78056)))) (q (q (q (w 0x1bd405b81b5196e 0x23042ae89c514ba 0x641e780790142 0xac4c88a770d72) (w 0x28639a89d48033 0x5bc49f87390031 0x1a7400f4019859e 0x1cc23c813901aa)) (q (w 0x26044518125002a 0x6b428b85270a5e 0xb0432d401594ee 0x1bd438888330d0a) (w 0x264439c89c50ab6 0x5bc00a86b90056 0x190449f801901da 0x6600c802b1322))) (q (q (w 0x7e02f806906e5 0x5200cc2cf0031 0x2fc2e9851702c6 0x260418488a3082a) (w 0xc9c32d8847145a 0x1614393806f06ca 0xbe449f85e314ee 0x25b44e1855b0032)) (q (w 0x26444e2896f08fe 0x1cc03f40158056 0xfa443081e91362 0x230407e8cbb0596) (w 0x2c0455e8a2d002a 0x196c4248845108e 0x270c0378365064e 0x29dc14b85e312da))))) (q (q (q (q (w 0x25bc00c82f9127e 0x156c52e85850e4e 0xb3c0158991138a 0x260200ac93f0e72) (w 0x5403c8cb708ce 0x6418488a3036a 0xac4c88a77127e 0x1ce44e282cf02de)) (q (w 0xee437d4015927e 0x13c406282fd00f6 0x5616680148033 0x664297827f1455) (w 0x1a6039808a80bf 0x34a200ac0150fad 0xb3400a406f80da 0x1cc279812c802b))) (q (q (w 0xa8c43e407f90ae 0x68c0e58126814f 0x32e2af8370816f 0xe2035c06b06a9) (w 0x154c2594039899a 0x16f40c2807e819b 0x13cc05b889504fa 0x543a2829510e6)) (q (w 0xac16880a70ab6 0x5454f8b0b00ff 0xb441cd8014816f 0x156c00e829481ab) (w 0x2c2c05b883f074e 0xac16880a708be 0x1cc416782cd002a 0x14fc05e401d802a)))) (q (q (q (w 0x32dc641839c816f 0x20fc4f38847145a 0xa5403f82ad0d46 0xbf40a880e10ab6) (w 0x2a8c585887300f2 0xac16880a7001e 0xb3400a8a4f0e8a 0x2a4c168801d1416)) (q (w 0x5439880150e8a 0x33c00a401d859e 0xb4456e401d803a 0x119c00e407f802a) (w 0x1fc01580a7008e 0xb3400a8b0905a2 0x216a00ec0150e86 0x1e415687450986))) (q (q (w 0x2a7c527800f1546 0x1d0c00384cb098a 0x7401580a701aa 0xaaa023c01505a2) (w 0x56c0ac821905ee 0x32dc165849703d2 0x308442488951602 0xd2407e833b13ce)) (q (w 0x1a8c3528047107e 0x1b0c0a882970d3e 0x25045518a9f00f2 0x1cec26584c50ab6) (w 0x130c3a18a4f000e 0x29c22f86db003a 0x2c2c06a87450056 0x1cc4167801505a2)))))) (q (q (q (q (q (w 0x772003c2cd002a 0x1e414640158a86 0x1454034401d8512 0x42408a838c8057) (w 0x1cc661404789ca 0x22dc63b88ae80d3 0x182c3ae407f93ce 0x33e0038617050e)) (q (w 0x79206ac73b1655 0x406a40d9800e 0x1c08e8007019e 0xec30d80bc81ab) (w 0x178c03a82130b72 0x1c30b8571050e 0xfa073c94101bf 0x1c13d81f500c2))) (q (q (w 0x13643728024807f 0xe3c395815081d7 0x45600382810c2e 0x4764e180d50f41) (w 0x35444582d501cd 0x1cec06a888b05ae 0xe0419240d5823a 0xa7c003828704a6)) (q (w 0x39e30582b50576 0x39a08ec00704f1 0x15c40008b2b0c2e 0x222400380d50e12) (w 0x47e00385c081cf 0x84a09cc0070c35 0x178c03a85b90352 0x15c430b8139050e)))) (q (q (q (w 0xb5416b893f000e 0x51442840e781ce 0x2960c0817d014a 0x18343a2845710e5) (w 0x98c0734141800e 0x37c499414b800e 0x420acc0e701d6 0x1c18f831304f6)) (q (w 0x36406f887282bb 0x13ac49a415f81ce 0x58607380df0296 0x3ae07380eb07f9) (w 0x3ac16f8af9014d 0x574433416381ce 0x2a6c1d3855b00be 0x1b7c06a888310f2))) (q (q (w 0x58c08a8b55001e 0x15c409c80bd01b2 0xa0430b82b500ea 0xb4c16a800701ce) (w 0x58e297865c81b3 0x3640738141014d 0x50606c815905ae 0xf720acc0d902bd)) (q (w 0x8bc1bb858f151e 0x1a8c3a288730f96 0xe6a0afc0070de6 0x1edc3f7815f09e6) (w 0x17cc1d3855b0456 0x1cc45518b0b0996 0x117c2b880e10c1a 0x3640ac800701ce))))) (q (q (q (q (w 0x14bc2c640e18282 0x22541d380f90ab6 0x2a8c49c8943161e 0x35406f873102ba) (w 0x38426680d9001e 0x2f415a81150282 0x1d42b886170272 0xb5c00380e70502)) (q (w 0x13ac0b5407581c2 0x1d4073814b01d6 0x24c49a40d585a6 0x1d406a8161168a) (w 0x1b416e4075800e 0xd3c3a44093817a 0xaaa067c0cf0b0a 0x24c00685b90636))) (q (q (w 0x222430d833701ab 0x15c414380cf0dd2 0x2cac00380a70c2e 0x449f40cf869e) (w 0x1c06780d99112 0x4ec0cc8b66819f 0x149c262855b0662 0x5140ab40df847e)) (q (w 0xfac0528183056e 0x41c1a182ab0082 0xaa42dc80270992 0x2c403c82f50126) (w 0x185c2b8861b050e 0x41c0944027800e 0x167c19b8093001a 0xa1c30d802709fa)))) (q (q (q (w 0x22242c285710c2e 0x13142358a671182 0x37c4e2823f0a4e 0x127c13280751302) (w 0xd3c5958007019e 0x1702013c00701b2 0x10613080070c2e 0x102052c0070569)) (q (w 0x1060138113169a 0x15c430b860b15e9 0x270c30780751302 0xb9a058c0070e82) (w 0x14a43ba825b0616 0x2c2067c6b7032a 0x1d044e186f5169a 0xb5449f8529012e))) (q (q (w 0x44c0208a211146 0x2c603a8981004e 0x13401d87d3171d 0x84c2cf86ab0b4a) (w 0xa1c2f18af50b72 0x2d3400385710c2e 0x270c02d86f5019e 0x264405885030e82)) (q (w 0x25c2c285a90342 0xb5449f81950a52 0x44c03a89811442 0x21d401380411146) (w 0x9c16a8d188077 0x2f2013c03b138a 0x1cec2a4403b8172 0x2c60138041800e))))))) (q (q (q (q (q (q (w 0x15c430b807906a5 0x1a8416980b9800e 0x2a7c43d8a0b186e 0x33e30983cf00ea) (w 0x13ec05c86a10049 0x37c44640258c26 0x29c36f802510e6 0x9601389050e62)) (q (w 0x1fbc10b81850391 0x156c0e28c31107e 0x1d1416989430dea 0x1c23584c509f6) (w 0x941db87310546 0x9c3a280b1019e 0x1d140128587000e 0x2262012c027019e))) (q (q (w 0xe9c2ad825300be 0x258c4c282d30996 0xa8c03a8319153e 0x1c398860d08ae) (w 0x11fc06f8aa28173 0x185c30d80d4819f 0x9c007860d0ae2 0x33c58582d3000e)) (q (w 0x9436f80b90e62 0x183422b82a30162 0x2f205cc007004e 0x234331803f0c56) (w 0x346c425828b0402 0xbe4570883b145a 0x21a435b8617014a 0x29c3a28873022e)))) (q (q (q (w 0x220c306887b08fe 0x1d41b48027001e 0x21cc16980070e12 0x40443c80270e8a) (w 0x2c403a80b9004a 0x9601380b91536 0x6cc1908c250179 0x2c603a84f8807f)) (q (w 0x82a05cc0070ed1 0x442dc80bd0052 0x15c431580b90556 0x812008c0070c2e) (w 0x2c7c01240b985aa 0x3c451b40d5804e 0x3e405287e305f2 0x250c49986f50ab6))) (q (q (w 0x134430b8731120a 0x1b7449d85270d6e 0xb5c003800f1272 0x943a280b105aa) (w 0x215a058c0d5004e 0x2b3c04684550516 0x22bc0088b0f0cc6 0x1c44419868513ce)) (q (w 0x13fc37a80a505f2 0x1cc42cf86f31286 0x10ec00785710c2e 0x24c435b870906c2) (w 0x9c089860d0e8a 0xb5c00380750b0a 0x2c406a82d51546 0x8f2008c027004a))))) (q (q (q (q (w 0x7c1f3402589ce 0x65c08488570256 0x61400088950316 0x63c41f4027800e) (w 0x9c01f802510ae 0x1b9422b84e70036 0x1c0c28001001e 0x23611f840e804f)) (q (w 0x1d44bb87431301 0x1c15d40b18022 0x36600382b881ab 0xada070c007061d) (w 0x1c15040e7800e 0x3c600381c081d7 0x14ca080c0070a3d 0x1c2b84115800e))) (q (q (w 0x506003829e8277 0x15d20a2c0070645 0x1c18f414b800e 0x566003836c82af) (w 0x181a0aec0070c01 0x1c304415f800e 0x5a6003831482c3 0x18aa0b7c0070c15)) (q (w 0x1c3214173800e 0x5f6003844282ef 0x199a0c1c0070cbd 0x1c1cb418f800e) (w 0x65e00386808327 0x1b120d0c0070605 0x1c36541a9800e 0x6d600386d0835b)))) (q (q (q (w 0x1bf20e0c0070dd9 0x1c37f41c7800e 0x74600387068397 0xf8a0e9c007097d) (w 0x1c07441dd800e 0x786003871a81d3 0xa3a0f2c00707d5 0x1c3b641e9800e)) (q (w 0x81e003821683df 0x115a0c3c007030d 0x1c3cd420b800e 0x84e00382268423) (w 0x141210ac0070f69 0x1c1174217800e 0x8a600385a6844f 0xf4a117c0070ea1))) (q (q (w 0x1c1634239800e 0x596003816484b7 0x432131c0070a91 0x1c122410d800e) (w 0x99600386c6848b 0xd8a0a6c0070299 0x1c0de4267800e 0x9e6003859e837b)) (q (w 0x213ec0070c2d 0x1c2bc4001800e 0x5e00380168503 0x4a0edc00703b5) (w 0x1c0ec4013800e 0x94e003825283b3 0x34a146c00706b5 0x1c15440d3800e)))))) (q (q (q (q (q (w 0xa4e003833c851f 0x3412101c0070405 0x1c01e4295800e 0x95e0038256807b) (w 0x1f214bc007066d 0x1c14e407d800e 0xaac0a080d4800f 0x4e4049800d0b72)) (q (w 0xa1c13e85cd0276 0x21fc3a18888850f 0x372143c2870022 0x2d1400082870022) (w 0x441438629050e 0x2a9c15e812681bb 0x2664007899e850f 0x98a14cc0dd0022))) (q (q (w 0x2d1414b429d8e7e 0xa5e3a189b10dd6 0x1214261828718bd 0x230441c81af1462) (w 0x14d41d9830515c2 0x27ec45183770c7a 0x4ec13e82530406 0x169423586b700ea)) (q (w 0x2d143a18737138a 0x2c414e8297014e 0xa643a180dd1362 0xa640008743127e) (w 0x220c007888880eb 0x122c03ac0dd00ea 0x1d2008c011133e 0x443a18d2d05aa)))) (q (q (q (w 0x1d613380d88023 0x25ba058c1410459 0x23423840dd8e86 0xdfc093408d8932) (w 0x4ee27081b70592 0x7fc12f82210139 0x100c0328a1f037e 0xba40f3810c80cb)) (q (w 0x7440d681470446 0x111c032410d8022 0x43405e810b0786 0x19600381c708b2) (w 0xcac352871901cd 0x25740ae802f000a 0x74429d801500ca 0xbe008811508ea))) (q (q (w 0x3044ae87190519 0x74400a8475022a 0x1c640b240658022 0x744032802f0216) (w 0xa340ad812c805f 0x454060895d04b6 0x7441c584db08ea 0x1ad462640658022)) (q (w 0x444d388a30183 0x2304197853081cf 0x1b6407388330d0a 0x192086c1d10a2e) (w 0x43449f41479656 0x1f2086c263028e 0x43459a802f0dd6 0xbe444847509b6))))) (q (q (q (q (w 0x29a03ec9e30015 0x9844c0899f005e 0x135c07a80bc805f 0x4f404540f5838e) (w 0x43c04d806102f6 0x1a940da4061834a 0x424639895d008e 0x4540ae800709b6)) (q (w 0x2224023c01108ea 0xe44018408b9302 0x6ac15e809103b6 0xa1c094828f0346) (w 0x13c403c80c505fa 0xb5404580a68063 0x352017c93f005e 0x4a2045c11503b6))) (q (q (w 0x8ba048c4e500f2 0xbcc5d8409b8f0e 0x76c04985b902de 0x314085810502f2) (w 0x35627280790122 0x163c3f886890619 0x5fa085c4cf11ea 0x2304430810902e6)) (q (w 0x3544b7410d833e 0x95c10c410f9112 0x2f4155866b001a 0x61c14681410166) (w 0x149c1318145037a 0x64408640b38a2e 0x267c0598888821b 0x49403682b28167)))) (q (q (q (w 0x4240b981a3027b 0x2cc08585631182 0x1b64017810f021a 0x22244cf8331134e) (w 0x43a059c0111656 0x16b404d410f9656 0x27743cc87050eae 0x1fc407280db00a2)) (q (w 0x115468d81490a26 0x133c0cc85290d76 0x974057409b86fa 0x206c042864b04aa) (w 0xf6c0288753106e 0x11a45ac84c10742 0x26c457786eb0d12 0x1dac51286850f76))) (q (q (w 0x1fcc07280db0bde 0x26c3fc87f10fde 0x218422a8d1b0292 0x66429489b700d2) (w 0x4244d3837d099e 0x158c2af88c10022 0x664087810b0aa2 0x2cac05988a30a52)) (q (w 0xcc436c88751112 0x444cf802f134e 0x164c50a85c8805f 0xbe16a802e80a3) (w 0x2160c282070315 0x8b2017c02f127d 0x6b405282ef03b2 0x2642057c28d017a)))))))) (q (q (q (q (q (q (w 0xd441b2402f805e 0x2f2059c267034e 0xda072c229051a 0x2e9a087c06703ea) (w 0x178c05941438286 0x8b2059c11f03b2 0x3640a081d9021e 0x7bc08f81db017a)) (q (w 0x2f206cc11504ce 0x45403a414583b6 0x19c0fc803680eb 0xa1401d822c806f) (w 0x29414081d903b6 0x2edc243403b8dd6 0x5520a3ca2513d2 0x16e2041c30b0106))) (q (q (w 0x2543a7416583b6 0x1c3421886370c6a 0x4cc3bf89e902e2 0x58c60688491086) (w 0x158c079833b13ce 0x14bc0ca86b50dea 0xec45308b78812b 0x3d60e38c3b01ea)) (q (w 0x2e2c07a81430381 0x228c04a88c101eb 0x26dc4ab80c501b2 0x135426189c3134e) (w 0x2fcc0e38475022a 0x267c0008889012e 0xb5c4c8802f0022 0x25601780011112)))) (q (q (q (w 0x60c0b381db0841 0x149c4c0811f032e 0x30345b3812f0a2e 0x6342b180f30676) (w 0x99c36c80011112 0x2cc46040978022 0x25e4e1899f012e 0x71c26b80c501e9)) (q (w 0x231a059c475022a 0x1e4a079cbf111ca 0x231a07ac30b05fe 0x4be35a863513da) (w 0x6c406b82c100a9 0x18dc3bb83650f22 0x1fe419383350672 0x255c07b8b6713de))) (q (q (w 0x269c35a86f5136e 0x444481950db2 0x15600880330a5e 0x115443084931625) (w 0x83c4d840d78896 0x1542a8855506ea 0x25bc09789b712ae 0x444481950a5e)) (q (w 0x15600889a70dea 0x7e42a889db0bc9 0x17bc4d883c506ea 0x202434280550bda) (w 0x2ac3f7830b05fe 0x8a407280d7011e 0x1b644d386b50dea 0x14bc0008889032a))))) (q (q (q (q (w 0x156008896f08ea 0x27c0048b8b0301 0x11542a888610362 0x2ac574833f0896) (w 0x15417c815901c2 0x1ad437a80b312de 0x65402d85e3134e 0x228c29780011112)) (q (w 0x444e1899f012e 0x2184027811a8013 0x3014232804301de 0x289433b87910f1e) (w 0x1a3419a83390eee 0x1fc431986370c8a 0x32bc5ef8b670ff2 0x26dc4ab80f71952))) (q (q (w 0x1b644d386b50dea 0x10e008852f032a 0xdc087839f07e5 0x178c0028067077a) (w 0xd72002c011018a 0xde31a87d10d1a 0x2d6c324803b1361 0x26dc4ab81c311b2)) (q (w 0x3c42d9403b8db2 0x168404088030c66 0x9240aa88390cee 0x87417f8b870c8a) (w 0x20c0e1803b16b6 0xdc5e1874f0f0a 0x255c38e844b000a 0x269c35a86f5136e)))) (q (q (q (w 0x14bc0ca805b0db2 0x10c2af8555079e 0x228c4c08a21018a 0x4400088890bc6) (w 0xec019885e806f 0x1fc418582ff144a 0x2dfc0558383070a 0x1bd44db803712a6)) (q (w 0x65402d89a70d6a 0x10c2af85550a5e 0x228c4c08a21018a 0x4400088890bc6) (w 0x70c0f682ca806f 0xc2c077869111b2 0x2fb442f8b871786 0x27a45da82e7180a))) (q (q (w 0x21244218b01144a 0x155429786d90d6a 0x2bb461e404f8abe 0x14bc35a83830c6a) (w 0xb2c04080ee80ab 0xa6c17f85d102aa 0x140e1803b16b6 0x23c216844b0106)) (q (w 0x51c2fb879f0fe2 0x1b6435a871d006e 0xf3c297819500b6 0x1f345e187b1009e) (w 0x269c37a80550f1a 0x314021855f0aaa 0x178c45189811442 0x255c4db80011112)))))) (q (q (w 0x3bc08d40058022 0x1d3c05680810eea 0xbe4055815505ce 0x15542af8bc3000a) (w 0x255c1e780c50086 0x6542f186b5136e 0x228c4c080551442 0x269c00088890dea)) (w 0x58022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581209),(1,3800484190580992712726),(2,337595835288326221576125505717119543345192),(3,118211795853465),(4,5111781306087485453194818205974568),(5,14631420108),(6,84121834545192),(7,2040039),(8,229),(9,9408956473663820980310),(10,139103053717710),(11,2056380),(12,64383085357337342664302632),(13,1121514518138265747),(14,8523409190180961329192),(15,950343643813781641),(17,16644579452),(18,1121514515453960345),(19,75263565271766405856362529),(21,77076880029566672840040488),(22,37782658542155949306093600),(23,1117015865776136278),(24,959377232220069928),(26,7768700182563646550120300613918744),(28,123151275712537),(30,972894630923362344),(31,972863841443659921),(32,16711122968),(35,118211795476633),(36,8560325187527941095464),(40,38386973864501524803575840),(41,812120101569158100485778120709),(42,309521885785522513702205759513),(43,812120101421584147895967621137),(44,56993206157934504951763540400417611842),(45,74959230689865670297657432),(46,1144053407936053374),(47,2535593383625649662643498148962333),(48,67103315804722276449968168),(49,9408879927316784029736),(50,968391028410359848),(52,716156463458951208),(53,80274080735272),(54,84121834528808),(55,9150301217023463596072),(56,8523301065852458090536),(57,84122371432488),(58,117110941827229),(59,139649050722388),(60,110511187370024),(61,117112150016204),(62,9076838540038467322057),(63,115460311844438632270110817),(65,309511609325525762674612404241),(66,534850852577972283837937877025),(67,657605269384118312),(68,7674624745369370665000),(69,117109934825512),(70,117661972267093),(72,968384431072133160),(73,70126183778596859853979688),(74,9298276029011027763286),(75,5111781306087485363103034449264680),(76,556749474090244277097970156648469169831942),(77,17282012708759935155014802730230456337),(78,4422080338314117699579800034803847),(80,20771540433842114880613154476613959702),(82,1540260),(83,14362001432),(84,905311496703254663),(87,64986810307294872915197992),(88,12013912236),(90,7708187196958725059795520710180941),(91,73752887684684622135869572),(92,136902083575833),(93,711654509541597217),(94,9798992004),(95,5030577371623336987363503568920616),(96,114852638899389978756259869),(97,8560194570494497988648),(98,15638011944),(99,2535603288354815978322932972199996),(100,10404368998033204142103),(101,314473646016451012746042482720),(102,309520072249192119220941848608),(103,75263011540662180318470229),(104,1135044009858662472),(105,1148513573162688552),(106,1117010918578004008),(108,959377234501804072),(110,15101132872),(111,4686004472810408943681),(113,114852565022341691370676284),(114,117110605922344),(115,114857103151081700782211137),(116,1033125766064871882756),(117,1466515),(121,2535558722513623106095966696579104),(122,15089999660526044823581),(123,106390084249006641569308697),(128,2040053),(133,21103888007511978234632696901969362976),(134,74961333623207964585762849),(138,2007253),(139,314474552710815725917550682143),(140,19608080564319599263883720396680380437),(142,959354142341644435),(143,12953354397),(145,702645111263600673),(154,67299306957264459480380537973057519647),(155,812120101642985617424204243012),(156,16375906451),(157,9150598488684133294120),(158,720660063086329896),(159,945858736622321811),(160,1532083),(162,90719508283432),(164,250093207781356225952315768849),(165,120960776315090),(166,1032479775533247790653750550596),(167,257522056942897136030431387656),(168,1121531561441304616),(169,25942836127355921462632722268036149248402267545620),(171,12685000861),(174,118211795779737),(175,16376021165),(176,9298257997024627933340),(178,1044931879701094440),(180,16980091054),(181,123151745474625),(182,9187478466036428816584),(185,118208171581587),(187,963868737152409734),(188,1117010915356762244),(190,140204578439324),(199,972894631594893445),(201,117109935161501),(208,16711647410),(212,134153640575110),(218,73752887684678023589863574),(220,7727890247903465320234632484626505),(221,9408875425917187055816),(224,117108324352147),(225,314468809833471633322033012780),(226,572005537026842655),(228,12986944728738264948768),(229,959382182840967301),(230,3579060206902842753046),(231,77078097838970447452274728),(232,120960709206169),(233,2023612),(234,107598678045244540498288645),(235,1648386740299874350),(236,11611185192),(237,11074052136),(238,990909030104375495),(239,14020088513049668362285),(240,1121523864859607193),(241,106390158162085375241347101),(242,1148539963522310316),(243,1026915284114505769),(244,846764151657382035),(247,16376103059),(249,9408965512752537133215),(250,96218475716648),(251,127005338427432),(252,127004801294376),(253,1099002018432000153),(254,87421443252359),(256,1044925283235307560),(258,136902083575872),(260,91820295004200),(261,136904768675993),(262,124826203092717423957786683),(264,14295728306),(265,75264044945690460454854788),(266,120960776315027),(267,75264229426643646371397820),(268,1044931881714384936),(269,1098976174002413629),(271,4686022491058282995759),(274,574473094970082798192624205956),(275,118761551708253),(277,124825391341390493196558377),(278,12483674284),(281,14020088501504192159789),(282,107598678058756990325628973),(283,126037785274990669888921660),(284,1728676),(285,1148544912062472232),(286,972895727750733977),(287,8322211925),(289,31435871780660690543067143),(290,16980287645),(291,123625283051928999770120196),(292,33551455035463848864268334),(293,31133566534276588088115231),(295,108203214755541699464142895),(296,86441664311034065799340054),(298,1648378493358686257),(304,16644571161),(305,16912449560),(306,1013430876733325465),(308,314466089824209518744547098646),(309,292183169080179185646930468886),(310,38387453493360439626801177),(311,136902620020761),(313,123616576058105324443631633),(316,2023588),(317,11879702568),(319,37782510954694210417598493),(320,1859772),(321,972865490710994984),(322,1108012517094187048),(323,972888031169339545),(324,15638257704),(325,11879456808),(326,12617556008),(327,127554959769640),(328,257522661737848336671320621092),(329,940899719710407028085709815924),(330,1315075283132653589),(337,14362550358),(339,8707908152267560583343),(343,7969930299079226761256),(345,689131016531509288),(350,87421443301508),(356,1013428673951506568),(365,106389051217824415411085329),(366,8560325168284608544808),(369,1878070867628875802),(373,554662426678370931948009996328),(374,1098998720098902173),(376,9408947493956987871391),(382,7969952819276588195880),(395,1013420427614298152),(396,14227914836),(404,1819512527936544812),(406,16980574334),(416,127005338173480),(417,140200551743647),(419,314474552489432268585780371473),(421,314467903397406377028096606240),(424,106115691282591),(427,9002984003701568512133),(431,9298167925025503092800),(432,9298167936027263213632),(436,9298113859840010592280),(437,1022576859644949537476464681022),(439,9372081013107238641757),(445,812120101569198641129231818822),(451,70126220906301878401376392),(453,121510330744989),(457,140204578291884),(458,16644841497),(460,8523395679932774531204),(468,125357211287577),(473,4685864854623413854237),(483,4665484109443757495728421985124487),(484,963883583378350214),(486,1035945575865442438),(500,846825948168123455144152727574),(504,1135023664799686749),(509,15053020595190753755202),(510,14362001473),(516,14093884498192089227295),(518,314474552969101674194794111049),(529,1135037413527888044),(530,8191345248066774179987),(540,8523368657784918974599),(542,59485508650031222213458178638443257922),(548,139098489757833),(569,262469585527588075255755751428),(576,136904768676053),(582,309517654471344368206515503124),(584,16644841624),(586,120960776315076),(590,1121531563521802441),(593,12617996333166656798742),(598,170160791926406762045179126039183645704224),(623,20771540443746541889260902150129844241),(634,119303454654488),(636,116561118134297),(645,309521886338924840862033125405),(647,7674633752569565028488),(648,130568600618777928190623764),(650,1148538315798208669),(656,126456722931737),(668,1135034113918247005),(675,2251609936497299083896645445173292),(690,103367843513966311968006217),(692,314468205850267250514920595478),(704,8265145769249180598430),(707,105563317149720),(710,240188780772721991279255486486),(717,20771540433842114733034686190803197974),(730,2576168112700127722386565512773654),(735,12544240881519320178708),(748,125358553669749),(753,12953460776),(754,1071984270166769830),(767,12885237785),(808,1531277205459083284),(813,14093884498192559169598),(834,3383679),(841,129359564235807841105625138),(873,108505593847455487841943602),(892,29319845722928921511714845),(896,9408947493956786569375),(897,12618144956902162350105),(906,2535603290470878943056945564057636),(907,623979815212817127169307402387),(914,4095636594410358423596),(915,1117015866312695895),(921,9371662145907978174590),(926,314474553190431071833931915324),(940,1842008532686258180),(951,136354877857879),(956,3350811),(957,2048751176628746425861783922286597),(958,3547421),(959,3547423),(961,3219749),(964,3350821),(965,255046177048825345263880806473),(977,14942340130748496445506),(979,314466089676631058707153936406),(981,1967626490880917485956264448360480),(982,3547457),(990,3481929),(1018,314470321470415540720478142508),(1025,3449189),(1045,102762421323924269040902169),(1082,67),(1103,127007486189734),(1132,262470492037476332793191841836),(1135,139646433239129),(1148,1135030266232430748),(1150,2231322579063310946033274303594518),(1151,136903627808969),(1153,2576153250166027710283027342082068),(1190,119311306506264),(1193,35062427820024499074736153),(1198,73752887684684622807498884),(1262,3416421),(1268,3416445),(1269,1121515609998917656),(1272,309521885785522518650746675232),(1273,3137917),(1279,16644841598),(1289,2393564522011669832017055712542742),(1296,1116978479696093205),(1298,3416405),(1302,3514721),(1306,3514711),(1313,716158662683574408),(1315,126035128817741066922393660),(1319,16712015912),(1331,29319845722928921511993375),(1334,972894631259349149),(1335,3514709),(1342,9371954918371362455710),(1346,1121531562716471449),(1361,136902620020800),(1371,240188780625143531241661005846),(1374,3449175),(1379,240186967199489090452979965974),(1392,14020097521899197399100),(1393,136903963369685),(1394,8412616123095850721344),(1399,102762421323925919114084425),(1401,1148544912062988454),(1409,13208332683068834390054),(1410,309520676712101926535528972310),(1411,13208332683068834390057),(1414,136902083592256),(1415,864776896871931929),(1421,126035128795223068785541180),(1423,16711122969),(1424,314474553190408551085539557407),(1426,123155503644737),(1429,16644571177),(1437,7969709596305985249416),(1440,1013431426689998984),(1441,2576175540340363448195508410384416),(1442,1843241),(1451,314474552120375782775898505247),(1452,1720444884832075841),(1453,14093884498194169970750),(1459,2576175540340474259280834415018016),(1461,106390158035981287140098077),(1469,62870636594536924620849285),(1471,106390084249001693230137369),(1475,14020088509750529450013),(1477,1117010915759415428),(1478,14093884496544902029359),(1482,9150296699125889671241),(1486,108312969494662),(1487,99135754568056224505602065),(1488,1148555359436914878),(1490,15101247574),(1497,136354073288905),(1502,2576175539736011340464121482543136),(1504,122408425186410819356295234),(1516,574473094970082794893887996036),(1518,12618126937555850543126),(1521,2576168112700718175857000131002400),(1522,12987449133546267705376),(1528,107599010100150317097787465),(1532,4219216619733235869011128433573952),(1551,1013428673951506582),(1554,972865490711093381),(1576,21104030026469165132010580581105737750),(1587,1720444885033271361),(1610,1013396238090027144),(1614,314470019017617729175188652064),(1618,1148545463832068262),(1627,959377232287178888),(1634,255046176938117856474140295190),(1636,12618469214426132832278),(1650,990909029500002437),(1665,1035945575865442455),(1675,107598678058758090038738980),(1676,17114792000),(1677,106389051208817216156344337),(1684,1116980129031184516),(1686,16644841536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2731181 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2244d88b8b0731 0xd945ad83510fea 0x154431b82f90386 0x2dac5c3870d0e22) (w 0x1a143f8883b01ee 0x29bc225844d0362 0x254c43087cf144a 0x140c1be81491056)) (q (w 0x288402a800512de 0x65429780091302 0x178c04b88a300b6 0x444489b712ae) (w 0x270c4d386b50dea 0xb5c00886d9133e 0x44448991012a 0x1d040174005805e))) (q (q (w 0x76c1004005800a 0x1544004c061017a 0x210c68d8c671096 0x21a40a681730fe2) (w 0x21e408b85ef06fa 0x2204441826306d2 0x120400789eb10e6 0x1bcc27184c30416)) (q (w 0x440808a4f0dca 0xde00883a8805f 0xee08582d506c1 0x63419d84f904de) (w 0x10e01b86d9000a 0x10e02182d5115d 0x13e198852716cd 0x24dc4bc89a9033a)))) (q (q (q (w 0x34202ac0110db2 0x1b642618aa3009e 0x15436c803a809f 0x163c0a687f08077) (w 0x24e41af89410bde 0x13c1be803b0662 0x154002800f09f2 0x1ac5fc403b8986)) (q (w 0x5343f8858b0896 0x2b9442b85ef0516 0x250449883611546 0xec0ce819b1272) (w 0x3c021817300aa 0x1bcc27184c30902 0xbc0808a4f0dca 0x9ba021c011000a))) (q (q (w 0x293c37286f309c6 0x21c5fc404f8202 0x215c0b9828b00c2 0x2dfc22582d5115e) (w 0x5343dc87f1173e 0xdc027837d163e 0x1bcc01784f90986 0x293c24081010dca)) (q (w 0x1542f7852080ab 0x158c01b8551009e 0x14007802f0086 0x215c0b98008806f) (w 0xdc0ce819b115e 0xbc02185510ac6 0x24ca004c005149e 0x26004802f87fa))))) (q (q (q (q (w 0x9da01bcb1f04c5 0x20e41ac8803046a 0x2f0457087a90f2a 0xc14523821f0136) (w 0x16841be85ef005a 0x2204441887910ce 0x21d400789eb110a 0x48c1988b670dea)) (q (w 0xb5400886d90986 0x1c42021c0110bb2 0x87c1fd883b01ea 0xb4065855514de) (w 0x2c3c01d882b0bde 0x24c44398aa3112a 0x10c49b893b1272 0x21d401b86f50bb2))) (q (q (w 0x12041f8820b001e 0x1bcc27184c30012 0x140808a4f0dca 0xc1406340098022) (w 0x26004802e805b 0x261c527820b1649 0x260048935000a 0x22017c1091675)) (q (w 0x5b2004c0050e76 0x257201bcae311f2 0x44080847509b2 0x243a280048077) (w 0x10e47f80048013 0x10c027c2d3125d 0x10e00480050e8a 0x4b402ac5ff0b0d)))) (q (q (q (w 0xd5c240821702b6 0x24080814b0076 0xf3c00284d908ea 0x23e453e403b8086) (w 0xdc02a804703a2 0x1cec00280090e3a 0x10c1e780050076 0x127201bc0050e8a)) (q (w 0x1427186e50202 0x9201dc009009e 0xd1c42b40258346 0xb4c457802706c2) (w 0x1cec01f8263004a 0x2408984e70036 0x22012c3cf000a 0xb5c439403f85a6))) (q (q (w 0x24012803f0087 0x12ea012c03b006e 0x1544084802f003e 0x78c2c78857115e) (w 0x5343dc87f100ae 0x24c444a837d099e 0xfc41698937004e 0x6c2f6873b04c6)) (q (w 0x1b9408984e70416 0x9402a8011079e 0xdc00280090076 0x24d2002c0050e8a) (w 0x2200dc005007e 0x6c000887f05ae 0xb5c43e4005800a 0x1600280090546)))))) (q (q (q (q (q (w 0x62004c011134d 0x85423b81111766 0x130c39382eb0296 0xee405e4019893e) (w 0xabc0a5821500f6 0x6e27882fd19ca 0x7c41fd877f0131 0x11543f288fd04b2)) (q (w 0xe9c2f7824b0696 0x112c00d896f07d2 0x147429680190f4e 0x21d42ad849f0a2e) (w 0x228c0cc89b70b42 0x230407e893f0662 0xa2c04e401f800a 0x116438c81bf01ca))) (q (q (w 0x5429d828f025a 0x64062807905fa 0x7c13484c30e4e 0x66400488c101fa) (w 0x24fc19882451146 0x5a4072401f800a 0x11240d581fd0a1e 0x164c16d844b10c2)) (q (w 0x25bc393836b0fde 0x664198801f0062 0x156c12288a3127e 0x8fc4c08889000a) (w 0x1d2200fc00504c6 0x1c7400f80258e12 0xe1c0df401f84c2 0x1e400c812d002a)))) (q (q (q (w 0x91426187270062 0x50410840158512 0xd041478169045a 0x10a41e440278512) (w 0x194c13a85e50e4a 0x32743d5824d03ee 0x115417c816900a2 0x1e443080e512de)) (q (w 0x540138449001a 0x26c40cc83310512 0x127c12288a3127e 0x2224002801f0ab6) (w 0x1411f82631302 0xa3c0588192802b 0x284a00fc2890682 0x92017cb670582))) (q (q (w 0x5613080150e3a 0x52012c0c50185 0xde00a80b90082 0xe2c2118459054d) (w 0x52c0af895d04f6 0xee008808b0326 0x6d415788f91a05 0x219a01fc0110296)) (q (w 0x13e00888810182 0xc401f80bb17c9 0x27a4516804f0426 0x127c6338843108e) (w 0x22c00780050ab6 0x1c24352803b044e 0x40452786f30d46 0x27cc03f403f8022))))) (q (q (q (q (w 0x2a8c35a80310526 0x1a9401f893710e6 0x130c26586f30d46 0x1bd40808005093e) (w 0x220a018c011149e 0xfc2798881006a 0x3c002855b18ce 0x2145de40358022)) (q (w 0xbe44ae82270076 0x74c35186a503b6 0x1ad42798a8503c2 0xc401a893710e6) (w 0x1c240808005149e 0xc601b80150022 0x9a418586470385 0x27c42978bbd04da))) (q (q (w 0x1b5c5878895160a 0x3e443a86f50ab6 0xb5449b86b51276 0x1a9401d40358022) (w 0x40427781510d46 0x11cc349403b949e 0x2fc4029865b058a 0x28d44ee87bd108e)) (q (w 0x1c0c0f887dd0fc2 0x17bc1d38cc50ad2 0x168401a803b125e 0x24dc49d89390d6a) (w 0xc401c80f905aa 0x3c002855b0dae 0xdc37a8709002a 0xf32018c01110ea)))) (q (q (q (w 0x945ec822503ea 0x9e4138815703b6 0xfc42c48b430342 0xcc410d80790e7a) (w 0x24c443d89630d4a 0x130c26284cb0de6 0x3c2ad86d7093e 0x293c2ec87090202)) (q (w 0x33245ec40258022 0x9e40da81db01da 0xd600886a500f2 0xee36b80df10f5) (w 0x40427d80350de5 0x3f43bc80c8806b 0x128c1fd82fb05c6 0x15940ef86470fea))) (q (q (w 0x25f42f7840d074e 0x33c4b1831912f2 0x28b405a803b006a 0x211442389e9157a) (w 0x1b5c633850b1086 0x176443a86f50ab6 0x61401740358022 0x22bc27d802f850e)) (q (w 0xd8423581c5019e 0x9401a88731262 0x1c24002855b0dae 0x4644814025949e) (w 0xb54498836108d6 0x156c36b803901f2 0x442ec8709000a 0x540188025006b))))))) (q (q (q (q (q (q (w 0xe2403e4015806e 0x52c24a86ab08ee 0xc65958014804b 0x81400a82df0082) (w 0x74c54240378062 0x9040c781e68077 0x2a140f0803b0d46 0xee30c801109de)) (q (w 0xfea01fc2d30029 0xdec0ea8565048e 0x1edc3ff8cc5146a 0x2c1c11581eb1022) (w 0x132c2f885a10ab6 0x24bc2068647074e 0x1ad449d892b0076 0x24dc00789390be2))) (q (q (w 0xdc01f80430022 0x560188015000a 0x13ec0e2802f115d 0x11ac2ad86d710e6) (w 0x2a8c01a8931098a 0xd8449c89410f16 0xfc49b873b1262 0x156c018800f002a)) (q (w 0x8c00ac011000a 0xbe00088888047 0x1634170830b0a8d 0x2844f88b6717c6) (w 0x1b5c0ca852f04d6 0xc635a86f50ab6 0x76c28086af12b9 0x228c08f80d900ea)))) (q (q (q (w 0x3e44db89a70062 0x127c43a802f0072 0x8c08a80050002 0x52018c011002a) (w 0xc601882d7005e 0x1b5c07c8c511301 0x8c01780390ab6 0x1d1400a80050062)) (q (w 0x13144c04015802a 0x540b589348047 0x544cf4005800a 0x512002c0050e8a) (w 0x2441de8049020a 0x118c15780c500f2 0x1d0c4d3401589c2 0xaf2018c011000a))) (q (q (w 0xd6093812d00da 0xde27081af0479 0x24fa00ac01d0029 0x222200ec0010e86) (w 0xb545a280398276 0x143a3893f000a 0xfe39f80048077 0x5744ae80291681)) (q (w 0x260408a847503a2 0xa52014c01109c2 0x8d40a983fb0f12 0x1ad42d08d1717e2) (w 0x8c414a4041860a 0x206438a848d0f06 0x92412a863517e2 0x2e342b685670082))))) (q (q (q (q (w 0x200c1ac8c6716b2 0x20e43d6877d0d0a 0xdf4073883d1066 0xc1406e80290a6a) (w 0x228c00a81890666 0x1b6444489b71182 0xc401d8005168a 0xfc13186f510ea)) (q (w 0x7600e88888077 0x1201dc0050076 0xee01d803f872a 0x1401d80370921) (w 0xee00287431322 0x592020c1790731 0x9c42a8804100da 0x1eb4342835918ce))) (q (q (w 0x26c4073883d1066 0x37401485ef0a6a 0x230400a81890666 0x138401b8263060a) (w 0x222439f801d1146 0x145a280310072 0x1d0c01d803f0bda 0x560028ba5000a)) (q (w 0x760d784ed0069 0xa6164806f183d 0x34a464a81e90565 0x109405e4035851a) (w 0xd04036800d0b2e 0x25bc27a8286806f 0x145c01b40399112 0xd417c8157018e)))) (q (q (q (w 0x14d401640298052 0x57c38b81c0805b 0x22c08a80e5017a 0x1e45a0801a806b) (w 0x222401bc4e908c6 0x8fc4c0403b968a 0x23040d78038807f 0xc5c45189810766)) (q (w 0x2d142c283cf0076 0xe616a8889000a 0x11a446c83a30955 0x2af4132825103be) (w 0x14dc098877f13d2 0x210c42285170a46 0x2c845ab85b51092 0x15ac07e84090312))) (q (q (w 0x3744608331060a 0x1bd435a89b71146 0x740fd873f04c6 0x2d1436b8031022a) (w 0xb544448875000a 0x2c0a00ec0150072 0xc16182bf0da6 0x228a01dc46b0b42)) (q (w 0xec4d88029005a 0x3742358b95098e 0xfc37a86b51302 0xb544448039003a) (w 0x2d1400a86d70062 0x560028743000a 0x1200ec02f127d 0x143a180151a5a)))))) (q (q (q (q (q (w 0x49c1418178800b 0xa603c8cb6802b 0xb613180050659 0x34a40ed82390395) (w 0xbe03c84f10252 0x28c0fa81f3078d 0x340a081d9045a 0x8440e980a5020e)) (q (w 0xb54016403181ca 0x264406a8888805b 0x7440dd854c8073 0x1e4a6800700ca) (w 0x4942258b7b02f1 0xee08681b30b2a 0x8ca01fc10900d1 0x9dc0eb86370372))) (q (q (w 0xd643ca881d049e 0xfc460832f026a 0x228c18281990b2a 0x218414580730076) (w 0x1fc440581371a36 0x133c0a687a90f72 0x1c4c0852706fa 0x161401c896f0bde)) (q (w 0x1ad438488750b9a 0x27144db8009005a 0x1436e89911112 0x1c39b899e800f) (w 0x1e16a8005138a 0xfe40ad83b90351 0x2c22c801b055e 0x29b4014807905da)))) (q (q (q (w 0x2e062811509e2 0x24a00dc037133d 0x34a408181db018a 0x1e40d180a9024a) (w 0x76c16e40299112 0x22240838d29006f 0x15641d6805e8073 0x5e00b80308077)) (q (w 0xc60d1811d0279 0x67c55b855103c9 0x88401580bf10c2 0x271428a80d3068a) (w 0x3b4694808b000a 0xae444896f0062 0xc5c4cf800b0045 0xf3201fc889000e))) (q (q (w 0x23e410c82af008a 0x64062828b08ca 0x4b40df8129093e 0x222401784c300f2) (w 0x1c242e6834f0b0a 0x6c016803f000e 0x144ff40199112 0x1314020c99f007f)) (q (w 0x6600380191302 0x1c00c803f0e4d 0x2e00588888033 0x228c297827f0df1) (w 0x1c016855d0016 0x222401788c10032 0xd62005c8890036 0xca43d6820d04e6))))) (q (q (q (q (w 0x194404185110f9e 0xfec3d1875901b6 0x149c23584df0ef6 0x1ad40cc8305019a) (w 0x27a40718a468037 0xebc12184a70fba 0x149c23585a101fe 0x31401c8068807f)) (q (w 0x6c430888900f2 0x228c182803b007e 0x149c53388c10052 0x2401685a110ea) (w 0x644db85cd0ede 0x1c005898108d6 0x1641f4400b8082 0x157458281cd01e6))) (q (q (w 0x127c2d080fd0322 0x25bc2f785cd0ede 0x3b40344029800a 0x1c4468d8bdd10c2) (w 0x20444f48a35145a 0x334079843d1016 0xbe4297803b0332 0x230401580171146)) (q (w 0x1ad42d088750052 0x17343b7849f005a 0x242f78019138a 0x1c005896f074e) (w 0x5e02080051112 0x2bbc010853501d1 0xa444058a250b7e 0x90c07d82c31606)))) (q (q (q (w 0x5c4c0846b0006 0x64005896f0bde 0x1c01680090b42 0xe2c0ee400385aa) (w 0x4e41048af3113e 0x45400f807108f2 0x3ac01a4007800a 0x1b400682bd017a)) (q (w 0x11f409f822c8013 0x5e405e81d9050a 0x4c14680a50502 0x22244c889c50dce) (w 0x346c430400b800a 0x2c6c1a087f100e6 0xdf400582f902ae 0x19418c8539099e))) (q (q (w 0x2224031896f134e 0x1cdc4cf872f1386 0xc4d889c51322 0x802005c011000a) (w 0x25740df8439173a 0x11c23a815d007a 0x133c00a8981022a 0x1cdc4cf82890986)) (q (w 0x22244e2806312de 0x6fa009c0050022 0x10e400a8b9d0402 0x25340ae803d12ba) (w 0xa2408a804708ea 0x26444e280630e6e 0x5600280111112 0x73c0fc82e5015d)))))))) (q (q (q (q (q (w 0xd041478219045a 0x21842a880730516 0x2c6c3f88d1b0b1e 0x4c00a831906fa) (w 0x228c18281990a5e 0x25bc39789c30016 0xa2439b8063133e 0x26c437389a7069e)) (q (w 0x22244c889c50006 0x2e16a8011000a 0x16040bb81611741 0xbac0be802711f2) (w 0x1e4278823b004a 0x2714373802f000e 0x1e0028889022a 0x23041d080fd158d))) (q (q (w 0x11541048031194a 0x218409c8121033e 0x3403980bd016e 0x4544e2801f00da) (w 0x1c9c4b782891112 0xc4d8849f000e 0x440058585069e 0x7e40254013800a)) (q (w 0x49401a83a102ea 0x22c2a88d2900be 0xa3c116814105e2 0x1cbc4e180090682) (w 0xa2444486df0dce 0x1c39389c50c9e 0xd3c00189b1093e 0x4c451800b0b0a)))) (q (q (q (w 0x1ad42cd4009800a 0x3f42ae872f1386 0x228c0cc80091182 0xd3c00387270026) (w 0xc4d889c5134e 0x140058585093e 0x8dc1f940078022 0x12b40e483a10fe2)) (q (w 0x66418285511766 0xd0c4518ba10e02 0xd0414780d30726 0x222436f86e700f2) (w 0x299c46089a70d76 0x8c24f808d0a4e 0x2c003831908d6 0xc4d8864f0512))) (q (q (w 0x260088005138a 0x6ac6128d290255 0x1fc468d886100e6 0x25bc27e8aef144a) (w 0x299c4608889134e 0x8c24f808d0a4e 0x1c18c846b0b0a 0x24008800b0006)) (q (w 0x27fc4cf400385aa 0x782001c0050006 0x1e002848300ee 0xec00d806910c9) (w 0x34004ca43114e 0x7bc39980bd0066 0x1b744df8101051a 0x23400789b50b42))))) (q (q (q (w 0x11ac53388c51356 0x1741b788df130a 0x268c527820b000e 0x4400280030e86) (w 0x11542f7814e8017 0x1cc03c886512e6 0x4400289ab009a 0x16844df8008801b)) (q (w 0xfc2358a67118a 0x1b7446f800b05f2 0xdbc00689ab011a 0x1c4c2820b00ba) (w 0x26d43a189a3149e 0x440028003001e 0xaf408380368013 0x299c462800d0012))) (q (q (w 0x261402e836f08d6 0x82c46f80a7000e 0x21d43a18a4f1346 0x2234001800f136a) (w 0xb540018731000a 0x1e00289c48007 0x1e00380031a31 0xe0028003161a)) (q (w 0xe0018745000d 0xb4c001400785ae 0x416b888c8013 0xc00280091286) (w 0x4398801c8003 0x70012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h27 h28 h60 h74 h91 h120 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2731181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z988 u91 91),(R u101 Z1891 101),(R u120 Z2678 120)⟩,⟨⟨Z258,Z3932,Z258,Z258⟩,(R u120 Z1218 120),Z2112,(R u57 Z2919 57)⟩,⟨⟨Z534,Z4025,Z534,Z534⟩,Z1513,Z2274,(R u121 Z3143 121)⟩,⟨⟨Z775,(R Z4121 u60 60),Z775,Z775⟩,Z1728,Z2430,Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z2697⟩,⟨⟨Z335,Z3954,Z335,Z335⟩,(R u121 Z1271 121),Z2191,(R u121 Z2936 121)⟩,⟨⟨Z600,Z4044,Z600,Z600⟩,Z1544,Z2336,(R Z3233 u64 64)⟩,⟨⟨Z798,Z4139,Z798,Z798⟩,Z1765,(R u57 Z2490 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2797⟩,⟨⟨Z405,(R Z3978 u60 60),Z405,Z405⟩,(R u28 (R u27 Z1347 27) 28),Z2222,(R u121 Z2974 121)⟩,⟨⟨Z656,Z4077,Z656,Z656⟩,Z1589,Z2368,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1808,Z2588,Z3661⟩⟩,⟨⟨⟨Z173,(R Z3915 u60 60),Z173,Z173⟩,(R u85 Z1159 85),(R u120 Z2053 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z474,Z4000,Z474,Z474⟩,(R u21 Z1449 21),Z2256,(R u121 Z3026 121)⟩,⟨⟨(R Z719 u74 74),Z4102,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u128 Z1648 128),Z2391,Z3337⟩,⟨Z927,Z1844,Z2641,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,(R u101 Z1896 101),Z2682⟩,⟨⟨Z285,(R Z3937 u60 60),Z285,Z285⟩,Z1222,Z2140,(R u57 Z2924 57)⟩,⟨⟨Z545,(R Z4031 u60 60),Z545,Z545⟩,Z1519,(R u101 Z2307 101),Z3158⟩,⟨⟨Z780,Z4125,Z780,Z780⟩,Z1749,Z2448,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),Z1958,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3962,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1294,Z2195,(R u121 Z2941 121)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4049,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,(R u27 Z1554 27),Z2342,(R u128 Z3240 128)⟩,⟨⟨Z807,Z4146,Z807,Z807⟩,Z1774,Z2541,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2824⟩,⟨⟨(R u1 Z417 1),Z3982,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1355 27),Z2227,(R u121 Z2978 121)⟩,⟨⟨(R Z669 u69 69),Z4081,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1602 u91 91),Z2376,(R u128 Z3313 128)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1813,Z2592,Z3670⟩⟩,⟨⟨⟨Z178,Z3919,Z178,Z178⟩,(R u85 Z1169 85),Z2064,(R u120 Z2895 120)⟩,⟨⟨Z480,(R Z4012 u60 60),Z480,Z480⟩,(R u85 Z1481 85),Z2260,(R u121 Z3037 121)⟩,⟨⟨(R Z723 u74 74),Z4106,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2399,Z3390⟩,⟨Z936,Z1858,Z2645,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u37 Z1906 37),(R u120 Z2686 120)⟩,⟨⟨(R Z297 u69 69),Z3943,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1226 120),Z2145,(R u57 Z2928 57)⟩,⟨⟨(R Z564 u91 91),Z4036,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1529,(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨Z787,(R Z4130 u60 60),Z787,Z787⟩,Z1753,(R Z2459 u64 64),Z3524⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3868,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1077 21),(R u37 Z1962 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z378,Z3968,Z378,Z378⟩,Z1313,Z2202,(R u121 Z2945 121)⟩,⟨⟨Z621,Z4068,Z621,Z621⟩,(R u27 Z1560 27),Z2346,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z811,(R Z4151 u60 60),Z811,Z811⟩,Z1788,Z2562,Z3635⟩⟩,⟨⟨⟨Z148,Z3899,Z148,Z148⟩,(R u21 Z1131 21),Z2022,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z449 65),Z3988,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u27 Z1397 27) 28),Z2236,(R u121 Z2982 121)⟩,⟨⟨Z683,Z4085,Z683,Z683⟩,(R u28 Z1607 28),Z2382,Z3320⟩,⟨Z883,Z1819,Z2601,Z3708⟩⟩,⟨⟨⟨Z183,Z3923,Z183,Z183⟩,Z1182,(R u57 Z2076 57),(R u120 Z2901 120)⟩,⟨⟨Z516,Z4016,Z516,Z516⟩,(R u85 Z1488 85),Z2264,(R u128 Z3090 128)⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,(R u101 (R u65 Z1698 65) 101),Z2420,Z3420⟩,⟨(R u27 Z956 27),Z1866,Z2651,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1932 101),(R u120 Z2690 120)⟩,⟨⟨(R Z323 u5 5),Z3950,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1245 57),(R Z2167 u74 74),(R u121 Z2932 121)⟩,⟨⟨(R u28 Z577 28),Z4040,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1538,Z2330,(R u128 Z3200 128)⟩,⟨⟨Z793,Z4134,Z793,Z793⟩,Z1758,Z2472,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u37 Z1974 37),(R Z2776 u56 56)⟩,⟨⟨Z401,Z3972,Z401,Z401⟩,(R (R Z1337 u74 74) u92 92),Z2218,(R u57 Z2953 57)⟩,⟨⟨Z645,Z4072,Z645,Z645⟩,(R u27 Z1571 27),Z2356,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z817,(R Z4157 u60 60),Z817,Z817⟩,Z1798,Z2567,Z3653⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u21 Z1142 21),(R u120 Z2043 120),Z2849⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,(R u28 Z1405 28),Z2252,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z701,(R Z4098 u60 60),Z701,Z701⟩,(R Z1630 u64 64),Z2387,Z3327⟩,⟨Z920,Z1839,Z2620,Z3715⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,Z1213,(R u121 Z2100 121),(R u57 Z2914 57)⟩,⟨⟨(R u27 Z522 27),Z4021,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1500,Z2268,(R u57 Z3112 57)⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,Z1723,Z2426,Z3449⟩,⟨Z972,Z1870,(R u120 Z2674 120),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u101 Z1892 101),(R u120 Z2679 120)⟩,⟨⟨Z261,Z3933,Z261,Z261⟩,Z1219,Z2117,(R u57 Z2921 57)⟩,⟨⟨Z539,Z4026,Z539,Z539⟩,Z1515,Z2275,(R u121 Z3144 121)⟩,⟨⟨Z776,Z4122,Z776,Z776⟩,Z1729,Z2432,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z343,(R Z3958 u60 60),Z343,Z343⟩,(R u121 Z1280 121),Z2192,(R u121 Z2937 121)⟩,⟨⟨Z609,Z4045,Z609,Z609⟩,Z1545,Z2339,(R Z3234 u64 64)⟩,⟨⟨Z804,Z4140,Z804,Z804⟩,Z1770,Z2511,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2804⟩,⟨⟨Z406,Z3979,Z406,Z406⟩,(R u28 (R u27 Z1349 27) 28),Z2223,(R u121 Z2975 121)⟩,⟨⟨Z657,Z4078,Z657,Z657⟩,Z1595,Z2372,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1809,Z2589,Z3663⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u120 Z2889 120)⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,Z1470,Z2257,(R u121 Z3027 121)⟩,⟨⟨(R Z720 u74 74),Z4103,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u128 Z1652 128),Z2392,Z3339⟩,⟨Z929,Z1846,Z2642,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,(R u101 Z1898 101),Z2683⟩,⟨⟨Z288,Z3938,Z288,Z288⟩,(R u120 Z1223 120),Z2141,(R u57 Z2925 57)⟩,⟨⟨Z547,Z4032,Z547,Z547⟩,Z1520,(R u101 Z2310 101),Z3166⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,Z1750,(R Z2456 u64 64),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,Z3963,Z353,Z353⟩,Z1296,Z2196,(R u121 Z2942 121)⟩,⟨⟨(R Z616 u92 92),Z4065,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1557,Z2343,Z3263⟩,⟨⟨Z808,Z4147,Z808,Z808⟩,Z1775,Z2547,Z3618⟩⟩,⟨⟨⟨Z139,Z3895,Z139,Z139⟩,(R u85 Z1112 85),Z2011,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z443 65),Z3983,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1367 27),Z2228,(R u121 Z2979 121)⟩,⟨⟨(R Z670 u69 69),Z4082,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1604 u91 91),Z2378,Z3317⟩,⟨(R u85 (R u65 Z868 65) 85),Z1814,Z2593,Z3689⟩⟩,⟨⟨⟨Z179,Z3920,Z179,Z179⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z481,Z4013,Z481,Z481⟩,(R u85 Z1482 85),Z2261,(R u121 Z3039 121)⟩,⟨⟨Z724,Z4108,Z724,Z724⟩,(R u37 (R u1 Z1677 1) 37),Z2401,Z3399⟩,⟨(R u27 Z945 27),Z1859,Z2646,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u37 Z1907 37),Z2687⟩,⟨⟨(R Z298 u69 69),Z3944,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1227 120),Z2164,(R u57 Z2929 57)⟩,⟨⟨Z565,Z4037,Z565,Z565⟩,Z1532,(R u101 Z2322 101),(R Z3182 u64 64)⟩,⟨⟨Z788,Z4131,Z788,Z788⟩,Z1754,(R Z2460 u64 64),Z3525⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z2753⟩,⟨⟨Z383,Z3969,Z383,Z383⟩,Z1319,Z2205,Z2946⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,Z1563,Z2347,(R u128 Z3296 128)⟩,⟨⟨Z814,Z4152,Z814,Z814⟩,Z1791,Z2563,Z3644⟩⟩,⟨⟨⟨Z156,Z3900,Z156,Z156⟩,(R u21 Z1132 21),Z2026,(R u120 Z2839 120)⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1399 27) 28),Z2238,Z2999⟩,⟨⟨Z694,Z4086,Z694,Z694⟩,Z1609,Z2383,Z3321⟩,⟨Z896,Z1821,Z2615,Z3710⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,Z1190,(R u57 Z2080 57),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u27 Z518 27),Z4017,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1490 85),Z2265,(R Z3102 u92 92)⟩,⟨⟨Z756,Z4113,Z756,Z756⟩,(R u101 (R u65 Z1703 65) 101),Z2421,Z3424⟩,⟨Z959,Z1867,Z2657,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 Z1933 101),(R u120 Z2691 120)⟩,⟨⟨Z331,Z3951,Z331,Z331⟩,(R u57 (R u27 Z1248 27) 57),(R Z2168 u74 74),(R u121 Z2933 121)⟩,⟨⟨Z587,Z4041,Z587,Z587⟩,Z1539,Z2332,Z3209⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,Z1760,(R u128 Z2475 128),Z3570⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R u120 Z2790 120)⟩,⟨⟨Z402,Z3973,Z402,Z402⟩,(R (R Z1338 u74 74) u92 92),Z2219,(R u57 Z2954 57)⟩,⟨⟨Z647,Z4073,Z647,Z647⟩,(R u27 Z1572 27),Z2361,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z820,Z4158,Z820,Z820⟩,Z1799,Z2571,Z3654⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u21 Z1144 21),Z2044,Z2850⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,(R u28 Z1406 28),Z2253,(R u57 Z3013 57)⟩,⟨⟨Z713,Z4099,Z713,Z713⟩,(R u128 Z1642 128),Z2388,Z3328⟩,⟨Z923,Z1840,Z2630,Z3716⟩⟩,⟨⟨⟨Z189,Z3929,Z189,Z189⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u57 Z2915 57)⟩,⟨⟨(R u27 Z528 27),Z4022,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1504,Z2269,(R u57 Z3117 57)⟩,⟨⟨Z772,Z4117,Z772,Z772⟩,Z1724,Z2427,Z3454⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),Z2675,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u101 Z1894 101),(R u120 Z2680 120)⟩,⟨⟨Z262,Z3934,Z262,Z262⟩,Z1220,Z2138,(R u57 Z2922 57)⟩,⟨⟨Z542,Z4027,Z542,Z542⟩,Z1516,Z2299,(R u121 Z3150 121)⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,Z1732,Z2435,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z344,Z3959,Z344,Z344⟩,(R Z1282 u91 91),Z2193,(R u121 Z2938 121)⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R Z4047 u60 60),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1550,Z2340,(R Z3235 u64 64)⟩,⟨⟨Z805,Z4142,Z805,Z805⟩,Z1771,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2806⟩,⟨⟨(R u1 Z408 1),Z3980,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1352 27),Z2224,(R u121 Z2976 121)⟩,⟨⟨Z660,Z4079,Z660,Z660⟩,Z1599,Z2373,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1811,Z2590,Z3665⟩⟩,⟨⟨⟨Z176,Z3917,Z176,Z176⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z477,Z4008,Z477,Z477⟩,(R u85 Z1475 85),Z2258,(R u121 Z3028 121)⟩,⟨⟨Z721,Z4104,Z721,Z721⟩,(R Z1653 u92 92),Z2394,Z3341⟩,⟨Z930,Z1848,Z2643,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u101 Z1901 101),(R u120 Z2684 120)⟩,⟨⟨Z293,Z3939,Z293,Z293⟩,(R u120 Z1224 120),Z2142,(R u57 Z2926 57)⟩,⟨⟨Z551,Z4033,Z551,Z551⟩,Z1521,(R u101 Z2311 101),(R Z3179 u64 64)⟩,⟨⟨Z784,Z4127,Z784,Z784⟩,Z1751,Z2457,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z366,Z3964,Z366,Z366⟩,(R u28 Z1300 28),Z2198,(R u121 Z2943 121)⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4066,(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,(R u27 Z1558 27),Z2344,(R u128 Z3291 128)⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,Z1782,Z2548,Z3619⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z1129,Z2016,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z446 65),Z3984,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u28 (R u27 Z1395 27) 28),Z2230,(R u121 Z2980 121)⟩,⟨⟨Z671,Z4083,Z671,Z671⟩,(R Z1605 u91 91),Z2379,Z3318⟩,⟨(R u85 (R u65 Z873 65) 85),Z1817,Z2594,Z3690⟩⟩,⟨⟨⟨Z181,Z3921,Z181,Z181⟩,(R u85 Z1171 85),(R u57 Z2070 57),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,(R u85 Z1484 85),Z2262,(R Z3050 u91 91)⟩,⟨⟨Z736,Z4109,Z736,Z736⟩,(R u37 (R u1 Z1678 1) 37),Z2402,Z3412⟩,⟨(R u27 Z953 27),Z1860,Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u37 Z1908 37),Z2688⟩,⟨⟨Z308,Z3946,Z308,Z308⟩,(R u120 Z1228 120),(R Z2165 u74 74),(R u121 Z2930 121)⟩,⟨⟨Z566,Z4038,Z566,Z566⟩,Z1533,Z2325,Z3183⟩,⟨⟨Z790,Z4132,Z790,Z790⟩,Z1755,(R Z2461 u64 64),Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u37 Z1970 37),Z2770⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,(R (R Z1335 u74 74) u92 92),Z2214,(R u57 Z2951 57)⟩,⟨⟨(R Z640 u5 5),Z4070,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u27 Z1566 27),Z2348,(R u128 Z3297 128)⟩,⟨⟨Z815,Z4153,Z815,Z815⟩,Z1796,Z2565,Z3651⟩⟩,⟨⟨⟨Z159,Z3901,Z159,Z159⟩,(R u21 Z1133 21),Z2029,(R u120 Z2841 120)⟩,⟨⟨(R Z455 u74 74),Z3994,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u28 (R u27 Z1400 27) 28),Z2241,(R u57 Z3010 57)⟩,⟨⟨Z697,Z4090,Z697,Z697⟩,(R u28 Z1612 28),Z2385,Z3322⟩,⟨Z899,Z1824,Z2616,Z3712⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z1196,(R u121 Z2093 121),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u27 Z520 27),Z4019,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u85 Z1493 85),Z2266,(R u57 Z3106 57)⟩,⟨⟨Z759,Z4114,Z759,Z759⟩,(R u101 (R u65 Z1704 65) 101),Z2424,Z3433⟩,⟨Z968,Z1868,Z2663,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u120 Z2692 120)⟩,⟨⟨Z333,Z3952,Z333,Z333⟩,(R u57 (R u27 Z1251 27) 57),(R Z2169 u74 74),(R u121 Z2934 121)⟩,⟨⟨Z596,Z4042,Z596,Z596⟩,Z1540,Z2333,Z3211⟩,⟨⟨Z796,Z4136,Z796,Z796⟩,Z1761,(R u128 Z2477 128),Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u120 Z2791 120)⟩,⟨⟨Z403,Z3974,Z403,Z403⟩,(R (R Z1340 u74 74) u92 92),Z2220,(R u57 Z2956 57)⟩,⟨⟨Z648,Z4074,Z648,Z648⟩,Z1582,Z2362,(R u128 Z3303 128)⟩,⟨⟨Z822,Z4159,Z822,Z822⟩,Z1800,Z2583,Z3656⟩⟩,⟨⟨⟨Z165,Z3908,Z165,Z165⟩,(R u21 Z1145 21),(R u120 Z2047 120),Z2852⟩,⟨⟨Z470,Z3998,Z470,Z470⟩,(R u28 Z1408 28),Z2254,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z717,Z4100,Z717,Z717⟩,Z1646,Z2389,Z3331⟩,⟨Z924,Z1842,Z2636,Z3718⟩⟩,⟨⟨⟨Z190,Z3930,Z190,Z190⟩,Z1216,(R u121 Z2106 121),(R u57 Z2916 57)⟩,⟨⟨(R u27 Z531 27),Z4023,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1507,Z2270,(R u57 Z3118 57)⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,Z1726,Z2428,Z3458⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),Z2676,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,(R u101 Z1895 101),Z2681⟩,⟨⟨Z284,Z3935,Z284,Z284⟩,(R u120 Z1221 120),Z2139,(R u57 Z2923 57)⟩,⟨⟨Z543,Z4029,Z543,Z543⟩,Z1518,(R u101 Z2304 101),Z3155⟩,⟨⟨Z779,Z4124,Z779,Z779⟩,Z1737,Z2444,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3960,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,Z2194,(R u121 Z2939 121)⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4048,(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z1553,Z2341,(R Z3236 u64 64)⟩,⟨⟨Z806,(R Z4145 u60 60),Z806,Z806⟩,Z1773,Z2537,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u101 Z1999 101),Z2823⟩,⟨⟨(R u1 Z411 1),Z3981,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1353 27),Z2225,(R u121 Z2977 121)⟩,⟨⟨(R Z668 u69 69),Z4080,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1601 u91 91),Z2374,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4167,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1812,Z2591,Z3668⟩⟩,⟨⟨⟨Z177,Z3918,Z177,Z177⟩,(R u85 Z1168 85),Z2059,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z478,(R Z4011 u60 60),Z478,Z478⟩,(R u85 Z1478 85),Z2259,(R u121 Z3036 121)⟩,⟨⟨(R Z722 u74 74),Z4105,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2398,Z3352⟩,⟨Z932,Z1854,Z2644,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R u101 (R Z1904 u69 69) 101),(R u120 Z2685 120)⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,Z2143,(R u57 Z2927 57)⟩,⟨⟨Z556,Z4035,Z556,Z556⟩,Z1527,(R u101 Z2316 101),(R Z3180 u64 64)⟩,⟨⟨Z786,Z4128,Z786,Z786⟩,Z1752,(R Z2458 u64 64),Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1961 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z377,Z3966,Z377,Z377⟩,Z1305,Z2201,(R u121 Z2944 121)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,(R u27 Z1559 27),Z2345,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z810,Z4149,Z810,Z810⟩,Z1785,Z2553,Z3620⟩⟩,⟨⟨⟨Z146,Z3897,Z146,Z146⟩,(R u21 Z1130 21),Z2020,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z447 65),Z3987,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2234,(R u121 Z2981 121)⟩,⟨⟨Z677,Z4084,Z677,Z677⟩,Z1606,Z2381,Z3319⟩,⟨(R u85 (R u65 Z875 65) 85),Z1818,Z2595,Z3707⟩⟩,⟨⟨⟨Z182,Z3922,Z182,Z182⟩,Z1180,(R u57 Z2074 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u27 Z515 27),Z4015,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1487 85),Z2263,(R u128 Z3084 128)⟩,⟨⟨Z747,(R Z4111 u60 60),Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),Z2406,Z3415⟩,⟨(R u27 Z954 27),Z1865,Z2650,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R u37 Z1913 37),Z2689⟩,⟨⟨Z309,Z3949,Z309,Z309⟩,(R u57 (R u27 Z1239 27) 57),(R Z2166 u74 74),(R u121 Z2931 121)⟩,⟨⟨(R u28 Z568 28),Z4039,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1537,Z2329,(R Z3184 u64 64)⟩,⟨⟨Z792,Z4133,Z792,Z792⟩,Z1757,(R u128 Z2467 128),Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z2771⟩,⟨⟨Z400,Z3971,Z400,Z400⟩,(R Z1336 u92 92),Z2217,(R u57 Z2952 57)⟩,⟨⟨(R Z643 u5 5),Z4071,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1569,Z2349,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z816,(R Z4156 u60 60),Z816,Z816⟩,Z1797,Z2566,Z3652⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R u21 Z1140 21),(R Z2034 u56 56),(R u120 Z2842 120)⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,(R u28 (R u27 Z1402 27) 28),Z2251,(R u57 Z3011 57)⟩,⟨⟨Z700,(R Z4097 u60 60),Z700,Z700⟩,(R u28 Z1618 28),Z2386,Z3325⟩,⟨Z904,Z1830,Z2618,Z3713⟩⟩,⟨⟨⟨Z186,Z3927,Z186,Z186⟩,(R Z1205 u56 56),(R u121 Z2096 121),(R u120 Z2908 120)⟩,⟨⟨Z521,Z4020,Z521,Z521⟩,Z1496,Z2267,(R u57 Z3111 57)⟩,⟨⟨Z762,Z4115,Z762,Z762⟩,Z1712,Z2425,Z3439⟩,⟨Z969,Z1869,(R (R Z2672 u56 56) u60 60),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z2693⟩,⟨⟨Z334,Z3953,Z334,Z334⟩,(R u121 Z1268 121),Z2170,(R u121 Z2935 121)⟩,⟨⟨Z598,Z4043,Z598,Z598⟩,Z1543,Z2335,(R Z3232 u64 64)⟩,⟨⟨Z797,(R Z4138 u60 60),Z797,Z797⟩,Z1763,Z2488,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u120 Z2792 120)⟩,⟨⟨Z404,Z3976,Z404,Z404⟩,(R u28 (R u27 Z1344 27) 28),Z2221,(R u121 Z2973 121)⟩,⟨⟨Z650,(R Z4076 u60 60),Z650,Z650⟩,Z1587,Z2366,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z827,Z4160,Z827,Z827⟩,Z1801,Z2586,Z3658⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u85 Z1156 85),(R u120 Z2049 120),Z2858⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,(R u28 Z1411 28),Z2255,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z718 u74 74),Z4101,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u128 Z1647 128),Z2390,Z3333⟩,⟨Z926,Z1843,Z2639,Z3719⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u57 Z2917 57)⟩,⟨⟨(R u27 Z532 27),Z4024,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1510,Z2271,(R u121 Z3132 121)⟩,⟨⟨Z774,Z4119,Z774,Z774⟩,Z1727,Z2429,Z3467⟩,⟨(R Z984 u91 91),(R u101 Z1890 101),Z2677,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
