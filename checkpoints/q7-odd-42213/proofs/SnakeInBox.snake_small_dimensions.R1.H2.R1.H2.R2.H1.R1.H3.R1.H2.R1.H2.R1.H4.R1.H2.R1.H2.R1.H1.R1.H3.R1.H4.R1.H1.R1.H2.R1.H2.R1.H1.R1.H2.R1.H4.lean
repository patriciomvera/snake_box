import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2755306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 11215908654132681343016) (lf 15101206735) (lf 958547)) (node (node (lf 10671562899) (lf 125355600674856) (lf 10671562899) (lf 10671562899)) (lf 68723570810925) (lf 5973385241) (lf 14020088513050675216444)) (node (node (lf 35736342749201) (lf 14227955796) (lf 35736342749201) (lf 35736342749201)) (lf 55530505183301) (lf 69825498701903) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 1794255) (lf 15638241449)) (node (node (lf 82209907429028706310520840) (lf 116558702215196) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12953460881) (lf 14698586323) (lf 2056371)) (node (node (lf 963857191877623942) (lf 15772057652) (lf 963857191877623942) (lf 963857191877623942)) (lf 139100905971869) (lf 1008925627905638552) (lf 1148555359906676926)) (node (node (lf 123705863954589) (lf 139653010145376) (lf 123705863954589) (lf 123705863954589)) (lf 125908377182341) (lf 140202699612319) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 116558836432926) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 121510599237781) (lf 16980549845)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 17114341567) (lf 51133398294557) (lf 3350935)) (node (lf 8265006124671624741008) (lf 98531217785703672605851654) (lf 8302034753247350751392) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 14027448463) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 14362001443) (lf 117108257235091) (lf 117108257235091)) (lf 335897) (lf 999917878962176198) (lf 1693418338862825560)) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575585) (lf 123709890928797) (lf 3522847)) (node (lf 99517413499013) (lf 57729259987013) (lf 9003074085041039229124) (lf 3391835)))) (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (lf 1384489) (lf 8560262142083443769480) (lf 7047274569)) (node (node (lf 86321394720901) (lf 10201423896) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 14027432081) (lf 1007715)) (node (node (lf 1302681) (lf 138549740404776) (lf 1302681) (lf 1302681)) (lf 106115557187765) (lf 5973286937) (lf 16980484285)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 55531042021381) (lf 52232909938719) (lf 3326259))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 1053962173398220994) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11289668610479358230546) (lf 8043744303020015894674) (lf 1126034062429536434)) (node (node (lf 10805780629) (lf 13087801408) (lf 10805780629) (lf 10805780629)) (lf 1564735) (lf 8255168603) (lf 2089185)) (node (node (lf 123708011454623) (lf 138553766936676) (lf 123708011454623) (lf 123708011454623)) (lf 8412670170696942895236) (lf 9371954918371161129118) (lf 3342661))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 15906611405) (lf 139104127590605)) (node (node (lf 15944596496389) (lf 126454441230366) (lf 15944596496389) (lf 15944596496389)) (lf 1098981675319574676) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 68725987057741) (lf 3547567)) (node (lf 811043) (lf 113812943986823) (lf 15504023779) (lf 3293521))) (node (node (node (lf 92919001325703) (lf 138548129792016) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 16040845519) (lf 1958121)) (node (node (lf 86321931657349) (lf 876579) (lf 86321931657349) (lf 86321931657349)) (lf 12819341499) (lf 5973401685) (lf 8389615675)) (node (node (lf 10551960982613844549658) (lf 117661166649416) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 869299194305052832) (lf 9298167940976811344076) (lf 3260709)) (node (lf 1026915284316102788) (lf 99135754527523827993837576) (lf 9003074083391570215076) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 876623) (lf 7047028777)) (node (node (lf 25840603766799) (lf 86871887822876) (lf 25840603766799) (lf 25840603766799)) (lf 97318390276241) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 1761433) (lf 13087703092) (lf 1761433) (lf 1761433)) (lf 139100906021021) (lf 123709622509769) (lf 2089087)) (node (node (lf 35736342700049) (lf 15772336214) (lf 35736342700049) (lf 35736342700049)) (lf 117111747322053) (lf 69825364418591) (lf 3211577))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 5436448781) (lf 1941739)) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 102762089264516544363790356) (lf 958549)) (node (node (lf 14563942553) (lf 123158187999296) (lf 14563942553) (lf 14563942553)) (lf 69823350956063) (lf 16846135515) (lf 2072769)) (node (node (lf 106113677893777) (lf 138553901154406) (lf 106113677893777) (lf 106113677893777)) (lf 56630151028807) (lf 106389051217826615441096736) (lf 3260743))) (node (node (node (lf 1630343) (lf 86871082516496) (lf 1630343) (lf 1630343)) (lf 4094009357) (lf 7449747535) (lf 69826438291503)) (node (node (lf 46731190509573) (lf 139648580960286) (lf 46731190509573) (lf 46731190509573)) (lf 1564839) (lf 1761367) (lf 8523800679)) (node (node (lf 85837127663781805736280084) (lf 15302418532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551768223) (lf 68725718556701) (lf 3178773)) (node (lf 88253503491431971867082756) (lf 127008023109831) (lf 59930430971973) (lf 3473749))) (node (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 53331750412305) (lf 1941681)) (node (node (lf 117108257235077) (lf 98967321215016) (lf 117108257235077) (lf 117108257235077)) (lf 9224227824150620029082) (lf 53332287348761) (lf 16980598971)) (node (node (lf 14966579355) (lf 13422649416) (lf 14966579355) (lf 14966579355)) (lf 680003) (lf 9298167940976408625308) (lf 3260711)) (node (lf 25841275035655) (lf 119311039013063) (lf 108203214782563847118798918) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 1679555) (lf 15638257865)) (node (node (lf 113810124972175) (lf 105563585773596) (lf 113810124972175) (lf 113810124972175)) (lf 11879686289) (lf 5704933395) (lf 2007251)) (node (node (lf 1302663) (lf 123157382692916) (lf 1302663) (lf 1302663)) (lf 106115557073053) (lf 123709622493337) (lf 14093884496544902398014)) (node (node (lf 87045020344130017658339344) (lf 126458870415456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907571875973) (lf 123710025162959) (lf 3326269))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 7315628109) (lf 1941613)) (node (node (lf 12013707411) (lf 105563719991326) (lf 12013707411) (lf 12013707411)) (lf 4094074901) (lf 102762974726248130400518164) (lf 8389566517)) (node (node (lf 32437673631771) (lf 15772155968) (lf 32437673631771) (lf 32437673631771)) (lf 12953575611) (lf 53332555817045) (lf 3227907)) (node (node (lf 123708011454617) (lf 17046683755) (lf 123708011454617) (lf 123708011454617)) (lf 56630687948871) (lf 12986944727638820388896) (lf 3490121))) (node (node (node (lf 40133315338247) (lf 9664225296) (lf 40133315338247) (lf 40133315338247)) (lf 12684992677) (lf 7449862223) (lf 16040911055)) (node (node (lf 83418980732527781374738436) (lf 548899) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 434201) (lf 12618104419557713788998) (lf 974937)) (node (node (lf 6936696433977169445004) (lf 1925187) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356260897) (lf 139103053766869) (lf 3326229)) (node (lf 125905692598437) (lf 8486466154191170060422) (lf 107598678058756990325784612) (lf 3408215))) (node (node (node (lf 110512261111941) (lf 10201096216) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 12396576851988690042896) (lf 1712305)) (node (node (lf 117110136348821) (lf 109962437656616) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860061) (lf 53332287332425) (lf 2072701)) (node (node (lf 35736342749213) (lf 117661971955796) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 53332690034719) (lf 3162411)) (node (lf 96218610196615) (lf 114912455598217) (lf 1071984270166999206) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 15503581351) (lf 7969930299079227113608) (lf 7047274597)) (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 14027448465) (lf 1007735)) (node (node (lf 1253523) (lf 126455112319016) (lf 1253523) (lf 1253523)) (lf 68723570810909) (lf 6510288969) (lf 14020088513050138345532)) (node (node (lf 53328528793617) (lf 15772319828) (lf 53328528793617) (lf 53328528793617)) (lf 55531042054213) (lf 53332689936415) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 1925327) (lf 128108474212521)) (node (node (lf 82209907429036952849072140) (lf 117658213859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7084346957107568115856) (lf 14295916691) (lf 1859795)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 1008925627905540248) (lf 2089213)) (node (node (lf 106113677910169) (lf 126459138850916) (lf 106113677910169) (lf 106113677910169)) (lf 8412670172896167502018) (lf 122609976598687) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 128655344124076) (lf 14832738501) (lf 16980484325)) (node (node (lf 46730922074131) (lf 117658348077086) (lf 46730922074131) (lf 46730922074131)) (lf 134702322458773) (lf 119311307415701) (lf 16980549813)) (node (node (lf 102814874558611) (lf 14227767363) (lf 102814874558611) (lf 102814874558611)) (lf 106115691307167) (lf 68725718605853) (lf 3416479)) (node (lf 303139) (lf 98531217821735768159698950) (lf 1859683) (lf 3293515))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 1405158271601672216) (lf 1777753) (lf 2056315)) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (lf 106115557105825) (lf 139103053717709) (lf 3244321)) (node (lf 125906229502117) (lf 40136939708425) (lf 9003074085041039229092) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (lf 89464347790445215167578120) (lf 8560262142083443753096) (lf 7047274537)) (node (node (lf 95118293082253) (lf 15771828248) (lf 95118293082253) (lf 95118293082253)) (lf 12953460911) (lf 15101206729) (lf 1007699)) (node (node (lf 14429708441) (lf 139649252048936) (lf 14429708441) (lf 14429708441)) (lf 106115557187741) (lf 123709622509781) (lf 16980353213)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 97926090784102505085681668) (lf 69825364451359) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 368675) (lf 5436448837) (lf 909419)) (node (node (lf 7674638256168252850316) (lf 10469859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482931) (lf 1744981) (lf 2007157)) (node (node (lf 10268876937) (lf 109964048269376) (lf 10268876937) (lf 10268876937)) (lf 69823350956091) (lf 104576584825608357357961242) (lf 2089153)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 8412670172895966150788) (lf 1843297) (lf 3162439))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1695823) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 10604077086) (lf 46731190542357) (lf 46731190542357)) (lf 1098977826827436180) (lf 9002984002601856041108) (lf 1040503)) (node (node (lf 33537319477275) (lf 15033172035) (lf 33537319477275) (lf 33537319477275)) (lf 12819226783) (lf 68725987057693) (lf 3383707)) (node (lf 1351717) (lf 127008023060679) (lf 1053968771944571074) (lf 3375445))) (node (node (node (lf 110511187370119) (lf 139647641436176) (lf 110511187370119) (lf 110511187370119)) (lf 7449468967) (lf 8781650092566125265038) (lf 1958097)) (node (node (lf 99516339658901) (lf 1925155) (lf 99516339658901) (lf 99516339658901)) (lf 12685107355) (lf 48934106603545) (lf 8523833435)) (node (node (lf 10551960982613844549646) (lf 123158724870216) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1597507) (lf 8265136760400524181660) (lf 3309861)) (node (lf 1026919682362613892) (lf 99135754527527676485877768) (lf 9003074085041038983332) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 745539) (lf 15638257893)) (node (node (lf 43432789811215) (lf 10469269532) (lf 43432789811215) (lf 43432789811215)) (lf 11879686313) (lf 1728595) (lf 111830139851395718072385586)) (node (node (lf 1302675) (lf 109963242962996) (lf 1302675) (lf 1302675)) (lf 106115557138605) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 125907840344261) (lf 69825364353055) (lf 3178813))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 6241755205) (lf 1958123)) (node (node (lf 3422724115) (lf 10603487262) (lf 3422724115) (lf 3422724115)) (lf 1466515) (lf 102762974726248130400632852) (lf 958517)) (node (node (lf 14563877001) (lf 125357211287616) (lf 14563877001) (lf 14563877001)) (lf 69823216705567) (lf 14832853147) (lf 16980385985)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 56630687899719) (lf 12986944728738600517664) (lf 3375433))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 5436465167) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 11274616867) (lf 46732801187861) (lf 46732801187861)) (lf 12752142502) (lf 103367511432038939215151174) (lf 8523800663)) (node (node (lf 85837127663781805736230924) (lf 15435874371) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9371810785588751483038) (lf 68725718491165) (lf 3227925)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 59930162274341) (lf 3490133))) (node (node (node (lf 110510650499205) (lf 92369177608216) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 53331750395977) (lf 15906513073)) (node (node (lf 117110136316053) (lf 105564391079976) (lf 117110136316053) (lf 117110136316053)) (lf 1548349) (lf 5973401673) (lf 17114816731)) (node (node (lf 8191210140627843104910) (lf 15772221512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 811075) (lf 1826911) (lf 3309863)) (node (lf 10846892702916925472774) (lf 114912455614601) (lf 108203214782563847118798886) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 1794253) (lf 15638257833)) (node (node (lf 927837191354310790) (lf 10469531676) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751733905) (lf 6107619411) (lf 2007219)) (node (node (lf 14429708423) (lf 125356405981236) (lf 14429708423) (lf 14429708423)) (lf 139101174472861) (lf 119311307448473) (lf 14093884496544365527102)) (node (node (lf 88521357631641) (lf 15033262176) (lf 88521357631641) (lf 88521357631641)) (lf 125908377247941) (lf 140202833862871) (lf 3211583))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 7315496973) (lf 68726792429645)) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (lf 3557072917) (lf 119311307530389) (lf 7852564565)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 106115691405471) (lf 68725987057755) (lf 3252619)) (node (node (lf 123708011454609) (lf 17047576702) (lf 123708011454609) (lf 123708011454609)) (lf 47834057990151) (lf 15101305041) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 13087408144) (lf 40133852209159) (lf 40133852209159)) (lf 11611185293) (lf 14027448519) (lf 16040911023)) (node (node (lf 83418980840616371454885892) (lf 1597475) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4362412057) (lf 12618104422856315822150) (lf 958569)) (node (node (lf 8117288054694580748428) (lf 1597547) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11806208975238779502624) (lf 121510733455517) (lf 3408153)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 107598678076773038304034852) (lf 3424599))) (node (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 6510288981) (lf 68727732019293)) (node (node (lf 53328528793629) (lf 123159530176596) (lf 53328528793629) (lf 53328528793629)) (lf 1859779) (lf 53332690001999) (lf 3195179)) (node (lf 127005338443943) (lf 128107668906181) (lf 1044962122311188646) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (lf 15503515783) (lf 8560226109437932765320) (lf 57731273498697)) (node (node (lf 24740957921293) (lf 125354526933016) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 14027432137) (lf 974947)) (node (node (lf 14429659283) (lf 11275165736) (lf 14429659283) (lf 14429659283)) (lf 68723570745373) (lf 53332287234073) (lf 114852565098911132447113276)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 55530236715013) (lf 69825498701855) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 1794243) (lf 15638012073)) (node (node (lf 114910844559501) (lf 123155772080156) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 14698602707) (lf 1859763)) (node (node (lf 2214797333) (lf 139650057355316) (lf 2214797333) (lf 2214797333)) (lf 9298023808194401632412) (lf 1008925627771322520) (lf 17114833121)) (node (node (lf 123705863954585) (lf 15301697636) (lf 123705863954585) (lf 123705863954585)) (lf 7822338331541218279556) (lf 140202699514015) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 15906480325) (lf 15906676941)) (node (node (lf 46731190509587) (lf 123155906297886) (lf 46731190509587) (lf 46731190509587)) (lf 846776247694688404) (lf 9003002018649834406084) (lf 16443547861)) (node (node (lf 120409073901723) (lf 14228676692) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 68725987057749) (lf 3449251)) (node (lf 319523) (lf 118211393167559) (lf 6913040483) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 125353990062096) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 16040714439) (lf 1958125)) (node (node (lf 117108525670547) (lf 15301640227) (lf 117108525670547) (lf 117108525670547)) (lf 4228358203) (lf 53332287348821) (lf 8523849851)) (node (node (lf 34636831121435) (lf 17047249022) (lf 34636831121435) (lf 34636831121435)) (lf 12953559217) (lf 121510330736797) (lf 3326241)) (node (lf 125906229436549) (lf 57729796874311) (lf 8707908163813707907236) (lf 3277149)))) (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 647245) (lf 7047258185)) (node (node (lf 918828891648401540) (lf 138548666662936) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 14027399313) (lf 1007667)) (node (node (lf 1253511) (lf 105565196386356) (lf 1253511) (lf 1253511)) (lf 103916399665309) (lf 119311441764553) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 97926681079912863791333380) (lf 69825364418639) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 876589) (lf 6241787981) (lf 876643)) (node (node (lf 7674638256168252850312) (lf 15771861020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 51132995510293) (lf 1024117)) (node (node (lf 14563877013) (lf 116561118134336) (lf 14563877013) (lf 14563877013)) (lf 35738356146207) (lf 14967087323) (lf 17114603713)) (node (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 1630279) (lf 53332690051153) (lf 3211591))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 5436465223) (lf 1957999)) (node (node (lf 46730922074117) (lf 15771877406) (lf 46730922074117) (lf 46730922074117)) (lf 9002857884217955877012) (lf 9003002017000365523092) (lf 974951)) (node (node (lf 33537319477269) (lf 15033983072) (lf 33537319477269) (lf 33537319477269)) (lf 17114325167) (lf 68725718556749) (lf 3326223)) (node (lf 55528357437477) (lf 118210990497927) (lf 1876069) (lf 3391829))) (node (node (node (lf 110512261111943) (lf 85772107743256) (lf 110512261111943) (lf 110512261111943)) (lf 7449600047) (lf 1712209) (lf 1958065)) (node (node (lf 117108525703317) (lf 16912449571) (lf 117108525703317) (lf 117108525703317)) (lf 16845873339) (lf 53332287348809) (lf 8523833403)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 565315) (lf 9298167940976811344028) (lf 3326245)) (node (lf 1026919682631049348) (lf 99135754527527676485861384) (lf 1892455) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 12175328519692063703106) (lf 128108608659657)) (node (node (lf 9961593105864873598982) (lf 92369446043676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751766673) (lf 5839167571) (lf 2056437)) (node (node (lf 14429708435) (lf 116560312827956) (lf 14429708435) (lf 14429708435)) (lf 106115557138589) (lf 119311441666201) (lf 14093884496544902529118)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 125908377215173) (lf 105785658228184424664121374) (lf 3195197))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 7315497029) (lf 1925347)) (node (node (lf 1220755) (lf 92369580261406) (lf 1220755) (lf 1220755)) (lf 1482805) (lf 102762974708232082422267924) (lf 8389566565)) (node (node (lf 972865490711117960) (lf 126456722931776) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216607263) (lf 9224371956933029675162) (lf 1843393)) (node (node (lf 106113677861009) (lf 16912449643) (lf 106113677861009) (lf 106113677861009)) (lf 47833655336967) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 46732801122309) (lf 12080021539) (lf 46732801122309) (lf 46732801122309)) (lf 532533) (lf 12617996333166656897094) (lf 7986798679)) (node (node (lf 121506840682651) (lf 15436636262) (lf 121506840682651) (lf 121506840682651)) (lf 1581121) (lf 105181121531399715726917660) (lf 3277077)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 107598678076773038304280644) (lf 3539285))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 53331750395921) (lf 1908945)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311931) (lf 48934106505241) (lf 17114816699)) (node (node (lf 1318945) (lf 138551887888456) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 53332690034775) (lf 3326247)) (node (lf 10847144907794593103878) (lf 119310502125705) (lf 108203214755541699262988326) (lf 3539297)))) (node (node (node (node (lf 106662426886276) (lf 3391859) (lf 106662426886276) (lf 106662426886276)) (lf 792726454291169416) (lf 1925325) (lf 128108608430249)) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (lf 12953460905) (lf 5839151123) (lf 2056419)) (node (node (lf 1761439) (lf 126455917625396) (lf 1761439) (lf 1761439)) (lf 103915996946589) (lf 123709622395033) (lf 14093884494345342271550)) (node (node (lf 88521357631633) (lf 15772418144) (lf 88521357631633) (lf 88521357631633)) (lf 117111747289221) (lf 123710025162911) (lf 3309887))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 14027432133) (lf 68726792429613)) (node (node (lf 1269907) (lf 13087522846) (lf 1269907) (lf 1269907)) (lf 33538661720085) (lf 117112149942421) (lf 7852433461)) (node (node (lf 87421711769747) (lf 139650862661696) (lf 87421711769747) (lf 87421711769747)) (lf 12953575599) (lf 53332555816989) (lf 3293443)) (node (node (lf 8264866511433774596240) (lf 139654889193596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 56630687883271) (lf 15101304993) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 109960827043856) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 14966989007) (lf 17114718415)) (node (node (lf 86321931657363) (lf 13422362659) (lf 86321931657363) (lf 86321931657363)) (lf 532521) (lf 14967054551) (lf 958553)) (node (node (lf 8117414157133615939732) (lf 1925315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575613) (lf 123709890928845) (lf 3522841)) (node (lf 125906229469349) (lf 1646665) (lf 130307497681061) (lf 3473751))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 26941189333009) (lf 123709085573321) (lf 1007733)) (node (node (lf 6641530511650192507012) (lf 117659019165736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311917) (lf 53332287332377) (lf 14020088513050675347548)) (node (node (lf 35736342749209) (lf 125358553464916) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 69825498701911) (lf 3244331)) (node (lf 11342766215) (lf 119310502109321) (lf 1071984270166769830) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 8560262138234951729288) (lf 57731273498665)) (node (node (lf 42333143965709) (lf 126454038577176) (lf 42333143965709) (lf 42333143965709)) (lf 11879702697) (lf 15101206733) (lf 974931)) (node (node (lf 10671562887) (lf 15771959336) (lf 10671562887) (lf 10671562887)) (lf 95507501207548606221221916) (lf 6510288921) (lf 14020088509751603462204)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 55531042086981) (lf 69825364451415) (lf 3309875))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 1925339) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 125354795368476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959840787) (lf 14430134419) (lf 1728691)) (node (node (lf 10330573015638421438472) (lf 12885450816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9298010295745849426076) (lf 6376104027) (lf 17114833089)) (node (node (lf 106113677910161) (lf 15772450916) (lf 106113677910161) (lf 106113677910161)) (lf 8412634141899923931268) (lf 8265145767599913156766) (lf 3227973))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 13758931085) (lf 15906676909)) (node (node (lf 46732801122323) (lf 125354929586206) (lf 46732801122323) (lf 46732801122323)) (lf 1098981675319574692) (lf 8117540287063797563540) (lf 16443547829)) (node (node (lf 981886983952621714) (lf 14362001475) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325179) (lf 53332555767837) (lf 3514795)) (node (lf 417827) (lf 127007486189767) (lf 106993846205060452603936802) (lf 3178833))) (node (node (node (lf 110510650499207) (lf 15771762704) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 13893165199) (lf 16040960209)) (node (node (lf 117110136283283) (lf 15435874339) (lf 117110136283283) (lf 117110136283283)) (lf 4094124083) (lf 48934106603593) (lf 8389615707)) (node (node (lf 34636696870927) (lf 116561655005256) (lf 34636696870927) (lf 34636696870927)) (lf 12953559201) (lf 139103053717661) (lf 3227941)) (node (lf 810742502202318980) (lf 99135754527527676485877828) (lf 9003056068993060733092) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 745551) (lf 7047258153)) (node (node (lf 17043571204103) (lf 139648178307096) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766697) (lf 15101206673) (lf 811091)) (node (node (lf 14429659271) (lf 12080144436) (lf 14429659271) (lf 14429659271)) (lf 139100906021045) (lf 119311441764505) (lf 9335178535360133824700)) (node (node (lf 53330676293661) (lf 14362173526) (lf 53330676293661) (lf 53330676293661)) (lf 97926681115943859833552900) (lf 52232641437727) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 7315529805) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 102762974726248130400632900) (lf 958565)) (node (node (lf 10805780617) (lf 117660629778496) (lf 10805780617) (lf 10805780617)) (lf 69823350956079) (lf 14832853203) (lf 2072801)) (node (node (lf 123705863938201) (lf 15772467302) (lf 123705863938201) (lf 123705863938201)) (lf 47834058006599) (lf 12986944728738600517712) (lf 3227975))) (node (node (node (lf 1368199) (lf 85771570872336) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 6376005711) (lf 69826438291535)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (lf 1098981675319459988) (lf 9003002018649834291348) (lf 974935)) (node (node (lf 85837127537679366701088780) (lf 15301640259) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 17114325151) (lf 51132995575837) (lf 3522833)) (node (lf 55528894341157) (lf 127007083520135) (lf 59930162520133) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 86871619387416) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 53331750412361) (lf 1941713)) (node (node (lf 99516071190661) (lf 17046683683) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 6510288983) (lf 17114833147)) (node (node (lf 10671579279) (lf 126457259802696) (lf 10671579279) (lf 10671579279)) (lf 581699) (lf 9298167940976811278492) (lf 3227943)) (node (lf 1368103) (lf 110514274869385) (lf 61029942616135) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 1695949) (lf 128108608659625)) (node (node (lf 96217938927759) (lf 98966515908636) (lf 96217938927759) (lf 96217938927759)) (lf 12953460909) (lf 6107603027) (lf 2007267)) (node (node (lf 1761427) (lf 117659824472116) (lf 1761427) (lf 1761427)) (lf 139101174472885) (lf 123709622493385) (lf 14093884496544902529086)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 117111478853765) (lf 123710025195735) (lf 3309885))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 5167947789) (lf 2056427)) (node (node (lf 10403094675) (lf 98966650126366) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 102762974726246480931749908) (lf 8389566549)) (node (node (lf 17044376608787) (lf 12885778496) (lf 17044376608787) (lf 17044376608787)) (lf 11732417495893935505438) (lf 1810525) (lf 139654889996480)) (node (node (lf 123705863905425) (lf 16913358972) (lf 123705863905425) (lf 123705863905425)) (lf 56629748359175) (lf 12986944728738332016672) (lf 3457353))) (node (node (node (lf 22541129293831) (lf 105562780467216) (lf 22541129293831) (lf 22541129293831)) (lf 12685025453) (lf 7449731143) (lf 17114718439)) (node (node (lf 83417800140907063963435012) (lf 12885426211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434217) (lf 12618104422856315822162) (lf 974953)) (node (node (lf 121508719763613) (lf 876611) (lf 121508719763613) (lf 121508719763613)) (lf 4362592317) (lf 123709890978005) (lf 3293461)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 107598678076773038304280612) (lf 3359063))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 53331750363153) (lf 1908913)) (node (node (lf 117108525670533) (lf 13087604776) (lf 117108525670533) (lf 117108525670533)) (lf 68723570860085) (lf 5973401625) (lf 16846119099)) (node (node (lf 18144022470673) (lf 139651399532616) (lf 18144022470673) (lf 18144022470673)) (lf 1630403) (lf 69825498701915) (lf 3522857)) (node (lf 11745435815) (lf 119311039013061) (lf 1071984270166999238) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 1695939) (lf 15638241481)) (node (node (lf 44531361882121) (lf 109961632350236) (lf 44531361882121) (lf 44531361882121)) (lf 11879653521) (lf 14430150867) (lf 2056403)) (node (node (lf 1761415) (lf 12080472116) (lf 1761415) (lf 1761415)) (lf 139100905971885) (lf 1008925627905638600) (lf 17114718399)) (node (node (lf 106113677910173) (lf 138553498501216) (lf 106113677910173) (lf 106113677910173)) (lf 125907840311429) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 14832771277) (lf 68726792233005)) (node (node (lf 1728659) (lf 109961766567966) (lf 1728659) (lf 1728659)) (lf 93091568025196665124454420) (lf 121510599237829) (lf 16980549861)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 12953575583) (lf 68725718605909) (lf 3326211)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 15101272225) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 116557896908816) (lf 40133852209157) (lf 40133852209157)) (lf 15906349229) (lf 16040730831) (lf 17114718383)) (node (node (lf 99516071190675) (lf 14227767331) (lf 99516071190675) (lf 99516071190675)) (lf 532505) (lf 14967038151) (lf 860249)) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575601) (lf 139103322218709) (lf 3522845)) (node (lf 125905424130181) (lf 44535120453701) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 110512261177481) (lf 116558433779736) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 14027448521) (lf 958563)) (node (node (lf 7822122132367603810436) (lf 123156577386536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311901) (lf 5973385289) (lf 14020088513050675347516)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 53332690001951) (lf 3309867)) (node (lf 15503532199) (lf 119311039013001) (lf 1071983720075411622) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fe28184fb12cd 0x27061d984ed09a5 0x270e49784ef1261 0x27164bc84ef12f5) (w 0x271427d84e91311 0xb1434d82ce938b 0x3d40f0831d058b 0x3d40ed82c4859f)) (q (w 0x27263728718938f 0x12ba4e5c49509ad 0x1c624e6c6fd0d16 0x1fe24e7c6870d16) (w 0x1a1c26a49d19072 0x1b241d544d589b6 0x13c426a44db8d8e 0xc5416449d38afe))) (q (q (w 0x275e42187d693ab 0x20e441b47b38f66 0x1bf44edc7ed13b3 0x18ec2a489dd8b66) (w 0x179434b85ea93bf 0x17ae35285f88bcb 0x56c0b082eb028d 0x133c34c84c685d7)) (q (w 0x37c077801c898f 0x27864218840899f 0x16443808719106a 0x724f1c6e50da6) (w 0x132a4f2c101020e 0x1dc24f3c0fb072e 0x190c48d47719026 0x6a446749e99246)))) (q (q (q (w 0x90a4f5c99f1276 0x17c219dc33b0686 0x146c48a43438b8a 0x210c41149ed9226) (w 0x3cc26449ef9082 0x1f5c42187ca93e3 0x27d641987bc93e7 0x2312405c8131015)) (q (w 0x23fa4fbc1b90346 0x1faa4fcc8fb0a32 0x27f642089fb9086 0x13a426989f30969) (w 0x1a4a4ffc4950d62 0x16da40dc74b1036 0x146c4bd4a0189de 0x14644b34a0392d6))) (q (q (w 0x2622501ca030a3a 0x25a2502c96b0a2a 0x281650285130a3a 0x281e40288190fb9) (w 0x1f32504c68f0bb1 0x28363f68a0b9072 0x283e495851b1259 0x1f5a508c6230bc1)) (q (w 0x284e26989fb93f6 0xf2c50ac1ff0bf5 0x221c440887d10e6 0x1fc63f987f0942f) (w 0x21f4439861d142d 0x20a43e74a17910e 0x286634587148f9f 0x24c250dc3910989))))) (q (q (q (q (w 0x231250ec92b0a3a 0x27c250fc8bf0a3a 0x269c12149f18d92 0x27fa510c1d503ba) (w 0x1bc417849ff8d9e 0x289630189969447 0x224225bc6b1096d 0x7541214a27835a)) (q (w 0x225c07988a09453 0x28b614782429457 0x23c2517c391098d 0x244a518c8fb01e6) (w 0x261a519c96701e6 0x1f0a51ac92501e6 0x8d420a877f0fd2 0x18cc32f8242946f))) (q (q (w 0x39c15782c88cbf 0x28ee0ea82c49473 0x12c625886810971 0x1e0611a87410f01) (w 0x245251ec49f0991 0x28ae51580eb01da 0x1b2451fc2ab0591 0x101c21e84089483)) (q (w 0x291612a82429487 0x1f423c5c8390f15 0x16e23e8c7fd1032 0xc841644a47941a) (w 0x292e1a382429493 0x1f4a25cca470971 0x15144464a478fe6 0x25ec0dc892c949b)))) (q (q (q (w 0x294614e8226949f 0x294e0d781ad1261 0x29560d7819b1189 0x209252bc829104d) (w 0x210c3ff4a599416 0x1dfe3bf82348fff 0x296e30e82010449 0x89a52eca590dc1)) (q (w 0x7541134a5f8526 0x273c26b4a61851e 0x1fac3a587d71082 0x72420c4ef0b6e) (w 0x43c08288bd917a 0x27944614a638216 0x29224f2ca631292 0x72524c2ab0d86))) (q (q (w 0x2102531c10d0206 0x13bc26a48418afa 0x299e14e822494cb 0x25945314a698c4a) (w 0x29b6414883a94d7 0x28ba537c54b0e01 0x18e433d4a718aca 0x29d6341870094e7)) (q (w 0x179a53bc0e90269 0x1bdc3544a79872a 0xe44242840a94f7 0x29f60c2886e8723) (w 0x194c20a89f5101d 0x29fe41487da93eb 0x2a0e2698a81908e 0x1ed63f788290f69)))))) (q (q (q (q (q (w 0x1df4542c8210e71 0xc7c1214a87801e 0x2a143df4a89861e 0x1c02542c415001e) (w 0x1c02545c743106e 0x2a3e2dc8a8d93b6 0x1efa514ca290595 0x1a242eb4a919042)) (q (w 0x2a562be84d29527 0x1c41134a978da6 0x192632485e09533 0x2a6e38782f306b5) (w 0x90a54ec2f30591 0x1c62188c3110646 0x1d0439f432393fa 0x1d0633882268e7f))) (q (q (w 0x1fe4257868f0ba9 0x21ba3fcc7430f9a 0xac43544a9f823a 0x1fcc3ef4aa18dee) (w 0x2a8e0718a488fbf 0x2922552c11310dd 0xd644e44aa781ea 0x20d442385b30e02)) (q (w 0x1f6c3a587450fd6 0x125436984d30fae 0xd662a286b70dca 0x1af42a380d30965) (w 0x1f6e37287008e97 0x16ca554c9db0b71 0xe0c4954a139426 0x28342d94aab9266)))) (q (q (q (w 0x2a3654685b2955b 0x90a557c9fb0b65 0x1fcc3dc4ab18dea 0x1d763a4875c8f73) (w 0x225a3f9c383095d 0x1f3c41d4ab38196 0x1c0434584b28f9f 0x1d1c41d87d3156b)) (q (w 0x1d163c6878f0e8a 0x1ce639d8739001d 0x2a5239dc6b70e89 0x125436984b313e6) (w 0x12962528a7a8e8b 0x1d1e48983831235 0xea23c6c4350df9 0xaac163478f806e))) (q (q (w 0x29ee15589208fa7 0x90a3a4c7490eed 0xca438b477783f6 0x2a1e5438234952b) (w 0x8d255bc1e30fa5 0x1f3c259477d8efa 0x12cc34586fc9573 0x2aee35b87cb106a)) (q (w 0x90a3dfc7bf0829 0x72c1624abd8612 0xc341214abf8bb2 0x24e444c8ac1863a) (w 0x1a841768a289587 0x1a2c3804a298c6e 0x1f3441b84af158b 0x1a3c55f47438e86))))) (q (q (q (q (w 0x16840a08534906f 0xcc16441418de6 0x2b1e12c82c8957f 0x2aca3dbc8190f6d) (w 0x192c2f14ab3819e 0x6540c488989593 0x1d6e505875a9597 0x16ca566c33f06d1)) (q (w 0x6242d94acf8a8e 0xd662be835895a3 0x12ca558c6371561 0x2abc54b475b8eb6) (w 0xe842f34aaf8afa 0x2b5601b801c95a7 0x16da56bc34f0e41 0x131a56cc4d513f6))) (q (q (w 0x15f44854adb8742 0xacc3544add91fa 0x23ca570c4a315bf 0x151c3a24ae383fe) (w 0x22d23a2c0d30d7a 0x9c0b04ae5830a 0xc0c0bd8a8c95cf 0x4244604ae98d72)) (q (w 0x2bb608488c295d7 0x29a577ca7f09a5 0x20409a4af184ea 0x2bd6181889895e7) (w 0xb2455ec3131579 0x2be612c832495ef 0x2bee35480bf0951 0x1c6257ec49f0995)))) (q (q (q (w 0x1c0257fc5910662 0x9d404d47cf8f9e 0x2c0e12a81e89603 0x109c31a895d15f5) (w 0x5d40574afb8c6e 0xecc2c884d4960b 0x1a3c2f84b0789ea 0x2d407f4b0989b2)) (q (w 0x2c3615582d29617 0x28da587c5510965 0xd4a588c1390276 0x17ea589c2370472) (w 0x1a6c1694b158b92 0x2c5e33082428d37 0x1bfc58cca6d0ff5 0x2c762cc84e09637))) (q (q (w 0x12ca55fcabf0fa5 0x2af258fc9cb13e6 0x90a590c317136e 0x81a185c30b0632) (w 0x1d6c0934b23809e 0x2ae655c87008eb7 0xb1a592c6e50aa2 0x2c9e11c82ad03d2)) (q (w 0x28da594c25b02c1 0x17d2328c64f0ca2 0x122c2054b2b8d1e 0x2cbe01b81e8965b) (w 0x17e2598c7b307d1 0x27cc26c4b338b92 0x4d401582ca966b 0x20a43fd4b3781de))))))) (q (q (q (q (q (q (w 0x201640c88048ff7 0x228a59cc111122d 0x4341034b3b8222 0x29da59ec2d304de) (w 0x2445884b3f80ee 0x23c0488a869683 0x5a40b58139026e 0xeb42ff408f82ee)) (q (w 0x164446740918c9a 0x1ff209bc993137a 0x14dc26341399032 0xb241748af88ffb) (w 0x80c16948198596 0x1c045368826950f 0x1ab437288278dc2 0x2be64eb882294db))) (q (q (w 0x13cc1d986e109aa 0x13a42a88a6c9687 0x2fc56a4b458d96 0x1b8256ac4c9098e) (w 0x2be426b49ef93de 0x13a424a8af98dc2 0x4fe09f82f0968f 0x27225a4c34105a5)) (q (w 0x17625a5c6cb13de 0xac1624b4d86fa 0x1cd443b4b4f8052 0x12ca5a9c2e116a3) (w 0x25ba52cc6e114b2 0x26125aac6110c16 0x29125abc6ad0d62 0x12c2fd4a4584e2)))) (q (q (q (w 0x2d6e4a48a6296b3 0x1b3c5a34b5d8222 0x2d7e07984ca968f 0xb1a5b0c591168d) (w 0xb2a5b1c6970d4a 0x2d7a5b2c6970d4a 0x3a5b3c6c9093e 0x214588473f8e7e)) (q (w 0x2160bb815102a6 0x2c462e486130bf5 0x29125b4c06307d9 0x2d844c84b6b8672) (w 0x2db60848111119a 0x44409b8b471325 0x1b4c57f41378212 0x2dc619889e296df))) (q (q (w 0x7a2525c34d1495 0x15443804b738056 0x1b1c0f282ca96eb 0x9de13b82d296ef) (w 0x2c3a5bcc5c50be5 0x1ac424a84e914ba 0x2b1e56382ca96f7 0x2b525bec8250dc1)) (q (w 0x1b2459b82cb0b7a 0x183c3578b47125a 0x24bc5bb85911266 0x44453188b9099e) (w 0x24a41558109021a 0x2b56397893a899f 0x24f25bdc6cf16f5 0xb742678b7f8e52))))) (q (q (q (q (w 0xbb435444cf8e6a 0x2e0e2de81349703 0xd6c3d0c7a30f41 0x2d8445c4b859096) (w 0x24bc30886b10212 0x287428c892d0a26 0x2e1e39a84cf0b56 0x2b0c162802f02c1)) (q (w 0xb3c52582d30406 0x15441d98899126a 0x1f5c25784d90a6e 0x208c41c88430f9a) (w 0x2ddc55586e1104a 0x138c096813114c6 0x184449482ab0a3a 0x125435885ab143a))) (q (q (w 0x24bc3678519125a 0x24f4392893b0a26 0x1cd42678939170e 0x1f362e285f4899f) (w 0x2a0426b47d78766 0x1b942c88aff1087 0xb742674a638da6 0x1f5e36a87d6899f)) (q (w 0x7a2267c4cf16a5 0xb2c2658b53872a 0x122c30c8408970f 0x2e2e02782d29713) (w 0x133a401c8291005 0x125458744cf85ba 0x2d1a414c6ad09d2 0x157c2644b478d62)))) (q (q (q (w 0x2d2e3568b4a971b 0xb745c7c7351219 0x2c3a267c4cf05ae 0x17da5c8c6bd01a6) (w 0x125458f4b938b92 0x1ece3d983ea963f 0x134a5cac02d0995 0x16445774b978766)) (q (w 0x2e1457f4aef908e 0x2e6636983310dca 0x21d23b0c7a30ec1 0x2e225cdc2d705c2) (w 0x1b9457f4b89879e 0x105454887a695ff 0x2cbc16547a7871a 0x2cbe2c889c89523))) (q (q (w 0x2e76017825b03d1 0x198a026c04d1601 0xddc1ed46638c66 0xf5e1bb83d687b7) (w 0xf522e5c37b0b95 0xdd41d143d586ee 0x12a61bc84a88747 0x136a1d5c3750755)) (q (w 0xdd41d244db86ea 0xe9e1ba83a6874b 0xf621d4c3750751 0xdd43c743d986ee) (w 0x2c062878b668f1f 0x19024eac0eb13a9 0x7140f946418c52 0x7d60e281f483e7)))))) (q (q (q (q (q (w 0xe3a154c1c70551 0xdb41c6438f86da 0xefe1b783be871b 0xf021e1c36f0785) (w 0x70c0e843c186de 0x1956315865483a3 0x194a1c5c36d0715 0x18b42e346538c56)) (q (w 0x74e0e181d28b8f 0x29e252dc06d14b5 0x1afc5644a798d8a 0x2b4e3628ad29593) (w 0x1f5a5afc6c916bd 0x1b544e047d78c0a 0x2d9e36587189383 0x2bfa587c6b7161d))) (q (q (w 0x1b2c5364aff8da6 0x2cbe3698b2e94db 0x28a21acc4e506b1 0x1ac45b04a298d2a) (w 0x277e35a89de96c3 0x2ba2420c6cf1081 0x1b545a14ae98a96 0x2db63588b6c9687)) (q (w 0x4da328c62b0ca1 0x1cf400741378d62 0x1cf63bc8234801f 0xaa211ac77b0469) (w 0x1e1c15447798f0a 0xaa63c482a88ef7 0x10523c2c7bb0829 0x1f0420a47878f7a)))) (q (q (q (w 0x1eee3e184148f13 0x14aa20ac7c50829 0x1f8c29547bd8fc2 0x171e3fb85c68a57) (w 0x1a4a3e0c81d0d25 0x20e43de4693903e 0x1f0641c87c08f7b 0x1d3a3afc7a30ebd)) (q (w 0x20c43d5474f8f46 0x1cf6418873c8f47 0x1e523c2c8310f09 0x20cc11a47959066) (w 0x1e1e4198786846b 0x1d9a3a9c8210ea5 0x20843b747679042 0x1eae41087ae8edf))) (q (q (w 0x1da22e3c8210b8d 0x204c3d847699026 0x1e2640987888f5f 0x1f223abc7e90ead) (w 0x1fa400747b18fd2 0x1eee3f487ba801f 0x1db23a6c79f0e99 0x1e7c3ba476d8f3e)) (q (w 0x1d663cf87588eeb 0x1d923ccc79f0f31 0x1e7c15447658f3e 0x1e7e4ae801c8553) (w 0x7220fc41f0039 0xdd400e437986f2 0x1f0e46d801c86eb 0x723e2c95b0039))))) (q (q (q (q (w 0xddc00e436b86d6 0xdee1bd801c86ef 0x7220cc4190039 0x23dc00e4425884a) (w 0x1f864a8801c8f93 0x723f1c9410039 0x24a400e47e9928a 0x204e4b0801c8fef)) (q (w 0x7240ec9650039 0x255400e481f9292 0x20c643d801c9043 0x72419c94d0039) (w 0x216c00e48399222 0x7644e801c90b7 0x10a200dc01b0851 0x642144015802a))) (q (q (w 0x10a60e485c68033 0x2d0a2e3c4e50e89 0x40c3fb47458c12 0x18e42f4487b821a) (w 0x132c29b86a30e0e 0xde22f4c6c5098e 0x132426384a3072e 0x25b244ec6c10abe)) (q (w 0x102a46dc6110c1e 0x122c47bc61f072a 0xb2c5638b729223 0x25064e885d69253) (w 0x187c24583990815 0x4340818374928b 0x88c12a81ec9293 0x2536100861d14b6)))) (q (q (q (w 0x2b1c192c3250591 0xb2a4a8c6a10dea 0x10224aac1dd055e 0x259a4adc48b0c4a) (w 0x25f24aec4e909e6 0x24724b0c6b10d5e 0x1ce24b2c9130766 0x135c26a849d076a)) (q (w 0x25241bb84069687 0xb2a5b9c103021a 0x2e861558b9f83b6 0x18344d54ba38d86) (w 0x183445f4ba592ee 0x18344b34ba7918e 0x13a44e54ba992fa 0x1a544a84bab8d9e))) (q (q (w 0xbec17f889692a3 0x1ab435789a8975b 0x2ec62518374975f 0x2ece35786b31235) (w 0x2ed6489860d1235 0x88c16983471489 0x195c30d85eb044a 0x2d040b54a4583fe)) (q (w 0x24e0b5809302d2 0x4340b4c1030f91 0x43408188389683 0x2ee60ff85f8976f) (w 0x18842e48bbb8cae 0x2efe1be84cc977b 0x2c9c1568033058d 0x2f063d2838a964f)))))))) (q (q (q (q (q (q (q (w 0x2f0e1628b9d02c1 0x126624c84971509 0x12e62a380cb0971 0x12c425780c1106d) (w 0x20de50589d10d76 0x2a161568b270591 0xa5614a82890485 0x1fa2593c32906d1)) (q (w 0x15e42d94bc581c6 0x2f26156813e978f 0x23425e5c5770b65 0x2f1a5e6c33f0682) (w 0x273c2594bc78a72 0x1fb43f58a0b13c2 0x173c40d4bcf8b66 0x2f2e29e8bca97a3))) (q (q (w 0x2f4e07380fb06d5 0x132250dc5631435 0x6c3fb4bd581f6 0x2ba5ebc0150032) (w 0xccc38c4bd98112 0x7242eb88e497b7 0x47445c4bdd8386 0x2f8608f881c97bf)) (q (w 0xc1a5f1c5450b71 0x18bc37e4be58f26 0x3e428684c897cf 0x2fae374870097d3) (w 0x1b244f34bed85f2 0xdc41b684ae93cf 0x2fc63c287c697df 0xf2c2704bf388f2)))) (q (q (q (w 0xe2c39f87a897eb 0x175a3d4c36d004a 0x45c4094bf78c5a 0xb9c3e04bf9823e) (w 0x2f9e3148be685cf 0x1c1a5fdc5c50f81 0xe1c3fc4bfd8492 0xbd45f547f98c76)) (q (w 0x4e609c882a85eb 0x20ae18b8315115d 0x2fae3618317147d 0x1efa5ffc5c50ba9) (w 0xc5c3e94c0188de 0x18ac38a4c038d86 0x1cc449e4c058c5e 0x1ea2604c723180f))) (q (q (w 0x1cac4de47a9895a 0x2612605cc091276 0xf2c2fb4c0d8d92 0x304624f84cc981f) (w 0x1f32609c48d0809 0x1941f547cd8d9a 0x16dc2288714982b 0x18a45fb4c178b02)) (q (w 0x18f412486fe97ef 0x1b2424f8be88493 0x306601b837497d3 0x92260dc47707d9) (w 0x2ff2124c63d1526 0x195c3904a938496 0x30763668b7897fb 0x204a606c6c31819))))) (q (q (q (q (w 0x1ee44164c1f81f6 0x308e32b85fc9843 0x309624f80f90999 0x194a5ebc93917ad) (w 0xa8443548119022 0x18a431685d4984f 0x132c221856e9853 0x26424180aa9857)) (q (w 0x2a563268a94985b 0x120c32c83d108d5 0xdda235c5a30132 0x10bc4e64c2f8036) (w 0x20343204c318856 0x205c3294c338f76 0x186432b85f8986b 0x196c10185f8986f))) (q (q (w 0x5400c881e9873 0x1c8261dc9910036 0x27643ed4c3d8d3a 0x31062218160987f) (w 0x39c5c3cac7170d 0x310e4f386c9055e 0x1c6e38e86830e35 0xfa238ec6f10e1d)) (q (w 0x3e451f4385870a 0x1752622c6c9062a 0x18ec21586fd1632 0x127c5fa4b198d6a) (w 0xbb45424bf58a1a 0x132c22183a6988f 0x4c0738c498992 0x12bc2e886fc9897)))) (q (q (q (w 0x81a626ca0b13b2 0x16144de4c4f823e 0x196c2fe4c51919e 0x31563728a8c98a7) (w 0x15dc3df4c578b0a 0x32c5e74c598b02 0x15142d94bcf8a8e 0xa5c145824298b7)) (q (w 0x20dc179874298bb 0x3e407d801c98bf 0xf141e68c2e98c3 0x318e24f89e6985f) (w 0x290e52183ab080d 0x172a630c0e718c1 0xb420045cb8c6a 0x39c2654c658812))) (q (q (w 0x283650684b298cf 0x278438b4c698b66 0x31b63f885b298d7 0x31be2d989fd0e29) (w 0x1c521d5c3ab0805 0xd2c5434c718dca 0x3e456082c898e7 0x306e0308c1a98eb)) (q (w 0x1ad41c0863b0ba9 0x31de5f789428703 0x273263cc045077d 0x282c35a863b070e) (w 0x11342f849cd93b2 0x203c32a4c7b88a2 0xdb41f3893e98fb 0x1ad462f4c7f86de)))))) (q (q (q (q (q (w 0x2b401380aa98bf 0x32062c185b68157 0x742641c1f705a5 0x76c1134c85849e) (w 0x195c30c85f6990f 0x2eee30d8bba9913 0x322e1c480cd0961 0x17ca646c6b1163d)) (q (w 0x1b8c34487210c9a 0x208c4ec87ff0e02 0x323e36686e1104a 0x209e343868b104d) (w 0x1fbc3418a570dc1 0xdda648c5b3151a 0x15742ab80b5002a 0x324e02884c50996))) (q (q (w 0x14423184df07a9 0x15c420d856c992b 0x15c63f8882c8adb 0x279c5c34c978b66) (w 0x32660758a48970f 0x326e0c984770b6d 0xf6a567c4fb159d 0x125452c446388c6)) (q (w 0x2cdc5a04a5989d2 0xb5447882ab0d86 0x327439988f2993b 0x327e59f8b40993b) (w 0x328603b80ef0269 0x2d02651c8f11682 0x329628e813500ee 0x2c7a651c51d1945)))) (q (q (q (w 0x23ec2c8855109d2 0x2d0408880f111fa 0x242c36586ad0182 0x23cc64f88950e5a) (w 0x22d428e8ca305aa 0x32744844ca3994a 0x3276084851d1946 0xcc4651c7291215)) (q (w 0x23f44f18ca2994b 0xbfc2a88ca50222 0x1b0c364890911f6 0x22540dc88f30d56) (w 0x32960d288b5035e 0x131c4858b6111f5 0x102c30085bd0e52 0xb2c01b88fd0916))) (q (q (w 0x4a45a08111025e 0xaac28e81a5116a 0x23cc16a88f1194a 0x1b8264ecc9d0372) (w 0x44447e4ca58c12 0x1b8441e8a74994f 0x12bc53ac825148e 0x13fc413838318be)) (q (w 0x282c53a4ca98d6e 0x32ae5bb8b4094eb 0x240453a8b0f0182 0x154435b88271952) (w 0x32aa587c2ab09fe 0x2b1c5484ca98556 0x2c3c47d86c9098e 0x4a465489010c1a))))) (q (q (q (q (w 0x16fc16a88f10556 0x225447982ff0b7a 0x327447c81af0372 0x4d22dec72f1212) (w 0x23ec51886c91252 0x2d8465145bf91e2 0x23e4306811111fa 0x2c3e08488b49523)) (q (w 0x23c415585bf1522 0xecc48145bf9202 0xd3416984d90406 0x2bfc4858bc31582) (w 0x30444a8109116a 0x278425a85370aa2 0x208c5058c5f13ae 0x1b3c24a86e1104a))) (q (q (w 0x144c4fc88fd0706 0x240430685bf09c6 0x1ab447c85ab120e 0x2d022dfc8f10556) (w 0x23c42df8ca901de 0x1cbc4848c9d05aa 0x13fc37045bd8b7a 0x16f439a88f28b7f)) (q (w 0x27e60788b408b7b 0x2d62548c38307d1 0xdf45af4b598092 0x328e0158ad2993b) (w 0x2402655c5c916b1 0x1b04362890913be 0x124c24d84cb0f7e 0x2d0c26b83af0d16)))) (q (q (q (w 0x16c43f589d714ca 0x15fc23b81830a6e 0x13bc47c8853098e 0x1bc01688b50d9e) (w 0x42447e801f00ee 0x23d446981111682 0x4d42de88ff120a 0xecc26a49f993f2)) (q (w 0x16d2657c9d7195b 0x15fc58745b593b6 0x444658c8fd13b7 0x32d634584d69967) (w 0x32de2d989fb09ad 0x324265cc9d709ad 0x32ee359854b0606 0x32f62c286e515d1))) (q (q (w 0x44465e84ef11f9 0x1b945458844997f 0x2a2e2a583031392 0x242a660c5710dc1) (w 0x1cc4484872b197e 0x6b40d18895116a 0x23fc4fc82d511e6 0x1a2c57449f98b7a)) (q (w 0x68c44a88b51722 0x1a2c5464cbf835a 0x282c35e8b910606 0x2e462a285b30fda) (w 0x134c25783e10dc1 0x44447e84950d9e 0x2e4444a8c9f11f2 0x282c4eb8a57197e))))))) (q (q (q (q (q (q (w 0x16cc3f687eb0fde 0x32cc2a284fb0d7a 0x27e447d85bd11fe 0x1af6398890887c3) (w 0x1bc09a43e187c2 0x225442980e913f3 0x42445a817b0306 0xf845c8c1751682)) (q (w 0x32da1f0c5bd11fe 0xb544794c9f8da6 0x1ac1bc43e187c2 0x1b3c2bf8cb69967) (w 0x2e4447e88b5092a 0x32fe27d81110212 0x23fc52489090a8a 0x23c407588fb0b7a))) (q (q (w 0x151c65f4cc387c2 0x16f447d88ff112a 0x33045674cbf9986 0x23f42bf8baa9983) (w 0x330e083810f116a 0x331647c86091205 0x13bc2498537196d 0x33260798a3e998f)) (q (w 0x2d7c26386cf198d 0x22d401b88fd0afe 0x4245c88b410222 0x16f447f82ab0596) (w 0x23c465f86c901e6 0x11c09a43e187c2 0x276e4ed88fe9723 0xe5c5a94cbf8b7a)))) (q (q (q (w 0x331e32b85f696a7 0xf8428a8cbf11f9 0x1af43728c4c997f 0x1ac4395890b168e) (w 0x125436784d70fb2 0x4245724c4d9202 0x138c2de88ff196e 0x1b3c28d88fb092a)) (q (w 0x2b961f0851511fa 0x794665cb650bcd 0x2d1c3008c4d0d8e 0x1f6450584af06fa) (w 0x125435886cf09ae 0x138c65f8ae511e6 0x145447e851b11f6 0x292444a4ae587c2))) (q (q (w 0x31362a285471212 0x23ec2de88ff15ca 0x23ea572c3e10a36 0x23fc1f0851b189a) (w 0x11b42024c4d8b7a 0x12bc2d7860106fa 0x15fc50587eb168e 0x330c45a87d913ae)) (q (w 0x1ac4035810700a2 0x2aa43834cbf892a 0x330e56381e89553 0x23ec2718cbf02d1) (w 0xf8428a88fd0a36 0x313457285bd11fe 0x23f20b4c3e1025a 0x26a4edc51513b6))))) (q (q (q (q (w 0x2bc202828908ce 0x2241be846d0152 0x225442984af0b5e 0x18040c18a0b0fd6) (w 0x22d43ec89d701a6 0x135c6468cb7168e 0x32fc5a080770212 0x23ec24a86b109c6)) (q (w 0x145447e86cf0a36 0x282c3a5428991e2 0x6b42d988950fda 0x23fc4ed828902ea) (w 0x145447e849509c6 0xa26478851b11f6 0x23cc14485450d79 0x23ec0b488f105aa))) (q (q (w 0xf842de88ff0a36 0xa2625084cc82d3 0x295c37086cf194d 0x16ba233c6ad0fde) (w 0x1b3c2bf86e10ae2 0x276e36482c88d7b 0x2a2c4788a311481 0x2906255832906ba)) (q (w 0xbcc546817b161d 0x1ab42a58a4106d2 0x2424395890b0dca 0x214c15081b50e62) (w 0x2f645a04a4188ee 0x290444a8ae58266 0x11dc42981b50542 0x2ca2520c4e308da)))) (q (q (q (w 0x191c2d785e30a6e 0x240c3f886c50b92 0x183430488491202 0x2d2c4e482430c02) (w 0xca419e833906ba 0x242c3988909120e 0x204438a4b0f8e56 0xcd44eb89e11686)) (q (w 0x2b6442087eb075e 0xb4a420c6cf0b6e 0x19ac13a8b298bd6 0x2b94053830b0cea) (w 0x214c150808906d2 0x7c45a88410306 0x17b40998b410212 0x138c47a88d3120e))) (q (q (w 0x2424395890b0dca 0x240a420c1ad0e62 0x3b458788410e8a 0x242435684e3035a) (w 0x21063678a410e62 0x1b144788a31147d 0x1c0448082f30606 0x1fb423389d90c1a)) (q (w 0x210444a854b0b5e 0x242c35686e51482 0x138c398872b1212 0x147c25588fd0d9e) (w 0x23fc1f0816911f2 0x2cac4e044678b7a 0x290635687449083 0x2b72233c11108cd)))))) (q (q (q (q (q (w 0x242a572c7110222 0x23fc2338ae50e56 0x78c2f144678b7a 0x10343294ae58c8e) (w 0x2afc5a0440d8c82 0xb5447882ab0d86 0x1762587c46711e6 0x282c4e884b50576)) (q (w 0x1aec3f94c4d8d76 0x16f4255851e8fe7 0x3236268816907c2 0x183465fc8230dc1) (w 0x135c48089d70d5e 0x23c45188cb11952 0x23fc64682d50d9e 0x23e41f084e30b7a))) (q (q (w 0x134423388f302d2 0x325e64b86e0991b 0x2404266860d0a6e 0xb2c5a08ca9006e) (w 0x22540c78b418556 0x23c451883211962 0x125447d86c105aa 0x323434386810926)) (q (w 0x138c2de88ff09a2 0x23cc0b488f907c2 0x28c66538b0f08ce 0x32e2587c5c90bc5) (w 0x1b845a088230926 0x1b3c36481850c1a 0x147c65888b51202 0x4440848ca911fa)))) (q (q (q (w 0x23e427188ff025a 0xf8435682d511e2 0x23cc518890902d2 0x27220b4c5bd08ce) (w 0x13f462d43e18da6 0x9de13c827688cf 0x9e60b482df10e5 0x23c2518c2ab1715)) (q (w 0x5a443982d9188a 0x9e439588f29683 0x23ec5a0889498b7 0x16ca5a0c5450a96) (w 0x1cc447943238646 0x5fc6364c8d84f2 0xcfc4e488b51092 0xa844294c6d8652))) (q (q (w 0x329e0ba819306d2 0x31b442487f10b66 0x1b2c64689091682 0x23cc62d890b0a0e) (w 0x32a60b4887304f2 0x24245a08c6d194d 0x242c28386cb191a 0x21cc13c88f318b6)) (q (w 0x180c3294ca782d2 0x11c623a84710c82 0x2a1425c86c911f5 0x5a443985cd0ba2) (w 0x3040b3814e88eb 0x1b1c21d8a3f0146 0x11c423a89010c82 0x241c1508c5d10a6))))) (q (q (q (q (w 0x21cc16c88f10a0e 0x1032051c26d02d2 0x123447c860d0c12 0x28c1b4867b037a) (w 0x18040b181490502 0x20243708337060e 0x1e0c3cd880f0f26 0x1cf43af874f14ae)) (q (w 0xb943fa87ef046a 0x2a342d9863904a6 0x9b43268ca713ba 0x31b465489c90e2a) (w 0x242437286ad1682 0x16ac48288d3191a 0x141c16c827911e6 0x21cc62d890b0d96))) (q (q (w 0x62454640a382d2 0x225437286ad1682 0xbcc18b83151212 0xb6428388f10146) (w 0x9e4479816910e6 0x17c2051cc5b1216 0x13520a7c4d5140e 0x13120b3c8070fbe)) (q (w 0xb7c4794279893e 0x10360b488730503 0x2b742c2811d1169 0x1034395843b9216) (w 0x142c51e40a38146 0x275c3ff8b08881b 0x11d6137820688e3 0x138225ccb6b0fa5)))) (q (q (q (w 0x1cd447f478380a2 0x275c26c40a38146 0x1fd607a8b768f27 0x28e43980a30501) (w 0xe0c258416982d2 0x5c40ad428189f2 0x126c65b415b82da 0x252a0b6c53b0aea)) (q (w 0x2fac4af85450e6a 0x282c63b84b50182 0x140435884ab0fb2 0xb7c493836d06e2) (w 0x119a0b8c2d9121e 0x22ec3f6817f0b0a 0x251c257811d1416 0x258c4a58a970a8a))) (q (q (w 0x1ac40b8872b0e6a 0xdb41b8836f0a02 0x1aa20b8c73112be 0xd426448078b92) (w 0x1d453b4a07898a 0x89414d8858947b 0x2fba542c05500c2 0x306254bc5450d6e)) (q (w 0x2b7616282c9055e 0x151c2584b09899a 0x63c2d94b418196 0x2dae272857d0a8e) (w 0x316e35b855117dd 0x31b62bf817b196d 0x323607b8397098d 0x17da653c0771289))))))))) (q (q (q (q (q (q (q (q (w 0x7741624ca9878e 0x250c517893e9963 0x28be27184e909e6 0x17e2610cc2107d1) (w 0x541b54ccd841a 0x1b1c4aa4ccf8036 0x334e09c85d899a3 0x31da66ac25d03cd)) (q (w 0x226c27d8cd78a8e 0x250c0dc81ad1296 0x334e66986e099b3 0x254a66dc3950995) (w 0x1b045c64cdd8f9a 0x2d0627e8b40971b 0x337e26484430995 0x16ca615cc2b0991))) (q (q (w 0x133c47a4ce1830a 0x1a4e3ef869299c7 0x178227cc4f9152d 0x1a41124ce5872a) (w 0x33a64ff894299cf 0x131c353870b0591 0x33ae28d80f316be 0x286a66dc6c519b5)) (q (w 0x5c44a14a1b8d82 0x33be19d836899db 0x16ca678c47f0815 0xb644874cf382fe) (w 0xf4c1008b1099eb 0x3040798ce899ef 0x33e618a8cb099d3 0x131a67dc4b51285)))) (q (q (q (w 0x132267ec0f3072a 0x646674cff8946 0x128c66d4ccf92b2 0xdbc61086e09a03) (w 0xf2c2fe4c2186da 0x3416070836a9a07 0x155c2508a070992 0x34265058c5a9a0f)) (q (w 0x1782682c0f11a09 0x1002685c3950b92 0xf1423f861f072a 0x1a403a836a9a1b) (w 0x34462bf85b29a1f 0x33f2689c57f1425 0x29742574cfd8a36 0x335e66b89429a2b))) (q (q (w 0x33ea13cc39504f1 0x1a8c2f04cfb81e6 0x1b1c06f89549a2f 0x179c66a85e092ab) (w 0x102a66ac6990d46 0x13cc4a5893f08fa 0x42445d447d89de 0x33a41654d198afe)) (q (w 0x346416e88f503ba 0xb5448782ab0d8e 0x4444a3836d06de 0x1784224856e99d3) (w 0x1a8c2508beb098e 0xaac4ea8b5f01e6 0x1f645058cd70d8e 0x275468c889b09a6))))) (q (q (q (q (w 0xdc41b782ab0d8e 0x11264a58111128e 0xdc41b78b350e95 0x4444a384ef0d9e) (w 0x44468c8946966b 0xdac18d8ae699af 0x11c081853712be 0x30409a84af152e)) (q (w 0x2cd444d81ad13fe 0x282c224890f06da 0x249c66b84d30fb2 0x13bc1b786cf19d2) (w 0xdc408889471296 0xdac3518ca28893 0x4ac02381030996 0x11244a1812b8d8a))) (q (q (w 0x11dc205893e93ff 0x6d442c85b708da 0x4341b54ae782ea 0x4d407080f1166b) (w 0x11244a189ff15ce 0x335c26989d70fd6 0x252c2778ce9124e 0x251c367837106de)) (q (w 0x251449f44498222 0x88c0ff89530c12 0x1b8426785bd03be 0x13641b589d71046) (w 0xdc41b7810d0206 0x112408889470d9e 0xdc40608cfa8b7b 0x343c67149ff86da)))) (q (q (q (w 0x16f622485bd0206 0x77c573c1ff0445 0x184430488f512a6 0x250c095847c9947) (w 0x4444a385bd09d2 0x11f60708d008257 0x333c078855d145d 0x11f40868d0706d6)) (q (w 0x250c49f86c50256 0x11242de84e909e6 0x345a095c111128e 0xb245af84c70e1a) (w 0x250c48782ab01e6 0x1ab435886b312be 0x16fa095c12b0d56 0x187c09544498d62))) (q (q (w 0x3c41558b768b7b 0x1ac43598943121e 0x275c41186e10b7f 0x43408184d906d6) (w 0x1b3c2de893f09e6 0xdc41b78111128e 0x32fa095c12b0c02 0x1b3c27484d913ae)) (q (w 0xdc41b78111128e 0x184c4a945bd9286 0x28be28e893e8e1b 0x243c16a8731124d) (w 0x151c4af889b1492 0x252c4a18c77152e 0x328c49f851d0a36 0x1f645058133025a)))))) (q (q (q (q (q (w 0x4444a3837109b2 0xdac2df836f09c6 0x208c370810d0206 0x251c1b884d913ae) (w 0x16fc1b784e30222 0x2a5e086810306d6 0x16fc54b86010dc1 0x208c086810306d6)) (q (w 0x251c1b884d913ae 0x16fe1b784e30222 0x4444a386cf0256 0x2a5e32385e48257) (w 0x249a651c26b0ca9 0x33a64878cd785aa 0x33760f781ff19b9 0x33ee086810306d5))) (q (q (w 0x249c16a890f03b6 0x7fc0408a690446 0x1834307893f11ea 0x275c41186e10c02) (w 0xdbc4a98d1909a6 0x13bc35786cf06e2 0xdc41b787929a03 0x32fc27786cf0f27)) (q (w 0x1abc2778d010c06 0x4ac4a78d018d9e 0x254c0ff88f49a0f 0x2092687c6030c1e) (w 0x4444a34c4d989a 0x102a683cd071a33 0x23d42458d1b8102 0x253c306860f127e)))) (q (q (q (w 0x3476683894b0256 0x341c4a5808119c5 0x43468285bc9a3f 0x4ac4a786af026a) (w 0x335e0dc8cd69a43 0x3482691cd071296 0x1b3c68c4d2580aa 0x30842798d189a4f)) (q (w 0x1546938d1f127e 0xb5449381b91a42 0x1abc683894b1a3a 0x16f2694c12b129e) (w 0x146428e893f0c1a 0x253c3578d071296 0x349461045bd8256 0x253c35784f31a46))) (q (q (w 0x16f469486010256 0x347c66b8d209a47 0x34a43008d071296 0x348c68c45bd8b7a) (w 0x16f669385bd127e 0x35a66bc6011a39 0x31dc4af84b50aa2 0x1b2436187571286)) (q (w 0x93c0e882cb0ed6 0x27fc2ea85d90396 0x141b88a0b13a2 0x48c1b9836d001a) (w 0xaac095894f0d5e 0x1abc5be85bd121e 0x16693812b129e 0x3607986c90595))))) (q (q (q (q (w 0x2cd24ffc4e91a31 0x2d7c251800d03b6 0xaac27189ff1286 0x335a2dec5bd121e) (w 0x4ac4a7860d145e 0x12095cd071296 0x4ac683894b099e 0x142de8ce2800b)) (q (w 0x2522002cd071296 0xaac002800d006e 0x250c1cb89488257 0x251c27984e9127e) (w 0x16a22dec0050222 0xdbc66e45a98836 0x28be680894693ff 0x2cd628c850f1296))) (q (q (w 0x33a25bec0f317d5 0x4d44a581b90256 0x4444a38b351a02 0x253c016810d1a0a) (w 0x4ae00289490742 0x2cd65058cd9124d 0x16fc3ec82dd026a 0x4444a386cf09b2)) (q (w 0xd401b8ae711ea 0xdc41b78cfb005a 0x250c35885bd000a 0xb7459a4c778256) (w 0xd409a84d90fb2 0x25242df8947005a 0x141b8836f0222 0x4ac4a186b10b7a)))) (q (q (q (w 0xaac36382ca8b7f 0x16fe36685be966b 0x112266bc4d9128d 0x17d466cc7ff1046) (w 0x24fc111860903de 0xdbc0168399006e 0x4ac4a1800506e6 0x254c2df88f50d9a)) (q (w 0x31de002894918ee 0x16fc3864cdd8c42 0x16fe63b8cdd11ea 0x16fc4a78111145d) (w 0xaac36182ca8e1b 0x34c62d890f12be 0x6bc505889b096a 0xd426c81350fb2))) (q (q (w 0x25244a38c19005a 0xdbc088810d0206 0x16f4002836d06e2 0x349c09589430d62) (w 0x1c344a5851d145f 0x316e0988a2e8e1b 0xbac3ec8d091135 0xdc41b7810909b2)) (q (w 0x4c69389430b7a 0x106c1d48031006a 0x16fc38683a30886 0x257c62d80050256) (w 0x1e3c15582cb0d86 0x16fc38683a9006a 0x144c4a380050256 0x11244a14013945e))))))) (q (q (q (q (q (q (w 0x24fc3068d270256 0x31342df894f0e1a 0xdb41b88013121e 0x18344a185bd06e6) (w 0x16fc386894f127e 0xa7c42c40138256 0x27fc63f821d08ee 0x208c41687ff0f72)) (q (w 0x23d4224893f0c1a 0x349c4a185bd05ae 0x253c49f860d0f1e 0x16fc38683a9005a) (w 0x4c4a580050256 0x13e42a28a748747 0xb2c17986c312be 0xe8c48782ab058a))) (q (q (w 0x183401a80131296 0x1c3449f83a90f1e 0x1435885bf129e 0x1609589430b7a) (w 0x7fc4a986090be9 0x4e1b9836f03de 0x2b82095c6470bc5 0x30641218ccf0dee)) (q (w 0x178c2f081d90736 0x333a1d1c6c512b2 0x191c32282431542 0xf441e9865b0746) (w 0x17243628b110bf2 0x7fc30d849f12b2 0xea60ee8b348747 0x106e00282df10f1)))) (q (q (q (w 0x77427cc2e111e9 0x21e420d89271806 0x1443c8cf5000a 0x1417088788b7b) (w 0x130e26185e68b7f 0x254c1d481dd0b92 0xb643008609121e 0x1ab400288790dc2)) (q (w 0x23d436285bd12be 0x308237bc4e30b7e 0x18844a98a850c12 0x1e4c00989470746) (w 0x23d437b88230ffe 0x138c00288790b7e 0x257c356841b124e 0x1b411140138b7a))) (q (q (w 0xea40ee8bd303fa 0x21e431182d9121e 0x4c49f84f9000a 0x226a009c00510f2) (w 0x4c67643a3862a 0x106c493800510f2 0x140b888788027 0xdcc1b68cd282e3)) (q (w 0xcf457b44f98d5e 0x29a403682d317a6 0x183c687893f11ea 0x1b2415589590c1a) (w 0x2f4c08f8cd68b7b 0x208c0e589d70596 0x1b242de86e109f2 0x1abc1b8836f0556))))) (q (q (q (q (w 0x33d40b88943129e 0x21e420d89270026 0x258a009c4e3000a 0x4e00986cb0e56) (w 0x5c630e80790445 0x21e400982df124d 0x1cc2014013800a 0x5400d87e88837)) (q (w 0x2f2227cc9830032 0x2ac456083498692 0x16f614c828d0486 0x16fe06f80ef0fd1) (w 0x1bde0ee82ad058d 0x892386c2831459 0xf6a3c7c1fb050e 0x100420584650096))) (q (q (w 0x1d2c0bd8aac8f27 0x149c20a48598a8e 0x1b944ee48f58872 0x22624a7c6b70a8a) (w 0x9bc11149538642 0x9ac0f949ff844e 0x2852516c5f10bea 0x1b946374a2f8b92)) (q (w 0x6144284a858a8a 0x65453e4aa1832e 0x90c188871c94fb 0x31c06a873e8e3b) (w 0x3562a28742818f 0x5400c801b1061 0x13bc2d947439116 0xbc013821c955b)))) (q (q (q (w 0xcc014821c804f 0x9e6362827895ef 0x29be372830314dd 0x204588c51b0269) (w 0x11dc0c185b69793 0x28be30b8a2e97a7 0x59e1d981670fad 0x30862a582ff1519)) (q (w 0x1352626c1ff05a5 0x1f0a62dc5fd075a 0x2dda63bc2c9016a 0x40c3e18c7f81de) (w 0x320a667c2ab021a 0x16142d94cd3867a 0x1b541d985f499af 0x238266ec1c9038a))) (q (q (w 0x32742ec4ce38222 0x327624a88e511be 0x189436480f3170d 0x290424a88dd11be) (w 0x1f0424982ab0afa 0x1b9430086e1104a 0x71c35686cb0392 0x32744704b8799c6)) (q (w 0x2e1c47381110c26 0x20944e887c10926 0x7240e181c70dc2 0x180437286cb0d5a) (w 0x2e1c2778ce2970f 0x189426788d2970f 0x44447084f311ba 0x23825c3cb8711c6)))))) (q (q (q (q (q (w 0x2d7c46f8111092a 0x187c47285d906fa 0x1f0424989d10386 0x18045c386e1104a) (w 0x1ab436581c90dca 0x2d7c46f4c9d838e 0x70c2ec837d0706 0x333c4724ce98392)) (q (w 0x124c64e88dd19d2 0x1b8441289d10f82 0x18040e481c7170e 0x2e1e37286cb0d5a) (w 0x133464ec53714d9 0x1b2407982c905e6 0x238428a88dc99d3 0x33a446f84950706))) (q (q (w 0x333c47285d906fa 0x20944e887c10926 0x71c5c384e30dc2 0x180415581c90386) (w 0x2e1e37286cb0d5a 0x33b6170862111a5 0x237431282e111a5 0x33b447285d90706)) (q (w 0x1404370882513a2 0x1ab430081c90386 0x126c1df4cf58d96 0x17cc2fa864f0f0a) (w 0x1e9430c87a311ce 0x2f742ec863b0716 0x27443e087ff11ca 0x714412882319da)))) (q (q (q (w 0x70c0048003038e 0x180447488d90392 0xf7437286cb0d5a 0x45c08f87c28013) (w 0x13dc4708c630717 0x180400486e109c6 0x33d446f86cb0d5a 0x2e7a004cb8710e2)) (q (w 0xe2c1dfc6c901f6 0x239c66e838b91c2 0x1ffc17088d30c36 0x237428486e11046) (w 0x21c467a88df0012 0x180415586cb170e 0x292c16940098d5a 0x23ac1658ac70422))) (q (q (w 0xb7c46b47a38556 0x1f0c0fe8b49170f 0x1e8c07980e710e2 0x1b2400488ef0556) (w 0x2f761708870973f 0x292c5c54ced81e6 0xaac4758ced158e 0x40c5ee4b8b8d92)) (q (w 0x244778b8b0f86 0x2e2e46f8b9f11a6 0x235a5cfc50d18c5 0x234c3958bdd85ba) (w 0x1b2400488ef0f46 0x1e8e5c588df01f6 0x2e2e16e862511a5 0x239a631c1fd0f85))))) (q (q (q (q (w 0x2094370861b0d9a 0x23941c185d913a2 0x18040e481c3199e 0x2e2c46e84ff0d5a) (w 0xe0c2ec47a38f46 0x21c25c5c1c90386 0x1e8e3d18ced85be 0x1e8c67ac2dd11a5)) (q (w 0x31de55f8c768f47 0x23bc3d1872b11ad 0x15fc5a340098012 0x2439888ec8f47) (w 0x33741c588de99f7 0x208c4e887ff1716 0x140c36686e1104a 0x239446e88e70d5e))) (q (q (w 0xaac31086250c36 0x2e2e67a838b8c02 0x37c077810d0f85 0x2e2c46b8beb19bb) (w 0xb84438800911da 0x2e8a1c5c38b11a6 0x40c3e14b8b81de 0x234c5c58cf5821a)) (q (w 0x235c16f84cf10e2 0x23b41c588e319f6 0x15cc64740098012 0x224c4778551168e) (w 0x7dc3018ac116c2 0x13a417988e705a2 0xb14573822311da 0x76c03a8b8b11be)))) (q (q (q (w 0x238445983bf01de 0x714088810919ea 0x1abc00482ab11d6 0x88a1c5cccf11ca) (w 0x2e1a67dc1db0052 0x89416182c10972 0x33ec3e180470446 0x21c400488eb05a2)) (q (w 0x235a160c0b50716 0xa411382df053a 0xb4c02787c303b6 0x2415580b50582) (w 0x33b2004c38b10e2 0x2f463142c18716 0x90c19c82f105a6 0xb1434a81db03aa))) (q (q (w 0xaac4758abd0592 0x334c16088d70012 0x2615582c111ae 0x279a160c33d17b9) (w 0x2d8446f82c38a36 0x7142c8816711ba 0xe2e00488d30c1e 0xb0c25ccb4711bd)) (q (w 0x33d40e2816711ba 0xb04169820311ce 0x238466788e50c1e 0xaac00488d30222) (w 0x15fc39688e2838b 0xe2c47781c50587 0xb04169820311ce 0x2384155800911a6)))))))) (q (q (q (q (q (q (q (w 0x239408488b30222 0x21c45ee8cf5199e 0x2be20e2c00911a6 0xe2e36787210ae6) (w 0x1644372869309ad 0x2fac476838b11de 0x1a7c24982dd11ae 0x7240e382c1038a)) (q (w 0x42445982ab04ee 0x333c472860f0d5e 0x2384367800911a6 0xc920e2c8710222) (w 0x227436481b9035e 0x238c46e88df1942 0x138c27784f309d2 0x33d408888e1038a))) (q (q (w 0x8dc1558871021a 0x122c33d41c5847a 0x234c17081c48583 0x80c59941c58012) (w 0xb8466e8870864b 0x7160e2800911a6 0x23941708ccf10e1 0x1a4e00488d30c1e)) (q (w 0x2384364857f0971 0x4340888c771166 0x21c434982ab0212 0x2af426788e305c2) (w 0x2446982dd11ae 0x2b2004c1c511d6 0x135a0e2c48f036e 0x1a9c16544b99432)))) (q (q (q (w 0x127c2868cda8d27 0x22762e48c0e8f87 0xe92470c43507cd 0x15f438a4a19888a) (w 0x20942244b338dca 0x2d861c1860d18be 0x178c2f386450749 0x2f760fd8c52970f)) (q (w 0x33ba607c4a31885 0xc2437b4c438346 0xc0c4494c538d8e 0x71c06080ed057e) (w 0x2446a86b90386 0x146c59f8cf498bf 0x235c44981ad18c7 0x2446a82fb0606))) (q (q (w 0x33d263bc8dd11be 0x333e28d84c7072e 0x276466785370e01 0x2446a86b918be) (w 0x237c46e8c770f16 0x333e1d08cf498ef 0x333c472860d0bb1 0x1ae40e481c306fa)) (q (w 0x131c4e8800911aa 0x2992667c78b18be 0x1b844118cdd93ae 0x18343204ced89e6) (w 0x202c2bd83af19da 0x3643a887550f0a 0x333c28c88e30a96 0x1bfc38085370872))))) (q (q (q (q (w 0x70c0058003057e 0x237c47488d90456 0x48c24d89d90f16 0x235435c87c118ee) (w 0xe0e381c90012 0x2e2fc846507a9 0x7fc2e4829d19ce 0x180430488e7145e)) (q (w 0x186c11240d987ba 0x1d1447381ff053a 0x42403a88b30afe 0x2446a86b919ea) (w 0x1d409a851911c6 0x235416b88d319ea 0x6b43c58c5f0012 0xbec18188d71126))) (q (q (w 0x235463b88df0006 0xe5426640038012 0x2c50a41c38d8a 0x2416c88d48017) (w 0x3442001c00310e2 0xb5446a422b82fe 0xb6443844398012 0x1d560eb82268ea3)) (q (w 0x1b943c5c72b11dd 0xe001843911ae 0xcfc4778b2f1165 0x224a21cc3290682) (w 0x6b447188b3197a 0x2446a81b90346 0x36403a81ec9017 0x7dc46e8225043e)))) (q (q (q (w 0x23ac185831918c6 0x235c16b88d30c02 0x235416c887105aa 0x42445940d98012) (w 0x238c06c8893197a 0x134440583690e6a 0xa7416c88710dbe 0xb5446b82d711a6)) (q (w 0x10e43c5800911aa 0x2446a82d511ae 0x366001884511be 0x1b84277873511c5) (w 0x235435c82d511ae 0x36400188250012 0x36615882d28007 0x4244e582c31165))) (q (q (w 0x235c00184e90fb2 0xb0e00488d505aa 0x33d418cc1df0bc9 0xdf430085d111ca) (w 0x1e8c45944398c72 0xae438384390212 0x238c2a284b3095e 0xb0c50589d90e5a)) (q (w 0xc27484950d72 0xb5c46982d511ae 0xda2161c00911aa 0x16444594439853a) (w 0x1f043ec81091396 0x71c16188ef0dca 0x13a424a86b90392 0xe00488d50006)))))) (q (q (q (q (q (w 0x1d420e3c3ad145d 0xe00488d50006 0x235416a873111ad 0xe00188ed0012) (w 0x1fca0e4c51d15e5 0x1441ea42c38fa2 0x299404884b88f17 0x15f427782d30d4a)) (q (w 0xe36780028123 0x338a3d1c0750269 0xdc1d240038006 0x235400187508fa3) (w 0x1443c40038012 0x261b98428800b 0x9e2214c0f30b7d 0x146c23e42798a1a))) (q (q (w 0x16fe28b891088fb 0x1f323a8c6c91849 0x180c60e47cd8c06 0x21c628e8ca69017) (w 0x1e3a43cc6c917a9 0x1434686478f8c36 0x22ce31488f49127 0x2f7237bc6c70ded)) (q (w 0x1bbc4a848d38c36 0x235e3648c4a91ab 0x306a46cc54d1399 0x141464d48dd8a0a) (w 0x237e35c8a6e8a0b 0x1fe2471c0111299 0x10b458c47f98d6e 0x239e3648c7491cb)))) (q (q (q (w 0x29d2474c6cf14b1 0x1a0441348eb8d5a 0x23b63648b08904f 0x11c2477c6c919d5) (w 0x1adc61844718daa 0x91e123824891eb 0x2f3a124c6d30971 0x1ab464844b98312)) (q (w 0x253627f8b609223 0x323a048c6cf0121 0xb740b449518d5a 0x235e25188d6939b) (w 0x238a52cc6d31665 0x15343fc48e380da 0x23a635888e88ff3 0x91a47ac54d11e9))) (q (q (w 0x1ae454542478d6a 0x12e627e84b894df 0x290e20380351485 0x29d6305860f1345) (w 0x3312545c1d51805 0x127426c4af396aa 0x13d636a83b309ea 0xac494806906f1)) (q (w 0xecc2f84b098d4e 0x2efa599c5c51633 0x275c26983e70926 0x2d5641687b91046) (w 0x233a5b0c6ef0d51 0x2f3e4468bbf8212 0x2f5603481fd0445 0x2f7608781051039))))) (q (q (q (q (w 0x16e260dc60f1215 0x165260ec6e10ae2 0x13622cac7870fce 0x12ba3f3c6d50766) (w 0x2764505854d0f1a 0x27e607789f8984b 0x3cc3648cc30019 0x312e15583be9863)) (q (w 0x317e28c81b90269 0x22fc35a854b18ad 0x25d444f897712da 0x31d623b8c1c98c7) (w 0x133263bc54b14d9 0x106421283750ade 0x13c14e821c991f 0xb2c35382af191e))) (q (q (w 0x324618a83170d92 0x326e2c2857f1329 0x326c461857d11a1 0x28840fd89a2994f) (w 0x318a0fdc60d0c12 0x227c631c72b02f6 0x18045d3822503f6 0xc54184831705e6)) (q (w 0x227c63188be83f7 0x318e18a831705e6 0x22a264dc72b1935 0x228c55e87450f1e) (w 0x2442661c315115a 0x326c661817b0a96 0x29b44684cc385e6 0x330c448854b0e56)))) (q (q (q (w 0x2ebc0fd831505e6 0x323a0fdcc63062e 0xc5c364810d0206 0x330e0798c4b062a) (w 0x264c4d88c9b0e89 0x186c5d781fb119e 0x13c14e8ce718c6 0x330c2518379020e)) (q (w 0x138c62580f31922 0x4cc18b850f0a36 0x13c1b2821c83f7 0x77416586a7191e) (w 0x1b2409981fb12aa 0xc5418b8c4b01e6 0x1b245848c8e83f7 0x27ec26a4b0981e6))) (q (q (w 0x1b240fd8a3e98c7 0x7e410e41fb81e6 0x326e08188329923 0x7ec6258cc3821a) (w 0x41c080883283f7 0x8946738b08998b 0x77418a83171896 0xd8c10b81349613)) (q (w 0x2c2404088d686c7 0x7ec1b181dd044a 0x3244121436381e6 0x323c21380690e1a) (w 0xc5435382af1856 0xb2c18983170612 0x312c07986c9058a 0xde46474b0983f6))))))) (q (q (q (q (q (q (w 0x83c1b381349857 0x28fc0fd80f31612 0x29a2647c0f30d92 0x132c1ba83a700d2) (w 0xb2435382af19be 0x7ec62580f30d92 0x32466478b0903ba 0x235a57cc4ef15f1)) (q (w 0x86c0868c2b14d2 0x324418b831506c6 0x7ec58481dd191e 0x7ee07986c91896) (w 0x86e428818d1121 0x86c0bd8183109d 0xd8e3198b168437 0x140c4b44b098bfe))) (q (q (w 0x27ec4e54b1789de 0x151427289fb8b5e 0x323e0ff8b489857 0x235a648c2fd0e01) (w 0x106a667c0e719a2 0x19c1d5441b872e 0x161c38a40678022 0x164412443ab8dd6)) (q (w 0x338e2c484d699a3 0xc2c3858d146d 0x1a5c35184cc99cf 0x16dc21685b299d7) (w 0x23e001808e99db 0x1942042c0030109 0xc24c46518006 0x1cfe001873e8933)))) (q (q (q (w 0x3a39cc0030e71 0xc3bf400f8006 0x24e00180928eff 0x1df23c0c0030f01) (w 0xc39e477d8006 0x8d600182348e7b 0x28da5a1c0031685 0xc3d44a378006)) (q (w 0xe00180c68f53 0x28da063c52d0b4d 0x7f41124cef88de 0x4444c94cf580d2) (w 0x34160e786509a03 0xdda44ec6151139 0x185c2fc4d0781e2 0x2132684c5c903fe))) (q (q (w 0x204a686c87d00fe 0x11dc4344d0f8206 0x95433d4d1992ea 0x14e46344d1d84ba) (w 0x6441945398aea 0x347e4ce801b002a 0x20c2690c73f0829 0x296c1128d2380f2)) (q (w 0xac10f4d258c3a 0x2e6c0b44d27844a 0x1b2c36689b29737 0x34ae3bb85fc9a53) (w 0x17ea275c4eb1395 0x1efa4e5c20107a6 0x1c82696c57b0aea 0x13fc4bc4d2f9496))))) (q (q (q (q (w 0x33824aec95d12d2 0x146c2634ce18a8a 0x34ce1cb80f11a63 0x34d636480fb0999) (w 0x34de34e86a505e1 0x34e6369859109ad 0x241a69dc1ff0bfd 0xb5c4834d3d853a)) (q (w 0x35063078d3c9a7f 0x10742f087d10bc5 0x34f23e8c6350c62 0x18546724d3d8c22) (w 0x339631a86310d8a 0xcfc4dd8ca707c1 0x278426883290682 0x1b3c27786e11046))) (q (q (w 0x12c1ea4d438d66 0x351e2f289a69a8b 0x222a6a4c6130bf1 0x241c36482e11992) (w 0x2b743538b5e9993 0x1b240798b910592 0x18cc10c8ccc9a97 0x2ec3cf42198c6a)) (q (w 0x18dc55f82c90d52 0x133c4ce40bb8c6a 0x1efc3d583c0999b 0x3ac5bd88ac9a9b) (w 0x43c3cf4d4f8182 0x2d409a4d51820a 0x40c086879e9aa7 0x355e17089069aab)))) (q (q (q (w 0x17826acc2d91241 0x18d431883950d8a 0x357610382d29ab7 0x3572591cb2305a5) (w 0x8fc6aeca310556 0x24826afc5ed06be 0x317a69fcd5f1a7e 0x3c409a4d5f81e2)) (q (w 0x18dc24f86a89ac3 0x1b246b1c2ab0c6a 0x34fe14e8d3e9acb 0x355a53dca7b05a5) (w 0x18cc31a85f903fe 0x1d0c69f89af1acf 0x35a620e8423084e 0x30d26b5c6e50df9))) (q (q (w 0x8546ab47818f02 0x30d416c8a7a986b 0x109c3a1835f1ad2 0x1b8253dc41d0846) (w 0x332261ac6af1a82 0xd944c1873303f6 0x1acc35889b71242 0xd9653d86e10d5a)) (q (w 0x866040821915cd 0x248436382ab15f5 0x339410c890705ae 0xd943008d3d12e6) (w 0x34fc4d78c35134e 0x86626886cf14f6 0x269c69e889d12e5 0x30ec3198c3506ca)))))) (q (q (q (q (q (w 0x26bc20e8423084e 0x26ea10cc2191a7e 0x86610c86cb0e56 0x15cc2c887211375) (w 0x19dc2fb83ad09aa 0x4440848991119a 0xd7c31a86330c6e 0x275c53d8d3f135e)) (q (w 0x1e7a10cc2191046 0x5a21b2c0df01de 0x13bc4ce489d899e 0x86610c89910e6a) (w 0x86610c811114f5 0x1c3a53dc1111321 0x26dc39986c30ad6 0x18c4213841d0c6e))) (q (q (w 0x30d64e689388ad7 0x1b244c14cc98432 0x18dc24984950d52 0xe0c6a34d3d8c6a) (w 0x233269fc63106fa 0x15cc2bf8721069e 0x30c26a0c6330c6e 0x28842f14d478556)) (q (w 0x18c4120823f134e 0x18cc5dc4a218c6a 0x127c5034bb98c6a 0x2ee22afc55f0d82) (w 0x34ea6b4ccc90c36 0x288269dc6350c66 0xb5437089210d5e 0x35be16f888a9adb)))) (q (q (q (w 0x2d342664d718212 0x35ce02883da969b 0x35d610c82d51271 0x35de10c8d711271) (w 0x1c846bb87290b4d 0x109c21186330c6e 0x25cc67d81c8884f 0x6143f38d55133a)) (q (w 0xd3c15588cd1a7a 0xd6c16f81751116 0x24e413d84270652 0x26446ba89210432) (w 0x208c4eb882f0f42 0x1b3435786030dc2 0xd4a213cd69135e 0x24e4120823f1ae2))) (q (q (w 0x24842138b0d0432 0x1b1c51043539aea 0x35546b74427934e 0x26dc17f88ad138e) (w 0x248410c89390d86 0x101c4b945a785e6 0x14425d87e7097a 0x34f4354821715f6)) (q (w 0xaac51f87d30176 0x35a44d786350c6e 0xd4c17985a71322 0x180c370882313ae) (w 0x35d449084270d5e 0x2ee6b489af0d9a 0x85e12682530bad 0x2ec1a9c1111add))))) (q (q (q (w 0x25ca05dc2191272 0x13dc279888b0102 0x13fc5808982897b 0x20403a8973074e) (w 0x35bc25e8991083a 0x24e225ec2191272 0x256a2d3c21905be 0x13cc4ce89731ae6)) (q (w 0x76c6a8899109de 0x12f42d3888b0446 0x35a421184270b9a 0x25ca05dc0bb09c6) (w 0x180c30489a71ab6 0x288616a8920897b 0x2ee10c89390176 0x28da57dcb8b1aa9))) (q (q (w 0x76c1114d5184da 0xcc44664d5b80ea 0x2ee05d8cc89ae3 0x2ea420c3b31081) (w 0x358c4c140bb8cee 0x1aac35986b11242 0x222c2798a7a8cef 0x14c1ed4d638b4e)) (w 0x2644277899d12b6 0x84c2718d690846 0x358c4b980bb1992 0x169e2d3888b0222))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,218259904036963),(5,574474002033391393987513073798),(6,959366238378950809),(7,1823994134176776196),(9,1777731),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,792726454290980997),(38,113260906135695),(51,4624924243810295344893577338691719),(66,3166850113202627131669033295454382120826470417),(71,47522051017481406482645614444041871364),(72,945889561694859118068370251863),(73,389300641935232441916208542080817074249745),(81,11275534376),(85,7674638256168252850309),(93,15772033190),(99,8265145769249180598430),(106,1032479775975951629076266516540),(108,12752216230),(149,9003056068993060544676),(155,9372080980671511461973),(156,3088741),(159,75564874335441879278280861),(160,9408830389920510238877),(167,2393596711475411674350242604179526),(173,8228238736214193242252),(179,31133566520766339901628454),(180,1376296),(182,37783285731457754704044064),(184,8523301078498788278405),(225,8449599694789079015572),(226,8301827550826086908040),(227,127008962322503),(228,8301940149613870915732),(232,10773132750418941878276),(233,10773348927599370608644),(249,1324083581899038726),(250,1324114368627269638),(253,8265100717857529208985),(267,107598678058756990325727277),(268,15772164273),(269,711654512695975969),(277,106389051208817217095589913),(282,1769972931565568044),(291,114861087508177387602190381),(292,115465033918161135642280023),(315,16040476847),(316,1031445275377049801),(320,102762421346446116274118676),(324,9003002020299101733012),(330,1053948428160475281),(340,1842004136921817106),(352,8781713156156255969456),(353,107900356057288093106585673),(354,103366241058964),(359,99517413433477),(371,1032478869355459468289500487739),(373,544759509646406076895413289100),(378,14020088509750529499195),(389,1053948428361777309),(392,1139539361270186141),(396,8707908163811694420101),(401,2576168112700238546999185020272672),(402,1071984270167023791),(413,1053948428495978655),(417,108203214782563847118823494),(420,77078245219249011094184093),(425,15772344385),(428,38388006895679902000398401),(433,1148549312122667180),(434,1058445428503257222),(437,80273342496835),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,107599010100150317097787465),(450,812120101569158100485777981445),(453,5172633490888915200537181450592338),(454,11953940561512800755716),(455,11953940565911115702276),(456,8560262144832491298952),(465,869298644078583836),(466,954875284611965060),(467,1026932878649892996),(468,125906229469332),(469,14093884494345342246999),(479,959366238378991749),(480,12027736546106405347334),(481,12027736550504854511622),(490,963883583378350214),(491,1035941177416278150),(492,1035945575462789254),(493,1035945575865442438),(496,14093884498192559169598),(518,9003024538847128756372),(522,15053020595190753755202),(524,112709740839044),(525,65289853509024612403519621),(527,113809252466820),(530,120406322233476),(531,1058473467928977508),(532,815235655193903188),(540,869299194304995488),(541,1144006670839177256),(548,1693418338057363529),(561,1035950524204638342),(563,106390084249006641368006681),(565,1040449725315408017),(568,124825649627337670391423046),(570,1035925232349929606),(574,1031441426146336915),(588,262468981064678267941168398340),(594,9003029041897000100018),(596,981902380739747986),(600,12544200349672429617172),(603,12544200348022960848916),(604,314471832406347149468475039769),(606,1058473470075936871),(609,604184865318429941228973097109),(611,990910679573102740),(615,1843241),(618,1540282755513507910),(621,1103494072113733764),(629,12618104422856248696857),(634,12618036865012607426579),(636,981901280825409620),(642,12986944728737324933137),(661,126941712488478997090025498),(668,2352999701897524548000900513529876),(687,9335065929974877429893),(693,71032214191144811187372156),(694,1135030266232471708),(696,3088737),(714,2555846082366163931527589801771038),(723,15772033113),(724,9371954918370355814558),(730,14056855885013754445856),(734,77077654891907955962388625),(735,1031448024021803144),(739,38386973832974677473402909),(741,15436906723),(754,1062977070777794724),(756,63142975006437219698499025649118642236),(757,1071984270166614182),(800,1639370194458083372),(804,76473561146694288360972484),(808,314470321470415540720478142508),(809,1648378493358686254),(810,1648386740299874350),(815,140203773083820),(817,1144045712428351662),(827,15772344437),(841,1098994319703179412),(845,16443228326),(862,287233524764600933984861028383),(891,1031427681311695017),(902,1053948428160475305),(909,1720444884026638398),(910,626471413061316077540284399773),(924,1787965337157812228),(925,93394131665628081068408852),(926,1751958533056086060),(927,1842008532686258180),(928,1067480666378371208),(929,981897982155882520),(930,522474187932753993),(931,8412616116498780954676),(932,3547433),(933,102762273731957281459183645),(934,3350799),(935,3547409),(936,8117535783463230546077),(937,3252501),(938,8560081978854747472005),(939,3318037),(940,3350805),(941,2352987321590326626475598363656200),(942,3547417),(943,3547421),(944,3547423),(946,3350817),(947,3252517),(948,3285285),(950,3350821),(951,3252519),(952,3285287),(954,3350823),(955,8634116660276118233255),(956,1801471740275482642),(957,1819486138784964626),(958,1783483730447679532),(959,1819512527466643500),(960,33551602663459632861003820),(961,999917878962176135),(962,14352044320389790793794),(963,14499618272979467206722),(964,14794766178158820032578),(965,117661570236615),(966,114852565098911131373248581),(967,127005338443912),(969,591805464962424588981524570308),(970,3219773),(972,3350845),(975,129202415255684),(976,3547457),(977,7969754636150751002757),(979,2150183033198643116711202311913476),(980,28110329535436439895031814),(981,3252551),(983,3285319),(984,3318097),(985,103669226351082535891025928),(986,2892105),(987,3481929),(988,3514697),(989,14942340130748496445506),(990,126035018123768025208995866),(991,14610298737421724516418),(992,126035018231867610875183154),(993,1031442526463664276),(994,80273342496875),(996,756685010740740136),(998,1612345298226036774),(999,12581242475301330190396),(1000,9003069581441411743944),(1001,134153036538020),(1003,13208332683068834390054),(1005,14020097521899197399100),(1007,3514711),(1008,1026900988382969956),(1009,900800198816596040),(1011,12618036865563303231561),(1012,954843394345042004),(1016,3514721),(1017,102762421323925919114084425),(1018,1031423832416821381),(1019,864771401797632064),(1020,126035128849273411341033549),(1021,3449189),(1022,972894630654935133),(1023,3383655),(1025,3449191),(1026,3481959),(1027,9224471042172816867506),(1029,1612349146651205670),(1032,1783486482179801134),(1033,1134987379439861884),(1036,623995531359238162279860240532),(1037,124826092412252981700476978),(1038,1143994578694602878),(1039,963850593599782998),(1040,1035908187637710950),(1043,4612154443372075573308),(1044,12544348967910376710164),(1045,869298644079050780),(1048,684627416702812184),(1049,1008886589873487968),(1051,8458230324885248585012813404741700),(1052,810728206269186100),(1056,59489889687644719326856261173129060390),(1057,14130737436900499054674),(1068,240188780625134525140777033757),(1069,657604719426961424),(1080,1031448023216103557),(1084,8117540287063797440645),(1085,105563385004096),(1097,1031442526463713481),(1102,1843368),(1113,15053034108739421585474),(1118,711649014467035166),(1129,127006881996969),(1130,9408969986663605567636),(1131,8412688192242479177875),(1132,15385147562958430838861),(1133,125357748199465),(1134,99135754568056224505602065),(1135,14020097521897922011165),(1136,812121612837113087063264665670),(1137,8523422693281852891271),(1138,37783433336941040001228877),(1139,8634035592734449189021),(1140,468424944620576788),(1141,12581242465404114894908),(1142,66498779337639292866560134),(1143,9335011878531736445081),(1146,114860497212358231730036813),(1147,8449581680390435315848),(1160,309516445471746788331390205984),(1172,73752887527039391577047177),(1184,126034796825896133218549796),(1186,8449622214435878797445),(1188,13221699716),(1190,54708505555060685084991561),(1191,314474552895283167754157989920),(1192,42373645531031201817337116636245098534),(1193,9334917296341484306460),(1194,1031423831812808851),(1197,8302007721203017785480),(1198,117661972889689),(1200,15302557813),(1202,8486403092793753395252),(1247,116561655111769),(1248,103366958043230825345597513),(1249,1008923977160794176),(1250,123159665344601),(1251,846776247090651269),(1252,14093884498194169839678),(1253,8560329705974398263431),(1254,1376321),(1255,1720444882952806462),(1256,3416421),(1257,12618009843414641926169),(1258,9002880402216092672153),(1259,3383639),(1260,3416445),(1261,959370086871089300),(1262,2535603292888878138225496202870816),(1263,309521885785522518650746675232),(1264,3383679),(1265,314474553190408551085338230815),(1266,84121498599454),(1267,7969952822025367494789),(1268,1067452076055625780),(1269,9297884160865784561694),(1270,8006697660041149349940),(1271,1724943536254419032),(1272,8117540287063797440665),(1273,2810197),(1274,274854729019115366590001463342),(1275,869283249036984350),(1276,7969808679346279424133),(1277,292183169190877665041144520784),(1278,3137889),(1279,1044931332160127112),(1280,12986944728738264907808),(1281,977365238222061640),(1282,977365238222078024),(1283,9003002018649834406021),(1284,107598678058756989319151652),(1285,3416405),(1286,106691983639995675218427924),(1287,8006751703236677795904),(1288,73753182891143743537709225),(1289,2393564522011669832017055712854048),(1290,1044962122311188649),(1291,68309917077839401898541080),(1292,1067469673342738564),(1293,9335025395928628043977),(1294,8006751703237483102272),(1295,8006598580850152505374),(1296,15772057665),(1297,9334908288592877338778),(1298,1026943867390058592),(1299,7121168378863580069916),(1300,9261116804849248575636),(1301,689132662241525788),(1302,7261830582517546880698291272876038),(1303,127008962560169),(1304,12752167047),(1305,7379386762146062336052),(1306,9371635122109512581172),(1307,262470492037476332793191841836),(1308,1098995419684708499),(1309,846776247359185044),(1310,7969754636151019479173),(1311,134153036538004),(1312,563006584579088457),(1313,574473094970082794893888102536),(1314,1148546563343458440),(1315,3514709),(1316,139100368904340),(1317,140203437580460),(1318,9297843613625530097688),(1319,7822144650911939199040),(1320,1044941227764777096),(1321,725165861937872960),(1322,725165861937872926),(1323,3449209),(1324,14093884498193632993367),(1325,1040442026653720711),(1326,1535792351904858200),(1327,1044930232648499336),(1328,8560158544446727987336),(1329,38388006855147505152696351),(1330,1540284405183602758),(1331,1044941227764793480),(1332,905329639316308104),(1333,139648245465214),(1334,4686036001856426803260),(1335,314474553264218049226603929629),(1336,7969952819276588228756),(1337,1071984268623085677),(1338,126459138875433),(1339,7969714102104837128325),(1340,8560320698775009566884),(1341,15771836502),(1342,711652310518341665),(1343,3449175),(1344,3137879),(1345,115759001083088888255889478),(1346,2576175540340953888138649257287712),(1347,127006345150639),(1348,1139539361270243502),(1349,1139516820744937641),(1350,2535603292888472296343975930331168),(1351,2535603292888472287334577115463712),(1352,812120101569158107083049582600),(1353,14020088509750529368109),(1354,14094388937636923261046),(1355,1044961020786090148),(1356,8560081976655388745861),(1357,53174251900070131614310201342227251232),(1358,1098977826827305021),(1359,118207700779032),(1360,711647912471830561),(1361,139100368904339),(1362,83572748959768),(1363,139100368904325),(1364,2535588435190149223542019976560672),(1365,8412616123095850721344),(1366,12986944728738600509472),(1367,314466089824209518745889587232),(1368,140204578291884),(1369,810733700538114069),(1370,7708157486397560741648699153154068),(1371,1099004215777730733),(1372,2535603292888287801877792377241620),(1373,124523971592764575579807764),(1374,1053948428361834670),(1375,1098981675319574661),(1376,1053946228801650845),(1377,7084401004151520624668),(1378,14020088509750529646652),(1379,1098977826827509908),(1380,9335097462319832473764),(1381,864776896871931929),(1382,869298093987987615),(1383,12986944728738130296861),(1384,106389051217826615440678937),(1385,8560320698775009263749),(1386,123707944042560),(1387,1148555359906676895),(1388,29319919509905216216023072),(1389,8449599696438547349637),(1390,9002898420463094104198),(1391,1126034062429536403),(1392,1126034062429560979),(1393,1040437078246555688),(1394,9003056068993060610221),(1395,1044962118485704840),(1396,309521885637935051961304080413),(1397,116558500888606),(1398,117658012532766),(1399,948300457841202021045948170271),(1400,53199193175658590463164552),(1401,126457260343401),(1402,7084252354570109820981),(1403,792726454291046533),(1404,35667591791684355139231826),(1405,1139539910489088153),(1406,9002984003701568995476),(1407,14093884498192089227295),(1408,968391031027835033),(1409,1026918033095172228),(1410,7674638247921580048417),(1411,103367843513964111937658905),(1412,77077544414117043620905126),(1413,954848893111279748),(1414,12752167078),(1415,9003074085041173471396),(1416,7859218286896569548936),(1417,1144019871287582878),(1418,1044962122512515238),(1419,117661166739545),(1420,886400735498763035597200875593),(1421,13171538285660035973180),(1422,8302007728900404797638),(1423,292188911588520834529724375060),(1424,869298644079460476),(1425,1035932379846656168),(1426,2576175539735679267542296971943956),(1427,869298093987987519),(1428,1071984270166704294),(1429,108203214755541698256355366),(1430,8560302678878136598664),(1431,14093884498192089202719),(1432,103669226351078687398985736),(1433,886400735498763035597402202185),(1434,125906229428372),(1435,73752444805181622010978437),(1436,98966314860596),(1437,85772175327260),(1438,8486358055704008655001),(1439,7969898751339095335045),(1440,12544222866020157857817),(1441,8052963399303364421297108674953220),(1442,38388006927205099391909917),(1443,57180913590357),(1444,140200686010534),(1445,4686036001856561020990),(1446,484602636411945350640138360852266651238436),(1447,103366240837765),(1448,123705259196440),(1449,7859218307238809895077),(1450,34439353320007497334100019086650666873569285840966),(1451,16913170549),(1452,1044962122310688903),(1453,117658012909654),(1454,10268737622),(1455,7969952822025031950489),(1456,9408979022453182972082),(1457,124807187701924),(1458,124806717800596),(1459,1720444884831944766),(1460,812120101089506725772176728081),(1461,106390158035979087915786269),(1462,1058430033595269205),(1463,14093884496542821785631),(1464,314474553190408551085539557407),(1465,8560262138231931338884),(1466,114852565098911130903347229),(1467,1031423832416747653),(1468,108203214782563847118823462),(1469,4612154440623094734868),(1470,1139527816666587289),(1471,123707944058944),(1472,9003029036947452944562),(1473,8302030247444471775368),(1474,14130498728526183006240),(1475,604184865318429938479321612420),(1476,8523409190730717003911),(1477,1139510222869700741),(1478,9335065929974743187604),(1479,123707138244660),(1480,972865490711117959),(1481,1071984270167023814),(1482,73752444949314401467441285),(1483,846786653983331405525146026057),(1484,314474552120375782775898505247),(1485,12080971928),(1486,125355601207437),(1487,968391031363379333),(1488,1098977826223325317),(1489,1139510222869659781),(1490,1144039663100477545),(1491,1026930676807311390),(1492,1026937276695650388),(1493,188022797295701),(1494,810733703222796349),(1495,16913301621),(1496,959382732328190084),(1497,15302295669),(1498,1026930678283706420),(1499,98966315237428),(1500,129208187412649),(1501,140203236540585),(1502,140203236565161),(1503,138548733771806),(1504,14315051745353585434628),(1505,564567155771003225575670390932),(1506,64079746868077093224218708),(1507,106389051204313617334009887),(1508,7859218291844841676948),(1509,106390158035981287140098077),(1510,106115690905630),(1511,138546786844696),(1512,8376937259345317332081841661321266),(1513,106389051217824415410806801),(1514,1044928033289609351),(1515,981897982156210240),(1516,62870636594536924620849285),(1517,115457101795695840444506143),(1518,1144032513120829566),(1519,118210385412126),(1520,1144032512651067518),(1521,106390084249003342833516576),(1522,117268165960611931365933084),(1523,1711436585663029340),(1524,8117535783463566090397),(1525,139101174407316),(1526,14020088509750529450013),(1527,12544308438262711230531),(1528,12433582936723997425730),(1529,262470492148165809933201719312),(1530,1040453574143418569),(1531,13134604256868827963428),(1532,138552894587004),(1533,1032478869355459471039554797618),(1534,1148555359436914878),(1535,107598678076773038438522948),(1536,980480551227314684194674253890),(1537,139101174407332),(1538,1720444884563615838),(1539,139654956302400),(1540,16979574848),(1541,8456732736),(1542,134702322122836),(1543,7969952817076222886035),(1544,9003002018100078477460),(1545,8560194582591139094664),(1546,812120101089506725772310945817),(1547,7748752016770491319457928652120096),(1548,108312969494662),(1549,1144006672785416293),(1550,292188911957478236201142583328),(1551,76170185763930494244798588),(1552,2535603292888472296341775363342365),(1553,1148545463832068262),(1554,1032479776197398126353701290061),(1555,1144020420103487504),(1556,13134604256868827963460),(1557,37783285731459403904360528),(1558,7637744768021773295756),(1559,70730204196258027646017668),(1560,68916630846258663591714948),(1561,269902968788186869195566759980),(1562,15772156072),(1563,1148544913740734630),(1564,127558852821167),(1565,981902380337037398),(1566,1148548762098712766),(1567,15385156583353704218684),(1568,61964717119179488180207756),(1569,70729281737441757120159897),(1570,117110941851805),(1571,9261364528668149719208),(1572,604183655912936430039030988932),(1573,117110136447109),(1574,127006345150633),(1575,1035946123473518759),(1576,9372080983420290474079),(1577,1031430430090764457),(1578,2576175539736011349473519827648544),(1579,2576175539736011340464119670374431),(1580,119688342092277903713206338),(1581,846822926517796851447824580695),(1582,128655813984433),(1583,8301994206003069091976),(1584,959366236432547868),(1585,1589822351414583366),(1586,8560262142083443769477),(1587,73752444949314404689027219),(1588,2352999702804366491168061698342932),(1589,15237582629114894729278),(1590,292183169117072673797705031709),(1591,2576168112700718175857000131002400),(1592,14093884498194169970782),(1593,127005539819679),(1594,2393611566755661710959759572860945),(1595,38388006927210597151375389),(1596,12027664488512367419431),(1597,108203214755541699263078479),(1598,1765480330611507246),(1599,1031423832416788613),(1600,106389051190798420002734111),(1601,104465551450281),(1602,10773389459995748507652),(1603,8560104498502151766149),(1604,1148544913740734662),(1605,102762421323925919113617413),(1606,8117540287063193264261),(1607,1148544911525953705),(1608,114852565098911131373150253),(1609,4949487367239440447556698884333764),(1610,14966915271),(1611,292188911957478237300922712096),(1612,139100368904345),(1613,1008890438164185184),(1614,8154032906458754646076),(1615,314466089898014509989328732192),(1616,7969898762884168753285),(1617,1648386740299874343),(1618,13872483031964199878729),(1619,1144031963700273247),(1620,8781695141208057831625),(1621,1044962122512015495),(1622,12618036868861905264713),(1623,15237474527328661594185),(1624,1031427680908943508),(1625,7785431306752970793092),(1626,12618126954048994869335),(1627,292183169190877665041144496160),(1628,15237542081323072151634),(1629,309516445471746786130017910813),(1630,38388006895680449608409117),(1631,1855547925448163416),(1632,2393611566755661719966959632908317),(1633,123155571048544),(1634,1008893737974136928),(1635,1148545463832297670),(1636,15772033192),(1637,73753035317174659844440212),(1638,15771369513),(1639,7969952816526467080339),(1640,115465033918161135239618591),(1641,106114818891945),(1642,70126147096801536703266948),(1643,106390158035981836895911967),(1644,1616857144392065097),(1645,8449581680390569533588),(1646,1860039978726907974),(1647,9002984002601856114836),(1648,871547570167862407739535269919),(1649,103367511418528140333039647),(1650,1058472921394749641),(1651,2576128491667288936085707345477676),(1652,35394955179117357827789532444312272984),(1653,1022438075987951764),(1654,12986944728738331992096),(1655,17614238560735380151456110419145769004),(1656,8560262141533687939208),(1657,106389051217826615440695321),(1658,1044931881915850887),(1659,1040457422433755271),(1660,8449478080004202143892),(1661,8560104494653659848837),(1662,8449599694788474871961),(1663,9003002018649833898131),(1664,138548733771862),(1665,8781695141207319584934),(1666,21103746035597721608254844369900052517),(1667,7859209275848755658886),(1668,130857387729065),(1669,73753182904657293078077641),(1670,6235684119378567299088),(1671,1134991227730559100),(1672,106389051208817217095598111),(1673,2393564521407059343750802237030431),(1674,292188911957455716003781165124),(1675,9003074085041039106244),(1676,9298059812248247607377),(1677,70125667467947571225632921),(1678,1071984268623061157),(1679,1008926177124515936),(1680,262470492037476332790507159556),(1681,60754758119759446761586712),(1682,571989053166296435671879008280),(1683,1044931881915957381),(1684,17047535735),(1685,589330189420618157237992784041),(1686,119687567288493311217205314),(1687,9408965508356302946476),(1688,8117526769666905809044),(1689,990909029500002437),(1690,8117526774614708363397),(1691,1022421581635739802),(1692,12618144951954360123423),(1693,129208120033449),(1694,1058445430180470867),(1695,8671014639922697543749),(1696,1148547104106078295),(1697,581890156182144378351852904501),(1698,963883583378350217),(1699,8412674663849263308932),(1700,1071983720276967590),(1701,7969952809929397239961),(1702,2150187984958800258232302042628102),(1703,581886528002841082798801608789),(1704,2251609936497372893390938420232236),(1705,972865490711109768),(1706,15771836548),(1707,15771959321),(1708,15772057625),(1709,8560104494653659881605),(1710,1035932380047982760),(1711,8301994206003068993669),(1712,7969952794534355206277),(1714,129207046414517),(1715,129208187412505),(1716,15772475569),(1717,14020097521899197530204),(1718,7626790196745151297761197693796417),(1719,15771828289),(1720,1058432782374019135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755306,get4 s2755306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84e0248213040d 0x24e26b1c2151399 0x21021a9c21906a6 0x35b2420c9d70ffe) (w 0x1b844e686ab042a 0x1b3405d82191272 0x35b62d38d69135e 0x35ce10a820d0bc5)) (q (w 0x35b44118d411081 0x182436680bb03de 0x35ca420cd69135e 0x35ce05d86350c62) (w 0x210642087291339 0x26426bac8231ad9 0xd4e4b983531082 0x269c3628d731399))) (q (q (w 0x1ffc05d81ef0fae 0x86449c8d6d1046 0x35a44d789730c12 0x16746b889c89083) (w 0x157c27089b70ae6 0x45c0fe879f07ae 0x127c10c89390846 0x35a405d850b189e)) (q (w 0x208c4f086cd047e 0x18241a989bb1ada 0x26446b489af12e6 0x1b146b943d79082) (w 0x1c4c3608a9a8abf 0x30742db87370a6e 0xa7c4338477032e 0x18dc2af89a716f2)))) (q (q (q (w 0x2ec0f7827b0c62 0x20bc3d085a70d9a 0x20b43f888230ffe 0x35b433b83d7133a) (w 0x25cc30482191272 0xd4c4dd8d69135e 0x24e44e688411322 0x19e420443538432)) (q (w 0x1f341d683530426 0x12f46b688230ffe 0x33242af89a7042a 0x2ec0f78d69135e) (w 0x146c6b743d7847e 0x86449c835307ae 0xf5e28b895a86a7 0x256c1518067040d))) (q (q (w 0x8ec2e687cd075a 0x7bc4d78219083a 0x8fc6b480bb0426 0x2882033c48b06a6) (w 0xecc4b942a3884e 0x157e289851d1322 0x4444c88cd90fad 0x260c36681ef12e6)) (q (w 0x2484213860306a6 0x273405d821505aa 0x35a44d782191272 0x19c3ff8d748b3b) (w 0x248421386030b3a 0x273405d821505aa 0x35a44d782191272 0x25cc66c87cc80cf))))) (q (q (q (q (w 0x180c033851d0abe 0xb5410a8921084e 0x7bc10c8939139a 0x35a44d786cd0176) (w 0x26746b783531306 0x2ea033c2191272 0x157e10c89391ac6 0x157c3e886c71441)) (q (w 0x157e10c893906a6 0x157c30f82a31399 0xa8e10c89390b9a 0x3ac01c804f0f3d) (w 0x222c45680a50202 0x6540c78867119a 0x25cc2028197030a 0x8341a989831a7e))) (q (q (w 0x208c3ff87cd075a 0x24e403386031ada 0x26bc15189a70432 0x2ec109821503de) (w 0x2961be823f1ad2 0x1b9c31e8d5106b5 0xbd43808707014a 0x26dc2a288d901aa)) (q (w 0xb1416582f30d86 0x222c0fe82ab06ca 0xb5416f820d1242 0x2de43e68457139a) (w 0x208c3d089d90ffe 0x180c6b6882f104a 0x1ac403382a3134e 0x1b342d383531306)))) (q (q (q (w 0x24e413d89590c4e 0x7bc6b489af0432 0x13942d940678176 0x1b9437f40a58a8a) (w 0x84e4eb87e68177 0x856516800f0ee5 0x22b210cc53b0ca1 0x15f42d7423f8a96)) (q (w 0xd4e1be87fc8547 0x26421b2c6251aad 0x15f44c188ad17d2 0x16dc29b85450a96) (w 0x12344338193183a 0x11b435685070d96 0x141c36586e10ae2 0x109c483455f8d5a))) (q (q (w 0x19ec2af860b0c06 0x3564318863300ce 0x25322afcd67135e 0x15f452045718a8a) (w 0x35942b889828b3b 0x16744c88d59084e 0x355c3658d67135e 0x1cac4dd855f12e6)) (q (w 0x1cd44ce8731136e 0x35944c844279272 0x32142ea455f8b3a 0x8fc53645a78bb2) (w 0x260a11fc2f3062a 0xb6449085710abe 0x186c31089af134e 0x26ec3658731136e)))))) (q (q (q (q (q (w 0x355c39a899d0e56 0x1c522afc939084e 0x25ca313c5810c9e 0x222c213855f06ca) (w 0x109e39e880886cb 0x1f322afcbf108f5 0xb7c1b24637877a 0x33944d343659116)) (q (w 0x34ec30e878a8cef 0x2b4233cc4231772 0x35044dd47138a96 0xcac3bf479f8afa) (w 0x19dc4b9432f865e 0x1dfe24a8c248cef 0xd940798d4f1305 0x1ff607b8ada8fa3))) (q (q (w 0x2db46aa83bf1305 0x2274404c2ab06ca 0xb5439a89389083 0x21064ce88411242) (w 0x26ea445c08112b5 0x21064ce88410e52 0x18cc30482c112e5 0x18044ce80670c62)) (q (w 0x2ee44d742c19082 0x180466689070582 0x27542b542c19082 0x1be4361831716fa) (w 0x219a2b5c2ab06ca 0x11b42468a01032e 0x8fc59348418582 0x219e16080671696)))) (q (q (q (w 0x18cc31288410cf5 0x260a420c0670c62 0x1cc44db48cd959e 0x22b43f888cc91b3) (w 0x5d40d6882d0d92 0x8fc43386e1147e 0x15ac4db86ad0fa2 0x15f427786cf06ca)) (q (w 0x20244e6423f8582 0x8fe4dd823f1272 0x25cc4c180ed1791 0x26dc536859d0a8a) (w 0xda439882f3064e 0xd9403382410476 0x24e44dd82c109de 0x241c33c89af05aa))) (q (q (w 0x134411f892105ae 0x22b446f88d88477 0x24e41b2823b035a 0x1b8441289d905aa) (w 0x1b3c11f89210d66 0x8ee16089bb09de 0x24e411d8d4311b1 0xb0411f892105aa)) (q (w 0x8fe42089728477 0x8fa120cafb06c9 0x20b44eb87f11382 0x2eec37089af1046) (w 0x34f412089b70d5a 0x13bc36786350556 0x24e4160823b0f3e 0x1cac49c8a21186a))))) (q (q (q (q (w 0x9b42f9423b8476 0xe0c504423f84d2 0x9a62a28a6c8483 0x8ec4c8811106c9) (w 0x26ec2be8c2a8477 0x11b4398872b136e 0x19c31886330cf6 0x1b3c160823b0c02)) (q (w 0x204248867a864f 0xc9c49c456b80f6 0x180c4d34327939a 0x2ee46aa89af03be) (w 0x89c11d860106ca 0xc9c11d860100ce 0x107431983270ad6 0xd9403386310846))) (q (q (w 0x8ec30082c10b56 0x19da033c36514f6 0x12f44d7860f0c22 0x8ec30080671306) (w 0xb045dc89068583 0x19c4c184bd135e 0x1362033c23b0c02 0x206a11dc73f077a)) (q (w 0xb0631782330ef2 0xc9e3c487e50aa9 0x1bfa160c62d0581 0xc5c4a943658c7a) (w 0x108e391893c883b 0x2fac601803301fd 0x72c1d182c4897b 0x12d42ec80c10196)))) (q (q (q (w 0x282c1b68373124e 0xb840b4437393a2 0x2b3439988c48747 0x6cc4624555862e) (w 0x3c3bd456b833e 0x1b943bf84148c63 0x3072319c5870b1a 0x4244624635832a)) (q (w 0x19e608488be8cef 0x1de607583151785 0x1e2649d8c991131 0x223a3cfcc991161) (w 0x1de23e8c88d0e4e 0x1c9c4584779835a 0x21da3f2c779115e 0x1f943e847898f12))) (q (q (w 0x8142fd47d18f12 0x20263bc88a68fcb 0x248a420c10d0039 0x153c69048678e62) (w 0x206a2a7c0d10a82 0x308a456c62f0c5a 0x1e7c44748cd8c32 0x23663638a3e8f3f)) (q (w 0x2f6a483c37f0829 0x187c20049218dda 0x243249cc51d0916 0x2fac43a47898f12) (w 0x1bb4172871892a7 0x184c32b8b928ddb 0x25ce0338a4a92b3 0x260e2a6853f0f7d))))))) (q (q (q (q (q (q (w 0x248a483c907095d 0x267649289918e46 0x24923cfc7270f3d 0x79440949a797d6) (w 0x26a459a810d0206 0x6960d28890935f 0x26de39787311261 0x267a4ddc7331341)) (q (w 0x28064de893b0e5a 0x282639387251261 0x26ee50489bb1279 0x28262e486571a91) (w 0x2462510c45509b1 0x29064cf89311806 0x2f3c3c4879f1339 0xe8c2bf857d0a8e))) (q (q (w 0x1e264e682d7168e 0x37c3cfc10d1065 0x24c448c8beb18fe 0xe8c441899f132e) (w 0x292e4e684cf05ae 0x1e9c53dc3b509b1 0xaac48c4a9b8002 0x292e16b84cf1496)) (q (w 0x1e26525878911d1 0x40c525c10d1025 0x248c4d7888c95a3 0x2b6e33b8882935f) (w 0x24c22a7c0c50a9d 0x27344cf891917d6 0x1e2406082d7099e 0x2db608488b895f7)))) (q (q (q (w 0x2ee65f58b7d90ee 0x2f6e49287271219 0x15f45e789cd1772 0x1e240608afb0afe) (w 0x1e2616b8b470746 0x79a57dc6130bc1 0x172457d464b8c96 0x24744f486bf15f7)) (q (w 0x19c1214bb99236 0xcee033833a8487 0x2b02188c0670621 0x19c55e4ac180ce) (w 0xc2e033830a957b 0x2912544c0671511 0x19c00a4a4580ce 0xa560338294802b))) (q (q (w 0x6a00cc0670031 0x19c473401b80ce 0x2fa60338c5c91cf 0x30ba5f8c0671925) (w 0x19c3864c2580ce 0x16f603385bc8e1b 0x310a38ec0670e39 0x19c6974c2b80ce)) (q (w 0x30d60338d2a985f 0x1e22033c0670eed 0x26d23bbc2090df2 0x4246534be797ce) (w 0x2ff2627c88f1887 0x313c395893512e6 0x1eb43ca8307048a 0x15cc26884d90782))))) (q (q (q (q (w 0x2823cac57d0af6 0x93402b820b0082 0x1d8c18381991526 0x35c3ab87530f2e) (w 0x1ba40a68795000e 0x1dfc2dc87070dc6 0x10ac1bf8435086e 0x15fc16b83a3092a)) (q (w 0x942568209168e 0x2764417874f0e92 0x1fc441189d7104a 0x13a435886e1105a) (w 0x25405040418d9e 0xc1c1148a9304a2 0x25612781d280af 0x1902050ca930c81))) (q (q (w 0x28410581f50452 0x66402b8707012a 0xf7c1f186e90b72 0x31405984d91036) (w 0x15fc16b84950e7e 0x275c417874f0e92 0x1e9c41687f11046 0x1dd43b6874d004a)) (q (w 0x2420a87650f32 0x1043dd880d1a5a 0x1b8441289d917ce 0x12b436784e90f12) (w 0x15ec2ba86b10eee 0x8241d18005168e 0x2f9c02087a714f6 0x209441189d913ae)))) (q (q (q (w 0x12b401287890dc2 0x13a436786b1092a 0x15ec3bb83a3000a 0x261048b470aea) (w 0x10635885451a29 0x1b3c24a80090f12 0x330a004c20909d2 0x265c48c82ab18fe)) (q (w 0xb1202bc4cf1106 0x27544584095957a 0x15a050c2ab0e56 0x15e10483a305ae) (w 0x1b1c54e40098012 0x22b44d28705054a 0x208c314862f123e 0x1e9a0ccc82513b2))) (q (q (w 0x53438341d38fce 0x74c21584350b72 0x15d42bd83a3000a 0x942a28209168e) (w 0x20944ec84950082 0x20b43f8882313ae 0x1b3c27486b10dc2 0x9400281d283eb)) (q (w 0x26ac36380a08453 0x2865be872b111e 0x21d4127c109116d 0x6640fa80a104a3) (w 0x12543c485450dc2 0xe8c27486cf0d62 0x15fc00480c105ae 0x15c1048b470afa)))))) (q (q (q (q (q (w 0x220c0d4886e8013 0xc5451f405793ee 0x22920ccc8b10143 0x1b1c39a80a18142) (w 0x1f9c50e41f59012 0x227449843e3826a 0xe8c5be857f086f 0x23a2374c209168e)) (q (w 0x1cac4d047058a8a 0x2438286e90e9b 0x20e23a7c209113a 0x1d3c3c44757802a) (w 0x424448474f8412 0x1d8c07581f48ec7 0x227444141f58a6e 0x7d6128820903ea))) (q (q (w 0x7d23b2c6c713a9 0xb5c1d188e916f6 0x16442be86e90012 0x1e241048b470e9e) (w 0x23644cb40098412 0xaac63f884083eb 0x273400446e9914e 0x9f45f940098412)) (q (w 0x72c162825084fb 0x9f426c803f0416 0x53451b85b903e2 0x30400282f3060a) (w 0x2af41b4414d8e92 0x24923a7cb7d179a 0x1d3c486876d8e56 0x9ec13e85b902ea)))) (q (q (q (w 0x7c426c803f0416 0x174c31e8a3704c6 0x1d24002814d0e0e 0x15d4696873917da) (w 0x20bc002857f0af6 0x20b43f8882313ae 0x1b3c370882513b2 0x7c63a68930829b)) (q (w 0xb5c0a6827d899e 0x3141048b470746 0x243f987f901a2 0x209424a8a0b095e) (w 0x1ac436784e90dc2 0x35ac1548bd0829b 0x2fb40a686e50c66 0x208c50589d9095e))) (q (q (w 0x1ac424a86e1104a 0xb5c5a384e90d9e 0x2410483a3000a 0x6b4458414d818a) (w 0x2df43958c4e8553 0xe8c268857f0afa 0x9f613e8209168e 0x173c06b80b31035)) (q (w 0x1b943198d6b0eb2 0x2764257838904fa 0x1b8441288231416 0x13a436786b1092a) (w 0xe8c00282d7168e 0x23a40a680090412 0x24c43bc88a4829b 0x2f422e9c8831232))))) (q (q (q (q (w 0x1cf45f246fb8df6 0x154444e85d28e7b 0xb5c0a685370a8a 0x242e682090746) (w 0x15fc08488ca829b 0x174c44e899a8ba7 0x2d1c1d1814d1112 0x9dc617414d8412)) (q (w 0x1a5418e8ac10e9f 0xaac07582cb058a 0x220c48c89a1114a 0x8244e6814c8eef) (w 0x267c5f58918829b 0x30439389a68f13 0x15f45e788e916fa 0x2d1c16b83a30afe))) (q (q (w 0x23a23cac14d0412 0x1e5449887890182 0x1e260a682d7099e 0x151c5e787d117b5) (w 0x1e5629b857f0afa 0x29042aa80331605 0x15c5e78beb0e66 0x9f42c8843704a2)) (q (w 0x2d1c16b83a30f2a 0x53400485cd0412 0x4dc44640098f12 0x4de00d881280af) (w 0x2610489cd0011 0x76c04a40a38146 0x30408981f71062 0x1c1408c82ab05a6)))) (q (q (q (w 0x21dc446886f067e 0x8ec20a40958146 0x12bc5f780c3070e 0x1ac424a8c8b0966) (w 0x1b820a6c4e90d9e 0x94627486cf0d62 0x24aa13ec72b1269 0x16e4236872b0802)) (q (w 0xaac64744378c36 0x10de21b827c8f13 0x10da3cac61d0801 0xdf426c83ad024a) (w 0x12cc3f984af029a 0x20b450589d70fe2 0x125412888251046 0x15ec27486cf0d62))) (q (q (w 0x148405180950aea 0x25625584d10b56 0x282c4eb814d1365 0xb4c412882303fe) (w 0x24f4155833f0dc2 0x134404a888f194e 0x28c27486cf0d62 0x2b6a04ac5750af6)) (q (w 0x49643b888f0e5a 0xaac0a6c34f05a5 0x165221bc8b915c6 0x275c25783871442) (w 0x20944118a0b06e6 0x1b3c358849504a2 0x8bc0f9437389d2 0xef400786310ee6)))))))) (q (q (q (q (q (q (q (w 0x3e2e283430be6 0x8bc13586370c61 0x8ec40b800f0caa 0x1ffc64584b30166) (w 0x20944118a0b0f82 0x13a436786b1092a 0x208c4eb85c50012 0x10da007c2b504a2)) (q (w 0x3c0f8827d0e5a 0xdcc20784130a52 0x1cd449e400f8012 0x494007822f9342) (w 0xef439c400f812a 0x1efc26c80d1018a 0x282c3fc89d70966 0x1ac424a88251046))) (q (q (w 0x220a04ac4e90d9e 0x1ca449841258e5a 0x3c2bf872b04a3 0x103e1d684d886e7) (w 0x3c2bf8373045d 0x1c1416c8922801f 0x1cac4868877019e 0x1cb448c422f801e)) (q (w 0x3c09288e9019e 0xb6443b4125845e 0xb64447422f921a 0x8bc0928373924a) (w 0x282c3f9400f801e 0x22e4084800e824b 0x134462744138e56 0x29743f944378246)))) (q (q (q (w 0x125406081c912ee 0x242c27486cf0d62 0x26842cac8e90012 0x234449e81a3086e) (w 0x5a2209c00f0826 0x27cc3f344378012 0x26840dc85948c6f 0x104c2bf800f0e56)) (q (w 0x2043128b2c801f 0x204207895a8b2b 0x94449e47738a3a 0x3e209857f001e) (w 0x77431086c71995 0x1c141be80c10827 0x1cac4de89ab0082 0x3c27486cf092a))) (q (q (w 0x6a444847058146 0x22920d4c56b114a 0x220c065899719f2 0x1e66051872d0182) (w 0x32c65883151161 0x1e64060888f1356 0x1c1638280a3001e 0x1f4c3ccc1f71579)) (q (w 0x1b1c310870d043e 0x23a23e8cc5303ba 0x1cac1b947058e0a 0x643ab43738e0a) (w 0x76409547058036 0xdf4209412b8c42 0x15fc46788c70082 0x1d5e27486cf092a))))) (q (q (q (q (w 0x2a5a404c621043d 0x29aa420c62103b2 0x1c1c31c85e503be 0x27644208c2b05e6) (w 0x104370837d104a 0x1ac424a84d1194e 0x188414e84e90d9e 0x1cd44d040419356)) (q (w 0x1cac4de8041115b 0x1061b98437001e 0x2447980c10751 0x3c0208933045e) (w 0x15fc5b6400f91d2 0x24f4007825106e7 0x68c513400f8082 0x946398800e8083))) (q (q (w 0x3040658a491131 0x944474822f10ee 0x77c11148d9801e 0x23641288372934f) (w 0x9444dd800e84a3 0x1e4c16a8746801f 0xdf45fe87210cd2 0x94625584d10a42)) (q (w 0xdce43780cf116d 0x21d448e80c30475 0x236627486cf092a 0x1fc24686250815) (w 0x65c3f9884d10fa 0x1fc431a85b9110a 0x282c257837d105a 0x27ce35886e1104a)))) (q (q (q (w 0x27de4b78b790f4d 0x1c8420583df0c9a 0x7fc107821109b2 0x25cc169869503de) (w 0x11b421582ab147e 0xb1420981d513e6 0x3042ba857b0ae6 0x2fbc41187ff13ae)) (q (w 0x282c257802506fa 0x125436786e1104a 0x28c47484e90d62 0x16ac25584d10a42) (w 0x1a846418ab0944f 0xf7c3d385cd04a2 0x13a4367849509b2 0x2976215846d004a))) (q (q (w 0x1a745dd82d511b1 0x105452e884104a2 0x941be846d0856 0x1c1c21a81d284a3) (w 0x17345de82fb110e 0x18d44f9888d10ea 0x15cc1b9834f04a2 0x27642ba857b0afe)) (q (w 0x945f7882313ae 0x1b844128a0b095e 0x13a435884950d9e 0x134429080a311d2) (w 0x27da0e9c5ab0956 0xf7c32686690f26 0x7fc51484d90e42 0x134416981ef03ee)))))) (q (q (q (q (q (w 0xaac215846d06fa 0xd3c16f886e84a3 0x104c51389f304a2 0x15ec2bf857303a6) (w 0x1ffc4eb80c10aea 0x941be8bef1046 0x1b844128a0b095e 0x13a435884950d9e)) (q (w 0x134429080a311d2 0x10120e9c5ab0956 0x19e40408625081e 0x42445a87570fe6) (w 0x3042bf800908da 0xdf441189d711d2 0x1b844128a0b095e 0x13a435884950d9e))) (q (q (w 0x1234057425183a6 0x1bc4fc80890a3e 0x16f408081070f92 0x41e45a889510a6) (w 0x25b403d86251825 0xdf41c3837f10ca 0x76c044803886e7 0x43455088bd00f6)) (q (w 0x35c05887630212 0xeb41b98d2d0ea6 0x65c083841309b2 0x9442dc8175031e) (w 0x2426884ab056a 0x208c4eb80c10afe 0xdf45f7882d0fe2 0x209450584af004a)))) (q (q (q (w 0x1ac424a86cf0dc2 0x48c2d588e909d2 0x93a01cc00f03a6 0x74c01c857f05aa) (w 0xb7c2688c4f001e 0xb544924039801e 0x5400c8136820f 0x220c394888e826f)) (q (w 0x74c16f800e83a7 0x43421242518072 0x1ce43bb80b103b6 0x266468f83bd012a) (w 0x1014522848508fe 0x2fbc4b580810c4a 0xad435884af06fa 0x125427487f30246))) (q (q (w 0x1ca41d688251416 0xe42b984550f7e 0x10dc257802517de 0x2094505849504a2) (w 0x1b3c27488e90dc2 0x208c4eb84d90d62 0x1b3c27486e1092a 0x1dcc4bb40958d62)) (q (w 0x12543f980951342 0x275c4128a0b0072 0x13a435886e11046 0x25612884370d9e) (w 0x1f8416982cf12e5 0x8a44d1810d03fe 0x1ce405880c50dd2 0x231c2c787bf1536))))) (q (q (q (q (w 0xea404a89ab0212 0x208c4eb80c1086e 0x282c257802517de 0x125436786e1104a) (w 0xaac47484e90d62 0x72204ac2510246 0x25b44538373835e 0x7d416486c71202)) (q (w 0x10d438382f305fe 0x94404a838706fe 0x23a406080390012 0x209450584af13b2) (w 0x1254367800f0dc2 0x25615584e90d62 0x231a0e9c2df03a5 0x7240848679129a))) (q (q (w 0x10dc3b18adb035e 0xb2436381d30246 0x14a438082f305fe 0xe415580950b12) (w 0x20944ec88e90182 0x1ac4367800f0dc2 0xb5443a409589d2 0x25400781d385be)) (q (w 0x94616f887483eb 0x125448c87730e8d 0xb542e684e90d9e 0x71c48e438782d2) (w 0x1b3c24a822909b2 0x2eb20e3c91b09d2 0x244c38381c9035e 0x16240e3837f086a)))) (q (q (q (w 0x48c48c824f0b1e 0x282c2578095070e 0x276441189d7092a 0x13a435886e1104a) (w 0xe447480c10d9e 0x7d421b8009001e 0x271a04ac00f05aa 0x44c0fb88131582)) (q (w 0xaac1a782d30232 0x7d628e888a838f 0x2544cf87291379 0x328c3e640398072) (w 0x190c2f240958686 0x1c8c44742298c42 0xe400782df070f 0x104e28e859487bf))) (q (q (w 0x1d3a215c5c50bb1 0x1c8c53545298dde 0xe41ef84371716 0x21b4069887487bf) (w 0x69445245959566 0x1ec09a41a594aa 0xe639180388c6b 0x41a334c27b044d)) (q (w 0x3e00783df0072 0xe646781c7115d 0xe20e3c5291511 0x15142bf80a30e46) (w 0x2f3a01cc00f0a8e 0xe409187631932 0x3c2bf85450a8e 0xa7c31282248073))))))) (q (q (q (q (q (q (w 0x220c16f81f08147 0x76c66141f18072 0x1f4c18f81c687bf 0x1ddc2a8899f0d86) (w 0x23fc0f8812307be 0xe400785730012 0x25cc64140398556 0xe63948038838f)) (q (w 0xd344b98ac11475 0x3c2a2899083e3 0xb7c48645298072 0x14a439489188dd3) (w 0x28bc4b240398072 0xb644414529875a 0x37407488328ddf 0x1d3e16a893081bb))) (q (q (w 0xe400785450e56 0xa1c14982428eaf 0x1dde31282210ee7 0xe416c87231119) (w 0x1c9c5b647938eae 0x4644094853977e 0xb54429488b919e 0xe43ab87930afe)) (q (w 0xe4393874e8f27 0x1c9e3ab8793133e 0x6860d081b31171 0xe23a7c72d10ed) (w 0xb543a7475785b2 0x1d3e01c87270eae 0x2db23abc72d11e5 0x6bc44c47938e5a)))) (q (q (q (w 0x16423d48538372 0x1f743db83e707d2 0x72449583b509b2 0x125406084ad0006) (w 0x142d584e90d9e 0x2aaa001c54d0246 0xf8c0e48935145e 0x16ac24a807501d2)) (q (w 0x12d426c83ad10f6 0x20944118a0b13ae 0x13a436786b1092a 0x1ac439680030dc2) (w 0x243ab84e90d9e 0x1cb444c400390a6 0x10543c287c70006 0xe400785270a9a))) (q (q (w 0x1e4c2c78123000a 0x2802001c7270e9e 0x1c9c2d580030e4a 0x24ea001c03905aa) (w 0x154439387250e5a 0xe416a800f0006 0x1b1c0ee87d28007 0x3c2a288ac8073)) (q (w 0xd1412140598006 0x9c456040e98696 0x1d40ed89c7043a 0xaac0ff82d314d6) (w 0xecc2e28a2c868b 0x26ac53d83451366 0x3ac0e483a912ee 0xb7c3b7888f035e))))) (q (q (q (q (w 0x275c3ff8a211306 0x16449e86e11046 0x1b3c3588495124a 0x258c004890b09d2) (w 0x154445885451342 0x23421a2c003001e 0xb5449e434b8212 0xc1a2805907c7)) (q (w 0x22c4551881c80b3 0x2afc65385470232 0xd1636182ab062e 0x26ea23dc0b50979) (w 0x24f44de8925068a 0x16400784d105b2 0x223c16f8003111e 0x2e2c535400f8006))) (q (q (w 0x1644de800f068b 0x41c00180091216 0xc02c89bd180e 0x18942034003968e) (w 0x6c00c801c801f 0xea44cb4059802a 0xa1c10e41079232 0x149e16f8882897b)) (q (w 0x21b407180f51061 0x1d3e37387bc8e4f 0x216a3abc0811489 0x1ec03a886512aa) (w 0x2d43cf476f80d2 0xaac1ef8b8b0596 0x7d449543df8d86 0x1e7e19c82428f27)))) (q (q (q (w 0x223a3e3c0cb1051 0x254c446485385be 0x15f45a3486590ee 0x1cd444148d98006) (w 0x173c173830692a7 0x35ac536838d0c7a 0x276450586e5095e 0xb9e35886e1104a)) (q (w 0x2084183c61d1429 0x28fc34b80bd071b 0x259618a89c702ba 0x2244454833f1899) (w 0x22fc09e87e29323 0xc544e3815d12ca 0xaac17385371322 0x8ec39c803b076a))) (q (q (w 0x18cc3df87970f4a 0xdbc1d687bb0f0a 0x1dfc2c68587092a 0x30c060882313ae) (w 0x254c3e381a9019a 0x209450584370dca 0x1b3c27486b10dc2 0x1364001859111b2)) (q (w 0x1b8441189d7092a 0xb9e36784e90d62 0x44c56189c70fed 0x226449a803b18e6) (w 0x334155823b0e7e 0x22e431987c70186 0x1254173892710ee 0x20945058591086e)))))) (q (q (q (q (q (w 0xc370882313ae 0xb9e36784e90d62 0x2b323cbc7351149 0x1cd44624965853a) (w 0x6a421b831512ca 0x23643cb80030b22 0x1fda0d4c2e716f6 0x57409e89658232)) (q (w 0xa9c11d413d938e 0x1bec31e8ce7126a 0x2b0c37f826318e6 0x24cc1c4813d05e6) (w 0x1b3c35884950752 0xdb44eb86e509d2 0x22642c888b90a6e 0x3d44b2413d8556))) (q (q (w 0x22640d0813d01c6 0x18cc0d489311172 0x12d42598b7b06da 0x236421b849505ce) (w 0x1dfc4ec8a0b0b22 0x1b8441186e5104a 0x1b3c27486b10006 0x57635282d2827b)) (q (w 0x24620d0c0b51071 0x4f646c813d171e 0x222a0d4cbeb133d 0x76c39988cf0226) (w 0x7dc58642a7858a 0x6a41538b21067a 0x15ac255847a8353 0x2dc51142a793d6)))) (q (q (q (w 0xc5c0ed88330e1a 0x46419f82ab0aaa 0x1cd4462899f1482 0x164409e81a9054e) (w 0x2de21b88d90006 0x2e8c08c81130fed 0xa9e1438af68353 0x2a240fb80b501fe)) (q (w 0x46405a87f685cf 0xb9a23dc2ab157e 0x1b0c0d4847b0642 0x12ac05b893b1172) (w 0x4f40018591086e 0x24343998922816f 0x4f446c80b71232 0x4f60368a68816f))) (q (q (w 0x90a05bc0b7168d 0x40c45e42e785e2 0x3314462447b8212 0x155616281db0e6a) (w 0xbcc18a8b450f2d 0xc2be85910aaa 0x15f42c885548ad7 0x1cfc48345558006)) (q (w 0x1cd44cf454f8a9e 0x3042b58555062e 0x22422aac0030afa 0x37c077801d0232) (w 0x16445bd856b01d6 0x89a2aac5550006 0x77462986230e1a 0x15f44db899e8ad7))))) (q (q (q (q (w 0x10dc39a85550006 0x16445b64555816e 0x3142a746fb8006 0x155437d40c581a2) (w 0x164412740d1816e 0x34400180b70a9f 0x34608c8838816f 0x1e7a2aac1fd14d1)) (q (w 0x2dc5a346fb867a 0x2b040748c82816f 0x1e5e15589c7059e 0x1e7e08981191065) (w 0x222e06180cd0e7d 0x173c40d80b30ef5 0x12b43d382f51ad6 0x1eec37286b1004a))) (q (q (w 0x20c43cb886c8b9f 0xdec1c687e28ef7 0x227c18388a8871b 0xe340ed8b650f2e) (w 0x1dec06180cd0476 0x12542e784af0aa2 0x275c27486cf0d62 0xeb41b7858d0b0e)) (q (w 0x2dec16f877a860f 0x27645058307071b 0x13641b78633086e 0x1dfc24a882313ae) (w 0x13a405b86e1104a 0xc37286b10d9e 0x1dea183c1190226 0xed41c680c51116)))) (q (q (q (w 0x161c21b8a0b060e 0x13641b786330b1a 0x209424a882313ae 0x1b3c00180b70dc2) (w 0x46408986b109d2 0x21bc16f80b6818b 0x3160018591018a 0xc1e08c81131061)) (q (w 0x229a1c6c88d1746 0x21ba1dac9a91492 0x2dc06282df071a 0x3160018591086e) (w 0xb7c43781190e4d 0xc060859116f6 0x2a240fb8776871b 0x76c0148abf061e))) (q (q (w 0xaac39f80b101fe 0x3fa3bbc87d0d86 0x7fc30e80b519f6 0xdb43bb84148ef7) (w 0x12ac00f8b0a8eef 0x1dec1de88868f4f 0x16342c3887d0eee 0x221c51788848eef)) (q (w 0xeb43bb87e70706 0x1b3c24a84ab09b2 0x22343d389d709d2 0xc9c0a482df0006) (w 0x10cc2be8823071a 0xdb42c6858711d2 0x282c24a80c1096a 0x1b3c00186e1104a))))))))) (q (q (q (q (q (q (q (q (w 0x2dc06286b109d2 0xe0c32040c5886e 0x12b42e78c911ad6 0x20344ec86cf092a) (w 0x1ac4274877f0f76 0x7244b643278dca 0x2fec1e04107820e 0xf021b6c0070166)) (q (w 0x35c00080230856 0x27441d4810706da 0x1e5c41041078246 0x17fa1b6c8a91192) (w 0xdb40ff82d3152a 0x2c405987c10b86 0x7c23d436d8556 0x1f9c086836d01ae))) (q (q (w 0x275c26c83ad020e 0x1e1c3d686e513c2 0x161c09180050b1a 0x15442be8591034a) (w 0x208c24a8327095e 0x16342c384371416 0x18cc3ac86e50efe 0x20940628123000a)) (q (w 0x1b3c00180b70dc2 0x231a06bc6b109d2 0xe0c1d481078212 0xdb603a87e2864f) (w 0x42446281c9117d 0x12d45bd81a5064e 0x2094505849501ae 0x1b3c27486b10dc2)))) (q (q (q (w 0x10dc00185910afa 0x43445e40d7818a 0x2e8c0848103034b 0x164438880d700ae) (w 0x10dc06281230006 0x37c08481a480af 0xc2c8805701de 0x9b43294057818a)) (q (w 0x15e02b8b46818b 0x94402b854f0005 0x15e5a38057016e 0x1cd456a40b785aa) (w 0x69616a892a81af 0x15c16a87351171 0xc9e08480030b22 0x19da1c6c1df0451))) (q (q (w 0xc2be8591064e 0x2d4416c8056864f 0x10de16c88308857 0x1bbc19380b70855) (w 0xc02b83270afa 0x2cc42694003968e 0xb5443b40578766 0xc9e209892a816f)) (q (w 0x7bc0ff880b110d 0x10b621683e68857 0x1c5c4d683291899 0x208c3ff89e11632) (w 0x18ac31786cf0dc2 0xe24318447b8c5a 0x1f144d280b10baa 0x22ac17989c70072))))) (q (q (q (q (w 0x18bc31485510dfe 0x247c4ab862d0466 0x7c08987c48163 0x8ce4ab82330c62) (w 0xef44d28a2f1359 0x74426c8bf7075a 0x8cc3b4800103a3 0x275c482822d0582)) (q (w 0x1ccc16f89368467 0x23a405889b50713 0x222411980070186 0x266c46581190212) (w 0x278438a857d0b22 0x208c4e889d90f82 0x1ac424a86e1104a 0x18ac31784e90d9e))) (q (q (w 0xc00489050c5a 0x7fc2f989ac8187 0x8ce316862b03de 0x28bc4d283830ba9) (w 0x1b3c3588b19135a 0x2414316862b0c52 0xf02256c0090006 0x1dc43d781f30be6)) (q (w 0x43405889b483e7 0x23a416f88890e4a 0x12b40f982c10166 0x13642bf83ad1336) (w 0xb4c49b834f1196 0x275c3ff82331692 0x208c4e889d90f82 0x1ac424a86e1104a)))) (q (q (q (w 0x104431784e90d9e 0x2414316862b0462 0xaac06189b90012 0x742058c003123e) (w 0x27444eb82c10ed2 0x209441180070002 0x1ac424a86e10162 0x241411684e90d9e)) (q (w 0x65a380030012 0x2692003c0eb06e5 0x2c60e581dd17ee 0x151449b87351335) (w 0x18a437f86fd05f6 0x11ec4b840b38c5e 0x6bc39281c91372 0x22242e988ab1336))) (q (q (w 0x26d406080cf01a6 0xa9400489050166 0x2764316862f0f82 0x13a400086e1104a) (w 0xc24a86b10d9e 0x274420784ac8167 0x1ffc24a882513ae 0x13a435886e11046)) (q (w 0x53446540c38d9e 0x33e2be857f1372 0x104c0a6c2d91111 0x12d41be80cf1336) (w 0x24143ff82330166 0x18bc3e082a50012 0x209450588230c5a 0x1b3c27480010dc2)))))) (q (q (q (q (q (w 0x30c4b884950d62 0x17ea000cb470006 0x95c4b9400380a2 0x298a004c2d3043a) (w 0x44c00e40b3892a 0x229406588828187 0x7260848874819f 0x74644880cb10dd)) (q (w 0x1cf20f9c17b18ad 0x8c6136822d84a6 0x2af2152c87b10ed 0x151c50642c199a6) (w 0x17f21b9c49516d6 0x103e11283c18cda 0x3fa208c7410bc9 0x3fe05a8011021a))) (q (q (w 0x2bfa160c2ab0581 0x764564441395de 0x12b603f80a288f7 0xd2225ac65b0bf1) (w 0x27fa1a4c2431562 0x61465b454f8c4a 0x7e411245c38afe 0x18dc3f941f9850e)) (q (w 0x18842f145cf892a 0x2b2412145d38c86 0x18741e78a428bab 0x1bdc5b185d48c5b) (w 0x88c113826f1512 0x77404086230bab 0x18ce0d883688c63 0x18de03a80691025)))) (q (q (q (w 0x19b60758ac10589 0x28622eac1dd0ba9 0x1bde2f385e3006a 0xfd63c783f511a5) (w 0xb1415681d50485 0x1cf656087258592 0x80452d83cf0781 0x15fc0bf8cb68783)) (q (w 0x2cfc6a988388e83 0x1d4034837a8eb3 0x255431085d50ba6 0xe4c2f2476983ba) (w 0x17242e947718c8a 0x102c22d83da8eef 0xee40a7477b880e 0x17920a7c6d30b1a))) (q (q (w 0x1dfe31181df0732 0xdda23cc19708f1 0x7fc594479780a2 0x1eb61798b268f4f) (w 0x190215dc2bb0bad 0x11946a24427884e 0x40c08687e28c83 0x1f062e1886e8f5f)) (q (w 0xee61de83b91a41 0xb4c15883630bd5 0x1f9e30e8ae686c7 0x22c225ac4b50485) (w 0x291c3a5480d81a6 0x236636a8b189117 0x179a474c6590bf9 0x192e35f85e10c96))))) (q (q (q (q (w 0x241e1cc81e50bcd 0x265a4abc2b305a5 0x5a24b2c8ff0c1e 0x1c34112499185ae) (w 0x27ae60d89aa9377 0x22124f9c6610bf1 0x183c47849f78c1e 0x7743bb49ff9236)) (q (w 0x26ea500c6c70eef 0x1fb42d749bb80ce 0x171c2a38a0b07ca 0x171e2be84950e96) (w 0x26ea506c1ff14d1 0x21c04249bb8102 0x1824000408582a6 0x286637d82d2810f))) (q (q (w 0x288615581ff1516 0x57a511c54718d1 0x60c44c8cb70a6e 0x1644177893110b2) (w 0xdc45c82d3064e 0x424158802f0066 0xa4c3b9885703da 0x7fc57382250146)) (q (w 0x12542e68603126a 0x243400086010d9e 0x23a2051c92b0102 0x1dfc43d43c7878e) (w 0x90c03389f290af 0x19261c9864891d3 0x21da4f9c3f30f1d 0x21da318c8f30c62)))) (q (q (q (w 0x183c479860d0146 0x216445c40a38002 0x1e3c18888990212 0xb6443b80a30102) (w 0x24ac49a89b70afa 0x183430188f31816 0x437c84950c1e 0x2432051c731121a)) (q (w 0x24aa42cc73105ae 0x23cc499864310ae 0x21dc39880a310b2 0x215e398890d05b2) (w 0x1c7432d82870cf5 0x77c1d28443087a 0x172423d85d30bc2 0x18242e389351132))) (q (q (w 0x2164479885707ba 0x12ac4db86431816 0x243400086010df2 0x1cc405189330d7e) (w 0x241c17082a48147 0x24ac49989350b92 0x1804308860f0c16 0x28c36187310002)) (q (w 0x37c1e087f6854b 0x2043c7872501de 0x18b21d2c8f310ee 0x2afc05a87f700da) (w 0x48c29082ab147e 0x180426884ab074a 0x24cc301893511e6 0x27cc33d43a58002))))))) (q (q (q (q (q (q (w 0xc7c32d8287186a 0xe94544830f0e12 0x18044998603126a 0x23cc05186c30002) (w 0x1cc4495872f054a 0x3045658a22874b 0x1f4c1d48321083a 0x24ac1d281dd0c62)) (q (w 0x28c36186b1092a 0x15f439882a511e6 0xe9637c8c0b136e 0x182449987771269) (w 0x1b0c00083a50c1a 0x1cc415288f30146 0xa9632c8ca88147 0x22921d2c47f0e09))) (q (q (w 0x30e412143c1830e 0x110e34e86f1087b 0x2e5a23dc613161d 0xaac63f45c78daa) (w 0x18b630f87708ba7 0x1ea21e3c619078d 0x1b4c1d546318866 0x1c763658c708757)) (q (w 0x241a3b8c6ad1ad5 0x186415247778d8e 0x12661b88498854b 0x338a115c4f10455) (w 0x1b5459947a98936 0x216637c8bb890af 0xd22313c6d10c4d 0x139c2e743499582)))) (q (q (q (w 0x173e30e89ba89cf 0x353206ac6b701a9 0x2fac0d448f386de 0xdce27283728353) (w 0x2be21dcc36f0771 0x126c29c49078d9e 0x26ee35986e08a73 0x8ea3a0c4f10e81)) (q (w 0x5dc049423b8daa 0xff41fd81f88127 0x90c2648445074e 0x4412e81e9055a) (w 0x1a9c26685df11da 0x159c16486a10e1e 0xc8407c82c50d86 0xab6302885684bb))) (q (q (w 0x14e21fdc6bf0ed1 0x1b2c4dd444589ca 0x22a435d83728a73 0x22f22efc9991346) (w 0x2a24387419b8336 0x215e1e484048ed3 0x342451784650f15 0x63c0ca886c91db)) (q (w 0x1fb409289a29377 0x125450985b30766 0x4960c7854709ca 0x22a445386050001) (w 0x496369857d024a 0x181644380cb1151 0x2a243b981f70449 0x27ce3618a3f061e))))) (q (q (q (q (w 0x23e2509ca890e49 0x183c4634a2391b6 0x180c4814a27916a 0x2662481ca751202) (w 0x221a514c8ff0c16 0x21ca51dc8730c16 0x1834480487393ee 0x26ca46dc8db1446)) (q (w 0x28a480c90b0c16 0xdda4fbc4e9139a 0x1c8c4924a23879e 0x13a405182d51483) (w 0x26ac30189b29487 0x246c301891c94ab 0x2662531c2d514bb 0xb540514a25944a))) (q (q (w 0x15f465c4a7589d2 0xb5416f81c894f7 0xac417782d28393 0xbc188877302be) (w 0x89412a81ed0066 0x225c29b8ae70f1e 0x21d45678aad0102 0x29ec16f81850fd6)) (q (w 0x2ed448c88b70afa 0x430086cf092a 0x27dc52181c903fe 0x28c16a84e90146) (w 0x4531872f09d2 0x21d20afc4e90146 0x28c16a82df1292 0x27dc23d81df09d2)))) (q (q (q (w 0x1afc32185c90bc2 0x726000860102be 0x942177c08114bd 0x1824489877f176e) (w 0x13a40518a75123a 0x27dc0af86430002 0x17bc269415f8392 0x1c8c1a288528393)) (q (w 0xc463618a1284a3 0xd164428603110d 0x27dc27482510145 0x1c9c524425182be) (w 0x40c1bb447b90da 0x17f4028847b1716 0x212416f871b0c9a 0x15f41b984d70fbe))) (q (q (w 0x180435886cf092a 0xca427480a30002 0x27dc15581ff05a6 0xb7c1ef88828d7f) (w 0x13a405182510d7e 0x11ea35fc15f13ee 0x74416f85c30a8e 0x12c1bd8103019e)) (q (w 0x27cc0748c3911a6 0x2e8c5248ac70622 0x7fc16986bf0182 0x180436784950556) (w 0x57c36189f70002 0xc420e8c4e90146 0x229a35fc0810f1e 0xd1464c85df0c06)))))) (q (q (q (q (q (w 0x28c358837305be 0xdce0008a2509d2 0x181406586030769 0x1eba1dac0c1068a) (w 0x27cc09283b50102 0xdcc0608ba31492 0x13a405186010df2 0x2894128815f13ee)) (q (w 0x2c2a051c00103a2 0xe41d48321006a 0x28c1fd81dd0452 0x28e0af89f70956) (w 0x25ba092c2df0689 0x268a0afc60d0c06 0x57e0af896d0c12 0x6400d801506f5))) (q (q (w 0x28e39780a283a3 0xb4c35282b111d1 0x1792128c1ff12e6 0xc8601c81dd0e12) (w 0x2b4c1b9c033098d 0x3dc0b043b58742 0x185453c45df8112 0x9c412146058b92)) (q (w 0x2e0ff800a84e3 0xb5449647098b92 0x74c16c890c8e37 0x17240ef8ad290a7) (w 0x1c543268c5a91d3 0x275c2be8a7b0d16 0xddc50a49f793c2 0x75c5734a1386f6)))) (q (q (q (w 0x4640898a1301d2 0x126c375852a9487 0x1cc4429452b8b0e 0x2dbc2c88cb490a7) (w 0x214c0e988769493 0xca40ae85fe90a7 0x9244e783ad0c9a 0x275c4f084d709aa)) (q (w 0x214e39888528bff 0xdd252fc0e51071 0xe841cd80190036 0x1b4c0ff89f68737) (w 0x284a53dc61b14eb 0x115c4084a8b8226 0x1b4c26a82491686 0x2a4e0e9890c9023))) (q (q (w 0x92426b826d139d 0x275c4f086d31022 0x15642b187048493 0xc401680a89023) (w 0x2a5e24d84d6952b 0x300254dc61d14e9 0x2a7667685b71796 0x20ca558c73110ed)) (q (w 0x24b2564c0e101e2 0x345c66d4acf8e66 0x1b0432183950c3e 0x156425084c495ab) (w 0x20453445598d82 0x2be615a8b9a95df 0x2d32581c6a705a5 0xb1a587c4930d1e))))) (q (q (q (q (w 0x7bc0b34b1983aa 0x2644492416785a6 0x2ca6279896a964f 0x2462598c2e11105) (w 0xf7e1ef893105aa 0x21f2599c5271261 0x1ba25a2c4f709e6 0xb7c41846e985b2)) (q (w 0x286e28d8a1a968f 0x2ca25a6c0b501f9 0x5ec4364b2989de 0x21da5b5c5b30456) (w 0x6244484b7985c2 0x2e5e6998bb696f7 0x34425dccd331a8d 0x174c43d4bbf830a))) (q (q (w 0xa361468242979b 0x2f3e436818d1099 0xdbe1b7837109a5 0xdc628d807d0815) (w 0x2f461ca851b0989 0x336a5edc20505a5 0x3cc2664be58a36 0x316062871497cf)) (q (w 0x131a5f7c6150815 0x342c49a4bf781da 0x1b0439886431256 0x273e4e785c697f7) (w 0x34c2600c06f0fc5 0x124c4834c07872a 0xdc69a86af1837 0xaac0068c311266)))) (q (q (q (w 0x1c2c605857d179a 0xb8443b80f30592 0x1be40b482ab0d82 0x26444e68731121a) (w 0x18445fd89328e17 0x1c2c300860f0c16 0x1c2e0b489cd0e62 0x13bc53d87451269)) (q (w 0x176424d8d04979b 0xdf42e284d30686 0x10242058935075a 0x283c04086251536) (w 0x48c00289331256 0x1ffc4eb882513a2 0x16dc2368ced1046 0x248416a882d0fe2))) (q (q (w 0x13bc367882313c2 0x3cc4f94a9b8d66 0x2434040862517f7 0x3c43fb4c319256) (w 0x2045e4810d1aa6 0x131a61ac92b141e 0x23b448e4c4f9292 0x302e5e68c0a98b7)) (q (w 0x24ac50783951a35 0x102a62ec6210e62 0xe5428d80810c46 0x11b40518c5c98ff) (w 0x1abc0fd893298bb 0x2f342114c839766 0x320c37088230e62 0x1b3c27785ab0e16)))))))) (q (q (q (q (q (q (w 0x32bc53d891c8847 0x2c3c26b4a419482 0x72c0798cad1346 0x1abc2e389a2961f) (w 0x1b3c5878bcd8d02 0x40c67a8a12961f 0x2f343704c838c36 0x320c58789d1104a)) (q (w 0xaac188800d050e 0x275c52080f31896 0xb5438586cf0d82 0x13bc2d985370846) (w 0x23645b786549483 0x1f743ef88051092 0x1e3c40789a31382 0x26943b782630f0e))) (q (q (w 0x2ecc35780f30622 0x1b8433e867f0d02 0x1c2c3678a411046 0x33b42118123000a) (w 0x13bc2db847708de 0x1abc12e88a68cff 0x32e441186e11766 0x1b3c33f849b0a7a)) (q (w 0x232229ec4ef0b66 0xa1c6418109195a 0x93c07983111896 0x1abc083467f93ae) (w 0x14f433f88230dc2 0xb5438584ef0d9e 0x1a0426b41078846 0x275c52b86e10a7b)))) (q (q (q (w 0x41c33fc7eb0fde 0x93a083c4ef0d9e 0x63c16a876304ba 0x41e0838423030a) (w 0x1acc3708c0b1045 0x1be41fd8731121a 0x41c38584ef0d9e 0x275c4f089ce8847)) (q (w 0x1a045418b668edf 0x1dbc41186e10cfa 0x14a462d899d0662 0x1b3c26886f907f6) (w 0x108c16a83dd09de 0x93a294c1070e16 0x14a421182d507f6 0x2db2083c1070e16))) (q (q (w 0x2a6c60443fb8e62 0x41c38580a30e62 0x13bc36786b30dc2 0x20b43f885b718ba) (w 0x13bc36786b30dc2 0x30c2211c1070e16 0x14a638581070e62 0x11b420383ad15b1)) (q (w 0x1dbe63f83950c46 0xfee294842307f5 0x1eba211c6cf0a79 0xfec16a89131896) (w 0x2eda294c70b020e 0x27c229ecd3305aa 0x14a428d853d1836 0xfec27789d70846))))) (q (q (q (q (w 0x14a66998c4e8847 0x2ecc4b680f30a36 0x108c41186e10d5e 0x108e08384ef0d9e) (w 0x108c29b867f1559 0xea2211c4ef0d9e 0x1dba29ec9131466 0x108c29e851b0102)) (q (w 0x13bc05183fb05aa 0x22f21fdc1070e16 0x424086801d02f6 0x2f246a980f101da) (w 0x108e0ba851b0102 0x30d229ec1850cf1 0x5d4211853d0e62 0x1c2c051810707f6))) (q (q (w 0x18ac15689ac820f 0x1e1c1358c7c87f7 0x9ae1fd82ad0fae 0xfac1f38021071d) (w 0x13443918c428043 0x158c5eb4107820e 0xfee3518648871f 0x1012211c1071561)) (q (w 0x108a29ec623072a 0x188c2ea456385aa 0x1abc60d8b608c93 0x41c36088850b96) (w 0xc7c0e38a888cf3 0x25cc16941c78556 0x1f4c33c81d503fe 0x1c2c36081c70072)))) (q (q (q (w 0xc1c43741c78556 0x27844eb8c4b1492 0x1c2c21184ef0d9e 0x158c43a81c7111e) (w 0x15c43e4307820e 0x17541be839500aa 0x22140ee86210452 0x208c37086810d5e)) (q (w 0x21d427786cf060e 0x15e083870b0ac6 0x19f4340884316cd 0x208c19483078dc2) (w 0x221c53d81ff05a6 0x1c2c27786cf00ae 0x21d40e3888f0556 0xe1a02bc1070ac6))) (q (q (w 0x15e08380570afa 0x49a083c10710a5 0x8941dc80550192 0x1d744eb862509aa) (w 0x20bc411892b093a 0x1b3c3708745120e 0x77440440c989de 0x7dc06486af1266)) (q (w 0x1cc41878a890ee6 0x1bc4338870e838f 0x1abc0fe80c90ee6 0xe407389330fee) (w 0x22645e581c7147e 0x15c3608731127a 0x1c2c083825d1896 0x13bc2d9853719da)))))) (q (q (q (q (q (w 0x1c8c27786cf0cfe 0x32439889368193 0x2072064c05705be 0x312c0d4811901ce) (w 0x29e20d4c723194e 0xb7c0d441c78c46 0x41c06481a98afa 0x32602b84d10e16)) (q (w 0xc1a18fc7311269 0x24f419485ff1046 0xc7c0ff8a2105a6 0x32427786cf0e46) (w 0xb7c08382ab0e16 0x1c2c26881a900ae 0x1ba2064c10700ae 0x46463041a98e62))) (q (q (w 0x107412e8a3f1122 0x6540c4817f020e 0x15e36080570192 0x11f41ca8a23080d) (w 0x326474851b0102 0x24ca083c0f30d7d 0x24aa183c9350c06 0x286a18fc9330c1a)) (q (w 0x116c1ed801907f6 0x20463f8559080e 0xe1e1ca86c10a36 0xfee02b8731060d) (w 0x107649a86091255 0xfec1c384238e62 0x15c300870b09a2 0x126c0e483aa8ac7)))) (q (q (q (w 0xc84398822e8757 0x158c1fd8423072a 0xc8602b86010e16 0x284c693829d063d) (w 0x40c0ff8601021a 0x34cc2ac838e87f7 0x1f9c47187f71832 0x20408383c715de)) (q (w 0x7fc08183fb0a36 0x13241fe8cea820f 0x48425180e715c2 0xe3e0ff8a5b044a) (w 0xe3c14386710ed1 0x1c8c3608b130886 0x7fc15582d30e62 0xe3c08c8a8a871f))) (q (q (w 0x1fac49585b30a6e 0x6242be8a750c1a 0x226443b893d1266 0x214c625825d0e62) (w 0x180427784d1020e 0x1c2c190872300ae 0x17844a48852820f 0x190c2e488e91402)) (q (w 0x1b04190810704bb 0x41e02b86010e16 0x2045fd805714c6 0x15c0af86010e16) (w 0x4960838057024a 0xc864d9860912ed 0xe3e48e86091225 0xfee443860910f9))))) (q (q (w 0x41c02b82d5071d 0x108c1c381d28847 0x41c02b860109a2 0x87a1c3c70b024a) (w 0x2a243b9842383ee 0xe1c0ee8039061e 0x15c300870b024a 0xe1e16a8bb4824b)) (q (w 0x2f242b38109037d 0x12b450980f11a66 0x214c081838711c6 0xd5402b86010b56) (w 0x1c2c09281ff020e 0x20f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1044962122310926471),(2,548888),(3,8301940156211544694937),(4,77075994671426125643939976),(5,70126220951341722898866310),(6,959366238378950809),(7,7969898772232433639560),(9,1777731),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(16,54504919585414888494128214616442478662),(19,792726454290980997),(28,125906699329705),(32,869283249036443676),(38,113260906135695),(43,1139527810693210199),(44,981897982155915292),(51,1040433780048076967),(66,3166850113202627106908418604445470220431294481),(67,56630687998025),(71,47522051017481406482645614444041871364),(72,945889561694859118068370251863),(73,47522051017484428944849675546907615249),(74,7424248318090156925334729075048518),(80,73752740007131645353918492),(81,16979255381),(82,106390084249006641502658592),(85,7674638256168252850309),(88,107601076428255733926944872),(89,38388006855147505354022943),(91,105563317248024),(93,14020097521899197530172),(97,716158111652544540),(98,7748786679091591310108375009312831),(99,8265145769249180598430),(100,70126220964851972092272793),(103,8264843990133075779605),(104,810735353900073012),(106,126035128817741066922393660),(107,15100510272),(108,12752216230),(110,8264848494286016135264),(116,12819202207),(127,116558702747783),(131,9335079439122142339159),(146,1139537163856912471),(149,1099004218327802025),(155,1135026966690889852),(156,3088741),(158,905329639316308103),(159,75564874335441879278280861),(160,9408830389920510238877),(166,10201423925),(167,314470019275912684101863923791),(173,8228238736214193242252),(174,15235268774),(175,126459139653737),(179,470471015927901549889426481225),(180,1376296),(182,37783285731457754704044064),(184,8523301078498788278405),(204,76775792425931166672994332),(205,48665057206258985411313694),(208,810729855536627764),(210,109964048269365),(212,16980017177),(225,8449599694789079015572),(226,8301827550826086908040),(227,8449626716386238996644),(228,6936876271849708409218719309029458),(232,124809201172684),(233,12080840769),(248,9408699764637844086932),(249,2576175539736011340464119670366237),(250,1013420430365892761),(252,1044931332159897735),(253,8265100717857529208985),(265,15237474524030059561033),(266,487303957653347351237809703411875531767812),(267,107598678058756990325727277),(268,21104030009139818081447655068085469228),(269,711654512695975969),(276,1139536612960837796),(277,12986944727638752878617),(278,269902967459890680502558244892),(279,105565197107264),(280,2251617368972795316747496375877660),(281,13208629956930205212776),(282,1769972931565568044),(285,8296352310013491277394382894022660),(287,108203214755541699262930991),(288,881448370657337257603008897060),(289,12483674284),(291,114861087508177387602190381),(292,8376949633909195156103541373288452),(295,98966314582046),(296,1148545463831855273),(302,76473561146695388073992361),(308,38388006927210597151580220),(309,487322567291501352247799435107966036549698),(312,105015844151468),(315,16040476847),(316,1031445275377049801),(318,140203168415808),(320,102762421346446116274118676),(324,9003002020299101733012),(326,102266461061265),(330,106115355779217),(337,106390158035981836896362576),(338,127008761307337),(339,788222854663676037),(340,9371815272693489451036),(342,13208364209366677250121),(349,881448370804924729788666912789),(352,106115557138601),(353,107900356057288093106585673),(354,103366241058964),(359,99517413433477),(371,75564874335436931207626906),(373,544759509646406076895413289100),(375,8560194568845431963801),(378,14020088509750529499195),(387,1035953271506542656),(389,106115557081245),(392,1139510223205376148),(396,8707908163811694420101),(399,1026930679089012800),(400,1144040762612105321),(401,2576168112700238546999185020272672),(402,1071984270167023791),(403,68009309341783832677384256),(407,14905541226988472623148),(413,106115691282591),(417,108203214782563847118823494),(418,1035953268822188056),(420,9408654724793481027741),(421,139648245415966),(425,972894627433259077),(428,38388006895679902000398401),(433,9408884439711766380710),(434,114852565098911131977089069),(437,80273342496835),(438,60452526669359389095280712),(439,12618104422856315822147),(440,70125556787483128968192145),(441,8117540287062857785477),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,107599010100150317097787465),(450,812120101569158100485777981445),(452,139103321284633),(453,5172633490888915200537181450592338),(454,1139536612960837765),(455,1035937877538447412),(456,8560262144832491298952),(461,1031444175731146949),(465,1376281),(466,8043721780623161327668),(467,1026932878649892996),(468,125906229469332),(469,63477573697286618966887176397136789591),(474,70126147164368727669645445),(476,262474421489161483201370275844),(479,959366238378991749),(480,8264843959344669401113),(481,12027736550504854511622),(483,127007486189734),(490,963883583378350214),(491,8301994210404135673992),(492,1035945575462789254),(493,1035945575865442438),(495,9335061413178023026784),(496,14093884498192559169598),(497,139650862661685),(506,1040450824424513705),(509,1035937875659399192),(518,9003024538847128756372),(519,8560329690578148442248),(520,8560320682279382057096),(521,2576175540340142186356811485421599),(522,15053020595190753755202),(524,112709740839044),(525,65289853509024612403519621),(526,1035937878343753792),(527,113809252466820),(529,1044931882318635172),(530,120406322233476),(531,32947139744644019507281964),(532,815235655193903188),(533,108205096607190933002035224),(534,812120101274010197505650245700),(539,684627416702812213),(540,869299194304995488),(541,1144006670839177256),(542,1044962122311090348),(546,35062427847049946270531604),(548,1693418338057363529),(561,1035950524204638342),(563,106390084249006641368006681),(565,1040449725315408017),(568,124825649627337670391423046),(570,1035925232349929606),(572,831925025839625061987854589985),(573,9334867736401463705624),(574,1031441426146336915),(588,32039670540121858879045636),(594,9003029041897000100018),(596,981902380739747986),(598,110512261349521),(600,12544200349672429617172),(602,8560329705972452130982),(603,12544200348022960848916),(604,314471832406347149468475039769),(606,788222854663798920),(609,604184865318429941228973097109),(611,990910679573102740),(615,1843241),(618,1540282755513507910),(621,1103494072113733764),(627,3800484193329906098249),(629,12618104422856248696857),(634,12618036865012607426579),(636,981901280825409620),(642,12986944728737324933137),(659,123155503644737),(660,8117540287063193231508),(661,15495837029652341907482),(668,1693423285859713077),(670,69218862422772157221511304),(679,905319743711641736),(682,905329639316062343),(687,262472305868950137102397882384),(693,8449514115399096279176),(694,1135030266232471708),(696,54708505555060685420535881),(714,810733705034899477),(718,4686036001307006525513),(723,59156568563266547544185103954687098884),(724,9371954918370355814558),(730,14056855885013754445856),(734,9408654726441876037777),(735,1031448024021803144),(737,292183169117072673797705310239),(739,103366958029716727928602697),(741,15436906723),(743,69822882543159460287029401),(745,125906229338245),(751,66498779238544706290983045),(754,1062977070777794724),(756,63142975006437219698499025649118642236),(757,1071984270166614182),(767,1022608294040697906403258073175),(770,1040457422299799716),(787,14093884496543895789647),(790,125907840344228),(792,3431418694817707868166),(793,7121298999746992775313),(794,7969754636150751002769),(795,9297920205609078169724),(800,1076477972109123721),(804,9335083936124767641736),(805,626467786025566774630070681732),(808,314470321470415540720478142508),(809,1648378493358686254),(810,1648386740299874350),(815,140203773083820),(817,1144045712428351662),(820,1044928033289470001),(822,815247201072816281),(827,123155570753566),(841,1098994319703179412),(845,16443228326),(862,287233524764600933984861028383),(884,12886376473),(886,14093884494344268259387),(887,123155503644725),(891,604184865318429938479321612437),(893,12953575596),(898,981897982156111924),(900,70126220964852521780977798),(901,1139527814988177495),(902,106115355779241),(905,106390084249006641569308697),(909,116561118134325),(910,1720444885033402462),(914,9002857884217687482516),(915,6678405983748827086872),(924,1787965337157812228),(925,93394131665628081068408852),(926,9002826355171669549204),(927,1842008532686258180),(928,35666890761360860283920409),(929,981897982155882520),(930,522474187932753993),(931,8412616116498780954676),(932,3547433),(933,102762273731957281459183645),(934,123158255353952),(935,126035128804232467466305562),(936,8117535783463230546077),(937,3252501),(938,8560081978854747472005),(939,1148544912062750873),(940,4381498180692119082354278908608564),(941,2352987321590326626475598363656200),(942,3547417),(943,3547421),(944,3547423),(945,85772174868508),(946,8449478080004806123673),(947,3252517),(950,106114952708148),(952,1711437685778645084),(953,12483698857),(954,3350823),(955,8560320698774204096645),(956,68916889154720540321357977),(957,574473699433001609407595872390),(958,1783483730447679532),(959,1062975419631083653),(960,33551602663459632861003820),(961,999917878962176135),(962,14352044320389790793794),(963,14499618272979467206722),(964,1148544911525978281),(965,117661570236615),(966,114852565098911131373248581),(967,127005338443912),(969,68009383128760127515590720),(970,69823436013043914066395305),(971,13355860100),(972,869298644079419559),(975,123155973701728),(976,3547457),(977,7969754636150751002757),(979,1071984270166704297),(980,12618104421207048380447),(981,3252551),(982,869291495843684413),(983,109961431515208),(984,3318097),(985,103669226351082535891025928),(986,2892105),(987,3481929),(988,3514697),(989,14942340130748496445506),(990,126035018123768025208995866),(991,14610298737421724516418),(992,26255336135195012660827303220437590040),(993,1031442526463664276),(994,80273342496875),(995,12544348967910376710169),(996,756685010740740136),(998,1612345298226036774),(999,12581242475301330190396),(1000,125907034874025),(1001,134153036538020),(1003,13208332683068834390054),(1005,14020097521899197399100),(1007,3514711),(1008,1026900988382969956),(1009,900800198816596040),(1010,1044962122311188615),(1011,1040442026183917704),(1012,954843394345042004),(1016,3514721),(1017,102762421323925919114084425),(1018,1031423832416821381),(1019,864771401797632064),(1020,126035128849273411341033549),(1021,3449189),(1022,8449599696438547423365),(1023,3383655),(1025,3449191),(1027,9224471042172816867506),(1029,1612349146651205670),(1030,9371648620261259255829),(1032,9335047913926496256052),(1033,1134987379439861884),(1036,623995531359238162279860240532),(1037,124826092412252981700476978),(1038,1143994578694602878),(1039,963850593599782998),(1040,1035908187637710950),(1043,4612154443372075573308),(1044,12544348967910376710164),(1045,869298644079050780),(1048,684627416702812184),(1049,1008886589873487968),(1051,8458230324885248585012813404741700),(1052,810728206269186100),(1056,125907236135081),(1065,16980017304),(1067,70125372315538792245166215),(1068,9334935305786890158132),(1069,657604719426961424),(1074,5608476799326570840088),(1075,106114952691764),(1080,1031448023216103557),(1081,1026913084218613784),(1084,8117540287063797440645),(1085,105563385004096),(1093,129660873218382780596396061),(1097,1031442526463713481),(1102,1843368),(1110,139650929770592),(1113,15053034108739421585474),(1118,711649014467035166),(1126,1148544912062988454),(1129,127006881996969),(1130,9408969986663605567636),(1131,8412688192242479177875),(1133,125357748715625),(1134,99135754568056224505602065),(1135,14020097521897922011165),(1136,812121612837113087063264665670),(1137,8523422693281852891271),(1138,37783433336941040001228877),(1139,959366238379032733),(1140,8560329707623531487365),(1141,12581242465404114894908),(1142,1040457422366900393),(1143,9335011878531736445081),(1145,262474119257666047147497807878),(1146,114860497212358231730036813),(1147,8449581680390435315848),(1152,1144040760464621673),(1153,126459139391593),(1155,4280113052794485399634),(1160,309516445471746788331390205984),(1168,14093884494344268242975),(1172,73752887527039391577047177),(1180,8449622206189340754073),(1184,126034796825896133218549796),(1186,8449622214435878797445),(1188,13221699716),(1190,54708505555060685084991561),(1191,314474552895283167754157989920),(1192,42373645531031201817337116636245098534),(1193,106113073414168),(1194,1031423831812808851),(1195,12752044179),(1196,140203236565190),(1197,8302007721203017785480),(1198,117661972889689),(1200,15302557813),(1202,1026943871617933408),(1209,17114325164),(1217,119688268305299409180672066),(1224,1376309),(1235,8560320667435773526149),(1239,9297825614070897082392),(1243,16979329088),(1245,702645111263600673),(1247,116561655111769),(1249,1008923977160794176),(1250,123159665344601),(1251,846776247090651269),(1252,14093884498194169839678),(1253,8560329705974398263431),(1254,1376321),(1256,3416421),(1257,12618009843414641926169),(1258,9002880402216092672153),(1259,3383639),(1260,3416445),(1261,959370086871089300),(1262,2535603292888878138225496202870816),(1263,309521885785522518650746675232),(1264,3383679),(1265,314474553190408551085338230815),(1266,84121498599454),(1267,7969952822025367494789),(1268,1067452076055625780),(1269,1144039660952993897),(1270,8006697660041149349940),(1271,1724943536254419032),(1272,8117540287063797440665),(1273,9335097435927727997064),(1274,274854729019115366590001463342),(1275,8377209640307959275337104757555287),(1276,7969808679346279424133),(1277,292183169190877665041144520784),(1278,3137889),(1279,1026919682362122292),(1281,977365238222061640),(1282,977365238222078024),(1283,9003002018649834406021),(1284,140203236565158),(1285,3416405),(1286,1040442027794571400),(1287,8006751703236677795904),(1288,73753182891143743537709225),(1289,8560329674633686073476),(1290,1044962122311188649),(1291,68309917077839401898541080),(1292,106114818867366),(1294,8006751703237483102272),(1295,8006598580850152505374),(1298,1035953273654026336),(1299,1026913084621266974),(1300,1035951070872674400),(1301,689132662241525788),(1302,7261830582517546880698291272876038),(1303,127008962560169),(1304,12752167047),(1305,7379386762146062336052),(1306,9371635122109512581172),(1307,262470492037476332793191841836),(1308,1098995419684708499),(1309,1035920283473354776),(1310,7969754636151019479173),(1311,134153036538004),(1313,8560329686729857687688),(1314,140203236073608),(1315,3514709),(1317,1134991228535865468),(1318,9297843613625530097688),(1319,7822144650911939199040),(1320,1044941227764777096),(1321,725165861937872960),(1322,1144040764491153513),(1323,3449209),(1324,14093884498193632993367),(1326,1035953270701236276),(1327,64381941429492603098791988),(1328,8560158544446727987336),(1330,1540284405183602758),(1331,1044941227764793480),(1332,905329639316308104),(1333,139648245465214),(1334,4686036001856426803260),(1335,314474553264218049226603929629),(1336,7969952819276588228756),(1337,1071984268623085677),(1338,1022608598670418695775146672215),(1339,7969714102104837128325),(1340,8560320698775009566884),(1342,711652310518341665),(1343,3449175),(1344,3137879),(1346,2576175540340953888138649257287712),(1347,127006345150639),(1348,139100905971886),(1350,2535603292888472296343975930331168),(1351,2535603292888472287334577115463712),(1352,812120101569158107083049582600),(1353,105565197107252),(1354,7674732831760427630725),(1355,12618104422856517156951),(1356,8560081976655388745861),(1358,539065757810709554696403300039671404560413),(1359,118207700779032),(1360,711647912471830561),(1361,139100368904339),(1362,83572748959768),(1363,139100368904325),(1364,2535588435190149223542019976560672),(1365,8412616123095850721344),(1366,12986944728738600509472),(1367,314466089824209518745889587232),(1368,139098421985304),(1369,810733700538114069),(1370,7708157486397560741648699153154068),(1371,1099004215777730733),(1372,2535603292888287801877792377241620),(1373,124523971592764575579807764),(1374,106115557138606),(1375,1098981675319574661),(1376,103915996954781),(1377,7084401004151520624668),(1378,14020088509750529646652),(1379,1098977826827509908),(1380,8265100695865148883040),(1381,864776896871931929),(1382,869298093987987615),(1383,1139534415010627648),(1384,138548733837436),(1385,8560320698775009263749),(1386,9335083944373252595860),(1387,1148555359906676895),(1388,29319919509905216216023072),(1389,123151745007640),(1390,9002898420463094104198),(1391,1126034062429536403),(1392,1126034062429560979),(1393,1040437078246555688),(1394,9003056068993060610221),(1395,1044962118485704840),(1396,309521885637935051961304080413),(1397,116558500888606),(1398,117658012532766),(1399,905329639316308121),(1400,53199193175658590463164552),(1401,126457260343401),(1402,7084252354570109820981),(1403,792726454291046533),(1404,11275534389),(1405,1099008066954502340),(1406,9002984003701568995476),(1407,14093884498192089227295),(1408,968391031027835033),(1409,14161526950),(1410,7674638247921580048417),(1411,103367843513964111937658905),(1412,77077544414117043620905126),(1413,954848893111279748),(1414,12752167078),(1416,7859218286896569548936),(1418,1044962122512515238),(1419,117661166739545),(1420,9002857884217955950761),(1421,13171538285660035973180),(1422,8302007728900404797638),(1423,292188911588520834529724375060),(1424,869298644079460476),(1425,1035932379846656168),(1426,2576175539735679267542296971943956),(1427,139650057699454),(1428,123158724812887),(1429,108203214755541698256355366),(1430,8560302678878136598664),(1431,14093884498192089202719),(1432,123155503644713),(1433,123158188458080),(1434,125906229428372),(1435,73752444805181622010978437),(1436,98966314860596),(1437,85772175327260),(1438,8486358055704008655001),(1439,7969898751339095335045),(1440,12544222866020157857817),(1441,8052963399303364421297108674953220),(1442,109961364054103),(1443,684627416702812225),(1444,140200686010534),(1445,4686036001856561020990),(1446,810733705035423876),(1447,103366240837765),(1448,123705259196440),(1449,7859218307238809895077),(1450,34439353320007497334100019086650666873569285840966),(1451,16913170549),(1452,1044962122310688903),(1453,117658012909654),(1454,10268737622),(1455,7969952822025031950489),(1457,124807187701924),(1458,124806717800596),(1460,812120101089506725772176728081),(1461,7139794463720405264970357685280799),(1462,105563384447006),(1463,14093884496542821785631),(1464,314474553190408551085539557407),(1465,8560262138231931338884),(1466,114852565098911130903347229),(1467,1031423832416747653),(1468,105563317338153),(1469,5829873742162616893465),(1470,105557411479576),(1471,123707944058944),(1472,9003029036947452944562),(1473,8302030247444471775368),(1474,14130498728526183006240),(1475,604184865318429938479321612420),(1476,8523409190730717003911),(1477,1139510222869700741),(1478,9335065929974743187604),(1479,123707138244660),(1480,972865490711117959),(1481,1071984270167023814),(1482,73752444949314401467441285),(1483,8117526769665832067124),(1484,314474552120375782775898505247),(1485,12080971928),(1486,125355601207437),(1487,968391031363379333),(1488,1098977826223325317),(1489,1139510222869659781),(1490,1144039663100477545),(1491,1026930676807311390),(1492,1026937276695650388),(1493,188022797295701),(1494,810733703222796349),(1495,16913301621),(1496,959382732328190084),(1497,15302295669),(1498,1026930678283706420),(1499,98966315237428),(1500,68916889244803528857551001),(1501,140203236540585),(1502,140203236565161),(1503,106389051208817217095868447),(1504,14315051745353585434628),(1505,564567155771003225575670390932),(1506,64079746868077093224218708),(1507,106389051204313617334009887),(1511,5756068777312087449624),(1512,73752924596187168736092313),(1513,106389051217824415410806801),(1514,1044928033289609351),(1515,981897982156210240),(1516,62870636594536924620849285),(1517,127006345150599),(1518,1144032513120829566),(1519,118210385412126),(1520,1144032512651067518),(1521,106390084249003342833516576),(1522,8449568167941815607444),(1523,73752592523266994365440153),(1524,12953534641),(1525,139101174407316),(1526,14020088509750529450013),(1527,69823915664422476025725064),(1528,604182749218571719067553030340),(1529,262470492148165809933201719312),(1530,1040453574143418569),(1531,8117540287062857719961),(1532,138552894587004),(1534,1148555359436914878),(1535,107598678076773038438522948),(1536,60451936342023283242221640),(1537,139101174407332),(1538,1720444884563615838),(1539,8449599694788474642580),(1542,134702322122836),(1543,7969952817076222886035),(1544,9003002018100078477460),(1545,8560194582591139094664),(1546,812120101089506725772310945817),(1547,7748752016770491319457928652120096),(1548,108312969494662),(1550,292188911957478236201142583328),(1551,76170185763930494244798588),(1552,2535603292888472296341775363342365),(1553,1148545463832068262),(1554,8043748802220925706372),(1555,1144020420103487504),(1556,13134604256868827963460),(1557,7121289985950399848601),(1558,7637744768021773295756),(1559,1148555359906676908),(1561,269902968788186869195566759980),(1563,1148544913740734630),(1564,127558852821167),(1565,981902380337037398),(1566,1148548762098712766),(1567,15385156583353704218684),(1568,61964717119179488180207756),(1570,117110941851805),(1571,9261364528668149719208),(1572,604183655912936430039030988932),(1573,117110136447109),(1574,127006345150633),(1575,8117540287059971965060),(1576,9372080983420290474079),(1577,1031430430090764457),(1578,2576175539736011349473519827648544),(1579,2576175539736011340464119670374431),(1580,119688342092277903713206338),(1583,8301994206003069091976),(1584,959366236432547868),(1585,1589822351414583366),(1586,8560262142083443769477),(1587,73752444949314404689027219),(1588,2352999702804366491168061698342932),(1589,15237582629114894729278),(1590,292183169117072673797705031709),(1591,2576168112700718175857000131002400),(1592,14093884498194169970782),(1593,127005539819679),(1594,2393611566755661710959759572860945),(1595,38388006927210597151375389),(1596,12027664488512367419431),(1597,108203214755541699263078479),(1599,8449568166842304110745),(1600,106389051190798420002734111),(1603,8560104498502151766149),(1604,1148544913740734662),(1606,8117540287063193264261),(1610,14966915271),(1611,292188911957478237300922712096),(1612,139100368904345),(1613,1008890438164185184),(1614,8154032906458754646076),(1615,314466089898014509989328732192),(1616,7969898762884168753285),(1618,13872483031964199878729),(1619,1144031963700273247),(1621,1044962122512015495),(1623,15237474527328661594185),(1625,7785431306752970793092),(1627,292183169190877665041144496160),(1629,309516445471746786130017910813),(1630,38388006895680449608409117),(1631,1855547925448163416),(1632,2393611566755661719966959632908317),(1635,1148545463832297670),(1639,7969952816526467080339),(1640,115465033918161135239618591),(1641,106114818891945),(1642,70126147096801536703266948),(1643,106390158035981836895911967),(1645,8449581680390569533588),(1646,1860039978726907974),(1647,9002984002601856114836),(1648,871547570167862407739535269919),(1652,35394955179117357827789532444312272984),(1653,1022438075987951764),(1654,12986944728738331992096),(1655,17614238560735380151456110419145769004),(1656,8560262141533687939208),(1657,106389051217826615440695321),(1659,1040457422433755271),(1662,8449599694788474871961),(1663,9003002018649833898131),(1664,138548733771862),(1665,8781695141207319584934),(1667,7859209275848755658886),(1668,130857387729065),(1670,6235684119378567299088),(1671,1134991227730559100),(1673,2393564521407059343750802237030431),(1676,9298059812248247607377),(1677,70125667467947571225632921),(1678,1071984268623061157),(1679,1008926177124515936),(1681,60754758119759446761586712),(1682,571989053166296435671879008280),(1683,1044931881915957381),(1684,17047535735),(1689,990909029500002437),(1691,1022421581635739802),(1692,12618144951954360123423),(1698,963883583378350217),(1699,8412674663849263308932),(1701,7969952809929397239961),(1705,972865490711109768),(1709,8560104494653659881605),(1710,1035932380047982760),(1711,8301994206003068993669),(1712,7969952794534355206277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1804081810d1425 0x144023840e870f 0x333c207c1ff1426 0x132a221cc4b0a46) (w 0xc441fa88d307de 0x103c25180e713e6 0xe1c2218c4b0d82 0x16ac26881071896)) (q (w 0x1c2c09280570c02 0x1c2c360812504ba 0x26dc02bc0570c02 0x2fda092c9cd020f) (w 0x1a2c2e3425d8a36 0x27844eb8b6f0b22 0xe1e0788cd48623 0x10020a0c4a10281))) (q (q (w 0x223a025c40b0096 0xd541ef43f5946a 0x49402b888300ae 0x3ec4184057820e) (w 0x15e3978056824b 0xf7e23f84850029 0x15a1c2c05f0709 0x135202bc10705be)) (q (w 0x127426b4107877a 0xecc27a8214877b 0x103e0ff8b0c842b 0x8564eb87ff0429) (w 0x872221ca2b0269 0x76c336828515e2 0x6ae03d81ab0112 0x24dc4828789123d)))) (q (q (q (w 0xa1616f82e105b2 0xa1614281111111 0x7fc0ed80090589 0xa144d645598556) (w 0x247a142c98f1372 0x1f145cf856385b2 0x14244c08971023e 0x45c08888890a02)) (q (w 0x1cb449b45d5931e 0x3ec5bb467185be 0x241416089368cf3 0x1b1c55f82e105be) (w 0x1f1416c891f0556 0x2aea33fc117023e 0x8cc2a280c10ffe 0x2d244c089b5058a))) (q (q (w 0xefc0ed8c030582 0xb8416f8905126e 0x1f1436682ab0c52 0x180c4c78117023e) (w 0x266c33f8563134a 0xa144dc898f0ce2 0x6c3e242338baa 0x2222142c019002a)) (q (w 0x8ce4c781110466 0x2e4a2eac3831851 0x1a6427046718cb2 0x1b8430189ac8cff) (w 0x20ec4b88a570796 0x14042708771129a 0x22ac4c086990aa2 0x1f144e38c4b157e))))) (q (q (q (q (w 0xb0401c811f134a 0x227448f89370556 0x18a408b82d905be 0x1a664da86ad0d96) (w 0x183437081390ba9 0x24dc1608039134a 0xb6416f889d123e 0x142c288898112e2)) (q (w 0x1b2c356869909c6 0x8cc0888889136a 0x4444448389131e 0x1b244c04139931e) (w 0x2c437087d30a02 0x45c63283748163 0x26b41e584850802 0x1804306860312e2))) (q (q (w 0xe408f89a50162 0x1bfc1798563113a 0x211c4e889d914ae 0x1b2c356871d108a) (w 0x18bc3148389136a 0x137414288890c56 0x4e42b985990b2e 0x2c64c782330222)) (q (w 0x7fc08b8d270f89 0x180430189ad053a 0x1abc4238a570dc2 0xe42c289a5180a) (w 0x47c08e82c11196 0xb8416f8905126e 0x22244c786cb0a0e 0x53448f41399336)))) (q (q (q (w 0x263c08880b10272 0xe1c26240b18466 0x1a3c2694139898e 0x24b20a6cc7b089e) (w 0xa1643f823385be 0xe1e28084ff10f9 0xe264968057125d 0x158e48a80a3122d)) (q (w 0x13822eac2d91101 0x20c112462f878a 0x1b2c4ca40839a4e 0x1664288862e8d33) (w 0x23f4307898a8c5f 0x30ec05184f88d7f 0x1c2e24387048de3 0x1c3e35886b31229))) (q (q (w 0x19f6381867d0e0d 0xdd20a0c55b0281 0x1eba381c11f022e 0x1f8a383c1ff1ab6) (w 0x25540ee85d317aa 0x1c1e300870702be 0x131c265852f0add 0x1f4489472d8d92)) (q (w 0x40442d476990aa 0x1dbe03e807710a2 0x22fc42e81011801 0x40609a8b910ede) (w 0x14e4ac80531411 0x103636480f90819 0x1dbe1bb837909c1 0x723c4c4ff1521)))))) (q (q (q (q (q (w 0x15142a587e90ea2 0x449747518a6e 0x20260eb821c900b 0x171a421c0b50241) (w 0x284a2e3c49b0b0e 0x7fc1118bd500ea 0x15c4bd485d8206 0x1443bd48d98146)) (q (w 0x188c1ca80c9080e 0x2af439240c98102 0x245c02b85628e4b 0x10b6219842c8ac7) (w 0xec663d83b107cd 0x12ca482c455146d 0x31e42f8499d904e 0x158426345f18be6))) (q (q (w 0x2676358899c934b 0x347a206c5610819 0x1dbc4f285130b0a 0x134420c841f084a) (w 0x17c63d585f0935b 0x13124dbc0970615 0x1f4441c49c18d92 0x1f2617082d90f92)) (q (w 0x14dc2a58c610999 0x2d7c3a149cf8d92 0x1aa24f2c4e309ee 0x14644d249f38556) (w 0x28063648be6934b 0x1366341868b09b1 0x872144c6c90511 0x3c4265468383fa)))) (q (q (q (w 0xaac0278b489437 0x3bc03a85589443 0x1566081810d103e 0x1b2c3668995131a) (w 0x15cc1a389509447 0x1ca44c489c51222 0x25a431282270ee6 0x228c2a88179129a)) (q (w 0x240f781f70cda 0x25e4162899305e6 0x312c0ed80751716 0x4244618a230556) (w 0x26341d4898b0c06 0x220416a89170ab2 0x207a2acc9cd05be 0xaac16581db0206))) (q (q (w 0x27244fe8ce08ee7 0xcc43b986c31326 0x245c5118ca71186 0x273416f888105aa) (w 0x1c444e289791312 0x1dce16f88810212 0x254606f80ef103d 0x245c16f88810ee6)) (q (w 0xb7c440810d05aa 0x220407785588ee7 0x2d6c16a891705be 0x22043b989950ab3) (w 0x312c5ad477385be 0x220416a89170ee6 0x276a3b9c9cd05be 0x76c5ad49db81e6))))) (q (q (q (q (w 0xb7c44089cd13fb 0x254251ac2d5122e 0x19a24a8c2c5021a 0x20fc3d0835b0c4a) (w 0x2e2c4c985510fb6 0x5e44a882f316b6 0x1c46188a30662 0x25e44ae81090102)) (q (w 0x273436e8a35001a 0x245c15582df1102 0x19a64ca877305aa 0x26342a8860314d9) (w 0x25e400387e71146 0x254417982ab001a 0x264c2e9898b00ea 0x7dc25e40079716))) (q (q (w 0x25342a888a31582 0x262c4c9800712d2 0x288c2e980751716 0x2544155800d12f2) (w 0x19a44fe899516b6 0xb7c44082d5122e 0x2532003c773139a 0x156400344bd8aa2)) (q (w 0x207a003c2df1102 0x2ae22acc06900ea 0x1cec15f868d0d22 0x1a2c63642bf8d6e) (w 0x2344653866995d2 0x152c27786cf09a2 0x1a340d183e28d1b 0x1a3630786e087c7)))) (q (q (q (w 0x12ba348c5451379 0x1aec50589d10482 0x16c36a82148483 0x15242dc405b80be) (w 0xf44338405f88e6 0xdce01b8372842b 0x11ce66d839519a9 0x242a338c3df0815)) (q (w 0xb64170892503ba 0xcc5ee86bb911e 0x132c01b8bdc8dbb 0x261c362849f0a1e) (w 0x45c5f046dd8dba 0x1aee36e86ba8e77 0x1b762b2855b0029 0x223a3b9c3d11639))) (q (q (w 0x242c0f582e11a8e 0x223a35dc9870d76 0xdc59382e11602 0x1aee4c3890b0d76) (w 0x22ca3edc6c918cd 0x1cea3baca2d0eea 0x223c16c892503b6 0x207235dc6bb0222)) (q (w 0xb041698a3903fa 0x76c37d82ab0d92 0xb64485892503aa 0x2f40ac47e785c2) (w 0x1bec21c48b3816a 0x51e29981468873 0x10e23f3c7e7130d 0x1f6a21cc16104b6))))))) (q (q (q (q (q (q (w 0xb7c49e47db8946 0x152c63a47e78fce 0x76c53549518d5a 0x223c4e682d5124a) (w 0x2c1443549fd8fce 0x2f4c2d98c2708da 0x1b8441687f10b5e 0xac01781df174a)) (q (w 0x13bc35686cf14d6 0x26ca435c9770afe 0xc2c09987450f1e 0x22c407681ad0872) (w 0x25dc43585370a96 0x15c4de86ad0a36 0xaa221cc9a10afe 0x29ac01987a307c6))) (q (q (w 0x268402b89bd0872 0xaa61a581fb124a 0x6e453580330f45 0x26544c382a90a32) (w 0x223c4fe893d0d76 0x5ec2d942a98fce 0x6344a8434b8a96 0x1f9c16b83f487c7)) (q (w 0x31b21fac2a91216 0xbcc4f5854b104e 0x28fc2e9819911a2 0x249453586c90212) (w 0x1f9c44786cf1322 0x26f415489fd127a 0x2654277898700ae 0x22744d083f50d76)))) (q (q (q (w 0xa7410f41998552 0x2654088888e8553 0x10e61cb8a1a87eb 0xfd628384ef07e9) (w 0x269235dc55b0991 0x39c264478f81da 0xdda3d1c6c90946 0xf6a3f3c0330172)) (q (w 0x21ae008807717de 0x4d4264802d1761 0x6bc2b0878f1722 0x105c210856e92a3) (w 0x27f62be8c54934b 0x5250dc4fd17c5 0x1c12511cc25078a 0x28b6296845d087e))) (q (q (w 0x41608781051071 0x1c1251ac10b116d 0x4543b74a418906 0x4407e476f8236) (w 0x1206240870a9493 0x20e2385c4cf1231 0xa6c54c4a5b822e 0x16c43da8b6894c7)) (q (w 0x29ae08e88b68f6b 0x151435b849518d1 0x27743458c6894f7 0x152c43a859509fa) (w 0x29aa2cac6b7112e 0x140c1f14a838b0a 0x2a2e5c289c887c7 0x2b7a548c4ef1231))))) (q (q (q (q (w 0x127c05a84c90a62 0x2bea54cc5c90d8a 0x1c141cd8a9b8c8a 0x23a441c8a99042a) (w 0x18442e488f11396 0x1b143008913071e 0xf2c5168400842b 0x1b40d04a9997ea)) (q (w 0x89a0d0c40700f2 0x77c3bf86738ce6 0xfcc3828117084a 0x6841e68893090a) (w 0x296a1f9c3950f86 0xf341f9840b00f2 0x23c41ca87c30342 0x9e454c891d0c16))) (q (q (w 0x6863008215072a 0xf2c3ca8c650e05 0x45c6938424842b 0x9e6374829d03fe) (w 0x9e2082cd330209 0x1c14082887511c6 0x854242845d145a 0x2ed452e89ff17ea)) (q (w 0x296a082c6010342 0x23c430089cb11d2 0xe3c2e489130c22 0x416082850d176a) (w 0x79c29b80330999 0x248c31c86470ee2 0x173442c8afb0bce 0x184c2e485ed0d8a)))) (q (q (q (w 0x8561988b4a8343 0x24521f9c11103a5 0x146422ec9170002 0x65c48647958a26) (w 0x127c28784e090b3 0x272e51a88749127 0x158a51ac1930306 0x77c52e4a998222)) (q (w 0x2a640d488749573 0x180413c8a5c8353 0x1e41134279823e 0x77c5318491053a) (w 0x45c08f842504f2 0x10fc2b484210c02 0x21d43748b9b0352 0x2aee2be876c84f3))) (q (q (w 0x1ba413c891709d6 0x11b42dc87eb13ae 0x245448c84fb0a6e 0x26dc0b9427990ea) (w 0x2e6c14d833f06d2 0x24340bf88b709d7 0x21d40c98855032a 0x15a4299827902ea)) (q (w 0x6a4516856d087e 0x23c213cc6d71232 0x15b65da8611177a 0xe3a4dbc6cf1671) (w 0x1dfa2b6c9130ada 0x21045db8c2f0cce 0x256448e860b11e2 0x308a1fbc3f107ee)))))) (q (q (q (q (q (w 0xfdc52e89ff03fe 0x27fa1fbc60107e2 0x344a3abca5d0eae 0x2b5c48688b71542) (w 0xeb424686570e56 0x2464516853712b2 0x1dea3bfc56d0eae 0x2045db80110732)) (q (w 0x1dfc48e860b11e2 0x245c24a83f70eae 0x1804516856d0222 0xfde4db891909f6) (w 0x249459c857d13f5 0x13ec29b846d07ee 0xf521fbc9b71232 0xe3c5da895900a6))) (q (q (w 0x14c41fb827880a7 0x24540d4843f0ad2 0x44443a42798b76 0x12062ab848087ef) (w 0x117c684456d84f2 0x1844478843f0e0a 0x117e5da838f1226 0x15f42d78a750fd5)) (q (w 0x117c2108053124a 0x244c1c7861111e2 0x13bc300853708da 0x41448b856d1232) (w 0x199c684405384f2 0xe5436285c90bc2 0x3c0708d0688bf 0x12ac4f680810996)))) (q (q (q (w 0x2492007c4a107ba 0x16e43f58bbb14ea 0x156c44b8855031a 0x38648c84ef0a6e) (w 0x2dcc43a8a0d0dd1 0x14c1cb84bf07f2 0x1db21fcc60104f2 0x3c43a86e914ea)) (q (w 0x238c070869707f2 0x16e43f5860108be 0x14c2468855031a 0x11b429b855b112e) (w 0x245c2b6891909de 0x2492007c279020a 0xe54486872b0342 0x276400789ff139a))) (q (q (w 0x21540c685b90fda 0x13bc29b846d091a 0x41448b856d1232 0x156c44b84a100a6) (w 0x17bc56c400f84f2 0x1cac492857d14b2 0x13bc2dc87eb13c2 0x38608289171232)) (q (w 0x24340e989ed0191 0x23c442a818d01c2 0x247452e860b091a 0x11b42ad8897001e) (w 0x6a449184ab0a6e 0x9e4082856d1232 0x14c1d2805307ba 0x184c18c400f887e))))) (q (q (q (q (w 0x18e41be874711e2 0x1dc41f38c150ede 0x5fc4ec87b9116e 0x1b8460e8825105a) (w 0x1ba439589250d96 0x13841d6811110ea 0x1492029c9130d5a 0x14dc23680530222)) (q (w 0x24640078923145a 0x16ec2b4852f122a 0x1db2029c1a9087e 0x307443a86e90d96) (w 0x21542708a350a2a 0x14bc029848d0796 0x28b429b846d0ad2 0x246400786ad087e))) (q (q (w 0x14e0d489230b76 0x156c44b818907ed 0x21540c9887481c3 0x1c1422d846b1126) (w 0x16bc2c288b701c2 0x1b8460e882d0fe2 0x28b429b846d0d96 0x246400786ad087e)) (q (w 0x14c0d489230b76 0x21d439586e881c3 0x14c516845b1126 0x29120d0c0e1124a) (w 0x24344e681d300f6 0x24940d084910e56 0x28b40298bf501c2 0x2432029c5bb087e)))) (q (q (q (w 0x156c44b872b031e 0x1cac42c885481c3 0x249407087050906 0x20b43f885af0afa) (w 0x1b3c48a86e1183a 0x11b402989170002 0x3c356843f0a6e 0x6a449185bb1232)) (q (w 0x244c5fa891480a7 0x13bc28184fb122e 0x28b42dd891900a6 0x13bc59c887480a7) (w 0x120448c40e18a0e 0x9e62dd89188343 0x14cc275431981c2 0x215445b84830e0a))) (q (q (w 0x6240c9817f112e 0x10fc51681230dd2 0x24743668c1d02ea 0x248c356800f00a6) (w 0xc6429b846d0352 0xe962c2876c8327 0x61453543f99396 0x1fc42d783f9121a)) (q (w 0x1b3460e86e1105a 0x1ab40078053123a 0x14dc23681a91246 0x64e13c81930632) (w 0x215444b81411481 0x1af40cb818f116e 0x10fc29b846d183a 0x14c48e86cd0d5a)))))))) (q (q (q (q (q (q (q (w 0x245c00089150632 0x6a4491800f0326 0xfe6395890c84f3 0x2454240891904f2) (w 0x3c0c989170002 0x1fc415181a084f3 0x9e449286e1105a 0x64c48b8001122a)) (q (w 0x14c48e86cd0632 0x6a449186ad001e 0x2bea007c53708da 0x95412840538c8e) (w 0x7fc5738925044a 0x23ac4ce419394ea 0x9e63128d1a8343 0xc6639883f31219))) (q (q (w 0x117e2cf85a30e09 0x16da08ac1151071 0x32ca235c58502fe 0x105c2d4448180ee) (w 0x45608d81148907 0xf9a062c0c50e31 0x1604237871508ae 0x1fcc34384488237)) (q (w 0x1fb43f78a0b14ae 0x1126281860d0b66 0xf9c1f6803f0785 0x203c32987150b5a) (w 0x46c3df87870f56 0x1bf4118871c807f 0x208c17289d913c2 0x1b845a58a6d104a)))) (q (q (q (w 0x1e9a08dc6cb0dca 0x1c744e4864d0652 0x8c636587eb13c2 0x12ba1e1c07117b1) (w 0x198a066c0cd0932 0x2d2a1f6c67b0e56 0x304448a44918652 0x1bec44b869b0a8e)) (q (w 0x2bc0eb8c190362 0x1c457b8027043a 0x9e29b81171072 0x248a24cc54b10cd) (w 0xc2c39883690922 0x7dc24c88970362 0x141c0918b9b004e 0x176448d40278542))) (q (q (w 0x18c401184918386 0x17441c812701ca 0x247408383b9003e 0x448a81fd03fe) (w 0x244c29b84d5123e 0x36c01284908047 0x72c41c812701ca 0x87c693805500da)) (q (w 0x18943a9802314d2 0x113429b89130f7e 0x16dc2d98ced17a6 0x27444eb87f109aa) (w 0x124c347849d0eba 0x2094411882d122a 0x1b840008907105e 0x1b3c14e891f121e))))) (q (q (q (q (w 0x8e39a89190292 0x70c52e83611899 0x20e415984a301ca 0x2f4c29b891300da) (w 0x1cd448c81750b66 0x349c112819f116e 0x702012c601053a 0x29d408189250682)) (q (w 0x70c0898a5d189a 0x180415984a301ca 0x1562d58105122e 0x1e411181931571) (w 0x245c30080551072 0x1c245da4055820a 0x4143008055071e 0x176655819280ab))) (q (q (w 0xe54534825d1525 0x180402e838f00da 0x2ed206dc105122e 0x36c0c9ca5d11c6) (w 0xf2429e405580aa 0x1741c780db80da 0x41448b86010326 0x334432e892480bb)) (q (w 0x18e42f7829d0cf6 0x1a2c58a89dd123a 0x274c2bf8741075a 0x1ab4374819f116e) (w 0x64e367860102ea 0x21d463f8709071d 0x41448b86010326 0x29741e38bb48327)))) (q (q (q (w 0x156c382805d0326 0x15429b800f0aca 0x1563f589d713c2 0x245202ec079134d) (w 0x1d04115849500aa 0x39426640558a0e 0x245436283950946 0x245c02a85370a8a)) (q (w 0x180402e8839022e 0x245202ac1a91246 0x16141188467004a 0x5d452e872b124a) (w 0x2464283819f116e 0x152012c6010366 0x246404e8025027a 0x248c0cf88b70366))) (q (q (w 0x12543a040258352 0x18e44ee40558a8a 0xe540e185e10a6e 0x2d448b8055122a) (w 0x1a7c3718585022e 0xbc469b89250d2a 0x90c15981430e56 0x77c0ec88390df6)) (q (w 0xc2c0fe81a91246 0x1bec173405d83ee 0x71c42081550d3a 0xe5425180e50386) (w 0x245a09ec2b30616 0x4f448a8055022e 0x17411380791072 0x7dc0ff8a5d053a)))))) (q (q (q (q (q (w 0x6a4491802503fa 0x141c0cf88b702ea 0x9630081b31232 0xa744768cf70105) (w 0x941c78bb503fe 0x27430086db0dae 0x17643a86e91736 0x248c356816d0045)) (q (w 0x245c2b186cf0afe 0x3c45ca40838a0e 0x50e2bc8a36827b 0x297a0aac2dd1219) (w 0x62464b419381ee 0x337c2b286ab112e 0x19ea0d9c5070a6e 0x2ecc14e89e90c42))) (q (q (w 0x2e6c37486ad0d5e 0x16cc3f78a570dc2 0x1c1445b846902fe 0x127c28381b308be) (w 0x1b2c082811110ea 0x14b400785370ae6 0x16642ae87048383 0x70629681c11232)) (q (w 0x1c140e3c39d0e05 0x70426385970b32 0x120c1ce811484bb 0x9342ed42e7898e) (w 0x14ec51b863d0dfe 0xccc2d989df182e 0xb9c22f88b702fe 0x27843f88c7104da)))) (q (q (q (w 0x208c41689d113b2 0x141c3708b4b104a 0x246c372825d1232 0x1b04362837d1246) (w 0x70426484c70d56 0x127c48f890f0ae6 0x414388811110ea 0x2ffc01f41c18d96)) (q (w 0x14ec4898a370c7a 0xccc60b85b3072e 0x1ee43f88703066a 0x2d2c4ef89d113c2) (w 0x2094411882d0dca 0xdf437089231236 0x131c35586c10d8a 0x134448f890f0992))) (q (q (w 0x141c3658105093e 0x44443a817f0b0a 0x132c1d08702807f 0x127c37086ab1766) (w 0xc64491424d820a 0x161408a88b684bb 0x188433d864d0e3a 0x1dc431c8919053e)) (q (w 0x2374478885504ba 0xe541d0891305c2 0xdf40888875020a 0x45648c800f0a6e) (w 0x69c0ce8bad1219 0x5d42d98585116e 0x2bc15086e8833b 0x21540168031033a))))) (q (q (q (q (w 0xdf41ee88dd074e 0x296a018c50714da 0x676489811f072e 0x26454a81a70dd1) (w 0x6242d98585116e 0x248c2b38811112e 0x23741d388550062 0x3c08a819d07ba)) (q (w 0x20944ec81050a6e 0x1fc43dc882313c2 0x2464283824d105a 0xdf4365811110ea) (w 0xc401f8a6a8063 0x62408d40319232 0x2662c28cf2807f 0xc4263853714d6))) (q (q (w 0x141c126882d0fe2 0x1b2c08888751232 0x29b45d68b8e8063 0x127c5c68923020a) (w 0x14243178912822b 0x15842ab8705022a 0xc408888750a6e 0x2f42124115893e)) (q (w 0x127c51183970a6a 0x17040dd86e8817b 0xf9c030846d10aa 0x1b8441687b907d2) (w 0xeb405e89130a12 0x1a5433f837d0f06 0x1ab408a84c9098e 0x127c0188b8d1246)))) (q (q (q (w 0x1b2c082811110ea 0x71c26340318382 0x2a0c0d940618062 0xc4030855d1232) (w 0x4140888875093e 0x65401f40318d96 0x1b8441687f10b66 0xfe36585070d5a)) (q (w 0x1bb451b82fd066d 0x1b9438c8c7104da 0x64a030c7bb0f3a 0x1cd437440bd823e) (w 0x6760888875022b 0x2eca0d9c54b007d 0x1fbc52b86e10452 0xcc26285370132))) (q (q (w 0x4745a688b7006a 0x141c01886cb093e 0x248c36081491736 0x21d40828a830366) (w 0x225a0ddc91f0222 0xc601881bb017a 0x246200bc0171491 0xe32018c031033a)) (q (w 0x295c3708bb30742 0x1b2c08284e30fde 0x11b401340bd8062 0x1614374846b0132) (w 0x248c35686e0804f 0x2f63f780bd14ae 0x45c08f8839004e 0x2e6c365810509c6))))))) (q (q (q (q (q (q (w 0x142c48c811110ea 0x1412013c8b70062 0x9c2c28855017a 0x47c08e8839116e) (w 0x44443a8b9b022e 0x414286891309c6 0xc428589190d96 0xc61858368804f)) (q (w 0x1db205dc6ad0175 0x11bc64040bd804e 0x67632f8c2e820b 0xb4a0ddc3970e05) (w 0x5320e0c7210d42 0x40c3f4414d889a 0x180c37041c7821a 0x9c2114c97d12c2))) (q (q (w 0x874126c2e904ae 0x8a6366822884bb 0x30da138c50910fd 0x1b3c34c42e78d2e) (w 0x9ae2f6826a85d3 0x1b82178c18f1841 0xf3c3f242fd8c1a 0x1b1c2e48ae48633)) (q (w 0x17240f18b870c2a 0x2d451f438d8d8e 0x172405f86a905da 0x90a05fc6c70556) (w 0x1b1c2e4820315ca 0x97c16642ed817e 0x97e36381e30bc6 0x2fc17680b5096a)))) (q (q (q (w 0x2dda05fc2ab0b92 0x1b1c0f287770dee 0x90c2548b8085db 0x1bdc3238421059a) (w 0x7943bb85e307aa 0xa166c6c70022 0x2f6a001c5c9040a 0x2fc1c688130df6)) (q (w 0xe362e482ab05da 0xc9410282cd06ed 0xaac2e485f90bee 0xc641ba42cd817e) (w 0x97c2f380350dee 0x1b1c15585c903c6 0x19942f041e3817e 0x1724001837504bf))) (q (q (w 0xbb416680bf0d8e 0x2b92001c2ab0b92 0x19643c542cd8d8e 0x179c569837485db) (w 0xe3e1708830864b 0x8141928c1904bd 0x1b1c2e482ed0bf6 0xc92176c003017e)) (q (w 0x17dc102837703ca 0x2fc36385c90bf2 0xe5412f42058006 0x1724001820505da) (w 0x19942fb40038d8e 0x79460c83770bc2 0x1b1c2e480bf064a 0xbb61e987e4840b))))) (q (q (q (q (w 0xdd41cf86590029 0xe3e088838e864b 0x90c252832504bd 0x17ec2fb820303c6) (w 0x81405f86c70556 0x97e2e4800305da 0xe7c00a84a50879 0x78c1bb81e50bce)) (q (w 0x81405f86c70556 0x97c1e885c905da 0x21b2001c6130006 0x2af455b40bf85fe) (w 0x21da0f1c6c70df6 0x60446241e5939a 0xe6c2f0420590c6 0x156c00b425f8d8a))) (q (q (w 0xbb625084cb098a 0xc9624b853f0e9d 0x14a092c0e70249 0x79a029c6c5072a) (w 0x14c152840110d6 0x146c2e48605072a 0x8b6172822c8737 0x201a04ac6cd0129)) (q (w 0x14ec677439d8d8a 0xe7e67685b30b6e 0x12c21d3c0031191 0x10bc47040cd819a) (w 0x20944ec842d0ee2 0x1b2c370882d0f72 0x9b463843d18d5a 0x185c47443d387c2)))) (q (q (q (w 0x10f63648a3887cf 0x4920c9c0f90325 0xc4c58c412581e6 0x117e3628bd0889b) (w 0x78a234c695188d 0x33f45dc41e3867a 0x120e306878888d7 0x8b2248c6af0d19)) (q (w 0x18ac3c0422d8c52 0x53e327814e8933 0x29ea0a6c6d50299 0xe0c12044a589ca) (w 0xdbe1b78b428483 0x4e2254c57f16d5 0x146c06441398d8a 0x12c62b989ac8193))) (q (q (w 0xeaa25ac6d313ed 0x19402d43ab8daa 0x1960bb808480b7 0x182042c6d30bfd) (w 0x9cc04d4061980a 0x244a054c0af0152 0x18244d842738e0e 0x4343f044bf92ea)) (q (w 0x7fc0818bb51ab6 0x9cc3068601145e 0x7745ea882089d7 0x24740af89550ba6) (w 0x1804139860909d6 0x2b0403681f889d7 0x13a405945058e4e 0x2212059c0a3111a)))))) (q (q (q (q (q (w 0x182430688870006 0x149616f81d310fa 0x40c0ed80510fc1 0x18045da815f10ba) (w 0x2f52296c2730c1a 0x23b41ec891d03ba 0x180413986090a5a 0x9ce16a852509d6)) (q (w 0x21745b980371659 0xf6628e80810c02 0x13ae4648603118d 0x14964d886031351) (w 0x1494209872914a9 0xf640fa83ad09d6 0x42427484950d9e 0x4051889d04e6))) (q (q (w 0x2f541bb441389a2 0x14b62e9895503ba 0x7d2297c871176d 0x1804209852f0a5a) (w 0x444e827305aa 0x141443641f589a2 0xbcc394888f164a 0x18041d480390182)) (q (w 0x104e0e982df113a 0x44c08c8d231485 0x103c44780b310de 0x223420983450e52) (w 0xb7c13981f503a6 0x125435880a309a2 0x2274000860109d2 0x1f220facb510167)))) (q (q (q (w 0xb141638b4f0172 0x89c02487990d8e 0x1804629870d043e 0x1f1a024c89d03ba) (w 0x2e635885510f9e 0x2e456182870845 0x24ec372803905e6 0x77400086010146)) (q (w 0x2cc44e80010092 0x2e637280b88093 0x103c37d81d50551 0x2a045d5427383fe) (w 0x284a209c591165e 0x44c08c8a4300f2 0xca449584131172 0xc1c499840f0c1a))) (q (q (w 0x7d402487351276 0x444e86010146 0x78c52a40498166 0x7d630082730682) (w 0x2cc024873516fd 0x108e1598c4c8093 0x2cc0248735045d 0x1e4c1e78c188093)) (q (w 0x40c30683271256 0x1804183893310ba 0x21740ef887a845f 0xe641f78b728a0b) (w 0xc9c4958a1d0f26 0x8bc28289350c12 0x227400086010b56 0x12639a80b30092))))) (q (q (q (q (w 0x77462980670551 0x2a6a033c5c9059a 0x72463840b38726 0x3664b980d88393) (w 0x2422117c5870755 0x1cf2166c9a90c1e 0xc9e50a88d30d2e 0xe6644f86091151)) (q (w 0xeae4ba86111211 0x23c21f7c0031225 0xfbe1f786110006 0x9a2282c54b13c5) (w 0x9a64bb896b137e 0x14b64bf860b11f5 0x24ba297c0a312f9 0x126229ec92d0092))) (q (q (w 0x16bc328826d08a2 0xb122b3cb4b0e3a 0x39467f456d81de 0x28c02b897e8af3) (w 0x115422b871c8b3f 0x1144227871c88ab 0xe8467585e6889f 0x2c42228c6c503be)) (q (w 0x12622d1c07d01e6 0x9b422b825305ca 0x2a144ee8c570646 0x1514372857d0da6) (w 0x261402489928b53 0x18d22d6c5190a26 0x158464641b7836e 0x314c386821e8b77)))) (q (q (q (w 0x9cc29245c183ba 0x1e43aa45db8c02 0x248c3e885da8bc7 0xb7c16c81691276) (w 0x248a2ffc00105c2 0x12ac1c686139322 0x26c402487370c02 0x416689090c16)) (q (w 0x7fc0ef8524871b 0x204c31b8d27044e 0x4300810d0206 0x223439b838d053a) (w 0x1dea1c6c0490bfe 0xd442e84bf025a 0x18dc52580110066 0x426881030c02))) (q (q (w 0x12fa317c5ff111a 0xbbe300885d05de 0xbbe17781d715a1 0x26c430182d5135d) (w 0x180449d82ef04a2 0xe342ff888d0002 0x77c113462f8c5e 0x18dc525829d0c63)) (q (w 0xbbc12881030a4a 0x2234000862f0c02 0x24ea177c38d0bfe 0xbbc39585ff939a) (w 0x2e8456842ef871a 0x18be1778c0d071b 0x18d61778c0d147d 0x18bc60789e71495))))))))) (q (q (q (q (q (q (q (q (w 0xf6a31bc2ef130a 0x102c02886538c32 0x131c20b843f0806 0x1a9c1658b530e5a) (w 0x134431a83130c6e 0x30343178131025e 0x4be0dc82ef130a 0x1fac5b483530b61)) (q (w 0xd4e3ee89d70f6e 0x27c41be85370f69 0xd4c26b849316be 0x4bc4ba83ab1a32) (w 0x233c2bf86cf09de 0x6d40d1899f10d2 0x26140ba81b90262 0x4be317890905de))) (q (q (w 0x30341558b371a1d 0xd4e09782ef1722 0x16c609e86a7166d 0x275c3f8836f1539) (w 0x20b42bf817b137a 0xbf44678b491046 0x29c2308097009a 0x257c4da8295015e)) (q (w 0xa5600f84f30d9e 0x15fc1d987b314c9 0x1bec54388cf1362 0x346403184f30212) (w 0x26a45d7829510d2 0x19e45908309005e 0xaac56382c90596 0x22bc1778c0d130a)))) (q (q (q (w 0x18bc1d5812f1212 0x16b44cf813312ea 0x204a017cad106a6 0x146c6078ca11722) (w 0xbbc4c2812f005e 0x18bc4e6402f8c5e 0xb84446412f9276 0xc30942959212)) (q (w 0x2424166860b1362 0xd4e2ad81c2859b 0x3cc09a85b115a1 0xf7c201436f8d92) (w 0x55c01785fe8757 0x2afc4c9800d06e6 0xe3456881110556 0xdbe1b786c901e6))) (q (q (w 0x3cc09e802b0d25 0x3cc1c689cc827b 0x33721c6c93b0d92 0xe32230c3b30afa) (w 0xe3636482ab13aa 0x264c1c6802f025d 0xbe079836f0a1e 0xbc4c282ef1a01)) (q (w 0x4be0ff8a66805f 0xce437d870d1011 0x34cc5158c4e86df 0x248c48a85370a96) (w 0x2274548438d8352 0x46a2d6c8f10922 0x2ea2d8c5b302f6 0x27644e8863d042e))))) (q (q (q (q (w 0x29b40a5811a842f 0x295c29d852b0b66 0x15f4277882d0fe2 0x14ae2be83d28297) (w 0x1da428a810f0eb1 0x5ec43a8897021f 0x17fe0ba891302fe 0x208a087c10f1225)) (q (w 0x2f02109cca50426 0x9dc59146138f0a 0xa3614c828c8c5f 0xcc40c285850645) (w 0x105c21085688533 0x33540158a78882f 0x318c5df46358d46 0x17bc54246378afe))) (q (q (w 0xd6636a857d06b2 0x31232fc1d702e1 0x198e2be86e50d96 0x1a9400580791071) (w 0x18046268119025e 0x1ab426886e11736 0x198a005c8531246 0x1fc460b87bb102a)) (q (w 0x2c411882d13c2 0x243c48f88b70226 0x14ec37286cb0bda 0x198e42989230a92) (w 0x305c3dd88150189 0x208c41689e10fe2 0x2d6409040c58afa 0x313409786a50566)))) (q (q (q (w 0x3143708b9b0c02 0x17b4194866302c6 0x1ab427b84d10d96 0x243c16f890d0dca) (w 0x248c2a4853b123e 0x23ca062c12310a6 0x274c229804307ca 0xcfc331404382d6)) (q (w 0x1fc42db8043116e 0x211c424876114fe 0x31438c8b4b1096 0x1b2c2f6853b0a92) (w 0x24342be86e509ee 0x48c429892305be 0x8c45cd4043923e 0x10c01f85b30c02))) (q (q (w 0x214c49184f7123e 0x2e6a021c57d0246 0x2e19f800b0846 0x1ab43b8822d0e01) (w 0x115426a40c58dca 0x31429d854913ea 0x278452c852b07c2 0x209441189d913ae)) (q (w 0x6240bf88b70016 0x15f416f890d0086 0x1b2c2f6890f123e 0x48c429892309ee) (w 0x45448c400b924a 0x47c41c400b8016 0x7fc14e81171a4e 0x2c48b86e90c36)))))) (q (q (q (q (q (w 0x1172005c1231736 0x8244ff80438222 0xfda08ac00b10ea 0x16a4557416b8016) (w 0x93c24a85450306 0x245c070892510aa 0x2b4084809a8463 0x12340da82a100fa)) (q (w 0xa9461c816b0462 0x1c3c48a870b0bda 0x2c43a82dd121a 0x45430a85c90632) (w 0x10a03ec1a91246 0x21d408a807d07de 0x1262021c2090016 0x1ce45328a590776))) (q (q (w 0x12744eb89e10efa 0x241c4118333066a 0x246c4ff84911696 0x824365890f123e) (w 0x1f6356857d01c2 0x1fc426685370b61 0x1b84483882d0926 0x15f407086cb123e)) (q (w 0x3c60341158d5a 0x45430083ef0736 0x248c48b86c50742 0x45607881110ac6) (w 0x734412868f1281 0x1f424889070c7a 0x22dc08a891b13fe 0xd545db8109003e)))) (q (q (q (w 0x38410486cb0bda 0x249438589170afa 0x4442b189230d5a 0x55400588750086) (w 0x24419483e08087 0x275c4f08b390afa 0x1b2c35686e11046 0x23c40ff800b10ea)) (q (w 0x1f607089250086 0x248c0058a9910e9 0x91c047407d80fa 0x2a2c3b089d113b2) (w 0x225c5d6884b108a 0x5d40d78aff0662 0x4d42c88855121a 0x22dc48d81b718be))) (q (q (w 0x7c03a83e701e2 0x11744918bb70212 0x1e540b589170ac6 0x243c48f807d1232) (w 0x10c47889250d96 0xe3203ec00b10ea 0x104c070829913da 0x18341ec83311232)) (q (w 0x246c5da86e5121a 0x77c45b8923025e 0x42448b856300ea 0x24943658111176e) (w 0x21d403e860110ba 0x2e02188f10016 0x7fc149861b043d 0xacc5a486e88087))))) (q (q (q (q (w 0x21d4023883900fb 0x10c0eb8a45176e 0x1c82021c00b03fe 0x90c5848661192a) (w 0x313435086a50562 0x7fc005804312e6 0x20e403e88748087 0x238c128865f176e)) (q (w 0x2c5de80430c3a 0x2c1fc89cd03fe 0x1b3427f8ca48017 0x11bc2db40438d62) (w 0x24642a285c280fb 0x12427482ef092a 0x1b341f989170ac6 0x74c127800b123a))) (q (q (w 0x2461aa86e8811f 0xe5c48d82790b59 0x295c489848b19b6 0x2bfc2c888470e8a) (w 0x14645db88b701e2 0x2c48e86cd0212 0x158c49186ad122e 0x74c0478915004e)) (q (w 0x323429b829881e3 0x225c48989ed116e 0xbc43a28109176e 0x38416f857d10ea) (w 0x1ab437280f11232 0x9c48b85631246 0x2454005891d0d9a 0xeb431b4027811e)))) (q (q (q (w 0x1dc29b800f0806 0x244c4f683971a66 0x2edc45b857f0e8a 0x384005891d0212) (w 0x158c49186ad122e 0x21d404789150222 0x1ca4007c9190122 0x2492013c027124a)) (q (w 0x13cc10940918e52 0x2dc404840f18d9a 0x34cc2dd8537175a 0x2edc45b80f11226) (w 0x2c48e85190212 0x248c35689170926 0x2454013849f0ac6 0x3e00781d3011e))) (q (q (w 0x15242d7842f0df9 0x27b43b48442804f 0x21d40ba818302f6 0x15fc070822b0b66) (w 0x2e5c3a28912811f 0x247429b8545122a 0x158c49186ad0016 0x16743b6409189a2)) (q (w 0x3c486800b123a 0x45626885631246 0x23c414e83c3176d 0x45404780010c16) (w 0x60c0bd8855112e 0x16bc2d9846d02ea 0x2434005891d0122 0x23e2bf80e1001e))))))) (q (q (q (q (q (q (w 0x7f40fb844b0135 0x1fc2568bf3015a 0x70a048c46d013a 0x11c0c981210946) (w 0xda418581f714d2 0x29741ca88410df6 0xa7404888550046 0x3c486890f123e)) (q (w 0x21d43a2891302c6 0x248c356800b123a 0x33b45cd84d10ac6 0x1b3402a891502da) (w 0x3840bf85b70a6e 0x225c2bf800b123a 0x23c43a822b0a96 0x8e26885631246))) (q (q (w 0x6c442a80250105 0x152c48988970046 0x2e6c0bf822b0e8a 0x2474366808f10ea) (w 0x15fc007890d0016 0x13442b189230d5a 0x215402e81bc8047 0x89c0ef8bb6804b)) (q (w 0xa7452e86010102 0x2c48e860b11e2 0x1db202ec00f121a 0x21d44e985ef14b2) (w 0x3294370891300ba 0x1fbc4eb89e114ae 0x248c35680230fd6 0x247436684d10ac6)))) (q (q (q (w 0x384007890d0016 0x315c3d683228047 0x151449286e50b0a 0x23c4491829d0e56) (w 0x2474366860b0352 0x1c3c48a80e10016 0x24340118917017a 0xe942d9405d801e)) (q (w 0x23e0d489228107 0x1fc404785450105 0x1743708083905a 0x2c48e86cd0306) (w 0x2f4387891501c2 0x3c4868023122e 0x3c1d2890c8123 0x18242d8876c8137))) (q (q (w 0x5ec43a8897021e 0x247448f85b302fe 0x24438780e10016 0x245c05e89150a8a) (w 0x26c007890d0046 0x1b842ff805c815b 0x2c48e86cd194a 0x245c05e870f01c2)) (q (w 0x244007890d0046 0x1fc4056886680bb 0x3c486805d105a 0x112c0fb83ec80bb) (w 0x1804619848d095a 0x10d415089131736 0x329437082530ba2 0x276452b87011682))))) (q (q (q (q (w 0x1a2c24b86391416 0x31a42ca87ed0fde 0x1b34487891f0b66 0x1c3c070800b123a) (w 0x6d443a8ab302ea 0x6c444b8547011e 0x245c05e891500ba 0x26c007890d0046)) (q (w 0x444012408f90aa 0x2c48e86cd0dc2 0x1c3c0b180e10b56 0x24340118917017a) (w 0x23c04e805d001e 0x245402e81750106 0x24340118917017a 0x245a011c0e1001e))) (q (q (w 0x7c0684025823a 0x189c3b6405d8226 0xee420a84d30d16 0x41c1de805d0e7e) (w 0x2474366890f123e 0x384007890d0016 0x152441189e113ae 0x248c01188b70a76)) (q (w 0x3c4868abb0352 0x3c55d890c80bb 0x184117814a8107 0x113c37280270e02) (w 0x2474366890f123e 0x2764011800f0016 0x208c4f089d7104a 0x16bc0d489230d5a)))) (q (q (q (w 0x1db4070882d0fe2 0x3c486805d0106 0x9601188b7004a 0x20e202ec0790c61) (w 0x244c14e805d0226 0x46452e8601194a 0x1ab4370860b11e2 0x1b3407081a91246)) (q (w 0x22dc005891d004a 0x2e007890d0046 0x243400587351231 0x180c4c6400b801e) (w 0xbcc1848a6d0b9e 0x8d43c882e2801f 0xc8c12982f904da 0x5ec4a78a85151a))) (q (q (w 0x1b9435682e9131e 0x329c4618545132a 0x6b416883688047 0x3c61580231146) (w 0x204534862514c2 0xd5415a857112d2 0x271414e82090246 0x151439582e9132a)) (q (w 0x1cc401781fb12f2 0x89a007c7351312 0x25540ee86210ab2 0x3e14e800f1316) (w 0x2a011c5d316b9 0xb640054025957a 0x2624399899280c3 0x138c2644083925e)))))) (q (q (q (q (q (w 0x24618b800a811f 0x307a04dc4330f19 0x1b2455e8725087a 0xaac2268a18813b) (w 0x7f404e40ad8d92 0x2b602b80ad03ee 0xb1205ec02f0529 0x3463648b630986)) (q (w 0x38645085451055 0x152c083c5471309 0x15c29740e181c2 0x45602b8968821f) (w 0x55636784f30dc1 0x5ae00580031265 0x4f20b6c8d50015 0x3209ec6c90266))) (q (q (w 0x281c3fb41938556 0x2a3a0d4c6c90f46 0x1adc181874b0d16 0x15142dc87ed1416) (w 0x264c1778984836f 0x84e295822c839b 0x1292115c5450965 0x15f464f422f8afa)) (q (w 0x32da118c545092a 0xc5407089fd0d02 0x15f426881cd05e6 0x91e1e4840081c3) (w 0x2b7426d84471881 0x3302127c2c5006e 0x1e642e0427989f6 0x271c53181bc852b)))) (q (q (q (w 0x1dac2d342a583b6 0x1b344c642e393a2 0x1244c343098d9e 0x1244504317932a) (w 0x12427c43199146 0xddc200438d9876 0x144408f81170e06 0x2634024897e8737)) (q (w 0xeee16c887c874b 0x31b2030c2c100c1 0x22fc36783bd892a 0x13ec088810912d2) (w 0x26441f743c38a8e 0xc0c0d043d991b6 0xf0e1e1889e87cb 0x45798a3d0f5d))) (q (q (w 0x6b425589690a3e 0x159c0b2832487cf 0x2d2c37685b3004e 0x208c4f086e50b0a) (w 0x1dc4129882d0fe2 0x1ac4370882513b2 0x5962a284fb0d96 0x25ac1e1811107cd)) (q (w 0x4088896884a7 0xc941ec8252864b 0xdb409743c38e6a 0x18041e1810d0206) (w 0x94e39a8253064a 0x186c097810d06d9 0x2c5a192c9910206 0x152c0f9436d8222))))) (q (q (q (q (w 0x276c44f88bf05e6 0x2c1558c450212 0x1cd44b5836d064a 0x25d4356825312ce) (w 0x7ce39589770e62 0x25a458b857f0cd1 0x25d42a5896f0d9a 0x22fc4b58111022a)) (q (w 0x4560d6889f0346 0x2c155836713b5 0x31da08ac967022a 0x2bcc4bb889f05e6) (w 0x1cac62289db06da 0x25ac00582ab03f6 0xc96398897512ce 0x135426b849d0771))) (q (q (w 0x42400f8969194e 0xf0e4b887af0222 0x94c0f989910649 0x275c1e143258e6a) (w 0x29b441185490a76 0x25dc35686cd0dc2 0x11443d743c385e6 0x14dc2a5889f01da)) (q (w 0x29642f78a6487b3 0x1c0441a89d713c2 0xf0c300815f07b2 0x4444b48b170afa) (w 0x1ab44b7836905e6 0x1cac4bb86e5053a 0xaa21e1c73112ea 0x18040af81d905a2)))) (q (q (q (w 0x211c52b836d0dc2 0xcfc45f85850e32 0x1b941e183290df6 0x1ab4192872b12ee) (w 0x1b3408a873112ea 0x94c4b381f312de 0x2a08ac73512d6 0x227c16c81f3988a)) (q (w 0xc8c2a2854b12ce 0x5fc19485070dca 0x1b2c19f88bf0b0a 0x25d2129c34112ee) (w 0xeea129c2530e62 0x59445f4325822a 0x1cac0cf826912ee 0x103c01c836902be))) (q (q (w 0xc544b5893f053a 0x23e2134cc4512ce 0x25ac129826905c2 0xfc01c815e84d3) (w 0x141c4fe857d05e6 0x6ca1b6c00b0d5a 0x1f4445f815f0b0a 0x103c1b68969023a)) (q (w 0x1cac4bb82e111f2 0x9a444f81890a96 0x1cc44ba83250016 0x25ac08a887d04a6) (w 0x6f208ac73512e2 0xa741b4867b091a 0xb8419b816902c6 0xfc11a86010f36)))))))) (q (q (q (q (q (w 0xbe431c832904da 0x193431582f3060a 0x31bc54689dd0646 0x141c09186cb06aa) (w 0x6240a486e50d5a 0x6f614a803882c7 0x194462c87ff0be1 0x239418282f91046)) (q (w 0x180c60e8a6d0dc2 0x251c4c6898b0b8a 0x15f437286ad0d96 0xda2129c5810aee) (w 0x47408b88bd054a 0x19446354269823e 0xc1417c88230652 0x1b842e2826911ca))) (q (q (w 0x23244638c1d14da 0x47403084eb1176 0x189413981bd04a6 0x141c09186cb053a) (w 0x16140c486e50d5a 0x1862be80b10aee 0x184129c2e10875 0x2c08a873502c6)) (q (w 0x1c4412940618e22 0x2b3418a88a282c7 0x45c45e4253823a 0x224408f8315138e) (w 0x67c4514269994e 0xa74134811d04a6 0x1c442c2857d02c6 0xc540cf8acc82c7)))) (q (q (q (w 0x229c301803e84a7 0x8b2134c8a91156 0x31bc4ee832304da 0xa56372817f18ae) (w 0x94c27588cb0235 0x189413981bd04d2 0x1ab414a800b053a 0xa961aa86cb0a0e)) (q (w 0xfc513860b074d 0xc9600588b51196 0xcfc129828b1ab9 0x182c455811a8517) (w 0xc14588a9112a 0xdb6356800b06aa 0xdb4005828b04d1 0x1b2c3568295064a))) (q (q (w 0x4fa134c50706aa 0xaac1298be908d2 0x183c01f413f867e 0x4fc4558895114e) (w 0xdb41348c73157a 0x58c14a82a5064a 0xaac08a835500c2 0x1ab428386cb0016)) (q (w 0x58e170889480c3 0x4fa134c0610a96 0x4fe0058269062a 0x94c45083bf0185) (w 0x30e155829d0232 0x4fc001828b02c5 0x1842a2854b0186 0xb8447d40c38016))))) (q (q (q (q (w 0xcd451b413f8072 0x20945a582170666 0x17141148603029e 0x23ec312827312fe) (w 0x141c09f897d05c2 0x16144a189810d5a 0x47c08b87e8827f 0xc5417088fb138e)) (q (w 0x230409f8c4512f2 0x132209fcc45062a 0x127c286811f18c2 0xdcc1bc41638d92) (w 0x8a636484c90f46 0x29a2090c4a30241 0x273c1fe8b5303ee 0xb2c55e82290242))) (q (q (w 0xaac6308ac70592 0x14dc2a581630d92 0x225403685548243 0x4fc450812105c2) (w 0x15142a5853b0186 0x2c08a80610a92 0x2b405e40618246 0x176a056c993039a)) (q (w 0x30e30082cd037a 0x2ebc04e82791309 0x18940de811f19a6 0x27606180ad0556) (w 0x2f2061c6b104f1 0x2fe204ec189013a 0x20ac1708909138e 0x474628809d115e)))) (q (q (q (w 0x2c08a8061015a 0x2232030c6cb0e22 0x9cc1a2409d805e 0x220205ec60110e6) (w 0x42c28121953e 0x222435683550236 0x311443f854509f6 0x28ea09fc00b10da)) (q (w 0x4fc05e80030072 0x4fe005886d062a 0x58e2c2857d0241 0x27843f880270acd) (w 0x208c416814b13b2 0x1b8418282f9104a 0x1ab436584ef14da 0x21fa0a5c54b0dca))) (q (q (w 0x5ec4188279173e 0x474437811f022e 0x28ec0c4c14b1102 0xd5430f8003037a) (w 0x222435680050d96 0x94e0058163027e 0x9a608f81171061 0x58c12980bd0311)) (q (w 0x2c1aa8889027e 0x2f635680050d96 0x289c307817b114d 0x2d2c3d68a6c827f) (w 0xda40988b7282c7 0x89c1688abd03b6 0x1894577808103ee 0x131853a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,15504023733),(2,548888),(3,14362001473),(4,77075994671426125643939976),(5,1474612),(6,959366238378950809),(7,7896075757792915562582),(9,1777731),(10,119860593524869),(11,810733705035423879),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(16,54504919585414888494128214616442478662),(17,125906229338198),(18,106115557081140),(19,7708187196958725059795520710180941),(23,138550613057660),(24,7121298993149788815517),(28,125906699329705),(31,2576175536713955068365877486714905),(32,869283249036443676),(33,206715098931273),(36,15100207189),(37,8560262142083443753095),(38,113260906135695),(41,1040457422299799725),(42,37783285731455555479003161),(43,16980287575),(44,981897982155915292),(45,8376892688969767052955846304800777),(46,8560320685028630929541),(47,106390084249003342296588320),(48,76169447650944573715677209),(50,386578382959305066761281567924922548912145),(51,8560329707622189408425),(62,106389051217824415813804064),(65,963838496421363776),(66,124830114018639879542079575),(67,56630687998025),(71,9003002017000365129817),(72,139101174472756),(73,47522051017484428944849675546907615249),(74,906280312266801808104976138310),(76,106390158035981836895903769),(77,14020088513050675093573),(78,138550612819992),(80,73752740007131645353918492),(81,16979255381),(82,106390084249006641502658592),(84,515045321926098099812703469702),(85,7674638256168252850309),(86,1135024766795030652),(88,876630),(89,1099005318041018569),(91,105563317248024),(92,38388006850642804537008153),(93,1711437685778645052),(94,497710232071901500653493977112),(95,5756068766864579731480),(97,35667149038299738846527517),(98,7707630123939939599821518391328796),(99,8265145769249180598430),(100,8449572673190710550681),(102,462803294968578417144156475555498315423750),(103,8264843990133075779605),(104,70126147123832480853303460),(106,126035128817741066922393660),(107,15100510272),(108,140200283308198),(109,69218862422775455957721223),(110,8264848494286016135264),(112,343039854313167320989915162778831784960032),(116,12819202207),(120,522474187462950985),(127,116558702747783),(128,65287897906425674170875920),(130,106389051190797869844267039),(131,9298113844446847803421),(135,139103522553943),(138,13423353928),(141,172884213936292867497370404602579358482460),(144,83568655319064),(146,959366236432547864),(149,1099004218327802025),(151,1044962120096358536),(152,905329640121639065),(155,1135026966690889852),(156,4706086071084070274140598082797721),(158,959366236701008005),(159,564551438628430966344296767521),(160,1148538315798208669),(161,17614238573113873849913672600012554271),(163,995397782834733202),(165,172884213733463817585076351986313428631581),(166,886468435123296014099766976591),(167,38387232159456451478872143),(170,1693417238545752137),(173,8228238736214193242252),(174,15235268774),(175,126459139653737),(177,3914940856760319666265607539228760),(178,314474552747709210215202660383),(179,470471015927901549889426481225),(180,1376296),(181,1040437073750261812),(182,9408969986661927780404),(184,8523301078498788278405),(201,117110136406169),(204,139649050722388),(205,48665057206258985411313694),(206,1148555358832640172),(208,37782769200104043230756884),(210,109964048269365),(212,544758907139085347818329653312),(213,6678482549341814923397),(217,2576175536713955068365874802171929),(219,309514329519480530407497400349),(221,118211795820741),(222,1044961020584829097),(224,1148548761762906278),(225,8449599694789079015572),(226,8301827550826086908040),(227,116558501281876),(228,520008283728189317666372485627078737846354),(230,138552828133500),(232,124809201172684),(233,12080840769),(241,125907034955957),(242,105564391800856),(248,9408699764637844086932),(249,117110941655092),(250,7121303499497859432553),(252,1044931332159897735),(253,8265100717857529208985),(258,8264852992934283845665),(265,4259615217133325885145551220968712004245553180),(266,38388006927208947883974687),(267,1032480380770988406907712847917),(268,21104030009139818081447655068085469228),(269,711654512695975969),(276,66498890031610684641542278),(277,841837009926003066741801500692),(278,32945590051500394952376348),(279,38388006895679902000087060),(280,38388006895680451890552864),(281,116561118134297),(282,1769972931565568044),(285,8296352310013491277394382894022660),(287,108203214755541699262930991),(288,1032473428561973812063675949092),(289,12483674284),(291,70125667467950870096281735),(292,8376949633909195156103541373288452),(294,12819341489),(295,59546533407031705667272838),(296,1148545463831855273),(302,7047507509406495703176),(303,71335183677961896652873934),(308,118207701614616),(309,59485508650031222213458178638443257922),(312,954846689859633225),(313,1044962120096456873),(315,16040476847),(318,140203168415808),(320,102762421346446116274118676),(322,116561118691412),(324,8117553797861740028052),(326,12483698833),(332,314473646569853337156956200991),(337,106390158035981836896362576),(339,788222854663676037),(340,1044941227764793508),(342,13208364209366677250121),(349,881448370804924729788666912789),(351,309512818362206001125912772628),(352,106115557138601),(353,107900356057288093106585673),(354,103366241058964),(359,99517413433477),(369,69294203661002140062164114881468760068),(371,1148552610657673382),(372,17047404663),(373,544759509646406076895413289100),(374,604180935829842289425464361095),(375,138546787311701),(376,309521886338924840862033125405),(378,14020088509750529499195),(382,13872483031964065661001),(387,1035953271506542656),(388,15436791927),(389,106115557081245),(392,1022576859644922515328005054495),(395,1144038014773264510),(396,1013427578130890780),(399,1026930679089012800),(400,1144040762612105321),(401,2576168112700238546999185020272672),(403,70126220825222789310161044),(407,14905541226988472623148),(413,106115691282591),(417,108203214782563847118823494),(418,1035953268822188056),(420,9408654724793481027741),(421,106390084249006641569325085),(425,69219083806223987876536468),(428,21104029994284537610000579819748204576),(433,9408884439711766380710),(434,114852565098911131977089069),(437,80273342496835),(439,7121303492900588421253),(440,70125556787483128968192145),(441,990910679572848773),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(448,107599010100150317097787465),(450,812120101569158100485778120709),(451,109961364054101),(452,1139528366354497600),(453,5172633490888915200537181450592338),(454,8302016735550037934284),(455,968354193227153449),(456,8560262144832491298952),(460,1035937875927834652),(461,8560302678328850587780),(462,9224412494277075681458),(463,3925101313739088712783034078501311690052042784),(465,1376281),(466,1035951623716372582),(468,125906229469332),(469,65894427067769522454855813),(472,59489605733910268203474826212166672452),(474,70126147164368727669645445),(476,262474421489161483201370275844),(478,292183169117072673797906358301),(479,959366238378991749),(480,8264843959344669401113),(483,127007486189734),(488,38388006927205648610959430),(489,115457101809206639326847023),(490,963883583378350214),(491,8301994210404135673992),(493,1035945575865442438),(495,119860794826885),(496,14093884498192559169598),(497,37783285762986249623412753),(498,309516445287252322145890705428),(502,584377824726676274136057512110),(506,139646433239129),(509,1035937875659399192),(518,1013428127954018461),(519,127006345175209),(520,8560320682279382057096),(521,4686035992510107992095),(523,1135030266232471759),(524,112709740839044),(525,65289853509024612403519621),(526,1035937878343753792),(527,113809252466820),(530,120406322233476),(531,32947139744644019507281964),(532,815235655193903188),(533,108205096607190933002035224),(534,99135754550050072937701446),(539,684627416702812213),(540,73752444949314405024342149),(542,117110606307475),(546,35062427847049946270531604),(548,30528956037008634526900256),(551,1720444885033164879),(554,1720444885033148487),(559,8449599694789079015577),(560,15237582618668124790857),(561,1035950524204638342),(563,106390084249006641368006681),(565,8117526769665899298969),(568,124825649627337670391423046),(569,4706086069875033720009534223843460),(570,1035925232349929606),(572,831925025839625061987854589985),(573,9334867736401463705624),(574,1031441426146336915),(576,950370032562618505),(577,12101519022649973981192),(584,1693418337856061481),(588,4095636594410358423596),(596,871556941372119782221796794399),(600,64985408165572094997815391),(602,1022608598670405184976264560727),(603,12544200348022960848916),(604,314471832406347149468475039769),(606,54708505555060684615131165),(607,1135033563357347945),(611,990910679573102740),(615,1843241),(618,1540282755513507910),(620,1540298698432110662),(627,3800484193329906098249),(629,1035953269224841246),(634,12618036865012607426579),(642,2576175539736011317931827882352669),(658,1135033565236396137),(659,123155503644737),(660,8117540287063193231508),(661,115457101809206639528173615),(662,1035944473802907732),(668,1693423285859713077),(670,1013427578131185728),(679,905319743711641736),(687,262472305868950137102397882384),(693,8449514115399096279176),(694,846776246755074181),(696,54708505555060685420535881),(700,9003002018649833971859),(718,4686036001307006525513),(719,139103656788055),(721,7859218298441911443601),(723,59156568563266547544185103954687098884),(730,14056855885013754445856),(734,9408654726441876037777),(735,1031448024021803144),(737,292183169117072673797705310239),(739,103367843513966311968006217),(741,15436906723),(745,125906229338245),(746,117657945423925),(751,66498779238544706290983045),(753,8560194570494967881861),(754,1062977070777794724),(756,63142975006437219698499025649118642236),(757,1071984270166614182),(770,1040457422299799716),(777,2150158272584468679683760567369732),(787,14093884496543895789647),(790,125907840344228),(791,1076486767530885288),(793,7121298999746992775313),(794,4706086068968265568331064403099785),(800,1076477972109123721),(804,9335083936124767641736),(805,626467786025566774630070681732),(808,314470321470415540720478142508),(809,8597146621932096512134),(810,1648386740299874350),(822,815247201072816281),(824,70125741290952663082532997),(825,8744801640962185265288),(827,123155570753566),(828,1031441424804364421),(830,1711436585126035516),(833,792726454156722311),(840,9372080965826292457557),(841,1098994319703179412),(845,16443228326),(861,73752555643291296035217556),(863,1026938374059794518),(878,995412629462950021),(884,12886376473),(887,123155503644725),(888,9335034403677772824780),(893,12953575596),(905,106390084249006641569308697),(909,116561118134325),(910,1720444885033402462),(915,6678405983748827086872),(925,139652406214782),(929,981897982155882520),(930,522474187932753993),(932,3547433),(934,123158255353952),(936,4361203391989789400602839052197981),(941,2352987321590326626475598363656200),(942,3547417),(943,3547421),(944,3547423),(945,85772174868508),(946,8449478080004806123673),(947,3252517),(952,1711437685778645084),(953,8523409190731657134287),(954,32702415027626060132378026855025646915023186231302),(955,8560320698774204096645),(956,68916889154720540321357977),(957,574473699433001609407595872390),(961,999917878962176135),(962,14352044320389790793794),(963,14499618272979467206722),(967,1013427027301343385),(971,13355860100),(975,123155973701728),(976,3547457),(977,990910679572979859),(980,12618104421207048380447),(983,109961431515208),(984,3318097),(988,3514697),(989,14942340130748496445506),(990,126035018123768025208995866),(992,26255336135195012660827303220437590040),(993,1031442526463664276),(994,80273342496875),(998,1612345298226036774),(1001,134153036538020),(1003,13208332683068834390054),(1005,972894630655205523),(1007,3514711),(1008,1026900988382969956),(1009,900800198816596040),(1011,896314743211597958),(1012,954843394345042004),(1016,3514721),(1017,102762421323925919114084425),(1018,1031423832416821381),(1019,864771401797632064),(1020,126035128849273411341033549),(1021,3449189),(1022,8449599696438547423365),(1023,3383655),(1025,3449191),(1026,963875880353570880),(1029,1612349146651205670),(1030,9371648620261259255829),(1033,1134987379439861884),(1036,623995531359238162279860240532),(1037,124826092412252981700476978),(1038,1143994578694602878),(1039,963850593599782998),(1040,1035908187637710950),(1043,4612154443372075573308),(1044,12544348967910376710164),(1048,684627416702812184),(1049,1008886589873487968),(1051,8458230324885248585012813404741700),(1056,125907236135081),(1057,963857191877648518),(1067,70125372315538792245166215),(1069,657604719426961424),(1074,5608476799326570840088),(1080,1031448023216103557),(1081,1026913084218613784),(1084,8117540287063797440645),(1085,105563385004096),(1093,129660873218382780596396061),(1102,1843368),(1110,139650929770592),(1113,846764701413171340),(1118,711649014467035166),(1126,1148544912062988454),(1131,8412688192242479177875),(1132,139103254085719),(1133,125357748715625),(1135,14020097521897922011165),(1139,959366238379032733),(1141,12581242465404114894908),(1143,9335011878531736445081),(1146,114860497212358231730036813),(1147,8449581680390435315848),(1152,1144040760464621673),(1153,126459139391593),(1154,2150170653798176453410861072367660),(1155,4280113052794485399634),(1160,309516445471746788331390205984),(1168,14093884494344268242975),(1172,73752887527039391577047177),(1180,8449622206189340754073),(1186,8449622214435878797445),(1188,13221699716),(1190,54708505555060685084991561),(1191,314474552895283167754157989920),(1192,73752777004220176993034388),(1193,106113073414168),(1195,12752044179),(1196,140203236565190),(1197,8302007721203017785480),(1198,117661972889689),(1202,1026943871617933408),(1209,17114325164),(1217,119688268305299409180672066),(1224,1376309),(1234,1135030266232430748),(1245,702645111263600673),(1247,116561655111769),(1248,8117540287063797563573),(1249,1008923977160794176),(1250,123159665344601),(1251,846776247090651269),(1252,14093884498194169839678),(1255,527425932573040667241065750621),(1256,3416421),(1257,12618009843414641926169),(1259,3383639),(1260,3416445),(1261,959370086871089305),(1262,2535603292888878138225496202870816),(1264,3383679),(1266,4422092719529006231586096085147735),(1267,7969952822025367494789),(1269,1144039660952993897),(1271,1724943536254419032),(1272,8117540287063797440665),(1273,1126034062429536437),(1274,274854729019115366590001463342),(1276,7969808679346279424133),(1278,2576175539736011340464121482543136),(1280,8117526774614708363417),(1281,977365238222061640),(1282,977365238222078024),(1284,140203236565158),(1285,3416405),(1287,8006751703236677795904),(1288,73753182891143743537709225),(1289,8560329674633686073476),(1291,68309917077839401898541080),(1292,106114818867366),(1293,106390084249001693230137369),(1295,8006598580850152505374),(1296,140200686035079),(1298,1035953273654026336),(1299,1026913084621266974),(1300,1035951070872674400),(1301,689132662241525788),(1303,127008962560169),(1304,12752167047),(1305,7379386762146062336052),(1307,262470492037476332793191841836),(1309,1035920283473354776),(1311,134153036538004),(1313,8560329686729857687688),(1315,3514709),(1318,9297843613625530097688),(1319,7822144650911939199040),(1320,1044941227764777096),(1321,725165861937872960),(1322,1144040764491153513),(1323,3449209),(1324,14093884498193632993367),(1328,8560158544446727987336),(1330,1540284405183602758),(1332,905329639316308104),(1334,4686036001856426803260),(1335,314474553264218049226603929629),(1336,7969952819276588228756),(1337,1071984268623085677),(1338,1022608598670418695775146672215),(1339,7969714102104837128325),(1340,8560320698775009566884),(1342,711652310518341665),(1343,3449175),(1346,2576175540340953888138649257287712),(1347,127006345150639),(1348,139100905971886),(1350,2535603292888472296343975930331168),(1355,12618104422856517156951),(1357,1099005318041018564),(1359,118207700779032),(1360,711647912471830561),(1361,139100368904339),(1362,83572748959768),(1363,139100368904325),(1364,2535588435190149223542019976560672),(1365,8412616123095850721344),(1366,12986944728738600509472),(1368,139098421985304),(1370,7708157486397560741648699153154068),(1374,106115557138606),(1375,1098981675319574661),(1376,103915996954781),(1377,7084401004151520624668),(1378,14020088509750529646652),(1379,1098977826827509908),(1380,8265100695865148883040),(1381,864776896871931929),(1382,869298093987987615),(1383,1139534415010627648),(1385,8560320698775009263749),(1386,9335083944373252595860),(1389,123151745007640),(1392,1126034062429560979),(1393,1040437078246555688),(1395,1044962118485704840),(1397,116558500888606),(1398,117658012532766),(1400,53199193175658590463164552),(1401,126457260343401),(1402,7084252354570109820981),(1404,11275534389),(1405,1099008066954502340),(1406,9002984003701568995476),(1407,14093884498192089227295),(1408,968391031027835033),(1409,14161526950),(1411,103367843513964111937658905),(1413,954848893111279748),(1418,1044962122512515238),(1419,117661166739545),(1421,13171538285660035973180),(1423,292188911588520834529724375060),(1425,1035932379846656168),(1426,2576175539735679267542296971943956),(1428,123158724812887),(1429,108203214755541698256355366),(1430,8560302678878136598664),(1431,14093884498192089202719),(1432,123155503644713),(1433,123158188458080),(1434,125906229428372),(1435,73752444805181622010978437),(1437,85772175327260),(1438,8486358055704008655001),(1439,7969898751339095335045),(1440,12544222866020157857817),(1442,109961364054103),(1443,684627416702812225),(1444,140200686010534),(1445,4686036001856561020990),(1446,810733705035423876),(1447,103366240837765),(1450,34439353320007497334100019086650666873569285840966),(1451,16913170549),(1454,10268737622),(1455,7969952822025031950489),(1458,124806717800596),(1462,105563384447006),(1463,14093884496542821785631),(1464,314474553190408551085539557407),(1465,8560262138231931338884),(1466,114852565098911130903347229),(1468,105563317338153),(1469,5829873742162616893465),(1470,105557411479576),(1473,8302030247444471775368),(1476,8523409190730717003911),(1480,972865490711117959),(1484,314474552120375782775898505247),(1486,125355601207437),(1487,968391031363379333),(1489,1139510222869659781),(1490,1144039663100477545),(1491,1026930676807311390),(1492,1026937276695650388),(1493,188022797295701),(1503,106389051208817217095868447),(1505,564567155771003225575670390932),(1506,64079746868077093224218708),(1507,106389051204313617334009887),(1511,5756068777312087449624),(1513,106389051217824415410806801),(1515,981897982156210240),(1519,118210385412126),(1522,8449568167941815607444),(1524,12953534641),(1525,139101174407316),(1526,14020088509750529450013),(1528,604182749218571719067553030340),(1529,262470492148165809933201719312),(1534,1148555359436914878),(1535,107598678076773038438522948),(1537,139101174407332),(1542,134702322122836),(1543,7969952817076222886035),(1545,8560194582591139094664),(1548,108312969494662),(1550,292188911957478236201142583328),(1553,1148545463832068262),(1558,7637744768021773295756),(1559,1148555359906676908),(1561,269902968788186869195566759980),(1566,1148548762098712766),(1567,15385156583353704218684),(1570,117110941851805),(1572,604183655912936430039030988932),(1573,117110136447109),(1575,8117540287059971965060),(1579,2576175539736011340464119670374431),(1584,959366236432547868),(1586,8560262142083443769477),(1591,2576168112700718175857000131002400),(1592,14093884498194169970782),(1603,8560104498502151766149),(1604,1148544913740734662),(1606,8117540287063193264261),(1612,139100368904345),(1613,1008890438164185184),(1614,8154032906458754646076),(1616,7969898762884168753285),(1619,1144031963700273247),(1623,15237474527328661594185),(1627,292183169190877665041144496160),(1629,309516445471746786130017910813),(1630,38388006895680449608409117),(1631,1855547925448163416),(1635,1148545463832297670),(1640,115465033918161135239618591),(1641,106114818891945),(1642,70126147096801536703266948),(1643,106390158035981836895911967),(1645,8449581680390569533588),(1648,871547570167862407739535269919),(1652,35394955179117357827789532444312272984),(1653,1022438075987951764),(1656,8560262141533687939208),(1662,8449599694788474871961),(1665,8781695141207319584934),(1670,6235684119378567299088),(1678,1071984268623061157),(1679,1008926177124515936),(1682,571989053166296435671879008280),(1684,17047535735),(1689,990909029500002437),(1692,12618144951954360123423),(1698,963883583378350217),(1699,8412674663849263308932),(1701,7969952809929397239961),(1705,972865490711109768),(1711,8301994206003068993669),(1712,7969952794534355206277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f400e85450779 0x4340848b5d038e 0x295c24841898206 0x12543f7897d11f6) (w 0x2282129ccb70b66 0x25e213cc5450a96 0x94c46186bf02ca 0x27143638279151a)) (q (w 0x1b2c15589db147e 0x1c4465386e50d5a 0x38429b846a84a7 0x1ab436584ef13fa) (w 0xd9c12940e185e6 0x4440ba81ad0252 0x138c546428b8212 0x207c2a5817b1942))) (q (q (w 0xc5417988c31146 0x174c09f8168852b 0x168c13c818914da 0xa5427780e10436) (w 0x1ab436582f3062a 0x329c081810d0dca 0x86a070c7110212 0x1bec12983690542)) (q (w 0x624077856d03c2 0x276c4e281090d96 0x84c4e4413f8556 0x276442487710e02) (w 0x1b2c53287d90fbe 0x46a0c4c6e50d5a 0xeb40c486bf0162 0x121403b8619080a)))) (q (q (q (w 0x15a450c81e9040e 0x51c2998239047a 0xb1429b8b9d02b2 0x1d940758779049e) (w 0x276c4e2813f0292 0x329c098828b01c2 0x444084810d0206 0x1404e86ad017a)) (q (w 0x45439a835500c2 0x186388800b0556 0x1de4bd8a250001 0x280c4ed83671941) (w 0x174c4b2800112f6 0x40c09889891066 0x2f61558111021a 0xb04070c2e111fd))) (q (q (w 0x25941398a248237 0x1b244bd80010c02 0x46c55f41318d8e 0x25ea09fc1310556) (w 0xbcc16080b9181e 0x20cc05a80a10592 0x28609882ab027e 0x13c419811b0879)) (q (w 0x176205cc2ab1432 0x17144e8814f0c26 0x266441285530a86 0x2a1c2488a6d0396) (w 0x23fc4b282cb132e 0x3ec33c82f3157a 0x2e400f8abf077e 0x14842558c45114a))))) (q (q (q (q (w 0x134427b81310142 0x1ab44cd894b0d96 0x286402786fb1106 0x28a40d040a18556) (w 0x22940678a870aa2 0xbcc18a82c1157a 0x2e644185010556 0x321a067c0e11105)) (q (w 0x33c08dc29d0c4a 0x2e7c4bd80b9169e 0x2844c481171066 0xaac37d8a19009e) (w 0xb1405a8832809f 0x29840ea85e300da 0x38418982970c4a 0x2f40058883009e))) (q (q (w 0x45439a8061133e 0x18fc11a404f8016 0x115c32a880f0f0e 0x1a2437385f30bea) (w 0x1ffc33e870117da 0x152c412882313b2 0x26cc69486ad0dc2 0x24044de83f51162)) (q (w 0x7dc39589b912c6 0x2af437d8263150e 0xbcc3a682ab03de 0xc4c50c8313062a) (w 0x7d44f540618556 0x1b243e940a183c6 0x240205cc9870332 0x2f63008a55037a)))) (q (q (q (w 0x2f4207800313d5 0x46c48540a18142 0x1cec4478b4f05c2 0x28400089950222) (w 0x1cd408a80610172 0x1cc4005804f0e56 0x141c27d887e809f 0x2862cf898c80c3)) (q (w 0x262a05cc8d91311 0x152410c40bd821e 0x8d43cd833681c3 0x95c12c821e821f) (w 0x46e1a68a86822b 0x562098c33d150d 0x115c24c413f828e 0x626088892e829f))) (q (q (w 0x2f120f0c11d1181 0x223a0fac8a101ea 0x1394115421385b6 0x28c17786b7092a) (w 0x8f62ba8a968433 0x1aea068c1dd01a1 0xbcc06a424f8942 0x95e2a2883704a7)) (q (w 0x5ce04b835102e5 0x5cc0ac808b0691 0x9ce00a837884c7 0x21e407d83730d25) (w 0x24b4051892e8517 0x9ce00c8272852b 0x72214bc5610af1 0x72636889d713c2)))))) (q (q (q (q (q (w 0x2aa150c3970ef5 0xc5400540ab851a 0xa966a5800a851b 0x2a166c9cf0015) (w 0x17bc4fa42f9957e 0xc562778a65047a 0x13ec2a2816514d9 0xcde30c8d02864b)) (q (w 0x4e21a8c64d14e5 0x2a09cc51b072a 0x3e40054367881a 0x1f62bd807c81f3) (w 0x2a075c0eb0015 0x44444142af855e 0x4dc17f8bd686db 0x20fc55a405980b2))) (q (q (w 0x54a1d3c6b70faa 0xeee2a883a70ebe 0x2a18ec31d0015 0xb1c00541d583aa) (w 0xb2e165800a858f 0x2a167c2cf0015 0xc4c00542c98592 0x3ce079800a8627)) (q (w 0x2a162c2c50015 0xad407e43bd938e 0x3d607a800a81fb 0x2a071c0e30015) (w 0x39c00540df81be 0x3be077800a81cf 0x2a07dc0fb0015 0x1b2400543bf8d86)))) (q (q (q (w 0xf66363800a8787 0x2a0edc1db0015 0xc3400542ab8556 0xc3e187800a861b) (w 0x79a0eec1dd0015 0xad40f541e7856a 0x7b615a81ec83d7 0x2a1f3c9f10015)) (q (w 0x2b0c00543ef8fa6 0xfd6553800a87e7 0x2a1fbcac10015 0x2d7c00543f9969e) (w 0x100e580800a87fb 0x2a206cac70015 0x2a2400544159032 0x10be59b800a8847))) (q (q (w 0x2a219cb650015 0x24a400544359746 0x110e606800a8877 0x2a223cbeb0015) (w 0x28fc005444b9806 0x114646b800a889b 0x2a229c9e70015 0x3184005445d91ce)) (q (w 0x11ae518800a88d3 0x2a237cbc30015 0x33f400544a59942 0x12ce477800a895b) (w 0x2a261c7f50015 0x33a400544298852 0x36006800a8993 0x2a266c2b519a9))))) (q (q (q (q (w 0xea400544d3973e 0x136e59a800a8753 0x2a27cc5bd0015 0x27e400541fb83f6) (w 0x14be4a6800a8a43 0x2a299cc4b0015 0x174c00545539a8e 0x15662b8800a8aab)) (q (w 0x2a2b0cc990015 0xb0400545638ef2 0x159e2b5800a8583 0x2a2b5c7270015) (w 0xe400543498692 0x7c60f8800a8073 0x192a2b8c66d0015 0x2a8c0054575856a))) (q (q (w 0x16063bb800a8aef 0x1ba22cac9db0015 0xad40e9459f856a 0x11ee23d800a83a7) (w 0x2a207c40f0015 0x6ac00545a38c92 0x16a63a8800a8357 0x2a2d6c2b51699)) (q (w 0x270400545b18f46 0x16ee4f9800a8b73 0x2a2deca010015 0x1f6c00545c193ca) (w 0x10f621e800a8b9f 0x2a2e8ca210015 0xc00542898512 0x78e0f1800a8007)))) (q (q (q (w 0x2a193c3270015 0xad4176406780ce 0x496092800a85db 0x2a00bc2b5002d) (w 0xbc00545d38cf2 0x176e15a8634805f 0x2a2b6c56d0015 0x8c00544bd897a)) (q (w 0x64e0c9800a8047 0x2a0dec1bd0015 0x6a4005409d813a 0x3e007800a8353) (w 0x2a056c0ad0015 0x7d4005413d827a 0x8a6114800a83eb 0x11ca068c0d10015))) (q (q (w 0x95c0054473856a 0x98e131800a84af 0x4e2005c28b0015 0x15441f24139856a) (w 0xad62a881a08517 0x31c21f2c7351311 0x23022f8c6cb13de 0x103a2f9c0570146)) (q (w 0x10cc2f345ff83e2 0x185628c89508c27 0x5ce131817307ed 0x98e2a585b511bd) (w 0xfe22dac1111061 0x3a45218a13022a 0x7fc20781130232 0x45635782fc81d3))))))) (q (q (q (q (q (q (w 0x13c318c2dd1259 0x228430586cd07c6 0xbbe05182ee8c6b 0x157416c811f0351) (w 0x142c3b9859717ae 0x155c5eb4637893e 0x167c0d445578aba 0x1dcc31b87830aae)) (q (w 0x103a0d4c49f0a16 0x3194495449f8652 0x137c26e8a130c1a 0xc08b8933023e) (w 0x127c06b85731696 0x140430d848705b2 0x166c49e81a9125a 0x22742cc859717ae))) (q (q (w 0x1adc1818b748353 0x127e0bd8cd6890f 0x178209fc13f02c1 0xe4e1c986450c3e) (w 0x137631181dd0bc9 0x19c226fc54507c9 0x128c624450b8c3e 0x157639889928aaf)) (q (w 0x23f22cbc72b125d 0x2f922ccc88105c2 0x146c47b459b81da 0x4e22cfc47d0902) (w 0x11fc13941398c3e 0x12842cf8637887e 0x9ca09cc13908fa 0x2844203844108b6)))) (q (q (q (w 0x146c1ca86c50c46 0x11f424084a10d46 0x12b209cc1390b3e 0x12842cf81390c6e) (w 0x1ac1bb413988fa 0x24ba205c40b0802 0xf34064444185aa 0x146c035861f080e)) (q (w 0x4e41fe8991072a 0x15d2035c3950a36 0xdec203856f0102 0x122c0358377084a) (w 0x10e430f840b087e 0x4e41fe859b08be 0xe54362847d0a36 0x744321825e80d7))) (q (q (w 0xa42d640c98ade 0x11fc06484a119b6 0x101c200843f0916 0x4e630f806b072a) (w 0x14c466d87e70739 0x1814059856f0942 0x134402b89a507b6 0x2ce2d581390d8a)) (q (w 0x21dc14e805d0b59 0x187c03582d515f2 0x17543e182d900bb 0x1bba059c06b0166) (w 0x2ce059813980d6 0x1e401485db19b5 0x1cd405b439d872a 0x1ac05980b785b2))))) (q (q (q (q (w 0xe4c2df856e8167 0x2b5423986a300da 0x4400b82ed19b6 0x1ac1ca86c50166) (w 0xed407e40178c3e 0x131426386a30946 0x1ac1ca86c5002e 0x33c400c40178c3e)) (q (w 0x13341bc839300da 0x1ff42bc86a30942 0x187c1ca86c5098a 0x11fc06d40b3802e) (w 0x128c13984cd06f2 0x91a06dc61f072a 0x178207ec01908fe 0xddc1bd84010cde))) (q (q (w 0x1b1406d8cdb01ca 0x2cc2b2855b01fa 0x91e1ca861f002e 0x156c123839d0a15) (w 0x187c1ca80170166 0x3f42c0841e802f 0x336c12786a304e6 0x187c36280f914e2)) (q (w 0x2ce1ca80170b9e 0x10042dc848b0191 0xddc20c841f06f2 0xe5400b85cf0c3e) (w 0x121402540b38166 0x1a8c229404b81fa 0x12c05940c98b02 0x187c00b80c9072a)))) (q (q (q (w 0x2ce3568c1c8097 0x173c30f80c90f2d 0x101a07ec395002e 0x12c21280fd008e) (w 0x187c00b85cf0192 0x28ec0594017872a 0xc240b482e1111a 0x128407c83528097)) (q (w 0xe8c0358743179e 0x138c035804b15f2 0x1ac57c404b8a1a 0x4dc1bc82cc8167) (w 0x12141ef80190036 0xe8c436401988fe 0x152c1d1809c8037 0x6414480f90036))) (q (q (w 0xe5402585370166 0x1234236801700d6 0x166200cc47f090a 0x1434035801900ae) (w 0x199c2fb4019802e 0x1b1400c85c915f6 0x5c1f8861f072a 0x5c1f88a2e8033)) (q (w 0x152418a401b8032 0x15f452c852b0c4e 0x220444488870546 0x295c3f8853905b2) (w 0x20ec41e89d713c2 0x12e3728309106a 0x39443781190849 0x156c2db8ceb0306)))))) (q (q (q (q (q (w 0x2204426886d0afa 0x1352059c8df05b2 0x15f452c80c98bde 0x14e416c8881110e) (w 0x1fbc4eb89e114ae 0x74402580b30fd6 0x1ac362866f0bc2 0x11b428684e30c3e)) (q (w 0xe5423f8485091a 0x77400b80130036 0x772009c01903be 0x21da00dc01905b2) (w 0x6c0e9804b8e56 0x66400c81dd00d6 0x1792009c4ab0026 0xffc30f80130ce6))) (q (q (w 0x4e00b83950032 0xb6416f85671275 0x4c00c83ff111a 0x168a009c06b002e) (w 0x1ac00980570baa 0x5c286801907fe 0x128c25082728027 0xb7c2b389308033)) (q (w 0x1ac067401b85b2 0x6c00b85170026 0x1ac1ff80131106 0x4e2009c0170a2e) (w 0x24c200dc0170a2e 0x6c16f80d10582 0x5c28b88830c3e 0x1b442b401b80d6)))) (q (q (q (w 0x11c20240b3883e 0x220c00d83a2819f 0x6e00b851700d6 0x74a068c4a101b5) (w 0xd444ee40db80d6 0x221a07ec6e518de 0x278453a8a590192 0xbcc380883513ae)) (q (w 0x3f40ba836902c6 0x1bec447857d0dca 0x36c43b829d0e56 0x22043678057111a) (w 0x1434271861f00d6 0x14dc00d8013002e 0xb641ca88410d66 0x32638f8b228037))) (q (q (w 0x6e035801b15f1 0xea406dc3a303c9 0x3f603583dd009e 0x6e00d80170982) (w 0xb6408c80b51061 0x14d40a2819c826f 0x4da09cc6f30b42 0x197461e413780d6)) (q (w 0x29e4202801508c6 0xcc01486050c5a 0xe5409c81370022 0x6c009850d0c3e) (w 0x561a780170976 0x179435280c91a39 0x210402986470bc2 0x187c1ca86c5046e))))) (q (q (q (q (w 0x33a00ac0150026 0x187c1ca805380a2 0x143403588430026 0x10da00ac015002e) (w 0x29e4019806b016a 0x29a443b40c98c3e 0x1b416c806b03a6 0x191c0f380c903fa)) (q (w 0x1b1453c85e10066 0xfb2064c61f072a 0xa7466980e50166 0x15c4c8805d0e6e) (w 0xcc2ee82d91102 0x145c30f806b072a 0x5c28680150026 0x5606485c90d4a))) (q (q (w 0x39415481fd06f5 0x26440e9805d10ee 0x1ac00a80c90c3e 0x5407b805c802b) (w 0x77c57c401585b2 0x70c53c839301a2 0xe54362801519d6 0x5600d861f00d6)) (q (w 0x77406d401781fa 0xf7400a804f00d6 0x29e4029837a8037 0x5c07380fb0036) (w 0x187c1ca8013002a 0x5607382ca8027 0x5e09380c109b5 0x52a00dc2f30899)))) (q (q (q (w 0x4c57940338afa 0x22461640539206 0x1614490405d89f2 0x32635b8b248167) (w 0x259a067c4ff04e1 0xb22067c0cf070e 0xb12068c3bf0122 0x11424140e583b6)) (q (w 0xdcc627403d807a 0x2ca2022c19301e6 0x16ea07bc3dd0e5e 0xea40b684a30b96) (w 0xb4c0fe81251062 0x14cc1e182ab081e 0xa4c023868281fb 0x10544b9812503aa))) (q (q (w 0x3f615583c301fa 0x1374060837d096d 0x45c00341278752 0x7fc41883450002) (w 0xa4c2f1821f03fa 0x4de31282d503aa 0x28dc2b9832d0125 0x1f343268457185e)) (q (w 0xb4c44381ef0856 0x189409b897304a2 0xb541558889000a 0x221431d863d110a) (w 0x1a2c3738639024e 0x1c045f6867d0dc6 0x1d8450589d90ffe 0xb5441788251046)))))))) (q (q (q (q (q (q (q (w 0x24e2a882ff0d62 0x49e4478c3f1001 0x13ec3128b2d1105 0x21f45a282fc826f) (w 0x211c4418a5707ae 0x223c1988aff0a0a 0x11c43680fd10de 0x3e4446811900a2)) (q (w 0xb5406d8057024a 0x14636786af10ee 0xd142a280e90f81 0x424a88830c02) (w 0x1b3c177804909d2 0x3e405f805081d3 0x15c446887705aa 0x21fc1e182c900a3))) (q (q (w 0xe444282ab01d2 0x2fe43b82d501b6 0x4e63008ae70689 0x6842718137019d) (w 0x223417f85510272 0x21b41df80c1006a 0xbe41fc887f058a 0x20c429981db077a)) (q (w 0x2fc003811f022e 0xb5415580db0072 0x1ca409340bf90ee 0x171443685f50aa2) (w 0x7bc44383f7075a 0x88c573854f12b6 0x1b6431280791106 0x138c06786df09f6)))) (q (q (q (w 0x12ac35780bf05e6 0x45c08f883103b6 0x33e43b82d501b6 0xfdc426809310d9) (w 0x89c2a786e1053e 0x285c31280790d9a 0x1fcc447843310fa 0x209c4758a6d0182)) (q (w 0x1abc17982dd0342 0xb8a049c2d503b6 0xe0c2c988250f76 0x21f45a586e10b8a) (w 0x18944478d29110e 0x87c194834d0c36 0xb2c0fb82870d36 0x14fc436856b07ee))) (q (q (w 0x1404985510a9a 0x47c35782dd1112 0x76c00f82ab000e 0x7fc0b8409385aa) (w 0x2214306834510fa 0x2fc0678092824f 0x45c06d811f1062 0x21dc003811d10de)) (q (w 0x10d40fb82a68127 0x49c049888d0846 0x47c08b883103b6 0xb5406d80e9000e) (w 0x24e44280bf10ee 0x14cc02b8269000d 0x7c416940cf85aa 0xc9c1a240e98556))))) (q (q (q (q (w 0x135437083ad0c02 0x8a452b8a7f09c6 0x2bfc2c88537108e 0x1abc074888f16e2) (w 0xf0c16586cf110a 0x138c11441278556 0xcc41a285371696 0x223c2078b710b22)) (q (w 0x1abc17980fd082a 0xb2c05f80cf111a 0x2214134888100a2 0x44c43782ab0786) (w 0x24c43f85331062 0x4de43b80db05aa 0x4dc22e81f7024d 0xbcc418811310de))) (q (q (w 0x14405f80cf111a 0xaac29982691102 0x21fc43b80db05aa 0x2d2a093c8850126) (w 0x18942c88331168a 0x3a40fc888f0c02 0x3a60fe82ab08ba 0xd1429b808f1695)) (q (w 0x2c0c5b885910662 0x3f420a888f081e 0x7f4023886f01d2 0x220402881270232) (w 0x14cc067888d04d2 0x1abc049887f0786 0xb5415580db110a 0x14605f82f310ee)))) (q (q (q (w 0x23e0fe80470445 0x20c401a80290821 0x77431080b5011e 0xb5406d80510752) (w 0x974169403590ee 0x23e0148afc80a3 0xdba049c4f30229 0xb4408b883100f2)) (q (w 0xaa412d88b2816b 0x29bc0ff886d1a4a 0x13c3008873068a 0x223435a84ef0dc2) (w 0x223c369809310fa 0x211c52b8953110a 0x22344478591165e 0x13c05a8990817f))) (q (q (w 0x2fc440887d023e 0x1bec1ae835f06c2 0xcfc43787310652 0x140c5a540b58682) (w 0x36e4a980cf8b0a 0x22341948345016a 0x223c19f886f0e62 0x183406d40b58682)) (q (w 0x100206dc88d110a 0xb4430c83370cd6 0x21f428681bb0796 0x2fc44080b501b6) (w 0xca41ae835f06c2 0x21bc1a0888f0df6 0x33a05ac731067e 0x4ac43e81690c22)))))) (q (q (q (q (q (w 0x223c2e486c50026 0x220c095889c817f 0x2fe36285c9017e 0x4c43e8609019d) (w 0x2fc44387351106 0x223c37d8329016a 0x223419f886f0682 0x22c42640b58e62)) (q (w 0x7640c1830b04c2 0x29bc4c8832310da 0x2fa432386cb00c2 0x21fc2a285850dca) (w 0x1bec19c833d0652 0xd04447833f10de 0x78c398888d016a 0x343409740bf92a6))) (q (q (w 0x21cc1a2860d0306 0x18419283230c02 0x220c2c285450d96 0x21fc05f88850e6a) (w 0x1cc444686e5016a 0xd0419f888f10de 0x5a205ac329000a 0x4140a140398072)) (q (w 0x2d401a40bf873e 0x9e408388ae81b7 0x261c051899481d3 0x4160c68aa881fb) (w 0x2652083c18d036d 0x140c02741278b2e 0x3c35f412b925e 0x1564027400f8046)))) (q (q (q (w 0x29b2097c0231316 0xf0c007812b0036 0x1b2c097897901e6 0x228a007c355024e) (w 0x8c29b854b0ac6 0x1b2c097897903f6 0x3c2d58355024e 0x5a2007c3e50aba)) (q (w 0x444007401b844e 0x5a403387e0801f 0x1824308860d1042 0xa3416240678c02) (w 0x4be14e81688257 0xb2a09bc1dd02d1 0x13a09cc0df055e 0x151c24f41438c22))) (q (q (w 0x22f40338324828b 0x5c640e87e90fc6 0x1f8c42d806707c5 0x15f45a5418d803a) (w 0x1a84164419d89de 0x15fc46041b78d2a 0x5c441941c392f6 0xa945c8810302e3)) (q (w 0x1cac09180050266 0xac0848731005e 0xf0c22641d1858a 0x13440e881350a3e) (w 0x18d412441d1801e 0x66442f8a4f0386 0x236c37080011046 0x5c400f80e502d2))))) (q (q (q (q (w 0xf64086804f0206 0x1654164802f0d56 0x141aa82ab01a2 0x68c0d682c50246) (w 0x1cac36781d1036a 0xc8a068c00f1652 0xf7402740e58dca 0x34639a80d102e3)) (q (w 0x1f8a0d1c72b130d 0x271448841d180ce 0x15ec2c788c483a7 0x22940bb886283c7) (w 0x2d520bbc21b118a 0x2784279858d089e 0x6f451241e79046 0x4c400086011452))) (q (q (w 0x344007897b004a 0xb0406841bd8556 0x14b453681a283e3 0xaac17980250262) (w 0x9e400784ef03e2 0x3441468091005e 0x68c0a180008347 0x3c0de81f102d2)) (q (w 0x1b8c13b838a8287 0x29b441387010332 0x1b8441289d90556 0x68e36786ad09de) (w 0x1e943c2810903c5 0x48c002802116aa 0x3c36783c30956 0x9409881fb00a6)))) (q (q (q (w 0x1ee415580d10286 0x174464d4021905a 0x2c0c26489a0837b 0x1bec048802f1692) (w 0x4c40fd80530626 0xaac0688143004a 0x78e007804f09e6 0x1f343ff882302a9)) (q (w 0x265c01b81e303de 0xbc35681930aa6 0xecc0fd80530122 0x50c01281311332) (w 0x3c02782ab01a2 0x82c0f781e283e3 0x30cc1f4824b06fa 0x1ee42af80bb00c6))) (q (q (w 0x79c010874913b2 0x150c4178825105a 0x29b41e881550a6e 0x17342aa81bd1342) (w 0x22944cc83b303e2 0xbcc09180051336 0x72c0b483c3051a 0xbc35686cf0326)) (q (w 0x4c40fd80530122 0xaac0688143004a 0x86007804f09e6 0x1184031c72b0331) (w 0x5542a588231152 0x14c02780210346 0xa34179800f0d5a 0x7ec2558091005e))))))) (q (q (q (q (q (q (w 0x4c418986fb0326 0xaac0688143004a 0x182c00040218e6a 0x842e8842880a7) (w 0x52c398802e81a3 0x182406889870afa 0x28ac091800506aa 0x25ec0b88a331302)) (q (w 0x3c39a802101e6 0x50e190800081a3 0x3c0688087009d 0x77410089a2810f) (w 0x21c14e8a51044a 0x1844033816900d2 0x8406f80ef0c1a 0x1a40b440678c02))) (q (q (w 0x4033804e80d3 0x434214400f801e 0x2322007c021001e 0x161413140218212) (w 0x21e076861480cf 0x5a2068cbd3109d 0x32c15a414b8446 0x108c0fb80508197)) (q (w 0xefc21a82f90052 0xfda014c1db0556 0x14615582d303ee 0x29a010c021110d) (w 0x9d445e808900de 0x2cf4169810d0206 0xc741fb897300a2 0x4020b8c1090556)))) (q (q (q (w 0x156446188bf0a2a 0x230446384eb0002 0x5c4164859507b2 0x42442882ab0d9a) (w 0x1d8c2b0809d01d6 0xf0c21d41018042 0x9bc00080a710fe 0xd241a2809703ee)) (q (w 0x20c416784c30112 0x220408c81130ad6 0xd3c155811d05a6 0x169436e815a82e3) (w 0x21340b889ba82b7 0x6140cb810114fa 0x17a2080c175031e 0x1ca444141718742))) (q (q (w 0x22cc09f41a38202 0x22e11c831d0116 0x2cea09fc517052d 0x230a0dec8a10002) (w 0x5e446080010222 0x342b88601037a 0x8dc14881d5044e 0x139a006c07b0556)) (q (w 0x231c50f88c10aa2 0x15542908533013a 0x8446188bd0052 0x444086817502f2) (w 0x68c08081090206 0x22440d588bc8053 0x6ac18c88a4837b 0xa7c02681c48357))))) (q (q (q (q (w 0x13603d8833083e 0x1340d5c5330355 0x44416981030052 0x404155800d12e6) (w 0x360d1810d0212 0xb44028831902ed 0x1d42b680090222 0x42415581db0a66)) (q (w 0x216c0c088bc8013 0x43408480090206 0x62c0bc88508013 0x68c084800d0012) (w 0x230c02488c08013 0x181c00088c0801b 0x155429088c70a32 0x43408188c3117a))) (q (q (w 0x231401088510222 0x4040ba818b02f2 0x240b481a30212 0x42444e88c48043) (w 0x25243c781c68053 0x136081810d003a 0x2c8a0bbc0091139 0x25cc59e82d315e2)) (q (w 0x3ac044808b00de 0x5dc45288631066 0x424155810d0206 0x2401080290302) (w 0x260ba81010346 0x2ca4617857302cd 0x10ec039869512d6 0x18bc04b8997014e)))) (q (q (q (w 0x11d410384c3059e 0x4641a789990556 0x26243cf808901ea 0xd3c15582d3023a) (w 0x8402883bc8043 0x218c462879f069e 0x5f40c38729114a 0x5d40048191032a)) (q (w 0x23140be88828013 0x44408e802194fa 0x2ac2448d1e8053 0x5cc37a816f00ba) (w 0x25ec0a0815b17fa 0x2244b280f50002 0x65443189890f3e 0xa400181750322))) (q (q (w 0x1ca4010834f081e 0xd3c20781e50012 0x1ca400483550042 0x2ff41a381468043) (w 0x105c5ce80c702b2 0x11742b881b708de 0x3ac08d85ff07ee 0x8408481030ac2)) (q (w 0x2400181750556 0x2242004c7290052 0x2292010c18f030a 0x4240108adb02f2) (w 0x8600487290246 0x844dd83c11105 0x22f2004c7290012 0x3bc06f801d02f2)))))) (q (q (q (q (q (w 0xc640bc800c8043 0x2142014c5190a26 0x224445e818b00de 0x74037884e80a3) (w 0x40c02881790302 0x1460ba8b91026a 0x14407980ff0041 0x12442f40218052)) (q (w 0xbfc064402990c2 0x86084802080a3 0x1c026c0490099 0x2d7202ec1110aaa) (w 0x604006404d809a 0x134037813d0052 0x42401081490222 0x2ea42c88214801b))) (q (q (w 0x2a2037c0491182 0x224175848f0842 0x60429780290a6e 0x230c4c58979140a) (w 0xba4026831700de 0x158401785ab0012 0x40c08681110212 0x1464271814900ba)) (q (w 0x5d400681350a3a 0x22f2006c02101d6 0x812010c833030a 0x2d2c01740299542) (w 0x2e42c8833112ca 0x6144d089890356 0x1554088800902f2 0x84014852109c6)))) (q (q (q (w 0x34084810d0206 0x3064264404d82ea 0x241c46084930326 0x6f40178a270002) (w 0x63c65385f30d5e 0x234446288c3118e 0xa429084e3009a 0x43408180210aaa)) (q (w 0x5d415581110212 0xd2004c00d0012 0x861aa800d85be 0x1cc440940098012) (w 0x136088881e8053 0x204c0888057103d 0xa601487f7168e 0x109401481110de1))) (q (q (w 0xa6409841f0832 0x1fda02ec62502d1 0x11a40fa406f85aa 0x22e41482ee80e7) (w 0x2a04bc22f05dd 0x1b3c049400b8786 0x29605282ee8127 0xbba053c6d307a5)) (q (w 0xaac50c405580aa 0x2ae369852a8153 0x1f2063c6b70455 0x18a4213407d89da) (w 0x3fe35685f08193 0x16a2080c3d90c25 0x104c177413d86ea 0x51e35782168283))))) (q (q (q (q (w 0x17020acc62b13e9 0xb640d9415b8032 0x256301809482df 0xbba0b9c4e506b1) (w 0x139444541778462 0x1b94243883d092a 0xa3c0b4417985de 0x606149816882fb)) (q (w 0x5a20c2c1d702d1 0xa0c0b4418783aa 0x63e14d81688317 0x5a20c8c62102d1) (w 0x188c0b441958c2e 0x6ae30d81688347 0x5a20d9c61d02d1 0x8340b441b7853e))) (q (q (w 0x7161438168837b 0x5a203dc07b02d1 0x2040b4407f80fe 0x1d603a81688103) (w 0x5a2038c07102d1 0x76c0b4406d80da 0x75e0fb816883ab 0x5a20edc20102d1)) (q (w 0x7640b441dd83fe 0x77e0ef816883b3 0x5a203cc07902d1 0x8440b441e3841e) (w 0x7c60fe816883cb 0x5a20fac21f02d1 0x8940b441f7843a 0x5a6110816883f3)))) (q (q (q (w 0x7aa0f4c20903d1 0x1b3c0f341eb8412 0xa60148b4683cf 0x204c01487310fed) (w 0x7ee2b98ce08053 0x179a0fec38f0321 0x7e20ffc3d9026e 0xb640ff4201825e)) (q (w 0x7f41ba837b05c2 0x7742fd41fd9062 0x7f608881fc840b 0x81e16e800f0fed) (w 0x204203420985ae 0x13c3fb420b8a2a 0x2082106c2df05b2 0x1fc609420f840a))) (q (q (w 0x834418421180ba 0xdd43f1805d0416 0x10c107420b86ee 0x424418421586f6) (w 0x1742034217917a 0x1b142f3421b8102 0x1bec018421d8322 0x75c037821f835a)) (q (w 0x216c0ec8107003a 0x6c0fc846d1066 0x101449c8211138a 0x1f8c10581ff0102) (w 0x180430186090fc2 0xddc1bd83750052 0x45ae41078fd2 0xaac22e87e9020e))))))))) (q (q (q (q (q (q (q (q (w 0x77441081d703da 0x88e16a81868443 0x167403142218442 0x146440f87e31066) (w 0x12ac014850f0a36 0x1ffc4118092844b 0x4443f1881f0fae 0x88c3fb82250436)) (q (w 0x7bc1bb87e106ea 0x1464110856e8447 0x3c1fe85bd0fee 0x1be41ba822303da) (w 0x109420c83790052 0x146c2034221837a 0x896279804c8447 0x76411081dd1041))) (q (q (w 0x276405d8062844f 0x741818155104a 0x18e416a87f7043e 0x182440f825f03fe) (w 0x75c41081110442 0xa4356822703ba 0x12ac20f842506f6 0x79411187e3037a)) (q (w 0x18e1ba837703c6 0x1d0c01f860d0419 0x207439b857d001e 0x106401486f90f8a) (w 0x6f6419841f084a 0x1fc45df81091179 0x182437081e3905a 0x13bc36780290d5a)))) (q (q (q (w 0x78c04941e59062 0x79441089590fc2 0x20c41fe851b0fc6 0xddc39587f705be) (w 0xdd40148379059a 0xfa0f1c83309de 0x1f843a1801303a2 0x1cdc0de857d001e)) (q (w 0x1be43e281e3103a 0xb3420f84250832 0xdd401483791066 0x67c0d3818c837b) (w 0xbcc45e833b06d2 0xfc536812f0b0a 0x1f1440e87370d96 0x20cc28380290df2))) (q (q (w 0x74616f87f6831b 0xf74306818d0e56 0x1d0c17081870416 0x207c0fe84030fc2) (w 0xde41ba82cd037a 0x20cc20f84250832 0x7ac10d418d8052 0x6f6035851b07fa)) (q (w 0x180c1058001103d 0x41a0f1c7e103d6 0x182c16a87f7025e 0x78c0fe881f0002) (w 0xddc0de87e907ba 0x207a0f1c37506f2 0x7ae0fe813700a6 0x13843f881fb1179))))) (q (q (q (q (w 0x207c41685150216 0x1f8430180010dc2 0x78c00787f703d6 0xdd40de87e909f6) (w 0x1b341bc80290d5a 0xdec1bb8c891042 0x6f60ff87e08217 0x2042f2866f0809)) (q (w 0x1804301860b0fc2 0xddc644882106ea 0x132085c10b06f6 0x86a085c10b0002) (w 0x1fa428d83fd05ae 0xddc1bc83750216 0x1be395806e8217 0x100c3fb81e5103d))) (q (q (w 0xdd403782cd001e 0x42c3f183790246 0x412037c8330052 0x132a082c3030a96) (w 0x41400e80ed0266 0x216c39a883308ee 0x1fdc09781f900f6 0x89431c837905aa)) (q (w 0x8743f185e100c6 0xdd400986c50322 0x7601486ad06f6 0xdec0378cc71041) (w 0x12c440f406386ee 0x17dc3268a590e2a 0xa4372837706f6 0x20742ce804c820b)))) (q (q (q (w 0xa42d5882100de 0x208c4f0810480df 0x18c40e86cb022a 0x743f0806f0356) (w 0x86a00ec5030b56 0x1b3c02640638a36 0xb5439a87f6809b 0x18c3f1801d1066)) (q (w 0x7616b837506ee 0x81a031c2ab0b29 0x18040de406f803a 0xdec1ba86e10126) (w 0x41636780290d5a 0x20b43f88bbf042d 0x1f8c419806f020a 0x16f428d85190a6e))) (q (q (w 0x109420f815b0996 0x1fdc40f83790832 0xf0c00780f30806 0x760918375003a) (w 0x1a1434382c30bb1 0x1ab42ac83830c1a 0xa640cd406f89f6 0x207417481610dca)) (q (w 0x82c108810b011a 0x4dc3f0806f0fc6 0x3ac16281cb030e 0x1fdc1ba82f300b2) (w 0x10642b4841f06ee 0xa437c800f084a 0x743f4883309f6 0x207c0cb89fc80b3)))))) (q (q (q (q (q (w 0x42c105885b103a 0x1ab41ba83dd0422 0x13ec1bb87f70052 0x7fa037c01d0fd2) (w 0x23ac257408d8322 0x15641c1860d0d0e 0x13ec02c806f0fc6 0x743f486ad1066)) (q (w 0x2343f08029001e 0x14ba02cc37506f6 0x1641c6820b009a 0x1064014801d0fd2) (w 0x2343f0841f084a 0xe32026c37506f6 0x1342a288330b6a 0x1064014801d0fd2))) (q (q (w 0xb74091841f084a 0xa02026c00f0fee 0x282c12080d5057a 0x208202cc3830a8a) (w 0x209410a80430356 0x7f43f0860d00b2 0x13ec01483770416 0x4bc083820e80b3)) (q (w 0x430082d50fee 0x1fa41bd8059103e 0x8241bb804d003a 0x20cc088838c809b) (w 0x1064212841f009a 0xddc2fb401d803a 0x13640e837b0cae 0xc2a02cc01d086d)))) (q (q (q (w 0x6ac026406f83ae 0x20c439a81d0809b 0x745a34105803a 0xf0c0c682c6820f) (w 0x2072085c0590556 0x42c1798c570e56 0x22f40bf81070fee 0x4f435687e9023a)) (q (w 0x20cc283802900b2 0x41e00e8831020a 0x1b34365804d1041 0xb8404687e10ab2) (w 0xdec1ba8029041a 0x20cc02c801d1062 0x41e0838105820a 0x42e06082f30341))) (q (q (w 0x6ac1bd83770409 0x126c11d8816827b 0x1ffc27b826b012a 0x56e4eb84f50766) (w 0x56c2ce87351065 0xe041f58385029a 0x275c3ff805b0f72 0x2094411882d13a2)) (q (w 0x183427b802906d6 0x1f842e282df0fee 0xb8409e88210766 0x207c00e8831041a) (w 0x1f841068093020e 0x41c40f801d1062 0xa4170808c8053 0x20c41ba837b00b2))))) (q (q (q (q (w 0x2b449d401d803a 0x41a014c2d905be 0xae015805b822e 0x6fa046c2d51275) (w 0x4d436e8109036e 0x146c69981f9165a 0x7e2083c201072e 0x2040a541358102)) (q (w 0xb4c0c286fa827b 0x714121414d8296 0x7740fc415b8302 0x4428d82a082c3) (w 0x20402e84088023 0x6360ee8b48830b 0x357a095c0f90255 0x43400e419780ea))) (q (q (w 0x3c20d0cd530337 0x21fa0dbc3b31656 0x2120dec88d00ae 0x1b2c65f81d183ba) (w 0x684034801c83c7 0x7ae1f2892e83cb 0x173c41941fb85aa 0x25ac08f82d909a6)) (q (w 0x2624280897b0a12 0x6ec27184f70a0e 0x13dc4c4850912d6 0x6ee283850112f6) (w 0x720fec6dd1919 0x81e08681ff8206 0x24c2104c1111311 0x82e16b800f05ba)))) (q (q (q (w 0x76e1e781db0bf9 0x41c107c1030f2d 0x2b240ee88cd078e 0x2040d9865703b6) (w 0x460088b7283b7 0x7540c942118102 0x84602e8210842b 0x8220edc11103b6)) (q (w 0x138c10581db1652 0x76c08889c483b7 0x17240ef8ad283b7 0x6ec441420b832a) (w 0x24c20edc1db042f 0x86e16c8509009e 0xdb210ec2d70101 0x87400742218436))) (q (q (w 0x24c411089891652 0x80210ec21b1106 0x183c512822383ba 0x532112c9970c02) (w 0x62c0f682430562 0x7740fc814b02fa 0x174008414d8366 0x138c007814d02fb)) (q (w 0x2ca44e2806b043a 0x86c44182211312 0x220c00782d71262 0xb540f6c9310436) (w 0x271410a801c8437 0xb740888103021a 0x6820f6c1ed0436 0x164433b421b9ac2))))))) (q (q (q (q (q (q (w 0x3bc0ea82c4843b 0x7b60f682168443 0x842047c02d011d 0x64a108c96b1406) (w 0xd5439b4217826e 0x89e26880b90e22 0x1b84411821d195d 0x2e44cf86ad0d9e)) (q (w 0x17b410881ed09a2 0xb5c268800112f6 0x8461138931001e 0x24c441e8487001d) (w 0x7b40458051148e 0x134405c899f0dca 0x4dc26d4051892a 0x14406080d30117))) (q (q (w 0x18244b5806b12f6 0x84430585ed144a 0x7c4100893080a3 0x37607580dd05aa) (w 0x40c075c1df0039 0x80400d81f1043b 0x22c16a8931025e 0x20402888a501ba)) (q (w 0x1824512860b12d6 0x1462f682110c02 0x180411281df0295 0x20cc462859103c6) (w 0x7b408681030212 0x134405c899f0d5a 0x376028899903ba 0x23140a0821512f5)))) (q (q (q (w 0x40c08483291066 0x774155810d05a6 0x24c20a0c0511332 0x3760a082d501ba) (w 0x506034807503fd 0xb5c00140dd81ba 0x78e0f68491132e 0x3c4988aff0ced)) (q (w 0x3740f1882313c2 0x2e44cf80511332 0x37416b86cf09a2 0x25ac0ee82e680a3) (w 0x265c512860d0c1e 0xb244bd83d90002 0x1444d082ab00c6 0x3bc06f819a81bb))) (q (q (w 0xb4c12c897281bf 0x28944b581dd027a 0x7b437080930c02 0x2e44cf86ad0d9e) (w 0x265c02889a109a2 0x6ac03d816081df 0x9fc40588631332 0xd6c13d826704ca)) (q (w 0x20bc41187a10ffe 0xbcc045899701de 0xaac00480df01ba 0xb740918adb065a) (w 0x7740d581f880f7 0x24c416a807a81bb 0x20428d817c80f7 0x3be028874c81bf))))) (q (q (q (q (w 0x15cc3a2407b80f6 0x20410041618382 0x7740db899882fb 0x1b8441187ff03de) (w 0x2e44cf86ad0d9e 0xbd20cdc1ed09a2 0x9143c38235085a 0x58432a8973101e)) (q (w 0x1d14326849b08b2 0x208c1d9847101e2 0x20b43dc882513b2 0x58635686cf0dc2) (w 0x3746118075041d 0x66c0b089990356 0x267c0f6899b1296 0x24c403d84d10172))) (q (q (w 0x1ee02889a101de 0x20402e80dd0021 0x25ec03d896b1406 0x6a008c4d10002) (w 0x18244b58081043a 0x7740f88999144a 0x5040fc407b8c02 0x46008860100f6)) (q (w 0xb5410a855500ed 0x7740f88103003a 0x268203bc0ef1262 0x56c03b805101b2) (w 0x24c416e80110302 0x65458a401181de 0x11c0fb407783ba 0x366008852680f7)))) (q (q (q (w 0x3be169824d03e9 0xd0c638823f1209 0x1b442e286510e2e 0x73c2eb41418dca) (w 0x2c6c0b0c6b90c7a 0x60635c83010c7a 0xc4c01281d70151 0x66e08888768153)) (q (w 0x1b402e81f10401 0x7060c381f4836f 0x73e2928013097d 0x33401e83b70f99) (w 0x24cc2e287f90762 0x13fc35b89371556 0x282c49586090d9a 0x40c0cb81e4807b))) (q (q (w 0x162066c5190372 0x76a02cc06900ea 0x10bc0f24069937e 0x75416541978556) (w 0x78e16c80348373 0x26220f2c8051259 0x444003420f8022 0x4a40cb42118002)) (q (w 0xf640458103025a 0x8440af82d5025b 0xb141be8252832f 0x4060c881370202) (w 0x32ba0cbc1970019 0x1b8441181090386 0x4444bc872316ae 0x25fc30486cd00d2)))))) (q (q (q (q (q (w 0x65e006819712ce 0x24d4304811103c9 0x402108c1971256 0x4062a280390216) (w 0x84443b803d03c6 0x1ee4391893b0a8a 0x2094411882d0ffe 0x24d449586090086)) (q (w 0xf60348197125a 0x266430480010411 0x25ec4b58931001a 0x444006403d807a) (w 0x1ce03982c480d3 0x42e2c4858f04d5 0xa2a01ec7290079 0x1cac01e419781a6))) (q (q (w 0x82608881e2807b 0x6820edc4fb03b5 0x14740d78081167e 0x17940ef887a8343) (w 0x35433e837d0c72 0x135a06ac54513b2 0x15fc0d7c4950fb2 0xae410c42119172)) (q (w 0x35650580d50433 0x78c06a81090421 0x24c43008307039a 0x79414a892f1386) (w 0x82418482d50a7a 0x1e410640d58e36 0x2541d68405022e 0x95c3dd837d102a)))) (q (q (q (w 0x24cc23688f50b06 0x24ec0808a1b08ce 0x5fc5e3805d0e46 0x1ffc3f8811110ee) (w 0x208c4168a0b13b2 0x47437088b9104a 0x24d449886cd023e 0x1c440588069124e)) (q (w 0x1ac406a803d07ba 0x79204ac1db0002 0x1ca40008095000e 0x3bc0eb83f6812b) (w 0xaac0d181370072 0x83608880348203 0x282c4ec8ac5018d 0x27c00b40c78a8a))) (q (q (w 0x286c2c1843117e6 0x4ec06387ed08ce 0xe9c3ae875f02a2 0x2b2c17980c10776) (w 0xe404588b91132 0x151409b811d0202 0x24dc498893b060e 0x8343918069124e)) (q (w 0x35401e83dd03b6 0x5e39480950d62 0x7542b881c50035 0x2040868103020a) (w 0x180406a803d001a 0x4b40064105812a 0x1c24a85c28423 0x34184810909d6))))) (q (q (q (q (w 0x1c8c1088a2501d2 0x5c04a80d5020a 0x27c5f9410583b6 0x15ec3f68a1b0862) (w 0x111406383bb0eb6 0xbcc0608b1f1596 0x4b401c808b10ee 0x12542a281011132)) (q (w 0x24bc498893b060e 0x4144938937052a 0x35401e83dd03b6 0x5c18480950d62) (w 0x44414240178e52 0x7540e34095802e 0xb4412681f6813f 0x70c07481d2818f))) (q (q (w 0x110c394897912f6 0x15c416582f3061e 0x7140ad84290442 0x6c08681c70c06) (w 0x4b4084809f12fa 0x35404082ab0012 0x25400b897f125a 0x24b4006803d00ba)) (q (w 0x63c3194017802e 0xf403781f8807b 0x5a037c18f00fe 0x83c44140178e56) (w 0x9544b9836280ff 0x6cc040813d03f2 0x2b8c504409583ba 0x1640ad80dc813f)))) (q (q (q (w 0x17ac1698103068e 0x35632b81ab03ba 0x24ac306809f1265 0x27c04a81e2813f) (w 0x5c10482d503ca 0x1e402640958e56 0x56c0e0404d80da 0x774169834712e6)) (q (w 0x5c04a81ab0556 0x17e02f80be812b 0x1a2c24e80270771 0x8f426b84d5003e) (w 0x25204fc981038e 0xb5c04a40bf85ba 0xb84088804a8203 0x165a082c0bf012a))) (q (q (w 0x404a810505ba 0x24d416b804e820b 0x4b604a86110c16 0x4b4080872b02d5) (w 0x254082860f017e 0x24cc00788848203 0xb84007887e820b 0x40405f892d05ae)) (q (w 0x77c00d4095812a 0x21f205fc0790346 0x1072080c5030a0e 0xb64025412d85aa) (w 0x5ae088804b85aa 0x45c00e80fb0371 0x5ac1e182ab023e 0x8320b5c2e1012a)))))))) (q (q (q (q (q (q (w 0xe420b5c16b0e56 0x2bd20dcc05d0102 0x60c54f41c185f6 0x21dc05a803d109a) (w 0xc6c536888c807b 0x6a01ec03d05e6 0x6b41b441c383b2 0x22a4076888683a7)) (q (w 0x5a60ef816883b3 0x76e49885451275 0x15144bf41f7925a 0x293443f42099362) (w 0x87634889868423 0x2bc0eb86750401 0x177c04480710616 0x2fca038c12f0362))) (q (q (w 0x189c09d843100ca 0x278419a815102a6 0x20d41318a6f0ebe 0x1b943688585107e) (w 0xaa032c30311be 0xeaa015c1f5023e 0x1e41cb8421078a 0x23c00d408983fa)) (q (w 0x23e0c886c503be 0x1e400d8c191659 0x19a057c05d003a 0x68c0e1406782f6) (w 0xf84053810e82a3 0x161c4eb89e10f52 0xacc026814c821f 0x17e2026c711031a)))) (q (q (q (w 0x54e2e481dd032a 0x7740d5815d0409 0xc60cf803082bb 0x196c10185eb0261) (w 0xc041b241318616 0x1b9452c80b30ca2 0x40c02c418d8d72 0x5a60c88168832b)) (q (w 0x106c4d2865306e1 0x123428d8d33072e 0x1e4036801c833f 0x464089801c80db) (w 0x70e27881ec8363 0x22120fec5570039 0x16ba101c87d0026 0x140c0f6420588f2))) (q (q (w 0x28605089b0844b 0xb4a113cacf1309 0xac100422983ae 0xae0ee81ab025e) (w 0x2314464857d03a1 0x24f40b5892e8457 0x1cac0158994845f 0x26240b589a08463)) (q (w 0x221c0158876846b 0x8de16a82d91102 0xb4c0ae86410bd5 0x6ac0ee80b501ba) (w 0x221c2688877025e 0xb5411b83dd05b2 0x21dc398888c82bb 0x38401e423785b2))))) (q (q (q (q (w 0x161419a871d00be 0x47443780b3019e 0x222400288df10da 0xb6443b816b111e) (w 0x208c4f0882513b2 0x1acc370882d0fe2 0x254c0ae86cd0c12 0x89201ec2d910ee)) (q (w 0x21dc11b803d0e6a 0xf616a82d91102 0x23a02fc5c50301 0x10c370887f09c6) (w 0x18e405d883b14ae 0x77c00d802d0bca 0x7402f88850322 0x1b94180811f022e))) (q (q (w 0x1acc43b812f046e 0x223c0ae86cd0c12 0xf416c888102d6 0x11844a9402d85aa) (w 0x1acc01681551046 0xb6443b815d0c12 0xb4395888e805b 0xb5c16a82d910ee)) (q (w 0x265c39989a8805b 0x1024253806c807b 0x144424581a909c2 0x25f2021c3cb0366) (w 0xbbc4b3405f80ee 0x25407e408f92d2 0x12402b82268167 0x7e2041c0b90106)))) (q (q (q (w 0x44c018806d03ae 0x2544c34031867e 0x2ee39a892e8173 0x2ffa067c7351255) (w 0x24ba04dc09b0c76 0xd2021c9350086 0x18e415d40fd8e6a 0xd1433d85c500ca)) (q (w 0x31c4015864d110e 0x20ec23689e10ff6 0x152c033817b106a 0x222400286b311be) (w 0x21dc097805d0d96 0x474437858505aa 0x5ac44780b71106 0xb443e80130406))) (q (q (w 0x47c02d406585b2 0x1434032886d0112 0x19616c802d10fa 0x21b406d806f1099) (w 0x1845468cbd0306 0x21bc2c280650422 0x1acc16a8877023a 0x1be4016887d00ba)) (q (w 0x220c0b5888f0dca 0x16a030c2d9016e 0x21f42868089036e 0xbec43b8881005a) (w 0x19616c830310da 0x16a033c2d90241 0xac0db8345017e 0x19443f806702ca)))))) (q (q (q (q (q (w 0x18417d8877025e 0x21f400280b71106 0x22040b5888f005a 0xb54558402b85b2) (w 0xae16c802b111a 0x72030c0b506d1 0x1b45968b89072e 0x12d2032c51700ba)) (q (w 0xbbc0de406783ba 0x7744ab806c80df 0x254c0f1406d829a 0x1b41a2408985b2) (w 0x36c0f1802d10fa 0x72441a406d85b2 0xbcc0988701110e 0x1b940ba886d00c2))) (q (q (w 0x5dc24a81790afa 0x25443f8211111e 0x1be4359806d0026 0x21f402e808909de) (w 0x1bc0f1812f005a 0x223a030c2d90056 0x1740f1804d00ce 0x1b3c35986e11046)) (q (w 0x21fc009808909de 0x21f401580610002 0x21ba009c02d05b2 0x21b429d818d0062) (w 0x1b9446f8a6d004e 0x21f402e80050afa 0x80c03781e3025e 0x2764016800110fe)))) (q (q (q (w 0x1fc441189e1104a 0x1acc03086e1105a 0xac04484ef0d9e 0xc616c8013110e) (w 0xbdc40d849b0281 0x1b940188027056e 0x584025888f0afa 0x1fc400988870b8a)) (q (w 0x27444ec87ff13c2 0x2094411882d0406 0x18400086e110fe 0x2224002802d0d66) (w 0x13bc16c806f0d9e 0x4e16b802b0112 0xae086887107a9 0xb6009811103f5))) (q (q (w 0x29da018c1110025 0x12e0098b5d00ea 0x3272026c9490025 0x294c1b984f30382) (w 0x86c0a580cf063e 0x40c49d807500ca 0x15c0ee80cd10f6 0x6ac00980110a32)) (q (w 0x7740ca820080c3 0x18429e80678356 0x4c00884d105aa 0x3345b64061805a) (w 0x1640a5406d8026 0x77406a81990206 0x18402cc1ab0026 0x4c01680110092))))) (q (q (w 0x2a6c00c8bf080c3 0x54c03b804d0cb2 0x4c28c820b0d8a 0x4c016801100c2) (w 0x4c01581c6809b 0x173402f815308ca 0x1242688061009a 0xae01680130022)) (q (w 0xe9416a80cd1269 0xb426880110056 0x15fc068402b8026 0x4c02081ad036a) (w 0x2d89de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,15504023604),(2,548888),(3,14362001473),(4,4362502177),(5,990910679572586548),(6,12886147137),(7,12953264180),(8,123155570753623),(9,1245237),(10,9002970472558433034292),(11,140203169316904),(12,117112150016204),(13,1044931881580167208),(14,9798992004),(16,1245249),(17,125904349741108),(18,106115557081140),(19,7708187196958725059795520710180941),(20,138552827412505),(21,56081535901736),(22,871568124267992608118648774684),(23,138548733771828),(24,1761333),(25,21104029996760719920021728880931274781),(26,12886147096),(28,125906698272808),(30,1026926826234871904),(31,2576175536713955068365877486714905),(33,557133773284865897570389786649),(34,990910679572750388),(36,15100207189),(37,7969714102100340154408),(39,12952600628),(40,1008890437694128215),(41,56630687997993),(42,4353868498393769435161),(43,16980287575),(44,1040400788792713256),(45,14429503620),(46,15638011944),(49,117110606078004),(50,8523409189081449644072),(51,1040437627062755368),(52,14429978689),(53,125908377215129),(54,8301994135077857329182),(55,83571205922840),(56,66498779261061054354989096),(57,6936714435726596800540),(58,84121834528808),(59,127008962560040),(60,110510113595432),(61,792724804889272360),(62,12986944724889437282336),(63,123159664394264),(64,110511187370024),(65,1139528361791193152),(66,124830114018639879542079575),(67,1099002018432000153),(69,125904013918248),(70,138551351017525),(71,963886881912619080),(72,139101174472756),(73,206714964729929),(74,2089172),(75,4685909891720541372436),(76,106390158035981836895903769),(77,7708197100479039342841568797958221),(78,138546787024920),(79,284381915408837765449815927915108997493715210550829140),(80,126458199507046),(81,16979255381),(82,12986944728738264948768),(83,14093884498192559169583),(84,106115556081704),(85,14093884498192760496175),(86,1135024766794563636),(87,68010047252083025527226408),(88,876630),(89,139102583947390),(90,106115691118616),(92,14228111444),(93,123709420126272),(94,139103523487844),(95,1031434827398684712),(97,35667149038299738846527517),(98,7707630123939939599821518391328796),(99,860291443683557416),(100,4021840609816753848364),(101,37782769182087993775857689),(102,1013427027099983912),(103,123708480487488),(106,1148544908840575016),(107,15100510272),(108,123151745474625),(109,12819038232),(110,127005405282344),(111,8486466161338129522728),(112,2576175538225075449395465035399212),(113,86321663205428),(114,2576175540340474259280834415018016),(115,117107988783156),(116,1135023664799686749),(117,1031415034176127016),(119,8560140528398481260584),(120,522474187462950985),(121,117108257234996),(122,86321663090740),(123,139094194315337),(124,117108525670452),(125,117107988668468),(126,15100739608),(127,4686036005155767042136),(128,109961364119641),(130,1026875694917255192),(131,38551932541100188953031178474669252648),(133,59485508650031222397925618275825762335),(135,562167574183416813526599275726334167826476),(138,1693418337856061513),(141,140203236147375),(146,959348643239198744),(147,117656200593472),(149,959372834509135924),(150,1035937878343753781),(151,12953460776),(154,8560194570494497988648),(155,125905154768936),(156,1098968479300739124),(158,8560194564996805632040),(159,9003024534997898076307),(160,34897343597550057887119129673395410492580658888748),(161,9371981927318366642261),(162,106390158035979637671321629),(163,126035202730826948493983789),(165,1044926384022028328),(167,4095636590562067726380),(168,8449514106052710301736),(169,130857387728936),(170,1693417238545752137),(172,33551455035463848864268334),(173,12483698728),(175,126459139653737),(177,3914940856760319666265607539228760),(179,470471015927901549889426481225),(180,8449401510561984847912),(181,2089175),(182,9408969986661927780404),(183,314474552821527718306381013017),(184,63142975006437218517835339091332202556),(185,2576175536411686719970224013582368),(190,8560194579840346824744),(194,7969930299079226761256),(195,95118829191208),(196,105563384627264),(197,106114751782952),(198,285881048315881406196614146665901262418068792918056991),(199,106114751537192),(200,15638241320),(201,117108995465268),(202,84121833873448),(203,4612154441172850745373),(204,139649050722388),(205,118210385412120),(206,4686036001856762339390),(207,41875225656878787500975886538978148485),(208,1013420427614298152),(209,128108474212392),(210,109964048269365),(213,15638257704),(215,15348222545765329461333),(216,1302660),(217,128108608430120),(220,7969952819276588195880),(221,15033114649),(224,864776898751209525),(225,123151275712537),(226,11879702568),(227,116558501281876),(228,8376949640860924514815124446044242),(230,138552828133500),(231,1135033564229763177),(232,124830113842981351730110504),(233,7121298999746992775321),(234,90718635196456),(235,11745419304),(236,8486461622547485261848),(237,9298167925025503092800),(238,15503515688),(239,125905155432488),(240,118211727753246),(242,963886881375584320),(243,4204022622071227701919227094065830941015220294),(244,1026915284114505769),(245,117654187327552),(246,15033172057),(248,11208286248),(249,117110941655092),(250,1044931881714614312),(251,9298167936027263213632),(254,604183655912936424537983074436),(255,10268754052),(256,1044941227563221032),(258,479173402168130815113231919191026934751265),(259,1253508),(260,9298194957618987671645),(261,1040457422299242536),(262,14429978648),(263,123159664861280),(265,1143997876692066345),(266,959350842195345448),(267,1031441422924283944),(268,12544222867120810598453),(269,972894628239057032),(270,9372081013107238641757),(271,7121235941655359758489),(272,846760851511083048),(273,1044962120096088104),(274,15033114697),(275,1013426472713093184),(276,104465551450152),(277,8377189811202995542641490557992990),(278,32945590051500394952376348),(279,105561572687936),(280,1040437625251086376),(281,116561118134297),(282,123153758814294),(308,118207701614616),(316,954848891298914397),(318,140203168415808),(326,106115556941876),(330,1139528367697559616),(341,1466420),(342,13208364209366677250121),(343,12013690932),(351,309512818362206001125912772628),(354,103365100077108),(355,1098981675118133300),(356,1098981675118002228),(357,1098976176620339252),(375,8322211925),(376,309521886338924840862033125405),(380,1098981675117879348),(387,1035953271506542656),(388,15436791927),(389,106115557081245),(390,103916399468596),(392,1022576859644922515328005054495),(395,1144038014773264510),(396,1013427578130890780),(399,1026930679089012800),(402,38388006927210596950097951),(407,14905541226988472623148),(418,1035953268822188056),(421,106390084249006641569325085),(435,1013428127953821748),(448,107599010100150317097787465),(452,1139528366354497600),(460,1035937875927834652),(461,8560302678328850587780),(472,59489605733910268203474826212166672452),(479,16980549684),(481,16443416628),(483,127007486189734),(492,16443547700),(497,37783285762986249623412753),(498,117660696969302),(499,8117540287063797211188),(503,134153036398644),(505,7084401000295847854108),(506,139098758094900),(509,1035937875659399192),(518,1098976177224319028),(522,623995531359238160629116338228),(526,1035937878343753792),(529,139100905914420),(532,689132665597231156),(535,73752444791660927054290996),(542,117110606028852),(544,117660629778485),(545,134698496589876),(547,139101174136884),(548,30528956037008634526900256),(549,139101174267956),(552,8412688192242478899252),(554,1720444885033148487),(558,959364588843016244),(560,15237582618668124790857),(565,12751790132),(568,124825649627337670391423046),(573,9334737122111162384408),(584,1693418337856061481),(588,4095636594410358423596),(594,7969898751338826735668),(596,871556941372119782221796794399),(601,9335011878531736215604),(604,314471832406347149468475039769),(606,37783285749468853671723037),(609,1031422181739896884),(615,1843241),(617,968391031362986036),(618,1540282755513507910),(620,1540298698432110662),(623,7896075727001489162325),(660,8117540287063193231508),(663,37783285749472702767898676),(670,1013427578131185728),(682,125904350126132),(684,37783285749475451546968116),(686,117660697198678),(699,139098758209588),(718,4686036001307006525513),(723,59156568563266547544185103954687098884),(728,990910679572701236),(739,103367843513966311968006217),(741,15436906723),(744,140200685658164),(745,1031441424602669108),(792,116561118134313),(808,314470321470415540720478142508),(845,16443228326),(905,106390084249006641569308697),(930,522474187932753993),(947,3252517),(954,32702415027626060132378026855025646915023186231302),(983,109961431515208),(984,3318097),(988,3514697),(990,126035018123768025208995866),(998,1612345298226036774),(1016,3514721),(1020,126035128849273411341033549),(1023,3383655),(1025,3449191),(1030,9371648620261259255829),(1043,4612154443372075573308),(1048,684627416702812184),(1074,5608476799326570840088),(1085,105563385004096),(1110,139650929770592),(1135,14020097521897922011165),(1168,14093884494344268242975),(1186,8449622214435878797445),(1191,314474552895283167754157989920),(1198,117661972889689),(1209,17114325164),(1217,119688268305299409180672066),(1250,123159665344601),(1256,3416421),(1257,12618009843414641926169),(1259,3383639),(1260,3416445),(1264,3383679),(1278,2576175539736011340464121482543136),(1285,3416405),(1287,8006751703236677795904),(1321,725165861937872960),(1322,1144040764491153513),(1324,14093884498193632993367),(1334,4686036001856426803260),(1346,2576175540340953888138649257287712),(1362,83572748959768),(1365,8412616123095850721344),(1366,12986944728738600509472),(1381,864776896871931929),(1382,869298093987987615),(1392,1126034062429560979),(1393,1040437078246555688),(1397,116558500888606),(1398,117658012532766),(1407,14093884498192089227295),(1411,103367843513964111937658905),(1413,954848893111279748),(1419,117661166739545),(1432,123155503644713),(1433,123158188458080),(1439,7969898751339095335045),(1440,12544222866020157857817),(1445,4686036001856561020990),(1454,10268737622),(1463,14093884496542821785631),(1464,314474553190408551085539557407),(1465,8560262138231931338884),(1468,105563317338153),(1469,5829873742162616893465),(1470,105557411479576),(1473,8302030247444471775368),(1484,314474552120375782775898505247),(1490,1144039663100477545),(1491,1026930676807311390),(1492,1026937276695650388),(1493,188022797295701),(1513,106389051217824415410806801),(1519,118210385412126),(1526,14020088509750529450013),(1572,604183655912936430039030988932),(1579,2576175539736011340464119670374431),(1591,2576168112700718175857000131002400),(1619,1144031963700273247),(1623,15237474527328661594185),(1629,309516445471746786130017910813),(1630,38388006895680449608409117),(1640,115465033918161135239618591),(1684,17047535735),(1689,990909029500002437),(1692,12618144951954360123423),(1698,963883583378350217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4c16a80d51279 0x13625580588083 0x4c18f820b10f5 0x41c5b9405985aa) (w 0x16428d8081078e 0x1b8444c860101da 0x74441a882311be 0x1b2c359893b15c6)) (q (w 0x1342be805709de 0x4c16a85ed0056 0x1340338012809b 0x80403a8b5c809b) (w 0xb5402681890356 0xa52026c1dd0026 0x17e0e6805985aa 0x1f2c030c2190e01))) (q (q (w 0x7dc0e88067906a 0x1acc2be82d5125a 0x17b401585ab138a 0x10402681cd0dca) (w 0x10602680590882 0x54c10086591a89 0x18040ee8ba500ee 0x40ee860102fa)) (q (w 0x13404a8987132a 0x71a02cc0130082 0x7740d5820100ea 0x1de0098041009a) (w 0x1acc50589d900c1 0x1f645d540618a8a 0x1340e686e500c2 0x17b401580590afa)))) (q (q (q (w 0x1de03b80a300ee 0x6cc00980810445 0x4c0d6804a8113 0x28e39881cc8097) (w 0x147c02588a3197a 0x1dc08480891186 0x4c4e2804100b2 0x1342f6802b0b56)) (q (w 0x49a020c0130222 0x15fc3a2404d86aa 0x1acc00981091172 0x86a02cc041126a) (w 0x1d1203bc013032a 0x4c09180050216 0x27441c088230ffe 0x17143598155104a))) (q (q (w 0x4a40ef81708113 0x704044893310f6 0x1464036807714a6 0x20944ec8059041e) (w 0x24d420e892b02aa 0xb5402080130d66 0x14a202cc057011a 0x16cc44c853701da)) (q (w 0x20b43f8857f1976 0x24ec35984ef0dc2 0x146c10d817500ae 0x1ca410740898026) (w 0xc1c08488b90112 0x1ac0208309127a 0xb5400980590102 0x424653874480b3))))) (q (q (q (q (w 0x164066820f0d66 0x25dc02089b30026 0x4c06f80590e56 0x13422080598082) (w 0xb5449a404d80b2 0x692035c04100b3 0x32bc41140898b3a 0x1b427981550b22)) (q (w 0x4b416a86b31256 0x1040358089041e 0x37a035c013009a 0x1ae009806b0082) (w 0x75c1d7869b03cd 0x14dc29d830b02b2 0x22a4097816306d2 0x237c013802d03b2))) (q (q (w 0x20b413689d90fe2 0x1b8407f8329104a 0x48c00286b3033a 0x15f427786e50026) (w 0x4a016c04112de 0x4cc009406d8212 0x40c08680ea8113 0x6b403b80890036)) (q (w 0x1b44648cbd0732 0xb4300815f025e 0xb627780130082 0x25b409981690f5d) (w 0xc2c29d81d7031a 0x74c03b8163117e 0x9c44f81ad0212 0x27644f087f111be)))) (q (q (q (w 0xca44128823105a 0x48c002819d0dc2 0x13bc359812f0dca 0x4c016859d0afa) (w 0x6b409980768113 0x1b445f8cbd113e 0x4c016859d09de 0x6c0ef87ae80db)) (q (w 0x224300815f00da 0x104016859d025e 0x33410780df0026 0x134020830900d6) (w 0x15c046802d8026 0x118406f897480d7 0x83c27786e11046 0x2840e7806b019a))) (q (q (w 0x1acc0098057005a 0xb602680410612 0x58c5ae853700e1 0x329c5e98861031e) (w 0x228c0d681091186 0x20b44ec87f111be 0x2c5c30486e1104a 0x1c4418486b312d2)) (q (w 0xf94020898d009a 0xb400982d5125e 0x136020801301be 0x13416a855d125d) (w 0x50c4c3402d805a 0x19e0e48066809b 0xc0c15f406b892a 0x72c40688b100db)))))) (q (q (q (q (q (w 0x75c0a8801b043e 0xb5449e8201025e 0x2043008a55043a 0x13a400082ef041e) (w 0x261c0598317009a 0x4c020802d002e 0x7940ed806a809b 0x1b9437c86b3125a)) (q (w 0xb542be84ef0b56 0x134016804100b2 0x83c16a853c80b3 0x17c009802d00b2) (w 0x1840d74059805a 0xac4bf84ef0afa 0x1b9401680410612 0x1fc404f402b809a))) (q (q (w 0x208c41689d913ae 0x10418486e1104a 0x13bc359857d005a 0x17e015804d0026) (w 0x180c4be80bf038d 0x4bc016896700be 0xac02680130b3a 0x1514033405f80b2)) (q (w 0x15f402f84950002 0x13437286b309de 0x1cd402c402b8056 0x28c009802b041e) (w 0x228a015c02d00b2 0x147c304804b032e 0x1044c6897912d2 0xb5405d89c5125e)))) (q (q (q (w 0x2bb2025c02d0056 0x26540918005064a 0x1b2026c013041e 0x72c10f88a301a6) (w 0x80400d815103ae 0x1804301898b025e 0x137c0258081009a 0xb5405d892f138a)) (q (w 0xb44bc80170026 0x4e020802b131a 0x4c0e687310529 0x4e018802d05aa) (w 0x5e15685c70ca1 0x8a009c2d70025 0x6e009802f00ae 0x2a41f740218042))) (q (q (w 0x8449d82e1026e 0x4c00d83d9111a 0x174c073801c8043 0x4c155811f0116) (w 0x4dc0d180ee8057 0xb600980390556 0x8400d87310069 0xbc170802a805f)) (q (w 0xe2409b844a805f 0xbc440800705c2 0x6c255802100ae 0x8c440401b8026) (w 0x11540f340218026 0x14ec0ac882313c2 0x21b406280f90a6e 0xcc0558a59004e))))) (q (q (q (q (w 0x2224372857d033a 0x278441289d90d5a 0x4c41687f11046 0x5615780148047) (w 0x52017c0130255 0x7c401640158026 0x64c045887d024a 0x562016c013026e)) (q (w 0x1f4055853b195e 0x15f452c80270b66 0x20944ec84f30d5a 0x20b43f8882313c2) (w 0x4c10b40318dca 0x11643ba86fe8083 0x11c426c868f104e 0x1d141d980f10076))) (q (q (w 0x221c1fd82f3024a 0x10400180390116 0x208c4ec89d70ffe 0x1400d86ad104a) (w 0xb427983dd0d9e 0xee009802b0042 0x554020800307f5 0x8401683dd0076)) (q (w 0x4c00d86ad0056 0x4442e982688057 0xb600980210556 0x21ea01dcaa51061) (w 0x4c15585d3001e 0x1744254803a8083 0xcc416888f0fe2 0x182c43686e10a96)))) (q (q (q (w 0x222401a888703e6 0x1fc2e984ef0082 0xb7426780030556 0xac01684d10d9e) (w 0x4c00d86ad000a 0x7c4023814a8037 0x74016c1910057 0x4dc00a82ab0ba6)) (q (w 0x4c1ec801b05c2 0x2204007892e8037 0xa3403940338026 0xee00982790a96) (w 0xb2a020c013058d 0x4c164404b8026 0x16600982c4809b 0x39a02fc01301f1))) (q (q (w 0x4c07d40618026 0x1ae00983be80cf 0xf62036c0130785 0x4c15540718026) (w 0x1de009830c80e7 0xf9a03ec0130121 0x4c1f740898026 0x24600983f2811b)) (q (w 0x9204fc01307e9 0x4c20640258026 0x2ae00984148147 0x10ba059c0130845) (w 0x4c0b640b78026 0x2fe00984428177 0x112a062c013088d 0x4c22840cd8026))))))) (q (q (q (q (q (q (w 0x34e009845c81a3 0x129206ac01308d5 0x4c17c40df8026 0x3ae00984b281cf) (w 0x134a076c0130985 0x4c29740f18026 0x3ee009855481f3 0x2192081c0130ab1)) (q (w 0x4c2bb41078026 0x44e009847a8217 0x16c2090c01306cd 0x4c21e41238026) (w 0x4ae00985d08253 0x169a096c0130459 0x4c01f41318026 0x4960098124807f))) (q (q (w 0x12f2001c0130005 0x4c0c941338026 0x276009809c8287 0x13a056c0130159) (w 0x4c0f9404f8026 0x38e00980e28297 0x3ca0a6c0130851 0x4c00540f38026)) (q (w 0x546009828c8017 0x4da07ac01301e9 0x4c00741378026 0x54e00981d4801f) (w 0x112004c0130011 0x4c0c340458026 0x4e6009813882ab 0x22a01cc0130071)))) (q (q (q (w 0x4c031408b8026 0x566009822080c7 0x852054c0130151 0x4c082415d8026) (w 0x3d607a801c8027 0x1ef2026c1510099 0x162c2a084970276 0x2544ca41058dd6)) (q (w 0x220c00882348277 0x57e04a888e8023 0x6c43f802d0299 0x3ba016c08b026e) (w 0x2ce05981d70322 0x720b0c4fb03d9 0x4dc03880fb0272 0x1c41aa803480e3))) (q (q (w 0x1c40af4139823e 0x1fc30080970056 0x4dc00d80490002 0x4e4010808b0182) (w 0x2512016c009005a 0xb203cc39b00f2 0x13f40f6402d85be 0x3b4071801c8273)) (q (w 0x7d2076c08b00e6 0x58e097802503ae 0x4dc00d892d0322 0x24ea0b2c02d0072) (w 0x4dc03980a90166 0x2f7a059c02d0072 0x1adc179822f18ae 0x2cc44c855109a2))))) (q (q (q (q (w 0x24c456581650272 0xe4054887701da 0x4e6016811f00e2 0x1074245851100f1) (w 0x64409c85010196 0x1c407688771132 0xbcc001811f0152 0x2cc0b2802d0072)) (q (w 0x57c2ce804e80f3 0xcc43b807f110e 0x24f209cc0030036 0x4e45658095012e) (w 0x59404580c10036 0xac07680710166 0x58c4988079125e 0xb409b80390322))) (q (q (w 0x6440b1853c8057 0xb401c81370036 0xb74015c02b00f2 0xe6267802a805b) (w 0xac0018053110d 0x24b4007887e80a7 0x1e6016801b00e3 0xb400780fb10f5)) (q (w 0x182c192809c8117 0x221c43788830e62 0xac001808b10ee 0xe403c8005005a) (w 0x24d430581e48073 0x6c2688053001e 0x1e4016802b0006 0x8bc007815e8007)))) (q (q (q (w 0x6e001802d0036 0x8400d811d0071 0xb8401540038006 0x39c00e40038006) (w 0x7200dc06d0252 0x12a010c06100ce 0xae036806702a6 0x16a016c069000d)) (q (w 0xe6039811f0056 0x24b4497811116f2 0x27c00e402d805a 0x9b409640538216) (w 0x315c542894f01ca 0x7dc49d817f0b0a 0x52408e80531172 0x1e608f89310956))) (q (q (w 0xca418381dd05a5 0x1b2c03984b90186 0x2f7a045c0030d62 0x2b2c44c808b0b0a) (w 0x24c40cd82e100f2 0x1b2c0b086b100d2 0x1c497402d805a 0x54c02c402d805a)) (q (w 0x47c054801a80f3 0x3c43f808b80e6 0x740338078812f 0x1e6045802c80cf) (w 0x31407380531615 0x1f40078073023e 0x2fc03c898500fb 0x54c02d4079805a)))))) (q (q (q (q (q (w 0x1834027409f823e 0x27c01d803f0167 0x26044be8585023e 0x1e404581e10006) (w 0x13201dc02d012e 0x19a01fc06d00be 0x22c4bd404d8252 0x315a01dc02d0076)) (q (w 0xbcc078854b0202 0x49400d801d020e 0x21b40bd811f022e 0x1cc08e814b10de) (w 0xb8443f80130d5e 0xec016800f06aa 0x3c01d8b310006 0xd14192401b805a))) (q (q (w 0xb4c06681dd013a 0x47405a809f10de 0xc007800500e6 0x19e07180f48077) (w 0x54408f809f00b2 0x231c08188ce80f3 0xc14064408b8006 0x1bf4380833506fe)) (q (w 0x12e45a08bed0dca 0x229c4d48a0b13b2 0x161404c84490fda 0x1e4074808b02fe) (w 0x1ac425586cb009e 0x1f201dc0030076 0x584255803b00d6 0xee016801b023a)))) (q (q (q (w 0x19c4528133009d 0x27c0668059133e 0xec4cb811f0152 0xc00d86cb005a) (w 0x2740a281128077 0x4744378325023e 0x183c248882d0fe2 0xd5417080050026)) (q (w 0xc0b086cb001e 0x1e40078b3080f3 0x6e00d803b005a 0x329c17981a71599) (w 0xf8c0b78a6d10c2 0x1c44027812f0c1a 0xb844c7898b0d96 0xc2a583550066))) (q (q (w 0xee0a588a30aba 0x1b2c0e68103009d 0x6ec01d89791316 0xb44c483550066) (w 0xb439880030036 0x641e4801c8037 0x34cc0c280890246 0x71a00cc51b0372)) (q (w 0x4340a6804b02a6 0xbbc037805700e6 0xb600d809d00d6 0x714019c05d0269) (w 0x1674069896d03ae 0x2ab201dc00300e6 0x38400b87b1040a 0x1ffc3f88027065e))))) (q (q (q (q (w 0x193c4ec814713ae 0x208c416832b0c56 0x1b845a580ff104a 0x15f436986030b8a) (w 0x5e35684ef0dca 0x25f2013c1730001 0x2401388850076 0xbc40028017114e)) (q (w 0x1b9427786ad0afa 0x5740ff40178006 0xc408a4027821a 0x292018c4ef0da6) (w 0x25f40e880090fd6 0xee001857d1346 0x824072835713f9 0x13bc37c857d0da6))) (q (q (w 0x54c09e406b8d5a 0x2940e3896700df 0x7440ee81ab0fd6 0x15f4004803100d6) (w 0x9e01384ef0076 0x77403980db05a5 0x1400b8027110e 0x1740408b72802f)) (q (w 0x7944958a0f02ba 0x1344301859d0002 0x24aa013c0031266 0x208c049887b00de) (w 0x24d40e881dd0356 0x5c4998877004e 0xb4001857d09de 0x15c01440178036)))) (q (q (q (w 0x5c177823309a2 0x1be439b40178036 0x5e3888017004f 0xa600d80570139) (w 0xb6c016c0571275 0x18c400b801b0052 0x5e00d801705de 0x2e59f81570015)) (q (w 0x5e3888027002d 0x2b2013c0a303d1 0x6c00b84d10e62 0xee3538c488053) (w 0x167430680230229 0x1400984ef009e 0x1b400783550da6 0xf7402740058006))) (q (q (w 0xfc0a9803a8047 0xc036802f00be 0x229c44d8030805f 0x11544e940318006) (w 0x275c4f0822b0932 0x1fac13682e5060a 0x1c4c07289fd18de 0x15f436980310a96)) (q (w 0x167435681c30dca 0xc600b804f0036 0x464018817f16f5 0xbc039802b003a) (w 0x14011852301a2 0x6c00b800f09a2 0x1417080030052 0x1600d80170052)))))))) (q (q (q (q (q (q (w 0x4c43f80b30001 0xbe001800f06aa 0x154169833f174d 0x268c4be81dd0002) (w 0x208a018c00300e6 0x40c08a897f03a2 0x16742be86d30062 0x70c011804f05c2)) (q (w 0x6c0028029005e 0x2f44d44005802e 0x74405040178006 0x1406c89308047) (w 0x2144cc40298036 0x4644628591160e 0x1fc015801d03e2 0x140f6801b09a2))) (q (q (w 0x34417089d700e6 0xf7404985231046 0x144268807f009e 0xa400289970036) (w 0x13c59940298006 0x1444cb80010c1a 0x1400d802912f6 0x3449940058006)) (q (w 0x44400285ab007a 0x5a006c0031316 0x2212006c00d09a2 0xb7c001898b0222) (w 0x6e39a8932802f 0x5e0018005002e 0xbfc29b8b71118d 0x21c45380450212)))) (q (q (q (w 0x1ab400988850a32 0x1244be806d001a 0x360018017000a 0x5e039802b0361) (w 0x1400682df0035 0x1abc04d400d8006 0x1dc02c401b8c06 0x2bc00e815b02a6)) (q (w 0x2262014c11700ce 0x24b2017c92d0242 0x47c01440318072 0x192014c0050a22) (w 0x2aa01cc06d027e 0x1cd4002403b80c2 0xfe397809c807b 0xb7c49d811f00a5))) (q (q (w 0x1a2022c735007e 0x16a028c0050e6a 0x260c3b38131003e 0x24dc35a85c50762) (w 0x16200fc11f124e 0x45c00e815301de 0x7c49a81ab15c6 0x3e44e887ff0f72)) (q (w 0x2aac4128823105a 0xa437080671256 0x1b2c2808073023e 0x1ad41068051005e) (w 0x133c0a48735008a 0x3f200fc003000a 0x12014c0050222 0x504021402f81ae))))) (q (q (q (q (w 0x1fe45f680cf060a 0xbc2a881330196 0x276408287ff13c2 0x140437088251046) (w 0x22e444c8031124e 0x1abc3658005099e 0x1cd405882df001a 0x3400f8029000a)) (q (w 0x1c0f5401f823a 0x142d5801f000f 0x33c01e8042803f 0x180c306802905be) (w 0x7c00284cf001a 0x1e00285ab000e 0x3c29e815d10f5 0xb200fc4d1000a))) (q (q (w 0x16ac1138083015a 0x53a014c04909a2 0x334426a8921014e 0xb600386d30b22) (w 0x34e4016868f028d 0x21b40078898805b 0x13dc016800c805f 0x9c025402d800e)) (q (w 0x2e0c00c40278006 0x145c24580f30102 0x661aa84cf006a 0x3cc28c810d03f9) (w 0x1b41aa8019006a 0xc26780730056 0x25fa00cc00505be 0xcc06e81ef0f9a)))) (q (q (q (w 0x2e64423827b1006 0x3402488c115fe 0x6141d68009000e 0x133c04081090916) (w 0xfc17f80050a3a 0x1c26881a10632 0xd400c8005099e 0xc44011400986aa)) (q (w 0x3dc04985911046 0x27404781091182 0x1c268800d05de 0x2baa011c005099e) (w 0x1b8441189e116de 0x13440248ba912ba 0x1b9400280070da6 0x8c001800d0d6a))) (q (q (w 0x641aa80350012 0x7c07e400985be 0x140038009099e 0x43c00d86508033) (w 0xccc4e889d9028e 0x3fc5a588251046 0x1b4c2e286030dc2 0x13dc00686b50dca)) (q (w 0x1c2c88937124e 0xe401d82d28037 0x1b40398ae300ca 0x5e00b88b8803f) (w 0xf400f89350036 0x1be40048005099e 0x5c00d802c803f 0x275c412860d099e)))))) (q (q (q (q (q (w 0x33c049882313c2 0x1c0048005003e 0x640028735001a 0x2400280070052) (w 0x3401e853c801b 0x24002800709a2 0x1e0a980c6800b 0xbc031814b10ed)) (q (w 0x2a4026400980e2 0x22040b5888e801b 0xac5ae4017800a 0x44409d401980e6) (w 0x6600280170032 0x6e00e80bb15c1 0x75c0f880d3024a 0x1b406d888f05a6))) (q (q (w 0x81c00280730056 0x200fc0730056 0x7c05c809514aa 0x17b42e583550032) (w 0x8a200cc0050006 0x6a011c073069a 0x6200dc06d0042 0x31c046401985be)) (q (w 0xb4c023897302aa 0xac069801b03e2 0x6e011807300da 0x172c4d9801f0129) (w 0x56200fc003000a 0x36c1038075000e 0x1cc00f81dd05a6 0x1e1aa801905be)))) (q (q (q (w 0x10400e8047018d 0x66039806d002a 0x940f8818b00f5 0xac0468015003a) (w 0x24f405c819900da 0x560028073000e 0x34a406681031379 0x40938231013e)) (q (w 0x24f44d5804f0c1a 0xc0028015000e 0x14003893d115a 0x25cc0aa80188003) (w 0x1cc01581dd05a6 0x6c095800c800f 0x405c80070b96 0x252003c0050006))) (q (q (w 0x600080070956 0x67a003c0050171 0x34cc0ab81bf01d6 0x4444b4851b01be) (w 0x50c0138037021a 0x3c079810900c6 0x5c000807300da 0x2e28d800a801b)) (q (w 0x6fa00ac2dd0001 0x24ac05b800b033e 0x134402b8015141e 0x4340318109001a) (w 0x3cc036800f004e 0x1e0008073000e 0x133c003804f0069 0xb8400040078002))))) (q (q (q (w 0x84a003c0070017 0x3600080050286 0x94010833d01a9 0x3449e808d0096) (w 0x14036819900e6 0x46c0b3827c801b 0x52c0048091069a 0xc00980730292)) (q (w 0x241a5802e8013 0x1cac5be40098afe 0x27441687f10012 0x4409380570126) (w 0x4c006816b044a 0xc0028007002a 0x133c00280b90016 0x24f2001c4ab0002))) (w 0x254002800105ba 0x140af800f0006 0x82e10006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h75 h81 h91 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,Z1865,Z2647⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,(R Z1204 u56 56),(R u120 Z2045 120),(R u57 Z2917 57)⟩,⟨⟨(R u75 Z539 75),Z4026,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1518,(R u60 Z2239 60),(R Z3181 u64 64)⟩,⟨⟨Z785,Z4118,Z785,Z785⟩,Z1724,Z2390,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1895 101),(R u120 Z2686 120)⟩,⟨⟨Z376,Z3950,Z376,Z376⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨(R u75 Z560 75),Z4045,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1545,(R Z2272 u124 124),(R Z3263 u123 123)⟩,⟨⟨Z807,Z4140,Z807,Z807⟩,Z1758,Z2424,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),(R u101 Z1934 101),(R Z2776 u56 56)⟩,⟨⟨Z459,Z3970,Z459,Z459⟩,Z1331,Z2156,(R u121 Z2978 121)⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,(R u91 Z1586 91),Z2336,Z3328⟩,⟨Z828,Z1788,Z2483,Z3666⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,Z1128,(R u101 Z1988 101),Z2850⟩,⟨⟨Z489,Z3997,Z489,Z489⟩,(R u60 (R u28 Z1414 28) 60),(R Z2217 u123 123),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z723,Z4100,Z723,Z723⟩,(R u128 Z1642 128),Z2368,Z3467⟩,⟨Z926,Z1821,Z2588,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,Z1869,(R u60 Z2655 60)⟩,⟨⟨Z284,Z3934,Z284,Z284⟩,Z1216,(R u120 Z2053 120),(R u57 Z2923 57)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4032,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1527,(R u60 Z2243 60),(R u128 Z3199 128)⟩,⟨⟨Z790,Z4124,Z790,Z790⟩,Z1732,Z2395,Z3561⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,Z3954,Z401,Z401⟩,(R Z1256 u27 27),Z2112,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u75 Z592 75),Z4066,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1553,(R u37 Z2290 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z813,Z4146,Z813,Z813⟩,Z1762,Z2432,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z2796⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,(R Z1337 u92 92),Z2166,(R u121 Z2982 121)⟩,⟨⟨Z671,Z4084,Z671,Z671⟩,Z1595,Z2343,Z3339⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,(R u121 Z2516 121),Z3694⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z496,Z4005,Z496,Z496⟩,(R u85 Z1475 85),(R u60 Z2226 60),(R u57 Z3112 57)⟩,⟨⟨(R Z747 u11 11),Z4104,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1653 u92 92),Z2376,Z3493⟩,⟨(R Z932 u81 81),Z1842,Z2592,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1019,(R u37 Z1880 37),(R u60 Z2667 60)⟩,⟨⟨Z308,Z3940,Z308,Z308⟩,Z1220,Z2059,(R u57 Z2928 57)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4037,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1536,Z2254,Z3211⟩,⟨⟨Z794,Z4128,Z794,Z794⟩,Z1749,Z2401,Z3582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u37 Z1909 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z3960,Z406,Z406⟩,(R u121 (R u91 Z1274 91) 121),Z2139,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u75 Z598 75),Z4070,(R u75 Z598 75),(R u75 Z598 75)⟩,Z1563,(R u101 Z2310 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z817,Z4152,Z817,Z817⟩,Z1771,Z2457,Z3647⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3897,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1084 21),(R u37 Z1961 37),Z2824⟩,⟨⟨Z477,Z3980,Z477,Z477⟩,(R u91 (R u75 Z1384 75) 91),Z2170,(R u57 Z3010 57)⟩,⟨⟨Z694,Z4088,Z694,Z694⟩,Z1599,Z2348,Z3412⟩,⟨Z904,Z1808,Z2553,Z3712⟩⟩,⟨⟨⟨Z179,Z3920,Z179,Z179⟩,(R u85 Z1157 85),Z2020,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z500,Z4017,Z500,Z500⟩,Z1496,Z2230,(R u121 Z3138 121)⟩,⟨⟨(R u75 Z763 75),Z4108,(R u75 Z763 75),(R u75 Z763 75)⟩,(R u37 (R u1 Z1677 1) 37),Z2381,Z3503⟩,⟨Z942,Z1849,Z2615,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u101 Z1890 101),(R u120 Z2679 120)⟩,⟨⟨Z335,Z3946,Z335,Z335⟩,(R u120 Z1224 120),(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4041,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1540,Z2262,(R Z3234 u64 64)⟩,⟨⟨Z798,Z4134,Z798,Z798⟩,Z1754,Z2413,Z3604⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2753⟩,⟨⟨(R u65 Z440 65),Z3966,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u28 Z1300 28),Z2143,(R u57 Z2953 57)⟩,⟨⟨Z621,Z4074,Z621,Z621⟩,(R u91 Z1580 91),Z2330,Z3321⟩,⟨⟨Z822,Z4160,Z822,Z822⟩,Z1782,(R Z2461 u64 64),Z3658⟩⟩,⟨⟨⟨Z148,Z3904,Z148,Z148⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨⟨Z481,Z3989,Z481,Z481⟩,(R u60 (R u28 Z1410 28) 60),(R Z2194 u11 11),(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z718,Z4092,Z718,Z718⟩,Z1609,Z2361,Z3420⟩,⟨Z922,Z1815,Z2565,Z3718⟩⟩,⟨⟨⟨Z183,Z3926,Z183,Z183⟩,(R u85 Z1170 85),(R Z2034 u56 56),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z504,Z4022,Z504,Z504⟩,Z1510,Z2234,Z3158⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,(R u101 (R u65 Z1703 65) 101),Z2386,Z3517⟩,⟨Z968,Z1857,(R Z2642 u123 123),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z980 91),Z1866,(R u60 Z2649 60)⟩,⟨⟨Z189,Z3931,Z189,Z189⟩,Z1213,(R u120 Z2047 120),(R u57 Z2919 57)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4027,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1519,(R u60 Z2240 60),(R Z3182 u64 64)⟩,⟨⟨Z786,Z4119,Z786,Z786⟩,Z1726,Z2391,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u101 Z1896 101),Z2689⟩,⟨⟨Z377,Z3951,Z377,Z377⟩,Z1229,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1546,(R Z2274 u124 124),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z809,Z4141,Z809,Z809⟩,Z1759,Z2426,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R u120 Z2790 120)⟩,⟨⟨Z463,Z3971,Z463,Z463⟩,Z1334,Z2158,(R u121 Z2979 121)⟩,⟨⟨Z650,Z4081,Z650,Z650⟩,Z1587,Z2339,Z3331⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,Z2488,Z3668⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,Z1129,(R u101 Z1995 101),Z2858⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u28 (R Z1415 u27 27) 28),Z2223,Z3105⟩,⟨⟨Z724,Z4101,Z724,Z724⟩,Z1646,Z2372,Z3471⟩,⟨Z927,Z1822,Z2589,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1012,Z1870,(R u60 Z2656 60)⟩,⟨⟨Z287,Z3935,Z287,Z287⟩,(R u120 Z1217 120),(R u120 Z2054 120),(R u57 Z2924 57)⟩,⟨⟨(R u75 Z545 75),Z4033,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1529,Z2250,(R u128 Z3200 128)⟩,⟨⟨Z791,Z4125,Z791,Z791⟩,Z1734,Z2398,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z403,Z3955,Z403,Z403⟩,(R u121 (R u91 Z1265 91) 121),Z2117,Z2946⟩,⟨⟨(R u75 Z593 75),Z4067,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1557,Z2299,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z814,Z4147,Z814,Z814⟩,Z1763,Z2435,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z1958,Z2797⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,(R Z1338 u92 92),Z2167,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z674,Z4085,Z674,Z674⟩,(R u91 Z1596 91),Z2345,Z3341⟩,⟨Z883,Z1799,(R Z2537 u81 81),Z3707⟩⟩,⟨⟨⟨Z176,Z3917,Z176,Z176⟩,(R u21 Z1142 21),Z2009,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,(R u85 Z1481 85),Z2227,(R u57 Z3117 57)⟩,⟨⟨(R Z749 u11 11),Z4105,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1659,Z2377,Z3495⟩,⟨(R Z933 u81 81),Z1843,Z2593,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u37 Z1882 37),(R u120 Z2674 120)⟩,⟨⟨Z309,Z3941,Z309,Z309⟩,(R u120 Z1221 120),Z2064,(R u57 Z2929 57)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4038,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1537,Z2256,Z3231⟩,⟨⟨Z795,Z4131,Z795,Z795⟩,Z1750,Z2402,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z414 1),Z3961,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2140,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u75 Z600 75),Z4071,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1569,(R u101 Z2311 101),(R u128 Z3306 128)⟩,⟨⟨Z819,Z4153,Z819,Z819⟩,Z1773,(R Z2458 u64 64),Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1962 37),(R Z2829 u56 56)⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2191,(R u57 Z3011 57)⟩,⟨⟨Z697,Z4089,Z697,Z697⟩,Z1603,Z2349,Z3415⟩,⟨Z908,Z1811,Z2560,Z3713⟩⟩,⟨⟨⟨Z180,Z3922,Z180,Z180⟩,(R u85 Z1158 85),Z2022,(R u120 Z2901 120)⟩,⟨⟨Z501,Z4019,Z501,Z501⟩,Z1500,(R u60 Z2231 60),(R u121 Z3143 121)⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,(R u37 (R u1 Z1678 1) 37),Z2382,Z3505⟩,⟨(R Z957 u27 27),Z1851,Z2616,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1891 101),(R u120 Z2680 120)⟩,⟨⟨(R Z352 u69 69),Z3947,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1225,(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨(R u75 Z556 75),Z4042,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1542,Z2264,(R Z3235 u64 64)⟩,⟨⟨Z804,Z4135,Z804,Z804⟩,Z1755,Z2414,Z3608⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R u85 Z1064 85),(R u37 Z1915 37),Z2770⟩,⟨⟨(R u65 Z441 65),Z3967,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1302 28),Z2147,(R u57 Z2954 57)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,Z1582,Z2332,Z3322⟩,⟨⟨Z823,Z4161,Z823,Z823⟩,Z1783,(R u128 Z2475 128),Z3661⟩⟩,⟨⟨⟨Z150,Z3905,Z150,Z150⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u120 Z2839 120)⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,(R u28 Z1411 28),(R Z2195 u11 11),(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z719,Z4093,Z719,Z719⟩,(R Z1630 u64 64),Z2362,Z3433⟩,⟨Z923,Z1817,Z2567,Z3719⟩⟩,⟨⟨⟨Z184,Z3927,Z184,Z184⟩,Z1182,(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,Z1513,(R u60 Z2235 60),Z3166⟩,⟨⟨Z781,Z4115,Z781,Z781⟩,(R u101 (R u65 Z1704 65) 101),Z2387,Z3519⟩,⟨Z969,Z1858,(R Z2644 u123 123),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z982 91),Z1867,Z2650⟩,⟨⟨Z261,Z3932,Z261,Z261⟩,Z1214,(R u120 Z2049 120),(R u57 Z2920 57)⟩,⟨⟨(R u75 Z542 75),Z4028,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1520,Z2241,Z3183⟩,⟨⟨Z787,Z4122,Z787,Z787⟩,Z1728,Z2392,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u101 Z1898 101),(R u120 Z2692 120)⟩,⟨⟨Z395,Z3952,Z395,Z395⟩,Z1235,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨(R u28 Z577 28),Z4049,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1550,(R Z2275 u124 124),(R u128 Z3293 128)⟩,⟨⟨Z810,Z4142,Z810,Z810⟩,Z1760,Z2428,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u101 Z1937 101),(R u120 Z2791 120)⟩,⟨⟨Z466,Z3972,Z466,Z466⟩,(R Z1335 u92 92),Z2164,(R u121 Z2980 121)⟩,⟨⟨Z660,Z4082,Z660,Z660⟩,(R u91 Z1591 91),Z2341,Z3333⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z492,Z4001,Z492,Z492⟩,(R u21 Z1449 21),Z2224,(R u57 Z3106 57)⟩,⟨⟨Z727,Z4102,Z727,Z727⟩,(R u128 Z1647 128),Z2373,Z3475⟩,⟨Z929,Z1824,Z2590,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1016,(R u37 Z1873 37),(R u60 Z2661 60)⟩,⟨⟨(R Z296 u69 69),Z3938,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R u120 Z2056 120),(R u57 Z2925 57)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4035,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1532,Z2251,Z3204⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,Z1735,Z2399,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1048 21),(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z404,Z3956,Z404,Z404⟩,(R u121 Z1268 121),Z2135,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u75 Z595 75),Z4068,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1561,(R u101 Z2304 101),(R u128 Z3300 128)⟩,⟨⟨Z815,Z4148,Z815,Z815⟩,Z1765,Z2437,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z2806⟩,⟨⟨Z474,Z3976,Z474,Z474⟩,Z1339,Z2168,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z683,Z4086,Z683,Z683⟩,(R u91 Z1597 91),Z2346,Z3390⟩,⟨Z896,Z1800,Z2541,Z3708⟩⟩,⟨⟨⟨Z177,Z3918,Z177,Z177⟩,(R u21 Z1144 21),Z2011,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,(R u85 Z1482 85),Z2228,(R u57 Z3118 57)⟩,⟨⟨(R u75 Z757 75),Z4106,(R u75 Z757 75),(R u75 Z757 75)⟩,(R u37 (R u1 Z1666 1) 37),Z2378,Z3496⟩,⟨(R Z934 u81 81),Z1844,Z2594,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),Z2676⟩,⟨⟨(R Z326 u5 5),Z3943,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1222,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨(R u75 Z551 75),Z4039,(R u75 Z551 75),(R u75 Z551 75)⟩,Z1538,Z2258,(R Z3232 u64 64)⟩,⟨⟨Z796,Z4132,Z796,Z796⟩,Z1752,Z2406,Z3599⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3963,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1288,Z2141,(R u57 Z2951 57)⟩,⟨⟨(R Z617 u92 92),Z4072,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1573,Z2325,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z820,Z4158,Z820,Z820⟩,Z1774,(R Z2459 u64 64),Z3654⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,(R u60 (R u28 Z1407 28) 60),(R Z2192 u11 11),(R u57 Z3013 57)⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,Z1606,Z2353,Z3417⟩,⟨Z920,Z1813,Z2562,Z3715⟩⟩,⟨⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1167 85),Z2026,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z502,Z4020,Z502,Z502⟩,Z1504,Z2232,(R u121 Z3144 121)⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2383,Z3506⟩,⟨(R Z962 u27 27),Z1853,Z2618,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3835,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1036 u92 92),(R u101 Z1892 101),Z2683⟩,⟨⟨Z353,Z3948,Z353,Z353⟩,(R u120 Z1226 120),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4043,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1543,Z2267,(R Z3236 u64 64)⟩,⟨⟨Z805,Z4136,Z805,Z805⟩,Z1756,Z2415,Z3611⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2771⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3968,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1305,Z2152,(R u57 Z2956 57)⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,(R u91 Z1584 91),Z2333,Z3325⟩,⟨⟨Z825,Z4167,Z825,Z825⟩,Z1785,(R u128 Z2477 128),Z3663⟩⟩,⟨⟨⟨Z152,Z3906,Z152,Z152⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u120 Z2840 120)⟩,⟨⟨Z486,Z3993,Z486,Z486⟩,(R u60 (R u28 Z1412 28) 60),(R u75 Z2203 75),(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z720,Z4094,Z720,Z720⟩,(R u128 Z1636 128),Z2366,Z3439⟩,⟨Z924,Z1818,Z2574,Z3721⟩⟩,⟨⟨⟨Z185,Z3928,Z185,Z185⟩,Z1188,Z2042,(R u57 Z2915 57)⟩,⟨⟨Z506,Z4024,Z506,Z506⟩,Z1515,Z2236,(R Z3179 u64 64)⟩,⟨⟨Z783,Z4116,Z783,Z783⟩,Z1712,Z2388,Z3521⟩,⟨(R u91 Z970 91),Z1859,(R Z2645 u123 123),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z985 u81 81),Z1868,Z2651⟩,⟨⟨Z262,Z3933,Z262,Z262⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R u57 Z2921 57)⟩,⟨⟨(R u75 Z543 75),Z4029,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1521,(R u60 Z2242 60),(R Z3184 u64 64)⟩,⟨⟨Z789,Z4123,Z789,Z789⟩,Z1729,Z2394,Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u101 Z1901 101),Z2700⟩,⟨⟨Z400,Z3953,Z400,Z400⟩,(R u57 Z1254 57),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R Z587 u11 11),Z4065,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1551,(R u37 Z2278 37),(R u128 Z3294 128)⟩,⟨⟨Z811,Z4143,Z811,Z811⟩,Z1761,Z2430,Z3635⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3883,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u120 Z2792 120)⟩,⟨⟨Z469,Z3973,Z469,Z469⟩,(R Z1336 u92 92),Z2165,(R u121 Z2981 121)⟩,⟨⟨(R Z670 u69 69),Z4083,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1592 91),Z2342,Z3337⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,Z2511,Z3689⟩⟩,⟨⟨⟨Z174,Z3913,Z174,Z174⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u120 Z2888 120)⟩,⟨⟨Z495,Z4003,Z495,Z495⟩,(R u21 Z1452 21),Z2225,(R u57 Z3111 57)⟩,⟨⟨Z738,Z4103,Z738,Z738⟩,(R u128 Z1648 128),Z2374,Z3491⟩,⟨(R Z930 u81 81),Z1839,Z2591,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u37 Z1879 37),(R u60 Z2662 60)⟩,⟨⟨Z305,Z3939,Z305,Z305⟩,Z1219,(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨⟨(R u75 Z547 75),Z4036,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1533,Z2253,Z3209⟩,⟨⟨Z793,Z4127,Z793,Z793⟩,Z1737,Z2400,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,Z3959,Z405,Z405⟩,(R u121 Z1271 121),Z2138,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u75 Z596 75),Z4069,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1562,(R u101 Z2307 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z816,Z4149,Z816,Z816⟩,Z1770,(R Z2456 u64 64),Z3645⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3896,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2823⟩,⟨⟨Z475,Z3979,Z475,Z475⟩,(R Z1340 u92 92),Z2169,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z693,Z4087,Z693,Z693⟩,(R u91 Z1598 91),Z2347,Z3399⟩,⟨Z901,Z1801,Z2547,Z3710⟩⟩,⟨⟨⟨Z178,Z3919,Z178,Z178⟩,(R u85 Z1156 85),Z2016,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,(R u85 Z1487 85),(R u60 Z2229 60),(R u121 Z3132 121)⟩,⟨⟨(R u75 Z761 75),Z4107,(R u75 Z761 75),(R u75 Z761 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2379,Z3501⟩,⟨Z936,Z1848,Z2600,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u101 Z1889 101),Z2677⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4040,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1539,Z2260,(R Z3233 u64 64)⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,Z1753,Z2409,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u37 Z1912 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1289 28),Z2142,(R u57 Z2952 57)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,(R Z1574 u27 27),Z2329,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z821,Z4159,Z821,Z821⟩,Z1775,(R Z2460 u64 64),Z3656⟩⟩,⟨⟨⟨Z147,Z3903,Z147,Z147⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R u120 Z2837 120)⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,(R u60 (R u28 Z1409 28) 60),(R Z2193 u11 11),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z713,Z4091,Z713,Z713⟩,(R u28 Z1607 28),Z2356,Z3418⟩,⟨Z921,Z1814,Z2563,Z3716⟩⟩,⟨⟨⟨Z182,Z3925,Z182,Z182⟩,(R u85 Z1168 85),Z2029,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,Z1507,(R u60 Z2233 60),(R u121 Z3150 121)⟩,⟨⟨Z779,Z4113,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),Z2385,Z3515⟩,⟨(R u91 Z967 91),Z1855,(R Z2641 u123 123),Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,(R Z1037 u92 92),(R u101 Z1894 101),(R u120 Z2685 120)⟩,⟨⟨Z366,Z3949,Z366,Z366⟩,(R u120 Z1227 120),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4044,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1544,(R Z2270 u124 124),(R u128 Z3246 128)⟩,⟨⟨Z806,Z4139,Z806,Z806⟩,Z1757,Z2421,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),Z2773⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3969,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1313,Z2154,(R u121 Z2977 121)⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,(R u91 Z1585 91),Z2335,Z3327⟩,⟨Z827,Z1787,(R u128 Z2480 128),Z3665⟩⟩,⟨⟨⟨Z156,Z3907,Z156,Z156⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u120 Z2841 120)⟩,⟨⟨Z488,Z3995,Z488,Z488⟩,(R u60 (R u28 Z1413 28) 60),(R u75 Z2214 75),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z722,Z4099,Z722,Z722⟩,(R u128 Z1641 128),Z2367,Z3458⟩,⟨Z925,Z1819,Z2586,Z3722⟩⟩,⟨⟨⟨Z186,Z3929,Z186,Z186⟩,Z1190,(R u120 Z2043 120),(R u57 Z2916 57)⟩,⟨⟨Z507,Z4025,Z507,Z507⟩,Z1516,(R u60 Z2237 60),(R Z3180 u64 64)⟩,⟨⟨Z784,Z4117,Z784,Z784⟩,Z1723,Z2389,Z3524⟩,⟨(R u91 Z971 91),Z1862,(R Z2646 u123 123),Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
