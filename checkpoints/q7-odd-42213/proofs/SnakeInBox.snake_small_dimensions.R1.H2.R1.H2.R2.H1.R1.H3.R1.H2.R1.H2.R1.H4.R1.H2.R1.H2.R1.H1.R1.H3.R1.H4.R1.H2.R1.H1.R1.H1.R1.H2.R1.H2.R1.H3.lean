import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 16644833376) (lf 106113677893777) (lf 106113677893777)) (lf 12953575613) (lf 1585320401457348640)) (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 1695949) (lf 2056427)) (node (node (lf 46730922074131) (lf 11275624488) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 132505178595529) (lf 137454121795762)) (node (node (lf 85835946946058649289785356) (lf 1925302) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819325107) (lf 6376104027) (lf 3457297))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 2031851) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 112710479126669) (lf 16644177936) (lf 112710479126669) (lf 112710479126669)) (lf 4094009357) (lf 5167947789) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 8855446076609906933904) (lf 139105067180253)) (node (node (lf 8117414157133615890572) (lf 13422362691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311917) (lf 53332555767885) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3391845) (lf 2617319431) (lf 2617319431)) (lf 25841275035655) (lf 1630279) (lf 1071984270166999206)) (node (node (lf 1187857) (lf 15436283928) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 6375989319) (lf 1080995317913796814)) (node (node (lf 118208171532435) (lf 125355600674856) (lf 118208171532435) (lf 118208171532435)) (lf 12819292327) (lf 14832804051) (lf 141303956250817)) (node (node (lf 122606218076303) (lf 116561655005256) (lf 122606218076303) (lf 122606218076303)) (lf 139100905971885) (lf 139103322218701) (lf 3506473))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57727649128457) (lf 57729796874249) (lf 132506789404873)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 1712209) (lf 132507192107185)) (node (node (lf 102815008792731) (lf 15436513332) (lf 102815008792731) (lf 102815008792731)) (lf 16711688373) (lf 16711950551) (lf 3326211)) (node (node (lf 35736342732825) (lf 131955623329876) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405495) (lf 6376087583) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 15772450916) (lf 303139) (lf 303139)) (lf 17248559265) (lf 15101305041)) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 1433763) (lf 1695939) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 1491107) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 132505178595473) (lf 16980598971)) (node (node (lf 88521223397525) (lf 13087801408) (lf 88521223397525) (lf 88521223397525)) (lf 16845856923) (lf 14832853203) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 918828891648401540) (lf 10939990040) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 117108525670533) (lf 16107462768) (lf 117108525670533) (lf 117108525670533)) (lf 169328817643556) (lf 14295916691) (lf 1153060609606779068)) (node (node (lf 52229017165847) (lf 1753155) (lf 52229017165847) (lf 52229017165847)) (lf 68723570810909) (lf 53332555702301) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 127008023060679) (lf 1908841)) (node (node (lf 82209907429036952849072136) (lf 16644243480) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 100949364644900102929432590) (lf 62129856946257)) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 990909030104334484) (lf 1157563659344150720)) (node (node (lf 8191210140627843104910) (lf 15436677192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401697964) (lf 121510330736797) (lf 3244331))) (node (node (node (lf 40133852209159) (lf 3506545) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331929608) (lf 12101532530700077023240) (lf 136905372803301)) (node (node (lf 10134659219) (lf 98966650126366) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 62128917192783) (lf 9445818464107210014928)) (node (node (lf 120409073885339) (lf 16644472884) (lf 120409073885339) (lf 120409073885339)) (lf 16711491737) (lf 16711868569) (lf 3482023)) (node (node (lf 53328528744465) (lf 15302574180) (lf 53328528744465) (lf 53328528744465)) (lf 106115691307167) (lf 123710025195679) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 1884267) (lf 1466531) (lf 1466531)) (lf 581699) (lf 15504023779)) (node (node (lf 7379454317793767399558) (lf 98965710602256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1925307) (lf 1053962173398220994) (lf 110016382146554406048989228)) (node (node (lf 46732801155093) (lf 1597603) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (lf 35738222026781) (lf 14698569883) (lf 3326231))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 125908377215173) (lf 1062977070777794724)) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 13758931085) (lf 7584211023)) (node (node (lf 1237015) (lf 12215189544) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 8043744303020015894674) (lf 210014103650366)) (node (node (lf 52231030431767) (lf 15302418532) (lf 52231030431767) (lf 52231030431767)) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 118211393151111) (lf 62129453998121)) (node (node (lf 114909770817679) (lf 98966515908636) (lf 114909770817679) (lf 114909770817679)) (lf 11745419407) (lf 14027448463) (lf 13577312605488510992464)) (node (node (lf 1261021641035644936) (lf 105565196386356) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12282405017) (lf 14430036119) (lf 3187075)) (node (node (lf 18144022470681) (lf 16644636744) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 15637749927) (lf 14027399367) (lf 132506789159081)) (node (node (lf 10403111059) (lf 109961766567966) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 837756402579759250) (lf 1597622) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998272919339160) (lf 16711852185) (lf 3178761)) (node (node (lf 88521357631633) (lf 16107880560) (lf 88521357631633) (lf 88521357631633)) (lf 864796144299262110) (lf 122610245099679) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 16913318012) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 59930162274341)) (node (node (lf 86321394720901) (lf 116557896908816) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 7315529805) (lf 132507057823949)) (node (node (lf 83418980840616371454885892) (lf 14228414548) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12148170899) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 8117288054694580748428) (lf 15772155968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977645) (lf 53332555817045) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855906) (lf 125907840311429) (lf 131407143526567)) (node (node (lf 96217938911367) (lf 116558433779736) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 1695823) (lf 132507192058063)) (node (node (lf 87421443301523) (lf 109962437656616) (lf 87421443301523) (lf 87421443301523)) (lf 12148056213) (lf 1531274456545656852) (lf 141304224686305)) (node (node (lf 122606352326811) (lf 16107724912) (lf 122606352326811) (lf 122606352326811)) (lf 106115557073053) (lf 139103053766869) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 136904835916005)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 16711688375) (lf 14430150857) (lf 3252619)) (node (node (lf 53328528793625) (lf 125358553464916) (lf 53328528793625) (lf 53328528793625)) (lf 35738356146207) (lf 53332690034719) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 8560226109437932765320) (lf 909419)) (node (node (lf 7748434236364146507923) (lf 15436333086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494649641645491191824) (lf 62127843385361) (lf 2056371)) (node (node (lf 1286173) (lf 15033876576) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 1008923978503880856) (lf 3326221)) (node (node (lf 106113677910161) (lf 15436873824) (lf 106113677910161) (lf 106113677910161)) (lf 1441187619047702576) (lf 53332690051153) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 138553498501216) (lf 123705863938193) (lf 123705863938193)) (lf 12953559217) (lf 1585320401457250336)) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 1679555) (lf 1941613)) (node (node (lf 29139004465171) (lf 12080021539) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 114912858284177) (lf 17249018089)) (node (node (lf 85837127537679366701088780) (lf 16107618416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819325083) (lf 6241869851) (lf 3490065))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 16912449643) (lf 55528894275589) (lf 55528894275589)) (lf 46734143692805) (lf 128108474425541)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 7315628109) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 15302156388) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 8855446076609772716176) (lf 139105067180221)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 68725987057749) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3424613) (lf 4764803079) (lf 4764803079)) (lf 1324083581831888902) (lf 1468216364241534982) (lf 1044962122311188646)) (node (node (lf 26939175837705) (lf 10201423896) (lf 26939175837705) (lf 26939175837705)) (lf 4228243495) (lf 7449731143) (lf 1080995317913600174)) (node (node (lf 118209782145171) (lf 15436415016) (lf 118209782145171) (lf 118209782145171)) (lf 12819292311) (lf 14295916741) (lf 141303419248833)) (node (node (lf 7010483411371519295630) (lf 14362935368) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 123709890863261) (lf 3522857))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 12101532530700077023300) (lf 132506789404841)) (node (node (lf 1204243) (lf 16644276252) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 53331750412361) (lf 141303419363537)) (node (node (lf 120407194837147) (lf 12080472116) (lf 120407194837147) (lf 120407194837147)) (lf 16711590057) (lf 15101255833) (lf 3350935)) (node (node (lf 53328528777241) (lf 16644735060) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405471) (lf 6375989279) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 131956697071716) (lf 319523) (lf 319523)) (lf 9445602264933595480224) (lf 15101304993)) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 1794255) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 12885426211) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 132505178579145) (lf 16846119099)) (node (node (lf 103914386186389) (lf 109964048269376) (lf 103914386186389) (lf 103914386186389)) (lf 9224227824150620029082) (lf 16846135515) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 16913465468) (lf 125906229469349) (lf 125906229469349)) (lf 97926681115943859833552900) (lf 1062977070778040484)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 14027432077) (lf 9298240007368015970476)) (node (node (lf 117110136348821) (lf 2031651) (lf 117110136348821) (lf 117110136348821)) (lf 169328817643540) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 34636696870935) (lf 1753283) (lf 34636696870935) (lf 34636696870935)) (lf 95509714816837451367415836) (lf 68725987057693) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3228009) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 118210990497927) (lf 62129454227529)) (node (node (lf 82209907429036952849055752) (lf 138548666662936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702671) (lf 14027448519) (lf 62129856946225)) (node (node (lf 118209782145159) (lf 16644374568) (lf 118209782145159) (lf 118209782145159)) (lf 855784546461073558) (lf 14430134471) (lf 1157563658807279808)) (node (node (lf 8191210140627843072142) (lf 13422649416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298023808194401697948) (lf 139103053717661) (lf 3260715))) (node (node (node (lf 40134925950983) (lf 3539313) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331913224) (lf 12101532530700077006856) (lf 132506789388489)) (node (node (lf 10403094675) (lf 12215107614) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 53331750412305) (lf 9445818464107210014896)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 864791196094234776) (lf 15101239497) (lf 3514795)) (node (node (lf 53330676293657) (lf 1884374) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 123710025162959) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 1925350) (lf 1859747) (lf 1859747)) (lf 1614019) (lf 8634112179769926238370)) (node (node (lf 7379454317793767399556) (lf 12214992912) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1053944579064430754) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 29139004465157) (lf 13422362659) (lf 29139004465157) (lf 29139004465157)) (lf 8855301943827497320616) (lf 132505178579089) (lf 208915598770268)) (node (node (lf 121508719730843) (lf 125357211287616) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311931) (lf 16846119067) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 125907571875973) (lf 131407277777095)) (node (node (lf 113809185431687) (lf 10201096216) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 15906611405) (lf 7584210991)) (node (node (lf 17044108140563) (lf 105564391079976) (lf 17044108140563) (lf 17044108140563)) (lf 12685058227) (lf 1744981) (lf 141304224751857)) (node (node (lf 86441664369572614550798358) (lf 1884227) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3227943))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 127007486173319) (lf 1621357445551784008)) (node (node (lf 114910844559503) (lf 12215091228) (lf 114910844559503) (lf 114910844559503)) (lf 16040452263) (lf 14966972615) (lf 13577312605488510992432)) (node (node (lf 1261025489527685128) (lf 12080144436) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711606453) (lf 122609976533143) (lf 3195139)) (node (node (lf 53328528793629) (lf 138551887888456) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 9298154428528259072156) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 11342749833) (lf 13490512009) (lf 9150666052579047833768)) (node (node (lf 14161207443) (lf 116558836432926) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 53331750395921) (lf 9445818463007429755056)) (node (node (lf 981886983952629915) (lf 13423263816) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116998272785121432) (lf 16711950537) (lf 3293449)) (node (node (lf 106113677910173) (lf 2031830) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 122609976598687) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902597) (lf 16107044971) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 1603340847951945796)) (node (node (lf 95117487743109) (lf 14362476560) (lf 95117487743109) (lf 95117487743109)) (lf 3288702989) (lf 5436448781) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 1753123) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 68725987057755) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 113810124955783) (lf 14362542104) (lf 113810124955783) (lf 113810124955783)) (lf 3288719399) (lf 6376005711) (lf 132507192058031)) (node (node (lf 118208171548823) (lf 116559507521576) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 186923151433748) (lf 141304224686273)) (node (node (lf 122606352326807) (lf 2031683) (lf 122606352326807) (lf 122606352326807)) (lf 139101174472877) (lf 121510733455517) (lf 3408169))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 1646665) (lf 128108608659657)) (node (node (lf 7674638247921714299016) (lf 14362574876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 14966972559) (lf 13577312604388730732592)) (node (node (lf 10404224882845128286226) (lf 14362771508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282306713) (lf 16711868629) (lf 3260675)) (node (node (lf 35736342749201) (lf 15436775508) (lf 35736342749201) (lf 35736342749201)) (lf 4362592303) (lf 6510338127) (lf 3506485))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483373) (lf 647245) (lf 1941739)) (node (node (lf 1220629) (lf 10604077086) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 62128917192721) (lf 1859795)) (node (node (lf 33537051025429) (lf 15302312036) (lf 33537051025429) (lf 33537051025429)) (lf 12685107379) (lf 1117010369560772760) (lf 3211535)) (node (node (lf 123705863954577) (lf 15033262176) (lf 123705863954577) (lf 123705863954577)) (lf 1441187619047702560) (lf 53332690051105) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 15436906596) (lf 123708011454621) (lf 123708011454621)) (lf 17248559293) (lf 1585320401323032608)) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 1794253) (lf 68727060930661)) (node (node (lf 46732801122323) (lf 12080930868) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 132506252353743) (lf 2105593)) (node (node (lf 85837127663781805736280084) (lf 2031798) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845889723) (lf 1558297154291458074) (lf 3522833))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 16913358972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715013) (lf 130307497681093)) (node (node (lf 112710479093893) (lf 86871619387416) (lf 112710479093893) (lf 112710479093893)) (lf 11879686309) (lf 14027432133) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 1884323) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 14430150867) (lf 1153060609606910172)) (node (node (lf 18144022454295) (lf 14227767363) (lf 18144022454295) (lf 18144022454295)) (lf 33538661785629) (lf 53332555767837) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 44533509398537) (lf 15771828248) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 5302181903) (lf 1076488969238724782)) (node (node (lf 100615985488007) (lf 11275165736) (lf 100615985488007) (lf 100615985488007)) (lf 12282290327) (lf 14832804037) (lf 1157563659344281824)) (node (node (lf 8191075032088930599054) (lf 123158724870216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 139103322218653) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (lf 10920940892388331929636) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 62127843434569) (lf 132507057856721)) (node (node (lf 102814874558611) (lf 15772057652) (lf 102814874558611) (lf 102814874558611)) (lf 16711590041) (lf 16711868617) (lf 3416479)) (node (node (lf 53330676293661) (lf 138552693194836) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 12913153249393756454942) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 16644866148) (lf 1351843) (lf 1351843)) (lf 1597507) (lf 15101206689)) (node (node (lf 110512261177481) (lf 83572547584016) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 1925327) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 12886237248) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 114912724066449) (lf 1135045110511911098)) (node (node (lf 121506572230805) (lf 116561118134336) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 14832853147) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 125907840344261) (lf 1044961022799544484)) (node (node (lf 9961593105863934074886) (lf 98966247473176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 14832738501) (lf 9298226494919463764140)) (node (node (lf 117110136283269) (lf 2031779) (lf 117110136283269) (lf 117110136283269)) (lf 169328347742228) (lf 14430134419) (lf 1153060608667254972)) (node (node (lf 34636696838159) (lf 15033983072) (lf 34636696838159) (lf 34636696838159)) (lf 106115557187741) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 127007083520135) (lf 62129454227497)) (node (node (lf 97316511015053) (lf 86871887822876) (lf 97316511015053) (lf 97316511015053)) (lf 16040468655) (lf 14966989007) (lf 62129856913489)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (lf 12953510069) (lf 14967038151) (lf 1157561459784024256)) (node (node (lf 8191210140077751713934) (lf 15772221512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808194401632412) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 11342766245) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 12013707411) (lf 105563719991326) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 120409073901723) (lf 12886392896) (lf 120409073901723) (lf 120409073901723)) (lf 1116998272919437480) (lf 16711950549) (lf 3547567)) (node (node (lf 53330676293649) (lf 1753195) (lf 53330676293649) (lf 53330676293649)) (lf 105015642808479) (lf 123710025162911) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 16108011632) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 1876069)) (node (node (lf 9887797121270329483268) (lf 105562780467216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 46732801187861) (lf 13423108168) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 123709085524113) (lf 208915598770236)) (node (node (lf 121508719730829) (lf 15436611648) (lf 121508719730829) (lf 121508719730829)) (lf 33539064504349) (lf 9224371956933029675162) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 15906480269) (lf 7449731119)) (node (node (lf 17044108140551) (lf 11274838056) (lf 17044108140551) (lf 17044108140551)) (lf 12148170917) (lf 51132995510293) (lf 141304224751841)) (node (node (lf 86441664369572614550798350) (lf 1884355) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021021) (lf 139103322218715) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 127008023044231) (lf 1621357445551554600)) (node (node (lf 97317584773257) (lf 105563585773596) (lf 97317584773257) (lf 97317584773257)) (lf 12819226767) (lf 16040714439) (lf 111225344864161882050265136)) (node (node (lf 1261025489527668744) (lf 13087703092) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953510057) (lf 999917328870719638) (lf 3219847)) (node (node (lf 18144022437905) (lf 14363033684) (lf 18144022437905) (lf 18144022437905)) (lf 35738356244511) (lf 1826911) (lf 3391797))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 14027399365) (lf 9150666052578913616040)) (node (node (lf 12013756563) (lf 14362591262) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 62128917192777) (lf 2056419)) (node (node (lf 981886983818403986) (lf 14228570196) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124059) (lf 16711950489) (lf 3178765)) (node (node (lf 123705863954589) (lf 16913186940) (lf 123705863954589) (lf 123705863954589)) (lf 35738356260913) (lf 1008928926708908190) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 16108052592) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 1603340847951945764)) (node (node (lf 112709673787525) (lf 123154966773776) (lf 112709673787525) (lf 112709673787525)) (lf 7315267629) (lf 6241755205) (lf 139104396091597)) (node (node (lf 99516071190675) (lf 1753251) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 8117414157133615939724) (lf 16644571200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311925) (lf 53332555816989) (lf 3522841))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 8412526037914533249156) (lf 7822338331541218279556) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 123155503644696) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 7449747535) (lf 132507191861423)) (node (node (lf 118209782161559) (lf 14362673192) (lf 118209782161559) (lf 118209782161559)) (lf 12282388647) (lf 186922681532436) (lf 141304224555201)) (node (node (lf 122606218076311) (lf 2031811) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472861) (lf 139103053766813) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 7674638256168252850316) (lf 123155772080156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 16040714383) (lf 141303419363565)) (node (node (lf 10404369013426366930962) (lf 123157382692916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711606441) (lf 14430150809) (lf 3293443)) (node (node (lf 53330676293663) (lf 14227955796) (lf 53330676293663) (lf 53330676293663)) (lf 4362592287) (lf 53332689936415) (lf 3522869))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 483375) (lf 745551) (lf 1958123)) (node (node (lf 15944596496403) (lf 16644292638) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 101553901283135817486237712) (lf 1859763)) (node (node (lf 51129237069845) (lf 1884342) (lf 51129237069845) (lf 51129237069845)) (lf 12685107355) (lf 1117015867118911640) (lf 3244303)) (node (node (lf 123708011454623) (lf 15772418144) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047604256) (lf 53332689952801) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454609) (lf 15301697636) (lf 123708011454609) (lf 123708011454609)) (lf 17248559281) (lf 15101321437)) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 1925325) (lf 62129722662957)) (node (node (lf 15944596496389) (lf 1490979) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 123709085573265) (lf 16980599003)) (node (node (lf 85837127663781805736230924) (lf 16912924796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12550824091) (lf 14967087323) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 16644964464) (lf 95119098552453) (lf 95119098552453)) (lf 55531042086981) (lf 130307766132901)) (node (node (lf 112711552966797) (lf 10200834072) (lf 112711552966797) (lf 112711552966797)) (lf 12685025453) (lf 14832771277) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 1925283) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136010772) (lf 14698586323) (lf 1153060609606910140)) (node (node (lf 34636831121431) (lf 14228676692) (lf 34636831121431) (lf 34636831121431)) (lf 68723570810925) (lf 68725987057741) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 127007486189767) (lf 1071983720075411622)) (node (node (lf 82208726765350394861289480) (lf 131951596797976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702695) (lf 7449731087) (lf 1974385)) (node (node (lf 118208171532423) (lf 15771959336) (lf 118208171532423) (lf 118208171532423)) (lf 105015642841255) (lf 14295802005) (lf 1157563659344281792)) (node (node (lf 8191210140627843104918) (lf 125357748158536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 136904835915945)) (node (node (lf 1812127763) (lf 92369580261406) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 44535523123217) (lf 141303419347121)) (node (node (lf 120407060603027) (lf 131953475846196) (lf 120407060603027) (lf 120407060603027)) (lf 16711688361) (lf 14430052505) (lf 3449251)) (node (node (lf 35736342700049) (lf 15034138720) (lf 35736342700049) (lf 35736342700049)) (lf 106115691372703) (lf 123710025195735) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 138553766936676) (lf 1368227) (lf 1368227)) (lf 565315) (lf 9445746397716005126304)) (node (node (lf 7379454317793297612932) (lf 92368640737296) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1532067) (lf 1794243) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 1335363) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 132506252353741) (lf 2072701)) (node (node (lf 103914386186381) (lf 14362869824) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026805) (lf 14967070875) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 112713432342661) (lf 1062975421309026468)) (node (node (lf 9961593105864873598982) (lf 12215058456) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 15906480325) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 14698569875) (lf 7449862207)) (node (node (lf 52228882882575) (lf 15301640259) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472891) (lf 68725718556701) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 127008023109831) (lf 57731139051561)) (node (node (lf 88520417992841) (lf 92369446043676) (lf 88520417992841) (lf 88520417992841)) (lf 12819226791) (lf 16040730831) (lf 62129722499121)) (node (node (lf 1261025489527685140) (lf 12215287860) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282405033) (lf 14967038103) (lf 3162371)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3326251))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (lf 11879653543) (lf 13490512069) (lf 136904835899593)) (node (node (lf 14161191059) (lf 13087522846) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 120409073868947) (lf 1491011) (lf 120409073868947) (lf 120409073868947)) (lf 1116992775226982552) (lf 16711852233) (lf 3383707)) (node (node (lf 88521357631641) (lf 1925334) (lf 88521357631641) (lf 88521357631641)) (lf 864796144299327662) (lf 123710025097375) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 2031846) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 59930430971941)) (node (node (lf 9887797121271134789636) (lf 109960827043856) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 6241787981) (lf 139104396091621)) (node (node (lf 46732801122309) (lf 14227767331) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 132505178546321) (lf 208915598639164)) (node (node (lf 6936696433977169445004) (lf 12885778496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 1810525) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 117111747289221) (lf 131407143526599)) (node (node (lf 113810124972175) (lf 109961363914776) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 13503521126143666798638)) (node (node (lf 1252017190627065862) (lf 13087604776) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12685058213) (lf 186923151433796) (lf 141304224751809)) (node (node (lf 88521357615247) (lf 16107044931) (lf 88521357615247) (lf 88521357615247)) (lf 139101174472885) (lf 123709890977949) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 132506789404901)) (node (node (lf 6493974569610265067656) (lf 109961632350236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (lf 12953510041) (lf 15101255893) (lf 3227907)) (node (node (lf 35736342749209) (lf 123159530176596) (lf 35736342749209) (lf 35736342749209)) (lf 4362592315) (lf 6510338139) (lf 3424565))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 8560081976655523119240) (lf 128107132035269) (lf 893035)) (node (node (lf 14161240211) (lf 125354929586206) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 53331750363153) (lf 2056403)) (node (node (lf 981886983952621714) (lf 1753270) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341787) (lf 16711753881) (lf 3293453)) (node (node (lf 88521357598865) (lf 125359358771296) (lf 88521357598865) (lf 88521357598865)) (lf 11806208975238779502624) (lf 1843297) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 55528088969221) (lf 2031723) (lf 55528088969221) (lf 55528088969221)) (lf 55530505183301) (lf 1603338648727093284)) (node (node (lf 95118293082253) (lf 131951059927056) (lf 95118293082253) (lf 95118293082253)) (lf 3020201997) (lf 7315497029) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 8855378520966094717072) (lf 141304224768237)) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221912093) (lf 68725718605909) (lf 3244315))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 8412634141899923931268) (lf 1071984270166999238)) (node (node (lf 927837191354310790) (lf 125354526933016) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719375) (lf 5436465167) (lf 131407143362735)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 12282388631) (lf 1531274456545656852) (lf 141303956250849)) (node (node (lf 105014032031887) (lf 16912449603) (lf 105014032031887) (lf 105014032031887)) (lf 103915996946589) (lf 123709890928797) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (lf 57727112224777) (lf 40136939708425) (lf 136905372803303)) (node (node (lf 7674638256168252850312) (lf 15436316700) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 8781650092566125265038) (lf 132507192107217)) (node (node (lf 87421711769747) (lf 125356405981236) (lf 87421711769747) (lf 87421711769747)) (lf 16711606425) (lf 15101255881) (lf 3318163)) (node (node (lf 18143888220177) (lf 15772319828) (lf 18143888220177) (lf 18143888220177)) (lf 11732417495893935505438) (lf 6510338079) (lf 3178813))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 29138736029715) (lf 11274616867) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 101553901350691461298487312) (lf 1728691)) (node (node (lf 51131384569883) (lf 1491051) (lf 51131384569883) (lf 51131384569883)) (lf 16845873339) (lf 1794139) (lf 3440913)) (node (node (lf 88521223381137) (lf 131956428636256) (lf 88521223381137) (lf 88521223381137)) (lf 1441187618913386528) (lf 1585320401457348688) (lf 3408201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c39585cb11c5 0x21bc41b4a2d871a 0x1804518c797145f 0xaac15681969467) (w 0x1d9c43c8712946b 0x192c3108843146f 0x210251cc6850842 0x1884430884190ee)) (q (w 0x12c40544a3b8db6 0x28f6088832a8153 0x20d451fc87710e9 0x1804521c7131483) (w 0x12c4256819e948b 0x19c0378006948f 0x292e16c80bc9493 0x5da526c6fd0c81))) (q (q (w 0x293e0cc81a106fa 0x65a528c8831101 0x5d2529c15f023e 0x257a52ac31d0636) (w 0x295e4b3896b0d2e 0x29661f183e90525 0x296e3eb886f0f49 0x202a52ec8770fd1)) (q (w 0x11fc3bd8a5f90e6 0x160028001015e 0x180c44088831065 0x298643787d6815f) (w 0xcba531c8771035 0x190a52dc18714b6 0x11243214a658496 0x29a641e883a94cf)))) (q (q (q (w 0x29b63018a6b8fde 0xfdc537ca5d0fa9 0x21bc40e4327864e 0x1dac3ed832c94e3) (w 0x20d43024a739042 0xffa53ac81b0eca 0xffa53bc7650fd2 0x220c3f34a7994da)) (q (w 0x29f60f781c494f7 0x217a53fc3d307f9 0x1a5c3964a819106 0x1d7e3af878e9507) (w 0x20423c7c76b0f4d 0xa0423f87cd1062 0x2a16225801a8f4f 0x2a1e2cb838d0e51))) (q (q (w 0x1f3e14087630f9d 0x2a263b2881b0a79 0xa4a545c3c30e51 0x21b43c54a8d8e12) (w 0x1dac3f783fc8f17 0x6b4547c6031076 0x1d8c3c841ad835e 0x1e4643b87d4835f)) (q (w 0x26f649689bd0035 0x2a461ad83691309 0x2a4e2e6869d0e59 0x2a56410883d0fb5) (w 0x27ca539ca730a79 0x270a54bc5670aee 0x2a6654b89d10ad2 0xffa53dca7b1101))))) (q (q (q (q (w 0x29d429f4a9b94de 0x2a7641e882094eb 0x1cb2542c4151509 0x1c1c2ca4a9f8d06) (w 0x2a8e2de84909543 0x22023e6c7cd0501 0x59c2ca48819502 0x23bc00d4a818a5e)) (q (w 0x111c4e148ef91ca 0xa2c1904aa5889e 0x83c1b3836104ae 0x2aa65308878954f) (w 0x2ab638b8aab8656 0x2abe08485ab0752 0xcc2558c86f10f1 0x2a6e10e82f11536))) (q (q (w 0xe6c4fa8737131d 0x18ac4ec4ab38752 0x22b41a988ae956b 0xd7c1b2894e956f) (w 0x1f5c1944365956e 0x1c5c55bc8790ece 0x2aee10e83289573 0x22ba55ec62b117d)) (q (w 0x2b064558abf8496 0xfec561ca5d10e9 0x2b1e43b87ba958b 0x2b263de886f0fd5) (w 0x10c43164acb87fe 0x2b3638587008863 0x2ae61d485ab1571 0x2292567c4491175)))) (q (q (q (w 0xe6c1ff4ad183ba 0x72c0f881cf1146 0x2b561ee83fc95a7 0x2b4c4528ad783ba) (w 0x8743418abc95a7 0x219413286db042a 0x1fb43b387690f7a 0x21bc4004abd8fd6)) (q (w 0x11a456dc83715b3 0x1dc56fc60315bb 0x1dc4464ae183da 0x2b96436875695c7) (w 0x22fa573c0070f92 0xabc3554ae98c52 0xa4a575c6290c5a 0x21bc3de4aed8782))) (q (q (w 0x2bb2578c86315df 0x2b944064aed8766 0x22ea572c47f000e 0x290c2ff4af38ab6) (w 0x1d9443a87169487 0x2bde520871695eb 0x10ec5754af98c0a 0x2bf6436880c95f7)) (q (w 0x106c210868315d1 0x206c43b87fe95d3 0x22b455e8ad295ff 0x8fc1a38349062a) (w 0x18d456088af05e2 0x228a1a3c4f50c76 0x165c2d2859502c6 0x22943b388370c0a)))))) (q (q (q (q (q (w 0x2b8423485df1002 0x7b455f88ab00ee 0x22e42208347111a 0x13d439b88b115e6) (w 0x1c1c3808733118e 0x231422784910a56 0xd1e31d88bb082a 0xd260b185bd0b29)) (q (w 0x231c1a386511581 0x2ba436d43478e66 0x22ac32882f108c6 0x1da44008865157e) (w 0x110441b88390ece 0x13d4458863b0c6a 0x1a8c3144ac1918e 0x106c21088bf15a7))) (q (q (w 0x2ba6351862a95c3 0x223445180a101b1 0x73c0f681e500c6 0x72a580c3fd04d2) (w 0x22943018149039e 0x2c041e983dd0e5e 0x218c3e086d9115e 0x1d9c3b587eb106e)) (q (w 0xbc42318801100a 0x2b8455f88ab0ca2 0x18d411f8441068e 0x22ec57988b90c76) (w 0x231c27a87371162 0x177c45243478e66 0x2c060e781f10c06 0xa4c581c251115d)))) (q (q (q (w 0x2c040d083b5078a 0x14dc07d85a51146 0x1d9c40d88370a7a 0x118c3ff88010eca) (w 0x2b8431488bf0c96 0x129425384a90956 0x11041a385210a36 0x18ec31a820f0bee)) (q (w 0x116c57988b9118a 0x231c27a88bb089e 0xf1414943478e66 0x228c0d083b5876a) (w 0x14f429b80fb0b4a 0x118c3ff87651036 0x2b8431488bf0c96 0x129c25484ab01a2))) (q (q (w 0x23142fb851b094a 0x34646384f508b6 0x12da551c5cd1545 0xa4c00d86a7006e) (w 0x58c0b080eb0922 0x2a8c1da81a1033a 0x6c3838a8095c3 0x2b8405080990922)) (q (w 0x2b043024b019546 0x13d445885a503ca 0x7c45804ac1918e 0x34456088a3160b) (w 0xd1c16880bd017e 0x17c1078441082a 0x22e4462863b0c6a 0x1cdc45d844f15e6))))) (q (q (q (q (w 0xd415b40d18e66 0x1c2407582930036 0x34c39581a1033a 0x2c0428d84a90956) (w 0xb4405e80bf076a 0x187a069caa3041e 0xe0c1f74347843a 0x1d821c1c1cb038a)) (q (w 0xc6407c47618ec6 0x1d9440d85368ec7 0x2c061ce83649583 0x1c2c583c31b0e01) (w 0x1a6c24882930a56 0x108445f86290d32 0x14dc584c8c50836 0x1c5c43c8767103a))) (q (q (w 0x83c20a82571602 0x113c31d863500be 0x2bcc45c85a31176 0x232c3a088b1157e) (w 0x1d2a580cb0301a2 0x2c0c12b85f706b2 0x2afc02f820f1602 0xcf41b540d181a2)) (q (w 0x8741324abf866a 0x22da581c64d1603 0x22ec2a680d1159e 0x2b3e383870081a3) (w 0x2c2e2d281150a75 0x1c2424886a70525 0xed439687290e0e 0x232c4518b0d9546)))) (q (q (q (w 0x2c3e462839d0736 0x13d43288abd07fd 0x29043024abd85e2 0x232c2d18b118e26) (w 0x12a434184910e0e 0x231437886eb09c2 0x119412f83289627 0x232a58ac44108c6)) (q (w 0xaa438a82930e12 0x2c5427086e90d06 0x1d9c3ea88751002 0xffc3f487eb0eca) (w 0x231c5848b1305ba 0x231431e823f157a 0x2bcc45c8449116e 0x22c4587824b1156))) (q (q (w 0x113c1b2825106b2 0xcf43808415041e 0x22ec31a80d10a96 0x58438643658c76) (w 0x22940e38b0d02c6 0x73c0f281dd1146 0xcf4458870106ca 0x22bc12883590682)) (q (w 0x10542a585510a9a 0x344462863b041e 0x14da068c8bb089e 0xd9643c8767103a) (w 0x193c30f4abd8e2e 0x10841b24af3843a 0x264c210898a9613 0x25ec3428982961f))))))) (q (q (q (q (q (q (w 0x2b1656287169627 0xcac58aca6f07f5 0x2c6627a8604962f 0x1bac26586a10921) (w 0x180258dc4150de2 0xaa43744b1d95ee 0x2b0c38a4b1f8de2 0x2c8e1ce83ff1643)) (q (w 0x263c4ad8b2583d6 0x1a0c12b835906a6 0x1bc437482dd04de 0x2b2c1344b27841e) (w 0x19440f582f1073a 0x24f44c7895b00f2 0x25dc125835906a6 0x2b2e11f8b2713e2))) (q (q (w 0xd844f4821d12b5 0xbc410a898f0c56 0x1dac3e0826904ce 0x194427a8469100a) (w 0x24f44f886ab00f2 0xa0c16382470de2 0x270c24084cb1596 0x27544f7856f08ae)) (q (w 0x17c11f8441082a 0x18d4387863b0c7a 0x2c9e41e88049597 0x2cae2348b298f82) (w 0xbc432884f504d2 0x2cbe1258974965b 0xca410a821d1569 0x1a0c3f487650faa)))) (q (q (q (w 0x2cc61ce8b2307fe 0xacc0aa80fb033d 0x1d941498795013e 0x21d438585930b16) (w 0x1a0c25487150922 0xbbc37886eb1132 0x2abc46c8b3105ba 0x22661ce81eb13be)) (q (w 0x5543cec76d0f39 0x2562598c87f155f 0xcf41a987011132 0x2cb44f0897504a2) (w 0x8fc1078441082a 0x1e431d863d0c6a 0x22664e08b2f1276 0x2cce4c6835912e9))) (q (q (w 0x113c2ad854b1132 0x22660688acb0892 0x54a565cb2f1275 0x13ec3014b2f8262) (w 0x193c5958266966b 0x2cde21085369657 0x253a59cc10b11a1 0x92c4a74b3b86c6)) (q (w 0x14e45388878967b 0x18b4341841b0e26 0x2a7429d4b3f8c56 0x2d0e38b8b4190fa) (w 0x168c1b3896d073a 0xd8c59e81110496 0x1d643ab8006967b 0x14e457f8464968b))))) (q (q (q (q (w 0x2d2623886e8968f 0x1a1410a863113d1 0x1f6c389832d0d06 0x20843b3876b10f2) (w 0x2d2e2d1853b103a 0x85410e8b3f13d1 0x2d245a589f0969b 0x1c4c29f86830836)) (q (w 0x1d9c3b588791042 0x2d3419687d70fb6 0x18ec31e86350892 0x17dc2bc47d78b46) (w 0x34408887d70a66 0x2b1c40d48219132 0x1084327853904ce 0x2d261ac8982958f))) (q (q (w 0x444556839d1336 0x73c5984b4d8b46 0xdac341840b0e26 0xb3c16382510dd6) (w 0x124438582929663 0x1bc437584a90d36 0x12442598628969f 0xe401a8031033e)) (q (w 0xa4c11b83890e16 0x23543808b4f054a 0x95c1ac833d1332 0x80446b4b51841e) (w 0x1e4254851d0816 0x2cc437886eb06d6 0x2d4416782c704a2 0x17c20a8b3f0a96)))) (q (q (q (w 0x113c31d863d0c6a 0xd64167825696a3 0xc441008b538816 0x1e444b898b11ae) (w 0x262a5aac20f00e6 0x95a5abc993158e 0x83c5988b5986b2 0x17dc5a88b5516ae)) (q (w 0x18f431a805f047e 0xea41ce838d0646 0x4443eb85a3155a 0x208444c80d1167a) (w 0x2d463ea832c9043 0xb743288b531315 0x5541318267039e 0x102a5a9c23f041e))) (q (q (w 0x2d645aac2cf058e 0x262c46b88970402 0x1eec5a9807300f2 0x2d345a887650f2a) (w 0xe3402f820f1042 0x168c55683a9073a 0x34459e81110fae 0x28cc0aa48219132)) (q (w 0x13d43188a0a9467 0x1c4c302841b0d06 0x206c43a88370a7e 0x1e543cb87650ece) (w 0x168c03c8b3102aa 0xd6412b8b55039e 0x87459f89c71326 0xe743eb8821042a)))))) (q (q (q (q (q (w 0x17c1078aad071a 0x168c31d863d0c6a 0x3440888323167a 0x1384374453f9132) (w 0x1a1430b894908c6 0x1ffc43c87130d06 0x206c40e87650ece 0x2cfc4a084210a72)) (q (w 0xd6449847d7842a 0x14fc556839d1266 0x226459e85a30222 0x164c07c453f81a2) (w 0xa2c598c70d1043 0x8d412b87010036 0x24bc1a983350672 0x6a5a6c20f128e))) (q (q (w 0xce411a87011662 0x2cc6146828b066a 0x1c3c1078257129e 0xb743df826296a7) (w 0x259c3cc8b4f0ed2 0x25940f58b2d02aa 0xcf41a989510e02 0x1e45a9825106b2)) (q (w 0x152c2a8844f169a 0x110420a8b3f0af2 0x17c11f820f0bee 0x1c3c31d863d0c6a) (w 0x226459e85a30a66 0x2d3622d853f01a2 0x257c5a7c079158d 0x2d6e1a98b59925e)))) (q (q (q (w 0x1bac37884a90d59 0x2d7e03c8b2c96bb 0x2d864a089931416 0x2d8451c8b4f1291) (w 0xb1c5ac836116ba 0x2d6c12b8283051a 0x8fc1078441169a 0x1c3c31e863500be)) (q (w 0x34444c8b3d0b46 0x168c59f4a398a7e 0x257c1b08992969b 0x2d663278466969f) (w 0x5540f58b4f0842 0x2d3e03c87950ffe 0x2d8414182c716b9 0x28241a9836104ae))) (q (q (w 0x2d6e11f820f12be 0x206c3b28b4f0fad 0x2d345ad84210a72 0x17c2208a39042a) (w 0x1c3c31d863d0c6a 0x34444c8b3d0b46 0x1a1458847d78a7e 0x7ac5ae894909ea)) (q (w 0x95c4998283058e 0x251c497835306c2 0x1ffa51cc70f041e 0x193c2338b119582) (w 0x108451c8b4d80f2 0x28e62d1870f16b6 0x8dc24282850e19 0xd4c21e870112ca))))) (q (q (q (q (w 0x18a45a98039067a 0x83c38986830c56 0x168c29988750e1e 0x1aac27086f0969f) (w 0x18b420d84af08ca 0xa0c14682c70c56 0x110420a825716a6 0x2d4e387805f041e)) (q (w 0x7c45adc161038d 0x2c7c44888e90526 0x259c27084f70bbe 0x7ac59686050c02) (w 0xd044b2895111a2 0x2d4c128835906a6 0x168c11f820f00f2 0x20d43ff87d70216))) (q (q (w 0x15342a88b4f0eca 0x17dc29985790a96 0x14fc22d84411472 0x18ec44c80d1167a) (w 0x105402f86350c7a 0x24bc1a989308faf 0x226459e853f0fae 0x11244ad47d781a2)) (q (w 0x11244bb489992ae 0x1f5c44c835312e6 0x177c47a453f8a7e 0x2266252843c8faf) (w 0x1a0c31586ed046a 0x1e545974a398e26 0x21d429587651662 0x1a0c34c87130922)))) (q (q (q (w 0xa3438786290c5a 0x106c1b28a38965f 0x24c44b98079165e 0x14cc107825706d6) (w 0x28e60f583f30b46 0x18ac37680391131 0x2cbe2958acc9133 0x1a6c34c82930922)) (q (w 0x22643144b318cf6 0x94419e8b311133 0x28e6299820f1472 0xd4c1528039046d) (w 0x1b9c12b862b0c52 0x1d2c1078a39058e 0x28e62fb870f07e6 0x257c59ec07916b1))) (q (q (w 0x1c5c1ce892f12ae 0x1d943b387ff10f2 0x2d3e29b881b103a 0x2d4e4ab842112bd) (w 0x4445acc39d1559 0x11045a98b4e96bb 0x1bb25a7c5a316ba 0x181438984e10d06)) (q (w 0x1d943b3883510f2 0x2d8e2d1881b103a 0x7ac5b185a30a6d 0x25ec210897296c7) (w 0x95c1638b6316cb 0x105451c8b4f06a6 0x18f431a805f041e 0x34422784490c76)))))))) (q (q (q (q (q (q (q (w 0x17dc38783f30e96 0x92c59d4a398a7e 0x3442d18b5d1472 0x2cee24f87129473) (w 0x92c49c84211281 0x28bc3de4b4f96ca 0x1db43e14a2f8c0a 0x2d8e12382928f87)) (q (w 0x2544342874112cd 0x206c29d4b6792be 0x19442344b698eca 0x2db603c8b6b89ea) (w 0x6725a0cb410e25 0x44429d4b6f82c2 0x2dce0b0829296e3 0x72c0e388d105a2))) (q (q (w 0x2dd610781cf03c6 0x28da3b6c76d0fb9 0x14ec3a0881d1626 0x2b9c14047dd92da) (w 0x168c08887dc903b 0x1d943ff8462946f 0x259c43a864b09ea 0x2d9c5a987410e26)) (q (w 0x2b9e2d1895712a2 0x344220853f146e 0x1e410e8ac6946f 0x92c1ac89331316) (w 0x11045738111146e 0x168c29f80d1047e 0x4441ac87dc946f 0x112451b895f1326)))) (q (q (q (w 0x14fc0688a390b46 0x12cc0d088d28fbb 0xd4018862915d6 0xa0c14682370072) (w 0x1d04204835904ae 0x28de136870f041e 0x2cc413182dd1131 0x24cc128833d00f2)) (q (w 0x28dc3a5898b06d6 0x9b45a887650f76 0x2cfc1c683a9042a 0x8fc1078111155a) (w 0x253a51bc5330e1e 0x28dc4a88ae786b2 0x17c2fb84150fba 0x34431d863d0c6a))) (q (q (w 0x168c22784490a7e 0xd4c12b47dd9472 0x1c04386828b146f 0x10f42968319090a) (w 0x18a431580390036 0x2c4e02f820f082a 0x225416882c701b5 0xcc1a9836104ae)) (q (w 0x10f427084f7005e 0x105420d84af08ca 0x14cc02f820f0882 0x1d943ff807904b6) (w 0x168c341871310ea 0x2bac3a0896c96cf 0x95c145870d090a 0x1c041a9870f041e))))) (q (q (q (q (w 0x8d400d852d0632 0x24ca5bbc20f0c5a 0x1aac3a0898b16ce 0x12bc1a982570506) (w 0x105433d836316ee 0x18ec31a805f041e 0x14fc387844901a2 0x2c4a5b3c7dd1472)) (q (w 0xe4115843d090e 0x1f745b386290c56 0x14cc31d8635082a 0x1812115c70f0892) (w 0x28bc131448795b6 0x2cb444f82ef09ee 0x2d42517c1eb00f2 0x106c3164b138222))) (q (q (w 0x2c4c29c8215165b 0x24ba5b3c1111036 0x118a5bbc93316ba 0x1f241404b7989ea) (w 0x2dee3278a0a8f93 0x2df603c8b6b08ce 0x1d2a5bfc80d08fd 0x1d2e38785f706c2)) (q (w 0x168c2208b4d1265 0x1d044c58b0f1326 0xefc1d88292969b 0x1d2c1b18b4c9703) (w 0x14fc2248a390fba 0x2192115c0d10456 0x1f7641c874b90ce 0x192c3028adb08c5)))) (q (q (q (w 0x2504432c4f50842 0x108432584629473 0x95c3848b06969b 0x2c7c163826f0526) (w 0xcea5c1c20f0de2 0x58c2ca4b858df2 0x2e260318154970f 0x2e2e3ea88770f29)) (q (w 0x1cb419b82ab046d 0x18a401c843d095a 0x2afe1368abe971b 0x165c25380db145d) (w 0x1ffa517c72d0dd6 0x2e463108b8f9082 0x282c210864f16fa 0xc451786830d3a))) (q (q (w 0x2d7c10a823b005a 0x2e4e3518b8c945f 0xbd427d864b1475 0x36c517888f1292) (w 0xb44163802d0842 0x12a4149823b16c2 0x1a9c34e8723096a 0x85411f820f0d06)) (q (w 0x28be384868107e6 0x238403c810b158d 0x1ba45b088651292 0x10542cb8aa3094e) (w 0xaac11c48e18882 0x23843968a3b866e 0x1a042488b93145e 0x7ac55f87010e0e)))))) (q (q (q (q (q (w 0x83c220841507e6 0x9b410a8533047e 0x42c03c8b5691c3 0x95a517c8d51266) (w 0xd841ac82390506 0x28ba563c26d041e 0x165c56386811546 0x2e3451d87270e5a)) (q (w 0x854299823f041e 0x2e442334a2f84da 0x2c3c49980790c9e 0x9b410a8ac71326) (w 0x8dc0058aa6961f 0xcd619e8335157e 0x1a8c24887070e02 0x19ec34182af161e))) (q (q (w 0x110420a88e1145e 0x2386136805f041e 0xcd6136820f0669 0x1c24149825112e5) (w 0x83c15783350e02 0xd4c4b94335939a 0x1d945a88957145f 0x193417882650f76)) (q (w 0x235c374810b139e 0x1c1c55185d1094e 0x271c393872d1316 0xcd45c68a3b158e) (w 0x9b447089cd1272 0x83c2fb84150a96 0x18f431a805f047e 0x113c22485330c76)))) (q (q (q (w 0x2c0a19ac21501a2 0x255c4e385d185e2 0x99a470c939139e 0x193c51dc8070f86) (w 0x28ec5b54aa796fa 0x24cc4cd80790ca2 0x1d945a84a3b9316 0x2b1e0aa8795157f)) (q (w 0x24e219ac7050669 0x21043dd4a399472 0x2c3e016808e9607 0x2a9a52eca5d16a1) (w 0x2a9e03c8b610842 0x2d3a5abc1110659 0x1bac2708a750d2e 0x152c1378b830b4a))) (q (q (w 0x26043998b0d11a6 0x4444b681eb1306 0x96c02f820f082a 0x1124227824b048e) (w 0x18d431e863b01a2 0x1a5c5a98a74969f 0x1bac27085a50216 0x152c1378b8311a2)) (q (w 0x254439981eb161a 0x10545a7896512ce 0x18f431a805f041e 0x34422784490c76) (w 0x9be1b38363048e 0x234c4bd85a510c9 0x2cb44c9486592e6 0x262c27a8b4d08ca))))) (q (q (q (q (w 0x23b40698382965b 0x78c0ec899911aa 0xe0e2fb81cf03d6 0x1e64476c8671005) (w 0x2cb60aa8b2d169f 0x73259cc1111671 0x1c2438083870702 0x2df607a83208703)) (q (w 0x29d25c6cb4f02a9 0x2bfc29e4b918836 0x13d427d889695ff 0x18b42d28b909727) (w 0x13d459c886511a6 0x21944c08b0c90cb 0x15342a8838312e6 0x9bc363870506c6))) (q (q (w 0x1054125824706ce 0x18d402f820f0882 0x34422784490c76 0x2640d0426f866a) (w 0x25b45af89308707 0x1d9440d853890cb 0x181431688350836 0x233c2d2810b1472)) (q (w 0x28e627a81eb16be 0x2c325c8c7eb07f9 0x83c20a82510e0a 0x18ec2248a39089e) (w 0x8fc5af89470c6a 0x8fc22088650882 0x110411f88649473 0xcc28d80e090cb)))) (q (q (q (w 0x18b4574843d005e 0x87416e889516c2 0x28ec13481cf03d2 0x17dc20a8111165a) (w 0x1f0432886c70a66 0x1e45b588050ed6 0x254251dc4411266 0x28e44328a3b06a6)) (q (w 0x112431d8635047e 0x9bc19a80d1089e 0x7645ba88e890cb 0x23a410081ca9473) (w 0x180c0aa85df1672 0x9a417988911472 0x1dac41b87990f82 0x200c40287670ed2))) (q (q (w 0x194403c8b6b1002 0x1dae27a823f125e 0x201603c8075111d 0x28e603c8b8d16d5) (w 0x233251dc1111262 0x7645aa81cb077a 0x1dac51d81cf03c6 0xa0c14682d1059e)) (q (w 0x15441b0835904ae 0x110443287370a9a 0x9bc068805f041e 0x219651886048ed7) (w 0xd644b94a3b82aa 0x2dd6352862a965b 0x8745c6cabf0f75 0x4444e388e1172b))))))) (q (q (q (q (q (q (w 0xa4c1a9895716ea 0x83c1c0897304a2 0x262c4e686c7047e 0xcd431d854b1272) (w 0x18d4068826f165a 0x34a1c0c76b0892 0x34e16880bd03e2 0x271c3f4887716cd)) (q (w 0x16941cd8a9b07fe 0x255c08880d311ae 0xe04168825706a6 0x17c10785f7082a) (w 0x2734363844f0c76 0x2cb44c582f103d6 0x1dac49c863501a2 0x25ca069c26f0892))) (q (q (w 0x153406943818292 0x34e224876b0702 0x18b41c0c41b0a79 0x28bc4ab88e10222) (w 0x1d943b3881b0f7a 0xf741fe87e90fd6 0x7ac17880d311e2 0x1dac49c8b2d1316)) (q (w 0x18ec31a823f0d8e 0x9bc19a80d10892 0x2c6c153872c81a7 0xa4c34e876b894e) (w 0x1c0438387090922 0x2e0c4b98251067a 0x27344e787330a96 0x18d402f820f082a)))) (q (q (q (w 0x113c224863b0c7a 0x17c3b58b829037 0x874553476b8d4e 0x1dac4a4896716c2) (w 0x1c24248829315d2 0xcf438086810e0e 0x1054382835906a6 0x18d411f820f0882)) (q (w 0x944227863b0c7a 0x2d945a348778a96 0x2a8c59c893100f2 0xd845be85950b2e) (w 0xa341458441082a 0x1c1c02f820f04ae 0x234c0858b4691c3 0x1e44984aa796ca))) (q (q (w 0x78c46a4aa7954e 0x2a8c5534b1b83d6 0xdac19987290b2e 0x1244383870111c2) (w 0x1bac270869d0d2e 0x153438289831706 0x112431e8441082a 0x95c163828d089e)) (q (w 0x206c43b805f041e 0x34419a826f01a6 0x34e2a586350c76 0x1a137ca630f29) (w 0x2b1a146c7510e9e 0xcd60888333843a 0x283c10a8b310c55 0x110420a8b3d16a2))))) (q (q (q (q (w 0x2cc4314474f8222 0x1d3c20d8421141e 0x1e643b287691006 0x25ac08881550f2a) (w 0x83c20a8353067a 0x92c128894d00f2 0x18ec31a81eb130e 0x28a422489d3089e)) (q (w 0x200e1ac899e8e9f 0x200a3a7c9870e9e 0x261c125894d16be 0x8ac06989d30e9e) (w 0x34411f84410892 0x8ae2d2853a81a7 0x1e643a7c8670f7d 0x206e06989f49007))) (q (q (w 0x1c4c43f876d16ad 0x2386137853a90ef 0x2d2a551c20916ad 0x18d42fb857908de) (w 0x1d044f881110a66 0x14fc2d18b5d131e 0x25da553c0d101a6 0x256c1a98ac781a6)) (q (w 0x206e069881b154e 0x263a553c35312ed 0x2d1e40d873701a6 0x2d9c5a8821d13d1) (w 0x2c1446d4b4b8222 0x175427088f51136 0x18140d880731566 0x5541ff83fd0c02)))) (q (q (q (w 0x1e543f48835029e 0x2d7c5528b4b0eca 0x92c128893d05e2 0x8fc1078441082a) (w 0x7ac31d863500be 0x1ccc4f889ef0222 0x10a429e41b192ee 0xa043e287510fea)) (q (w 0xffc1eb83db0732 0x1f9c40c85d107fa 0x1bc17881110f72 0x14340b184908ea3) (w 0xed40f88ae1033a 0x2ace43787968f73 0x2c160a78ae18fd6 0xf740998b5187fa))) (q (q (w 0x6c04c87b911ea 0x4da3dcc9ef01c6 0x1d9c3cb814f035a 0x13a42648603106e) (w 0x203423f85db0d62 0x1d5c3aa87590f12 0x20543dc8a490ea6 0x1cc44d87510ede)) (q (w 0x27b4088841500ce 0xbc40f589a91236 0x6b62208b5f1386 0x58c264c31b0715) (w 0x2dd438f84910526 0x27a447a862b15d2 0x17441e983dd042a 0x1fac3df83fd04c6)))))) (q (q (q (q (q (w 0x1e5c3cc87670ed2 0xbc455281ad02aa 0x94449e83b516be 0x27c446d89770496) (w 0x16942d0859913de 0x105408881b10b2e 0x17c11f820f0882 0x7ac399863b0c6a)) (q (w 0x6b41a9895a835b 0x34440d80d3168e 0x98a0d6c0d312ee 0x29dc5a541b1842a) (w 0xbc446d85a50736 0x7ac4f7893d161a 0x83c20a89f112b6 0x2c4a3a8c63b0c6a))) (q (q (w 0x27a43f4821d0eca 0xe341ff893d12b6 0x124437b85890e52 0x19ec34e86971706) (w 0x1d4437886e905ba 0x2b1c125825106a6 0x18ec31e805f082a 0x6b42bc844708e2)) (q (w 0x14cc06986351036 0x6b606881eb0bee 0x1d464c7835912ed 0x263a069c0d3035a) (w 0x1d564c681ad8ab6 0x27543abc56f08ad 0x2d7c4f84759882a 0x113c55286f1127a)))) (q (q (q (w 0x25d23b4c4410996 0x8fc3b487590ab6 0x18d4069863d00be 0x91c128875501a2) (w 0xf1a3aac0d3058e 0xed41be876f8566 0x1c042a087290e4a 0x1e5e03881548f13)) (q (w 0x2752193c109064d 0x1efe22487b98ade 0x92c406c0d312e9 0x206e2ad8976902b) (w 0xa4a40ac24b102a 0x1c1c38484910ed6 0x152c5af870113c2 0x24ec2bc89c1089e))) (q (q (w 0x110420a89df131a 0x18f431a823f0bee 0x83c12b833d0c76 0xf74193454b80be) (w 0xed410e88f511b6 0x1ca44f481cd071a 0x1bdc2a086970f12 0xb744f88b830dd2)) (q (w 0x132c269876916be 0x256c4e181eb09ae 0x263c49e875913de 0xd0419e854b0ab6) (w 0x205412b8353068a 0x83c22087550f7e 0x18ec31e805f047e 0xc9e31a80d301a2))))) (q (q (q (q (w 0x25d22a0c21d1655 0xc9c1ac854b9036 0x11244ea432781a6 0x92c49d8b5f1382) (w 0x278411f8441101a 0xc9c39b898d0e66 0x270a3aac0d101a6 0x263c4f8893d16be)) (q (w 0x8fc220855b0ade 0xc9c3aa87330e6e 0x1d5440d824b01a2 0x1d5621d862c864f) (w 0x54a3acc2511035 0x1e40a9476995c2 0xd8c3ac8a368ed7 0x25d23acc05f041e))) (q (q (w 0x34c3ac878986a6 0x1efe10a8ab48eb3 0x2cca406c10d02a9 0x20564e0844116be) (w 0x2264270854113b1 0x270422084150dda 0x87432782668a83 0x276419e8b309133)) (q (w 0x21d43b287bb1132 0x8fc10786830e2a 0x1d044c6839d00f2 0x1efc131487584a2) (w 0x1fac3b387bd1132 0x21d42a082dd07fe 0x26340f5839d12ea 0x1e440a89e10e82)))) (q (q (q (w 0x18f431a823f082a 0x1d644ac80d10c76 0x113c19389e50a7e 0x34c4ea84491382) (w 0x66a068c0d31596 0x27c06e40d382be 0x1d943ea832a8a83 0x1d665a781528c77)) (q (w 0x27d23b2c30d01b9 0x67c46647678ab6 0x1efe10a83288f7b 0x1c023eac0791131) (w 0x3e240ac529063a 0x27d243ac12102be 0xc9c22787050a7e 0x10542ad8756864f))) (q (q (w 0x1d5e557883e8a7f 0x17c06883270a7d 0xc9e535860481a3 0x25da29fc56912b5) (w 0x15a406848cd8ad2 0x3461af80d0946f 0x37c06b84ab0a35 0x28dc06889768957)) (q (w 0x28de39986f081a3 0x2ab2524c1630335 0x14ea535c3a9022a 0x2c541944a7781f6) (w 0x2b1e3428712956b 0x1c02565c56913a9 0x1c52586c389070e 0x1812589c68b074e))))))))) (q (q (q (q (q (q (q (q (w 0x20ee41e84f71076 0x20be23f8a5f105d 0x2f21e4c37d0791 0xbbc1ff4a5f85a2) (w 0xf2c14283d0962b 0x18b4257862a8797 0xe8c0f083fe87a3 0x29ae2d78a6a9657)) (q (w 0xfac09f816b0399 0x1bc425486ea9663 0x9a440181549667 0x15e25a3c0790ca2) (w 0x9a25a5c44f088e 0x2d7e3288b4f80f2 0x1b625a1c5af1685 0xa141f848819102))) (q (q (w 0x18443214b618506 0x2ac44214b678cb2 0x2ac6210853c9087 0x225a5c1c1431379) (w 0xa4a5cbc07900e6 0x26f25ccc3ad0772 0x1b0a5cdc11f024e 0x2e3c2334b9d89aa)) (q (w 0x2e8615681a0973f 0x218a5d1c6110c81 0x1104323486f90de 0x1884421871a974b) (w 0x210e43388448e37 0x1b6c400c86f1001 0x1dc27c884588d6 0x2e9e05a82da90df)))) (q (q (q (w 0x1c9a5d4c1610715 0x14c3214bab8d2e 0x2ebe3238672975b 0x11aa5d8c02f0c59) (w 0x1d840034bb389f2 0x2ed6154862e8ec3 0x72a5dbc07708d5 0x2c406f4bb9816a)) (q (w 0x2ef640084689777 0x227e17882ef113d 0xc4a3f8c7f30fe1 0xbcc4634bbf854a) (w 0x15c06b4bc1911a 0x10b43144bc380a2 0xebc1494bc58d32 0xa2c1e74bc78776))) (q (q (w 0x184431f43cf8506 0x2254179899a9793 0x1eb63f987ac912b 0x10a423f8afd0fed) (w 0x2f2e37a862e95fb 0x2a343944bcd8e4a 0xc4156823a979f 0x292e26e8a4a97a3)) (q (w 0x297a054c0330151 0x8345e84a5f80ae 0xc86108832097a3 0x1b12386c6810e19) (w 0x19f436046c58cfa 0x116620a84588d83 0x115a309c4190c25 0x105c2984457882a))))) (q (q (q (q (w 0x10f6209843c8a63 0x95a21fc413087d 0x83c12c4257841e 0x1b0e33e86c284b3) (w 0x1aaa354c67b0d51 0x19ec35646ab8cf6 0x8ee106823a8d5b 0x8f211bc20d046d)) (q (w 0x83411c423d841a 0xe1e1c38b7c8473 0x1a525bec67d1739 0x19dc34946958cee) (w 0x1a4633b86908d27 0x10aa121c20b0485 0x103c214442b881e 0x110e20884428853))) (q (q (w 0x89235bc6790d6d 0xbcc43742258412 0x1d763ae800690df 0x1a3a9c753000d) (w 0x1f1414040078eb6 0x1f163e382808eb7 0x11fa140c7cb0501 0x202c23f47c79012)) (q (w 0x2026407847e8f97 0x11fa405c81108fd 0x20942c2447f9026 0x1eae44187aa8b0b) (w 0x1e022c2c8830b09 0x20f43c1478190ce 0x1e6e41e879a8f07 0x1e123d4c7f30f51)))) (q (q (q (w 0x21c43ad47858fe6 0x1f1e43887c68eb7 0x1f123a9c8730ea5 0x21cc3e547c590e6) (w 0x1ece43687b28f97 0x212a3f9c86d0fed 0x216400347f790da 0xa0642c8280800f)) (q (w 0x1dca404c8591011 0x20c43bb47739062 0x1e8641887a08eef 0x20aa3fdc8310ff5) (w 0x20c43ae480f9062 0x202e418880a8ebb 0x1eda3d1c7e50f45 0x1f943bc47b78fca))) (q (q (w 0x1226244801a8ef3 0x6a20bc4170035 0x103400d44138826 0x105620a801a881b) (w 0x6a20cc4190035 0x123c00d44838906 0x1f9649b801a891f 0x6a408c9b10035)) (q (w 0x269c00d48139346 0x20ae4c4801a904b 0x6a418c9b90035 0x25c400d483d9356) (w 0x21664da801a9097 0x6a433c8b50035 0x255400d486d935a 0x6600c84908037)))))) (q (q (q (q (q (w 0x1242438c9110921 0x54248400f801e 0x12464938870802b 0xe1a309c2130c25) (w 0x243c20643878422 0x10661098418881b 0x20423f2c9010fc9 0x245440948119246)) (q (w 0x209648c88249027 0x20c2415c90d1055 0x247441e48319252 0x212e484884a907b) (w 0x219a42cc92510b1 0x248443648679152 0x6e482801a90db 0xcb2437c65110dd))) (q (q (w 0x8743104871843a 0x220e3c88aba90e7 0x3c00a80191379 0x18ec3f448b59442) (w 0x1a1455b8714921f 0xacc3944911843a 0xe8c46849278d52 0x249c3924937873a)) (q (w 0x9ac57886da924f 0x2556179807309f6 0x1ca24b8c5970c01 0x7ac58c49898df2) (w 0x11245b689d09347 0xe341ff49a78882 0x26b65e881a09357 0x14e24d8c8410c39)))) (q (q (q (w 0x13d423549b58216 0x2ade0858a749373 0x9bc29c4af18b4a 0x42c5e9c155173b) (w 0x121c2354bd58b4a 0x2f5e4708154890f 0x1cb439482a91519 0xc2417f829297b3)) (q (w 0x13a4278847e97b7 0x2f7e37c872a97bb 0x27c050833b0d52 0x5525f0c1a117a2) (w 0x17643004be3820e 0x1026204874c8bb3 0x2f9636c872f0c05 0x1b4a5f3c2f107fd))) (q (q (w 0x9925f4c6770cf2 0xe2a104c20b0412 0xa4c0af83190e0e 0x2dc05a89bd116a) (w 0x264050809f0162 0x288449680e101be 0x17c429583488417 0x143445a43498e0e)) (q (w 0x1e410589d10a06 0x1e744354beb80c6 0x14b40a080f897db 0x47c0af831917df) (w 0x22404189bc8633 0x138427a820b13a2 0x28845ed88a08417 0xc641054bf1925a))))) (q (q (q (q (w 0x2fce43586d28417 0x2f9641f886b17c9 0x1e3609b80070f19 0x43c0808bf5808e) (w 0x1e740aa815304d2 0x14ea5fbc7c30412 0x1a525fcc5a50216 0x11fa34ac80b10a6)) (q (w 0x181430185a10bb6 0xd344c24bfb97ba 0x2ffe3268a0c97fb 0x1802600c5990a6d) (w 0x30162cc8c038bae 0x181436d8597153d 0x17662cc85d8980f 0x30260808133029d))) (q (q (w 0x1804605cb691069 0x303e35786d8981b 0x304607d82150675 0x25bc29e861f062a) (w 0x29da609c40f135e 0x2efc5ec833b0b2e 0x30561668bbe94ef 0x2f3a60bc7090e51)) (q (w 0x285c30082510b2e 0x2fcc510892d0e5e 0x2fec3e782950d0e 0x287c495883f180a) (w 0x30145fd46879376 0xeac531822a979f 0x2f3c07d87df106a 0x86419d87cf0eb6)))) (q (q (q (w 0x1f0c1ff8265042a 0xd2c11f86870fe2 0xf5c1ed88fd0292 0x1c3c19183d307ba) (w 0x7ac4dd8a1f1256 0x8ae4c2831513e6 0xd2c10582c714ed 0x1b1c12d814903e2)) (q (w 0x228418a8a21125a 0x9545cd420b89f6 0x269c10a86470676 0x1b4c3578a170c3a) (w 0x1cb439486830dea 0x99618a81eb12e2 0xaa445a80b701b9 0x7c439487270b9a))) (q (q (w 0x112450b4687813e 0xa4c34386f70aaa 0xd2410583eb07da 0x17542ef88fd0292) (w 0x22845fc88e304ca 0x138427a84fb13a2 0x2b643a58a69180e 0x1fb43f78a631082)) (q (w 0x8ac1fe87e90fd6 0x24b436385f70e9a 0x26144ce81eb1442 0xa043f0420b93e6) (w 0x3044135422b8756 0x9965778ab302aa 0x278c5fe820b1419 0xad4054420b97fe))))))) (q (q (q (q (q (q (w 0x1cac0d0854917c2 0xcea054c5cb0256 0x172c09581a117a2 0x1a1c37c80a88d0f) (w 0x1e00387868153 0x2fd2343c59d1805 0x54c13480fd020e 0x1e1e3e1879d02aa)) (q (w 0xcec3f0c039087d 0x152437c8559095e 0x172c09587290e5a 0x2a447149718a4a) (w 0x27424d3c1cf03c6 0x2e6e27a8a778ab2 0x14944b884090151 0x17cc2f888b48153))) (q (q (w 0xd3456a899c8813 0x177c301883f0fe2 0x20fc4358c0692e3 0x15644e880790f0e) (w 0x238c4b88bfd0e9a 0x2ffc2fb8b9b0152 0x14944d389bb1256 0x27cc4c2825b0d8e)) (q (w 0x3f43ae40a98416 0x5400c882a8417 0x186436d482b801e 0x1e427a846b04d6) (w 0x269e2ac89e292e3 0x2ffc4b889d117f2 0x2bbc56c874b141a 0x1fa43f587ed14c6)))) (q (q (q (w 0x27cc4ce88e307fe 0xe341db83c31636 0x108423540a98152 0x224070497180f2) (w 0x20c5dd4ad58132 0x2eee2cb853a9737 0x3825e7c6830da1 0x264044800f0a06)) (q (w 0x2fce04f80d697c3 0x54a5fac4f10c09 0x26725fcc067026a 0x300e1788bfb97fa) (w 0x168c30240a98152 0x12c4019843e980f 0x306609581a10a92 0x306e56a8b9b1379))) (q (q (w 0x28aa5fdc1eb17f5 0x1cbc1fe4ac7958e 0x18045fe899d183b 0x1fc43a58a690da6) (w 0x2b1c43f887b10fa 0x2b1e515868517f6 0x307e0a081471379 0x2b1a5c1c14b1705)) (q (w 0x300c0548a0d17fe 0x1e427a8844958f 0x15242ac841b13a2 0x278c47185250256) (w 0x2b1c2cb85a30b56 0x27cc51586851806 0x2a65ff80a9141a 0xdc2422c0fb02a9))))) (q (q (q (q (w 0x99a1b8c33b062a 0x1e740338153008e 0x213c3494ac78f86 0x19dc14e84990f8e) (w 0xbe43ad87d0909f 0x1d6e3e3881685f3 0xfb45d344fd89fa 0x205e01381548fa3)) (q (w 0x2e9e208840f1679 0x1c72601c6770e25 0x109c5604c218532 0x30961c987169847) (w 0xdc2003c0070231 0x43c0aa4119842a 0x1bc40b4c2780de 0x30a60ae81b4902f))) (q (q (w 0x2fe40a981330ea5 0x40407e85b29857 0x2dfc4048b451052 0x30b64c4833a81fb) (w 0x1522617c4490c7d 0xdd40da4c318a4a 0x2d143e483d507f6 0xe341fd4c3397f2)) (q (w 0x30de619878c986b 0x1c5261cc07908d1 0xfea14cc68f0532 0x3940034c3b87ae) (w 0x30fe01c8412987b 0x55240bc8170c3d 0xf541fd4c4180f2 0xafc6144c438726)))) (q (q (q (w 0x30a6128834a857f 0xf0c0f885591831 0x3ec19d4c198a4a 0x2b1c6088154988b) (w 0x3062563c79d00ce 0x40429d4c118b96 0x31262ef8600988f 0x3c00c80151021)) (q (w 0xa7614e8c209897 0x9aa610c41b1861 0x30f210fc21f00de 0x9a40a98155008e) (w 0x200c1354c4d8412 0x3082628c155189f 0x3ec08c4c5381f6 0x5da08cc15504d6))) (q (q (w 0x4ac2a44c5583e6 0x26b41b84c578a4a 0x30fe1068c3e935b 0xd2a62cc21f1899) (w 0x1f0c08c4c5b8292 0x46612d814d0f3a 0xff2415c9991055 0x1e2c09b4c5d87b2)) (q (w 0xff461282c30f92 0x11c60182090fe2 0x55407287c304d2 0x372104c79d02a6) (w 0x137a3c5c0b70a12 0x2dc28486b9089e 0x6420a4c038be6 0x126624c871298bf)))))) (q (q (q (q (q (w 0x17645fc8c0915c9 0x214c3484ae5984e 0x217435b48539016 0x2fe4604881c98c3) (w 0x1fc43ce8c43184e 0x1e9a631c2e705be 0x176461284990976 0x20fc43f86050c02)) (q (w 0x168c17382df18c6 0xf641d0881c8933 0x310c6138bf91812 0x1fc43ce83fd07fe) (w 0x20762d18601107e 0x11fa621ca3102a5 0x39461e87610d0e 0x30ee1c98c3a98c7))) (q (q (w 0x319616f82e70f99 0xff41d083db0f4d 0x1aec128864098cf 0x3c00a883c98d3) (w 0x205a4f7c9ef0032 0x2b1c1b88007042a 0x210412d8323029a 0x54c0aa80e50ffe)) (q (w 0x36a003c8070f3a 0x5dc008808f017e 0x120424288a103e2 0x13dc1418285054a) (w 0x67c11d843f09c2 0x1c5e8803908d6 0x96c0a689ad06e2 0xc5450689bb1256)))) (q (q (q (w 0x1e462b841b130a 0x238c095855913a2 0x278c4f985970b56 0x2b6c23540078b46) (w 0x2bbc62c48178c06 0x2b6e1ff87eb1566 0x1e9c40387f11875 0x169c2fc85db08d6)) (q (w 0x1adc3984c598b36 0x31b63f38a5118d7 0x1e9c42d83d71876 0x316440b84e31016) (w 0x2e0415c8adb05ce 0x274403c8007071a 0x238c62b841b0ab2 0x16ac2d3859b13c6))) (q (q (w 0x2a419185970b46 0x288450f892b125a 0x26744f98a0d1376 0x216e0f88c1a800f) (w 0x316647e8adb8632 0x71c186830316e5 0x228428b81f11836 0x82418c814900e6)) (q (w 0x27cc510892d11fa 0xf4c1d08835147e 0xffc1d188e307fa 0x2dca637c83f0fe2) (w 0x7c460d81c7061a 0x54a5b9ca21125a 0x30ec3d34c718f1a 0x20d43f88c2318e7))))) (q (q (q (q (w 0xd943894c75907e 0x181427e868d092a 0x27442ac89e318ea 0x1a364dd8a1f1256) (w 0x20fc20f87f118e5 0x175c2ed8605090e 0x30945618c3a883f 0x1e4276841e98e7)) (q (w 0xb7c173868d0f4e 0x26ec50f892b05de 0x107e2eb85db18e6 0x31d61fe8ac904d1) (w 0xe843d383db0482 0x4040878717168a 0x1cc5fb8bd710fe 0x9066398b7f09fa))) (q (q (w 0xff41d083db0d19 0x13cc61187e907fe 0x156430289e30482 0x287c49589d118de) (w 0x176c2ea8a271376 0x26142ef841f0bae 0x1e1c626424193e6 0x1094210879d0f86)) (q (w 0x1e43028487107e 0x9941c687168d1b 0x1e1e3f487eb147e 0x1e1c626cc6707fd) (w 0x90403c868d09da 0x176c2eb85df083e 0x26ec50f892b0646 0x31cc4c2831513e6)))) (q (q (q (w 0x145c61c89d08483 0x1adc37784bd0986 0x1f3c398885d0d5e 0xbbc16f83f51142) (w 0x289c50f892b05ba 0x49c0cb43f58742 0x36405881c1137a 0x145c0f884090142)) (q (w 0x1cc4e888a118de 0x82418c806300f2 0xfd41fe83dd11fa 0x2b6447187130d06) (w 0xe843f88a3f14a2 0x20cc41b838d0746 0x180458e883f106a 0x1c3a48c730482))) (q (q (w 0x289c4f985f7130a 0x2674506870f0152 0x8262d189a6800f 0xdc43f4838d15e9) (w 0x3194016802b189a 0x142c217880b08f2 0x95445a89bd0926 0x14ac31f86430d72)) (q (w 0x5242aa86fb0a5a 0x176c2eb85df11fa 0x24ac12d85d518e6 0x11244ce89bb143e) (w 0x145c45042418412 0xfd616e82ef0de6 0x11e420484ad0341 0x145c04c8b7303e2)))))))) (q (q (q (q (q (q (w 0x18c03981271142 0x94412a8263137a 0x52418c834b047e 0xff41e983dd11fa) (w 0x1a0c30b88e307ea 0x1d24389838d0746 0x1fc43e18a3f0e2e 0x904300883f106a)) (q (w 0x17dc0a68985062a 0x1124324899d0e1e 0x193c4e88209142e 0x289c4f98007141a) (w 0x1fc41fd40078152 0x201c1eb83910413 0x11042d484690f4e 0x149460c855511c6))) (q (q (w 0x165c4dd8a1f1256 0x14f407d89ac8483 0x1ffc1e181f114c6 0x1694210897111c6) (w 0xb9c450824113c6 0x96c0a682ef05be 0x1e4506864f133a 0x462120c59713a2)) (q (w 0x155208cc7f11356 0x25c422089e30a4a 0x90408c880708d2 0x1e4506864f0bf2) (w 0x176c4ce85d513a2 0x9062ef88fd0bae 0x285a1facadd0c09 0x171c2dc88b5089e)))) (q (q (q (w 0x119c07d841b1862 0x1fac5598ad902aa 0x3044471839107f6 0xfd427687a707ae) (w 0x24ac29285550882 0x283432789bb143e 0x228417382df00f2 0xe7c3e6441f85de)) (q (w 0xff41ff83d707b6 0x9a40238c62873f 0x2acc577815302aa 0x1094471839f0fd6) (w 0x228440584671822 0x13dc2768807107e 0x155434681190882 0x15f42998525083e))) (q (q (w 0x177c47e81490482 0x5342ea85db0bae 0x287c49583230bee 0x1c515899d1376) (w 0x274403c8a0d0c9e 0xfea120c9f3130a 0xf5c2d9839118da 0x1f1c3d38857104e)) (q (w 0x8fc13343918f96 0x201c5b087c30696 0x85401c84670476 0x4ac62b833b0836) (w 0x16744718c110786 0x2b7c24b84e30722 0x24ac12d85550882 0x193c51589bb143e))))) (q (q (q (q (w 0xb7c2cb8315141a 0x267417788a105ce 0x8aa20fc5250a66 0x6cc1fd817f06ea) (w 0x2acc1ee87ab0fd6 0x5240a988fd0f26 0x5fe50f892b0262 0x106c3ce88451861)) (q (w 0xdd63018817107e 0x17d419d84810fc1 0x30441e1812b18ae 0xe442bf859d11c6) (w 0x107c1ba849709c6 0x287c49585f70a66 0x28343278a2b1376 0xbbc4508597062a))) (q (q (w 0x1e416f82e702fe 0x5fe191899d13a2 0x2b1c0aa8c2701f9 0x212430d43918f3a) (w 0xf0c271884f0722 0x166421088e3102e 0x5fc4f185a10b4a 0x28ac4dd8a1f1256)) (q (w 0x274403c8a0d0c9e 0x11c07e417f862a 0x54c0aa821f04d2 0xe7c3f58ab315de) (w 0x1f1c40588270b66 0x2e4210fc0790c9e 0xf0c47e826507ba 0x87c2ce88e31822)))) (q (q (q (w 0x26ec50f892b0a66 0x1e4506864f1456 0x8641518620843f 0xff41ff83d70756) (w 0xf0c3ef82650fd6 0x166421088e30f8e 0x228410f89e30b4a 0x180c24b84f709c6)) (q (w 0x5fc08c883f1092 0x28ac4dd8a1f0646 0x274403c8a0d0c9e 0x2b20bfc99d062a) (w 0x1d4c61b877b098a 0x121c1fa84250092 0x3943d687f10c9e 0x20fc3ce815302aa))) (q (q (w 0x31aa10fc0790c02 0x1f2c3d3885707ae 0x67c0ab85848547 0xf0c2e5833b17a2) (w 0x2bb41288a1682af 0xf741a5878d158e 0x2884495892d07a6 0x261418a864f1376)) (q (w 0x54c0aa80e50262 0x1612072c0790f3a 0x41c07283fb02f6 0x1e43ce81550fe2) (w 0x55c59b89e281cb 0x13b415180e511c6 0xb9c07d821f09c6 0x29440aa82ef05be)))))) (q (q (q (q (q (w 0x20cc3ce811914c6 0x5fc300883f106a 0x96c4c283150482 0x27cc4dd8a1f1256) (w 0x1c515899d0152 0x274403c8a0d0c9e 0x2dcc1f5829281cb 0x7c460d830d0606)) (q (w 0x466510892d0a2e 0xf6c1508005012d 0xff41ff80cb0192 0x6c2002c7eb0efe) (w 0x3ec07e833b008e 0x2bbc0a98155184e 0xbbc00280979566 0xc6408c88a100e6))) (q (q (w 0x1f1c47187750786 0x24ac2fc85a10b4a 0x175418a89bb143e 0x278c0a485d70bb6) (w 0x28ac2ef88fd0ab2 0x52418c8118800b 0x39c24d81828197 0x53c302878d09fa)) (q (w 0x298c3ce87a9106a 0x238c085853b1046 0x19c03988a10196 0x26ec50f892b00de) (w 0x261422d8a2713e6 0xbbc064411991fa 0x238c02280cb1142 0x309c623810b0f1a)))) (q (q (q (w 0x1e14531815302aa 0x181441f88350f3a 0x26144f989bb1256 0x2f54471415791fa) (w 0x228427e80cb084e 0x116c51389bb143e 0x1e6c022815282f7 0x9ac15087c1018e)) (q (w 0xf5c1ed82150456 0xff41ff833b168a 0x1dfc07d8101021e 0xc8c1328bd70fd6) (w 0x173425b417f85de 0x26f434e842f014a 0x190c35c8255116a 0x11242aa86fb0c7e))) (q (q (w 0xd240bf8649142e 0x24ac47183c30632 0x52418a89bb143e 0x5fe515855913c6) (w 0xe7c0d8cae102a9 0x2dfc405817f0216 0x13840bd82ef09e6 0x278c002811902ae)) (q (w 0x175c2ef88fd0ab2 0x287c49585d50bb6 0x261451389f31376 0x30cc2638730800b) (w 0x1e743f883dd1812 0x20cc528883f0f5a 0xb7462c82e705be 0x238c4dd8a1f1256))))) (q (q (q (w 0x55e546872a8233 0x2fac34e817b8606 0xd240f882950812 0xf6c47e822b0196) (w 0xffc1e983dd07ae 0x20fc3f8811907fa 0x287c495892d0646 0x1bc2ac89e31442)) (q (w 0xf0c03988a10a2e 0x30ca0bfca2b11c6 0x1cc444587f10f5a 0xb9c16f806f1812) (w 0x2944398421f87ba 0xf7410f87930483 0x287c49582dd18b2 0x87e03988a11376))) (q (q (w 0x9961fe8a7b0e61 0x2fac34e830d02f5 0x32c1a481f10812 0x24b41e983dd11fa) (w 0xf0c03988a11442 0x12fc10f826482f7 0x145c0bf8603097a 0x238c0bd80731142)) (w 0x165c2ac89e30b4a 0x21f9456 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2765566021717100404828725806540655131583840281),(3,5030602140398646024404438050144281),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,810728206269186100),(75,1418844541163331058340842647726211698705748254893664264214305812193288),(84,74961813346618281858244633),(87,1724931989905735712),(101,41210956479757236734518694409124683921),(104,1121523314164293729),(105,66497856775239681491239059),(114,5030602142816903744204897142439961),(126,1382790497486574173689316830798016512346079236),(140,145228232271541267979977824381585187667418585621424758459616927748),(171,626468995135826804000127549602),(189,189339732056213750040574794199257495531801546061979657),(191,145228232430929784975127018572283999078226917345262154190164271113),(214,136903493419072),(215,3350807),(216,1445673074249859080),(260,1950094376940568608),(261,1002751380351690879196421210116),(271,12455247329609031744778997070154081300373287814579880523407369),(274,10773348923201055662084),(277,2515281252579394438835855339831324),(283,810742502202318980),(284,1026919682631073957),(285,1026915284316102788),(286,1026919682362613892),(288,227056533880894),(289,161631296610310),(299,819750800968704134),(300,1035923583082487942),(306,4058707070319363227680),(311,2793753),(320,14794766160564486242338),(326,14351864145614343290884),(332,1711436584655921197),(334,1711436584051941421),(337,4259594797033907313970616283948568337359142946),(351,3189390417520020448685580660267959151621275666),(380,2271892338242268744948661323317264),(396,968373436358566035),(400,837769598330101906),(403,1445708812874547232),(409,30527332484806378459922440),(410,30528513130475239671799816),(419,13134550210372348321833),(420,1139531116677685405),(434,209463139803204),(440,614076294861681134167680811156),(442,299484210213223333887750577621363996172296),(448,186930197864468),(449,66497856775238581375606917),(451,100067639189659),(456,1459284461164057018032843293014923955947161699116604148982500240334856),(474,9335106447525364908189),(484,9298023808193998979227),(485,1135012671898681500),(487,1135011022027219100),(488,1044961022799618212),(506,257520848017045989606123896840),(516,1117015317564457119),(518,80273342496835),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(532,11953940561512800755716),(533,11953940565911115702276),(536,8560320698775009566884),(542,954875284611965060),(543,1026932878649892996),(545,179225630400518),(555,963883583378350214),(556,1035941177416278150),(575,15053020595190753755202),(577,923326993851793540),(579,257520848017045989605989679112),(580,932334193106534532),(583,986377388634980484),(584,119860593524899),(588,1393940870750352041390638252023289298980954137),(597,4868332964281059952614886513688712),(612,9224227824150620070042),(638,2271892346101135253292025345753104),(664,981902380739747986),(671,136901278507060),(672,62870636653085369849487502),(677,16711598164),(706,1860038329325281306),(744,89464680070542517336350758),(748,12986944727088862855199),(777,128658297356515),(797,229252201357332),(835,1585320401255530525),(840,13429734148748914294828),(841,13429788193594314162220),(842,2515288693821595319438654726225964),(852,1080994217999302828),(853,1135039063399170220),(854,1135037413527748780),(864,131957436235982),(865,131957436039342),(866,131407076245678),(902,138555311210682),(909,309517654655852345188548050980),(933,3481969),(935,3481897),(936,16711860288),(937,14499438098204019703812),(938,8560320698775009263749),(939,1589788262325714952),(940,1481701871268839432),(941,12433582936723997425730),(942,14942159955973048942596),(943,3318039),(944,15089733908562725355524),(945,7748447747163028619411),(946,72845455256526777146785932),(947,138555176951932),(948,1445673074249875464),(949,10330505466592283009046),(950,3547445),(951,8744621485983115149468),(953,3318025),(955,3318029),(956,3350797),(960,3481873),(961,3514641),(964,136903426220116),(965,72845418376549429549342860),(966,19948530537359028045004804),(967,3514653),(968,3416373),(971,10330505461644010881029),(973,3514649),(974,3547417),(976,3318043),(977,3350811),(979,2150158270771006118241827568320546),(980,3547421),(981,3383583),(982,3547423),(985,3252519),(987,3350823),(988,136903560601684),(990,544750442628953971534915158044),(991,169335864131637),(993,3547433),(994,14499618255385133416482),(995,14352044320389790793794),(996,14610298719827390726178),(997,14499618272979467206722),(998,14905446625006743552034),(999,15089914065743839068194),(1000,71937838568131166416920721),(1002,89464237222577360865640473),(1003,117658348167263),(1006,3023201),(1010,756685010740740136),(1016,3547457),(1017,3252549),(1019,3252585),(1021,3318087),(1024,3023177),(1025,2433305),(1026,756683907134595081),(1028,14794766178158820032578),(1029,14942340130748496445506),(1030,10330415389651463372805),(1031,3318109),(1032,1026900988382969956),(1033,900800198816596040),(1034,1126024165952250003),(1035,257520848090832965900827885576),(1037,16711852214),(1038,11419163613188379689935629776353675937587967287321),(1040,75868175800576053846638739),(1042,954843394345042004),(1045,981897982156210240),(1047,12950091770787864870978),(1048,1080944183911415920),(1053,15827743314989084311569),(1054,117657543164036),(1056,3416421),(1057,3481957),(1061,100065357119620),(1065,2271899778577775274351287710793772),(1068,126453636186244),(1069,614081131044552415654418989201),(1074,1265564827779727392),(1075,684627416702812184),(1078,1008886589873487968),(1079,4169450589554852831249),(1080,1387164214124421140),(1081,107598382910851808959569961),(1082,64383048328718116948459667),(1083,37782916774054981492047897),(1088,14130714927699528908848),(1089,1878056573977665577),(1098,8855301925678172479529),(1100,89464237222577360865640456),(1103,1080943079768596521),(1114,136354073264332),(1126,16711598233),(1136,154487558414356),(1142,3481929),(1143,711649014467035166),(1159,176475643224084),(1160,4612194980714644938793),(1171,77380587633869427754893516),(1179,810733703222796349),(1194,279807093712985176152765308945),(1208,812120101569144593535388164121),(1220,1153060607593250995),(1233,106389641527147772022104089),(1240,1878060425221546020),(1242,12544200348022021005337),(1244,99136086640987943144554504),(1246,136349240836228),(1271,119861130412236),(1302,626473226892776360596723966005),(1303,136902620913736),(1304,2892057),(1305,29319919527889374464344072),(1306,6383316631413488566420),(1307,76473745654672370307825840),(1308,279803768023161506162335227924),(1309,29319845686869884097691656),(1310,1387155418501259289),(1311,3416445),(1312,3121505),(1313,4612172460519766851664),(1314,4612172460519766851616),(1315,7564052382712138514580),(1316,66499000599473590939918484),(1317,131401304367238),(1318,1071984270166614182),(1319,544759509646406076895413289100),(1320,3383679),(1321,56826191963905616159858828),(1322,981885336094474395),(1323,8744567407048492089396),(1324,8633945526239057166495),(1325,227799103071321209012989624332),(1326,176475173322772),(1327,113260906021007),(1328,3449141),(1329,3416405),(1330,8560329705973257527465),(1331,8560329705974398525606),(1332,3514721),(1333,68725181423645),(1334,1445708813008764960),(1335,2629941),(1336,3449173),(1337,382843355278901268),(1338,29319845709414273399390228),(1339,136353871994952),(1340,29319919473864323226796064),(1342,67101249760377172994998414),(1343,1441256888481480736),(1344,9224371956933029240979),(1345,9445872508951536042172),(1346,7933005284632488460420),(1347,1153060609605738557),(1348,229253879201812),(1349,9445872513898734067869),(1351,29319919473864323361013792),(1352,1384601),(1353,9445872508949925167261),(1354,2793781),(1355,1646745),(1356,1253448),(1357,279804976653788186213557207060),(1358,3514709),(1359,1153060607593250925),(1360,9335052421375286984858),(1361,1387155418031349785),(1362,127007486173256),(1363,16711860405),(1364,3121461),(1365,209460992057364),(1366,563000534983155732),(1367,1950076232515354632),(1368,1531279404348022804),(1369,3449113),(1370,2398355985748044578848),(1371,240188176051521727687804821529),(1372,563003283292323869),(1373,1387164214594281513),(1374,563000536661000252),(1375,229251731456020),(1376,229254349103172),(1377,3121473),(1378,4612100385331395133472),(1379,8782748878546405443401636015972359),(1380,2629929),(1381,136903425990740),(1382,1017933926403367090),(1383,1139534965237235890),(1384,5829855727766254919704),(1385,9335097462319832735940),(1386,62871559003799854209179781),(1387,1441205211434975263),(1388,3449161),(1389,5030569958794066004983773515718801),(1391,257520848090832965900962103304),(1392,2629913),(1393,5608458756888971116553),(1394,32156158269903500675845639862292422335080144560153),(1395,136902151143476),(1396,9335097462319832735908),(1397,623994323983129723818510745796),(1398,9335106447525834768546),(1399,3449129),(1400,29319587432472643843104793),(1401,13134536684180303421481),(1402,229256563753020),(1403,194072191664188),(1404,4612122918174146920480),(1405,5111761502069798697521240633606277),(1406,2150183033198643116711202311913476),(1407,180875367579668),(1408,89464348029142593159110694),(1409,2924841),(1410,1445673074249875476),(1411,1126024165750956215),(1412,1715926989540073545),(1413,1531277205324603421),(1414,124258908332187),(1415,7379454324941129851014),(1416,180875837481028),(1417,1711436585461260333),(1418,11806208974137992675345),(1419,2398355985748044546068),(1420,12987016787981905764384),(1421,864776896871931929),(1422,4612122919274463854624),(1423,9445818464106941382829),(1424,176480005750844),(1425,4612172442924828983328),(1426,37782916796561984512720921),(1427,3514697),(1428,2695465),(1429,11806479192864883712025),(1430,136902621012040),(1431,1017933926738911410),(1432,8191196642473344655502),(1433,9445818464106941358256),(1434,12987016787982039646225),(1435,1531279404817883209),(1436,810733700538114069),(1437,1711436584052170821),(1438,99135643779503741924089881),(1439,574473397570256365454703108116),(1440,563009333223923732),(1441,562996686692261908),(1442,14647012050793696116740),(1443,279796513545776008663348224020),(1444,136905305366640),(1445,8523404684932469547160),(1446,99136086627470547662479430),(1447,89464347903039054343880729),(1448,19647332181193240051105812),(1449,8412616116498780954676),(1450,9445602263833211363488),(1451,1387155418031357977),(1452,563000535318700052),(1453,67102393593621030745907350),(1454,4612100396326712680473),(1455,89464679944432381115809817),(1456,105565935476894),(1457,70730683680981960566825122),(1458,1026930678417760325),(1459,1121523316177813670),(1460,229254349103124),(1461,99136086609449551411879944),(1462,99136086609449551411879961),(1463,66497856896837421320347788),(1464,1531274456545533977),(1466,9335097462319832473764),(1467,475423382946137693177195593753),(1468,99136086640987943144570948),(1469,8855464037675323433001),(1470,131957435981998),(1471,14610298737421724516418),(1472,8633927506343123763357),(1473,1117010917370028164),(1474,1130506872711053460),(1475,75566055071195379098968221),(1476,1261083214357930004),(1477,2531609),(1478,163281033789460),(1479,2924873),(1480,1891547581784653856),(1481,900799097895395409),(1482,1337624618223345684),(1483,900799093062967305),(1484,8633945525139679756445),(1485,62871559003799854343397511),(1486,1265562078530797588),(1487,13171443683126738976776),(1488,66497856833789775383339156),(1489,1071984270167023782),(1490,1071983720075149383),(1491,12101519016052501323801),(1492,75564874335441879278280861),(1493,9445872513900143747260),(1494,8560329705971109666951),(1495,5030631864864154715403134682071206),(1496,8560320698771720708229),(1497,99136086640974748669059080),(1498,8449626707038779580580),(1499,99135754491495030840434705),(1500,67102393539577835217404049),(1501,186931808477204),(1502,13614165544744260255752),(1503,8855301943827497287845),(1504,8855121781692070961176),(1505,6494006103054195196039),(1506,8892375604550803497161),(1507,9335106449725394895010),(1508,1071984270167023814),(1509,1130533264211607716),(1510,77380587570812985120686244),(1511,13577871053491706593360),(1512,125355601207437),(1513,27808430103891370167140360),(1514,29319587378409656903999496),(1515,3394583733124747919368),(1516,633901773306272447823716139170),(1517,8633945523490613641361),(1518,123314603042287727034376258),(1519,1139540462862303411),(1520,4746623650774252489188737853563013),(1521,10330320812410021150725),(1522,1069614349934332331267163815968),(1523,11806425149670160670752),(1524,1657386792460812336),(1526,3023129),(1527,7932901679850289528979),(1528,1116998822943662096),(1529,53199119357155448965939336),(1530,12987016787981905797152),(1531,71946574852927107120253032021079826440),(1532,10330361346456337719303),(1533,1116992219900026905),(1534,16644579509),(1535,1117018059497611305),(1536,1531277205727518788),(1537,8892371093253319286929),(1538,1585320401255964704),(1539,12987070831176964505632),(1540,10330559504839942021139),(1541,194069977014292),(1542,3579091739247865233428),(1543,13577880060690558484528),(1545,881516075078420073062309994563),(1546,8855513621256522236069),(1547,1153060607593251003),(1550,11806416158963915948064),(1551,1117010915759415428),(1552,990910129816895557),(1553,1878056576125411405),(1554,1711436584052072507),(1555,10330559509787811454981),(1556,8523251546600273993878),(1557,65304004531043492653962202546790531076),(1558,77380587498732848476881044),(1559,8781695141208057897161),(1560,990910129817288852),(1561,131654728310941381071700067406979268288593133807826672279842045956),(1562,1441255788969967648),(1564,99135754491495030974652441),(1565,1441220604597854240),(1566,1703885830509216145508482672541700),(1567,108312969494662),(1568,10330505466592283009044),(1569,1589788262325731336),(1570,846776247694688277),(1571,1531274456545304595),(1572,1585320401322639391),(1573,8634103167071704154212),(1575,10367538570177045364744),(1576,257506036793989633953746812936),(1577,990910129816248341),(1578,65893578449967793822720146),(1581,7932955736241568268447),(1582,11806208967541325561887),(1583,579421832443704368047410167940),(1584,1837530228068040750),(1586,122105418783587037975224354),(1588,8892375605650314944687),(1592,46524318575695491746761247664333963268),(1593,563000535318749216),(1594,257511175503540295367743766536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff416f82e70545 0x20fc41987f114a2 0x5ec10f84fd0c06 0x16642d085a511c6) (w 0x26ec50f892b0b2e 0x278c22d8a2b144e 0x22d210fc0730ab2 0x5fc1cfc5cd0b7a)) (q (w 0x5fe4718a2b0972 0x2b40f88c3311f9 0xb7416f82e701c2 0x2d143be88a1143e) (w 0x32a1d5c92b1376 0x5ec47e85cd0812 0x2f441d583fd07ba 0x238c1e1833b02fe))) (q (q (w 0x303407d81010216 0x20fc3f8879d0f5a 0x228428b821f0c02 0x18c037806700e6) (w 0x289c00283151456 0x2a44ce800704b6 0x3944c2855913c6 0x309a065ca0d13e6)) (q (w 0x228441f81190f3a 0x3024619411985de 0x1fc43ce87ad184e 0x23f41ee87311116) (w 0x180c25e84bf15b6 0xb9c45085170232 0x24ac16e82ef05be 0x46647189bb143e)))) (q (q (q (w 0x8ac11f821904c5 0xf5c1ed81310696 0xff41ff815307a6 0x5ee3f8879d0f86) (w 0x55a0bfc7090e55 0xc341818bd90dce 0x22841ee88fd15b6 0x138425e84eb04ca)) (q (w 0x4640bd883f0c06 0x165c2d288e30786 0x287c495892d0646 0x278c18a8a2b1442) (w 0x4640bd41578ab2 0x20fc3ce81550216 0x24ac19181570c02 0x15644f18315143e))) (q (q (w 0x13f405782a28233 0x55e17782df05ce 0x3f41508045018d 0x54c0aa8c2707fe) (w 0x1d3c3c1879b0fda 0x8fc10c82630f82 0xf5c1ed834b0f9e 0x23f2063c47f07a6)) (q (w 0xff41ee80c70292 0x180c27e80970fd6 0xf0c0ab817b107e 0x16642d085a511c6) (w 0x26ec50f892b0646 0x2b204bc3151456 0x2fe46158c330ef6 0x228428b8adb11fa))))) (q (q (q (q (w 0xb7417782df05ce 0x311c08588e302f6 0x1eb45318155184e 0x20fc41a87f10f3a) (w 0x32c08c80970c02 0xc54002855913c6 0x287c4958323130a 0x289c0038a0d1376)) (q (w 0x116c4ce89f30152 0x23b4235400581ca 0x113c32340078f32 0x165fe8004812f) (w 0x2a618881f90815 0x2b62d2810b1819 0x31e280850b1169 0x12065c09901b9))) (q (q (w 0x126440e400597f6 0x1c2439340e58bbe 0x1e4517800481fb 0x55e56087e88233) (w 0xff20bdc6bb0c89 0x2b64233421f8362 0x2b943fc88370886 0x8ae5fc8c271856)) (q (w 0xff435782dd146d 0x2acc52887eb0e62 0x138432f822b0f26 0x177c40b84ed09c6) (w 0x30246138b448457 0x8ac4be42a197f2 0x2d941ee80e5130e 0x241c475855b12ea)))) (q (q (q (w 0x25ec327897f12de 0x1408c8a2f06a6 0x8ae20d846681cb 0x8641d0868f0e35) (w 0x56c2c288328757 0x1e9c3d085d7180a 0x40427184ed0f9a 0x168c5e984870756)) (q (w 0xe420adcbd50c9e 0x25c424388070b42 0x208c29b43ab8c9e 0x864310441f97ee) (w 0x1cb43d388490d06 0x8662cb85990722 0x20fc3ce8ac718e1 0x2f4c3008101021e))) (q (q (w 0xb7c20f42198432 0x56e2d18c7302b6 0x25bc4838733130e 0x56a20fc64f12fe) (w 0x176c1d5415b8c9e 0xa8a1d5c64f102e 0x8641c8827b1116 0xae41d585f909c6)) (q (w 0x1be4384869f0526 0x16642d08a8b0e5a 0xf0c32786c70b2e 0x3c601897c8433) (w 0x212c04c81a10b9a 0x7c41a48981007a 0x54c13785368723 0x224c1c8878d04df)))))) (q (q (q (q (q (w 0x3ec080810f09ee 0xf0c10c8bd3090e 0xc6420f815b130e 0x25d45b28bd511a6) (w 0x193c07281a30ab6 0x2604484896f12fe 0x28bc1a9897b120e 0x2c72072c0050232)) (q (w 0xd4c4b641198bbe 0x39600280e502b7 0x10fa10cc015187d 0xe8c5624391801e) (w 0x2c841fd43ab8b56 0x176c2eb880a883f 0x176c2eb8b7e884f 0x1ae455286448933))) (q (q (w 0x130e1e18c2c897f 0x121a262c2411065 0x1e451744c78b2e 0x16e62ad89c08a17) (w 0x54a30bc65116f5 0x156c3c446219006 0xffc1c68c128d1b 0x1fc45fb8a631082)) (q (w 0x1ade4b888070ffe 0x14373c3531305 0x1adc1a9897a8e37 0x1438d82f109ea) (w 0x13d454746b78c2e 0x177c1ee86e705e2 0x142c3468a2f0d6e 0x140ad800501ca)))) (q (q (q (w 0x142e20d881681cb 0x1e52346c5a30c01 0xa4a35bc1551512 0x180a185c30b0602) (w 0x190a373c1551462 0x39238dc5550df6 0x56a072c00506c2 0x2c44235415b83d6)) (q (w 0x1df62d18ac08ef7 0x14072836102b5 0x11142258c5e81cb 0x112e18180dc82b7) (w 0xffa3bfc1230829 0xb4c12b47839586 0x2e4212bc6430c7e 0x19fc30947859566))) (q (q (w 0xf742ef82648c27 0x1e2653486008f0f 0x396002856501c9 0x3723d0c0a10341) (w 0x35a3efc303016a 0x39455347e18162 0x133c3614005800a 0x200e3fe844281cb)) (q (w 0x138c23184c10c05 0x21161718c5c903b 0x10fa427c38d1889 0xa406e4857895e) (w 0xbac1ff402981be 0x269e2ee860290bb 0x115a4d5c39d0e29 0x154e02e84d30aa6))))) (q (q (q (q (w 0x180a4d6c3850e19 0x2f2517c1e909ee 0x17a40e381c505aa 0x1a5c39240bd8916) (w 0x2a360288bac94f7 0x962197c76d065d 0x18f602f82d30c7a 0x1b6a547c0b50385)) (q (w 0x1f743024aa589f6 0x1fd42144aa78db2 0x8c43154429851a 0x34432047f58d36) (w 0x18443154ac78c7e 0x1964308862895b7 0x2d9a572c68315bb 0x10844da4b1184aa))) (q (q (w 0x19643088ac6936b 0x2d9621085389643 0x6ee0dd81bd0331 0x6f61d0829d07fd) (w 0x244214ec6110e01 0x78c5ea4b73873a 0x2e465ce814e96f7 0x2eb608581e30b4a)) (q (w 0x2f5608585a50a71 0x2fae39c85190c1d 0xcaa223c4470c7d 0xabc11b4bf7822a) (w 0x2fee1de872c97f3 0x1caa608c3bd0e51 0x1db41954c138b96 0xd1e20783469833)))) (q (q (q (w 0x1bca60dc76d1091 0xbbc1fe4c2b8a26 0x30de0a385549867 0x18b2622c6970c55) (w 0x44429e4c4d887a 0x2e3c5794c57881e 0x316619b862a971f 0x317e34b869d087d)) (q (w 0x72a631c07502a5 0x1552055c3d30156 0x764300445188a2 0x31ae3418c1298cf) (w 0x1aaa636c69701f9 0x18443164c6f856a 0x31ce2f38aa098e3 0x1aaa63bc4490c89))) (q (q (w 0x2b643f54c798566 0x31f617886d898f7 0x382057c0af0e61 0x32062898c7f8142) (w 0x18a2641c1e507f5 0x1bec5fcc62d17f2 0x29fe53f834a990b 0x2a0a643c5691351)) (q (w 0x12142fa4c898e72 0x321e64389ba9917 0x8da646c7b30485 0x59c07c4c8f855a) (w 0x644124c918a5e 0x277e4ef8015001e 0x324e2e180a10331 0x291264ac2cd0d85))))))) (q (q (q (q (q (q (w 0xe411b4c978b46 0x326e31482ab1933 0x2a0c39286f50c56 0x235264ec7330d2e) (w 0x7ac56848d58786 0xef439d872c95a3 0xa4c1da817e993f 0x41408b876082ff)) (q (w 0x5400c88669943 0x1d8a433c8c5001e 0x31ca651c5290246 0xa4a639c5b50a56) (w 0xef43934ca586f2 0xe8c58e4ca78dea 0x13d41fa4ca98b56 0x1cc177821e87eb))) (q (q (w 0x32ae1a9892a843f 0x2e8a656c4210c3d 0x1cc0aa4ba384a2 0x32c61188b74995f) (w 0x32ce38086370aa9 0x30ba65ac4dd0d85 0x12bc21e4cb78c22 0x32ee27b86049973)) (q (w 0x5520bdc24702f5 0x32ac4834cbd83be 0x190426a84569957 0x12d415a86a8997f) (w 0x2fd62d08bf49983 0x16ca661c5c50e51 0xc6c5d44cc5892e 0x33261ae8906998f)))) (q (q (q (w 0x244c08881eb1881 0x15a42b2891f114e 0x32ac481891b0ac2 0x332447f87db0f36) (w 0x2a8c2b488a691ff 0x32ac481891b11fe 0x229c2ad8916914f 0xd6448348a79236)) (q (w 0x2ab2453c8a71216 0x1a144d548ff8b46 0x241e01c843c9207 0x242e34e850f0de5) (w 0x1ba2489c3bd1525 0x229c49549178d06 0x22ce64388b2914f 0x22ca48dc4b518dd))) (q (q (w 0x1cec489491f98ae 0x24ae5d388b29227 0x5ea549c2031925 0x76c422417b8cc6) (w 0x25c63278970908b 0xeaa34ac6770d29 0x7743c343ab83ca 0x87e0f3821e8f0f)) (q (w 0x2b2551c1e315e1 0x2404940ad83c6 0x120429040918122 0x16b461140938a46) (w 0x148e3348c9c8a43 0x2364a5808d1141 0x2bc62cc85a108fd 0x41e45381070415))))) (q (q (q (q (w 0x22da105c0190431 0x68210ccb9715c6 0x2e5e3968ae39982 0x10a25d3c2230659) (w 0xc343794429914e 0x2a541984c238d3e 0x165c62bc38d0a76 0x5da637c7250e4e)) (q (w 0x6840058c8783ea 0x324e5e8823b033e 0x327638385bd1515 0x241a655c4af0e59) (w 0x306c30f4cc9895a 0x28246254c1b865a 0x1a7c1e0872c9897 0x2c644d888349997))) (q (q (w 0x4b43bf49b18d0a 0x7340f781748eff 0x15744f94ccd8396 0x3346388853a999f) (w 0x183a669c5c50e55 0x1c5a66ac50f0b86 0x79c42e4cd78742 0xb541588ca490bb)) (q (w 0x71c53e81990336 0x2206440873094fb 0x1c92652c1fb0389 0x1802493c9270d4a) (w 0xa3266cc603092e 0x229c3a9428d914e 0x1d8645387608ea7 0x1d725a2c8a71689)))) (q (q (q (w 0x229c3e6475d914e 0x1f3e45387ce8f9b 0x1f123e4c8a70f91 0x229c14047c5914e) (w 0x1e36453878c8503 0x1e9a151c8a70545 0x229c63247a7914e 0xbe645382f898cb)) (q (w 0x30f2150c8a70541 0x229c6504c3d914e 0x328627187a6914f 0x232266dc39d0e2d) (w 0x15c445d4ccf999e 0x333e6678cdd8ab6 0x337e4ea85691171 0x338608d81251379))) (q (q (w 0x1d82671c8091051 0x40c0d981b5008a 0x6d2081c11302fa 0x574022c1b3008a) (w 0x40c6628105114e 0x11fc3e387a3104e 0x18043018cd9097a 0x29a43f387ab0cf2)) (q (w 0x196c65b41038fde 0x5763ae87cc8227 0x5f627e82eb0f4d 0x2ad20dacccf19bd) (w 0xd7449d42eb83ba 0x276c59089d9043a 0x24f23d1c55b12ea 0x2c844f4821d06ba)))))) (q (q (q (q (q (w 0x2ad43d1897713d6 0xf7439886af03ba 0xf7417547a38bbe 0x1d240178c5e85d7) (w 0x198c37882770dda 0x13d44508a27061e 0x333c2ac89d1145e 0x27cc2fb824b1862)) (q (w 0x15741b947ab89c2 0x180430185970f56 0x8541fd87ef14d2 0x285c4c289e305d6) (w 0xfcc07d87a313e6 0x1cc435781dd0646 0x77458b85df07ba 0x44458b42eb87ba))) (q (q (w 0x271c2bb88be8f47 0x15dc4e447ab9642 0x1b2430d87ab1182 0x9f415186cd09ea) (w 0x14d425e810304f6 0x18043018cd90b46 0x1fbc4208a690bb2 0x1abc1fd8b170fd2)) (q (w 0x1e8c45987310cf2 0xf740ee85df05d6 0x252c10e8ab484f7 0x1b263d188c91522) (w 0x1844125865d0c81 0x40c13e82a28d9b 0x33642d184bd09ea 0x29a42ec86010c06)))) (q (q (q (w 0x2c5c55a82170fde 0x2834366894b07f6 0x232454b89d10d92 0x22cc13d8a17130a) (w 0x1abc0ee82eb0f46 0x177c1ee87310cf2 0x27a410e893c8207 0x9f636286ec84f7)) (q (w 0xf7408182091115 0x5dc0cf410383ba 0x82600580350062 0xbae15782a50dd9) (w 0x1f4364c28d0ee1 0x1f343cf82be8d9b 0x1b6215fc75d168a 0x54436477189ea))) (q (q (w 0x1e7e4fe8019001e 0x219a3d5c76108fd 0x102a3e3c5cd0b7a 0x6e40d048278402) (w 0x12b465541b9833e 0x2a4637c872490db 0x68254bc10911b1 0x2d8a55ac2b50566)) (q (w 0x2e7c30d4b63841e 0x3dc2c88174973f 0xa0c14583c682eb 0x93422a864298bf) (w 0x2fde1cd8bf69957 0x2e9220ec41d0f55 0x8fc32347ab847e 0x32de10e826a974b))))) (q (q (q (q (w 0x55261bc455186d 0x1a043934cc583aa 0x4440a84ce58cf6 0x1a2e34587a699cf) (w 0x18a2674c0370879 0x115a675c62b1932 0xff2676c5610ae6 0x1f3a677c3dd03ae)) (q (w 0x31d2678c38f0732 0x1ea679c1eb00f2 0x7ac1fe407b8d92 0x33d603c826a8d93) (w 0xffa67bc09901b1 0x168c5ae4cf9864a 0x18fc67689fc99f7 0x12345098ac704aa))) (q (q (w 0x284a246c67d0cfe 0x19f433f848d0c82 0xd644c0448d9302 0x19fe1ae89808cfb) (w 0xcc267ec3531301 0x44431d4cff842a 0x287432f8a129a03 0x19945094a1d891a)) (q (w 0x34160d883fe9a07 0x19ec34085c50e49 0x2c2658487129a0f 0x34261ff8ac904d5) (w 0x27323abc7571631 0x1fbc5348b191a06 0xe3446281eb07fe 0x19ec392859719ca)))) (q (q (q (w 0xbc424687030d02 0x19f44cc867f128e 0x33f41e3467b943a 0xa1c33d89fd1a0e) (w 0x12343818ce50522 0x33f44b242878cfa 0x123432c8a0916e6 0x19fc4a38287144a)) (q (w 0xa1e50e867d1332 0x1162148c7f117c9 0xa1c50943c780b2 0xa1c1af8980850f) (w 0x9e0138c3c850f 0x14da0aec29902b9 0x3192246c4210b3e 0x1d6c27f467b8eba))) (q (q (w 0xc7409f887489ff 0x1274302467d8a52 0x1f4a33fc4ed08d6 0xbdc03880690ea6) (w 0x1c0e623878c8d03 0x12ec3adc6b10db1 0x231603c846a90eb 0x1e9c4a3c3970e29)) (q (w 0x26062d0860492cb 0x266630785150af5 0x1f3224bc4970db5 0x2fea4e6c3db07ae) (w 0x1bba4fec73d0b8a 0x13ac3d34a098a32 0x28762cb86049427 0x2d12512c76d17ed)))))))) (q (q (q (q (q (q (q (w 0xa1c5104c3d822e 0x1ce41e18cc2850f 0x1ce42e284c29443 0x202441485b08987) (w 0x339623e85b09013 0x2352347c68f0e29 0xaec12148d5876e 0x9a267ec26704d6)) (q (w 0x5840e14d0385e2 0x8741cd83309a0f 0xe6411083309a17 0x2f645aa834a8443) (w 0x2d56143873d0816 0x1f22347c3a10d1d 0x9543214c8d991a 0x343e3d88cfc9a1b))) (q (q (w 0x344610b83990661 0x1cc24c4c98916a9 0x2c40304b558d66 0xba417087c89a27) (w 0x16b42cf8b7e9a2b 0x34661cb83289a2f 0xf561ea83d90f91 0x90a672c47b19c9)) (q (w 0x33fc5e647b78f6e 0x2f3634b8a83071a 0x125e40484a3092d 0x125a647c031191d) (w 0x60224bc8750b02 0x195c3144181812a 0x33fe35282368b03 0x259c2c0c6110b01)))) (q (q (q (w 0x295e4af896114ae 0x2962149c2870525 0xa1c57d4a59850e 0xed614383b495f7) (w 0x2baa5c0c2871701 0xa1c5cc4aeb850e 0x2f1e1438bc69733 0x3a576c28715d9)) (q (w 0xa1c5ec400f850e 0x2f6e1438bda97b3 0x6200ac2870029 0xa1c5f04019850e) (w 0xe46143839097c3 0x56a185c2870615 0xa1c0bf415b850e 0x29f61438a7c82ff))) (q (q (w 0x2d8a105c2870415 0x3c00d4287850e 0x2d8e17886da8037 0x212a68dc2c31919) (w 0x1f4268ec00f0032 0x1f4612883030d76 0x3c00c801510b1 0x130425d84629a3f)) (q (w 0x6400a801a9a43 0x8a434d862a8037 0x4444574d238cda 0x4444744d25929e) (w 0x26401d4d27914a 0x1c761ce871c9a53 0x1f32638c65d18e1 0x2572695c38f0732))))) (q (q (q (q (w 0x22b2696c8bd0222 0x34be59c88a3022a 0x66c04f81610525 0x1e9a698c3b50342) (w 0xfac1494d3387b2 0x57c53e43eb87da 0x347600a8d1c94fb 0x29f269ac3e10525)) (q (w 0xf9469a41398272 0x1076211841c94fb 0x108e080810f0ec1 0x183a09cc0170271) (w 0xa4a69ac7390a0a 0x102a5adc3eb16b6 0x4fc4de4d378616 0x32fc3214d39828a))) (q (q (w 0x34ee5be8640997f 0x34f6471810b1191 0x330a69fc7dd0db1 0x8a45ba4cc38e6a) (w 0x350e35d86409a83 0x22d26a2c5b71169 0x32ea6a3c5070a22 0x17bc45a4cbb83da)) (q (w 0x352e2f78d349a93 0xa4a6a6c6bd0ddd 0x1fc44354d4f8d4a 0x18ac01b8cb89aa3) (w 0x1a243454cb98c5a 0x16dc2e180188d13 0x354e6a883fc8d17 0x355646883bd12a1)))) (q (q (q (w 0x54a3c2c78502a5 0x10f45754007800e 0x356647684689aaf 0x18c26a2c5c31a89) (w 0x350a6adc699085a 0x1bd43848293050e 0x306660c88229abb 0x53a6afc15f1379)) (q (w 0x1e9a6b0c3311716 0x167c3d34d638d62 0x135c45a4d658b5a 0x2b9620d8ae49acf) (w 0x35a60f484fb0c09 0xf526b5c50f0879 0xbd46824d6d968a 0xd2a6b7c1e700ea))) (q (q (w 0x6c41fd4d7187da 0x35ce55788228363 0x22d26bac1630331 0x6822e0c5b50b82) (w 0x350c1494d77871a 0xfac1a586fd0636 0x202627788089af3 0x1f7636887dd0c05)) (q (w 0x134e26984cb0c1d 0x2eda6bdc41b0ef5 0x19a45024d7d89ee 0x165c5ec4d7f8cbe) (w 0x360e5be8b109b03 0x28c46c2c1e9195d 0x2d9a59ac1e9166a 0x5426c3c441047e)))))) (q (q (q (q (q (w 0x103c20e4c4f989e 0x36263b68870883b 0xd845734d8b9046 0x2e165e88b8495cf) (w 0xa4a5e8cba90525 0xeec4364d8d8172 0x18ac01c8c99087a 0x184434b86570c52)) (q (w 0x18a467f862c9b1f 0x36463278a0c99ff 0x364e506864b144d 0x102a02dc05b0c85) (w 0x14043794d95978e 0x1c1c185842d0416 0x31b437a862b0c52 0x31c2280c6971756))) (q (q (w 0x17fa638c433045a 0x18c45064d97906a 0x366e1668ba29b33 0x2f4269dcd3b0c85) (w 0x14025e8c34b04a2 0x296469b45018cd6 0x3c00a88129b3b 0x2e2c1984d9f8032)) (q (w 0x31b6636830a9717 0x1bca569c42d15a5 0x16f43944da18d3a 0x1ae424882929b47) (w 0x1c1c3848ac70d76 0x369634e869f0dea 0xa4a5e8c3eb17a1 0xa9c3754da78d3e)))) (q (q (q (w 0x1ad413246eb8d3e 0x58c05388b49b53 0x111a6d5c19b0342 0x331c14944478d72) (w 0x36b615286f2998f 0x18a4675862b08ea 0x36b431544758cd2 0xa943154dad99d6)) (q (w 0x16f43954daf99d6 0x31a41494db18e0e 0x241a6d9c6f50e12 0x1bd4314862b10da) (w 0x19a434b87331756 0x36d61f581ca9757 0x36256dc65715b5 0xb2c1894db78a06))) (q (q (w 0x31426dcc0e101b2 0x358a6ddc07303ce 0x1fa41fc4d638d66 0x353a441c8831b7b) (w 0xfac6634d4f8e12 0x1c92663c72b0d4a 0x33aa6dfc6a30b9a 0x1b9a6e0c7250dea)) (q (w 0x28e26e1c1eb00f2 0x353c3964dc583d6 0x2d8a6a7c3b50e52 0x9446b84dc78d06) (w 0x372e21e8cfe9b93 0x341603c81e11a09 0x34aa6e6c23316e9 0x2ca44dc4dcf85ca))))) (q (q (q (q (w 0x37462e28d4e9653 0x173428680a1096d 0x29e26e9c6a3085a 0x78454d4dd583da) (w 0xe0e09283829baf 0x14c22c7c58f02ed 0xe2c2c8c0f70b22 0x356a6ecc31b160e)) (q (w 0x1ce44854d5b8cd6 0x111e33084469217 0x1ea214c40f0851 0x1c3c52b407b9166) (w 0x369632f8da494af 0x1a22207c40f15f9 0x192c4d846898cee 0x125e5f484969363))) (q (q (w 0x331a09cc11b0271 0x17543c44afd876a 0x2fa63288a148f13 0x1ca439687091b4d) (w 0x22ba6d3c3b5198f 0x5526edc36906ba 0xd2a6eec1e700ea 0x17a46a44ddf8df2)) (q (w 0xfac5dc8b5a9a93 0x29fe11f8a7e9773 0x71a6f0c1e1029d 0x7ac4514de382c6) (w 0x79c3c24de583ca 0x18c23c478580e6 0x2ca6594826a9bcf 0x324a6dbc0b71b6d)))) (q (q (q (w 0x1cb46168709055e 0x7d43074c2d993a 0x37a6283860e9927 0x2a2a6f5c6b304c9) (w 0x2a2e1e185c5185a 0x2b8c0d08b8519a5 0x2a2c39c83c30b8a 0x1aa6354817e9517)) (q (w 0x2e1617682e50f9d 0x11b4616c4a50879 0x184464d8ada88db 0x2bb460b82929937) (w 0x305e37a872895db 0x334e497864f12bd 0x1f326f6c79110e1 0xe3c1cc89cd1bd6))) (q (q (w 0x75c47e4deb9b9e 0x1ec402082429bdf 0xe3c1cc82c30f8a 0x1ccc34b84748083) (w 0xb7c3d34df18c22 0x8ae220822a9be7 0x1e5269fcd3f0c05 0x28c40a74df59bda)) (q (w 0x2fee2e58bfa9bef 0x37e603c84f50dcd 0x2f626fdcded1419 0x2f1a6fec40b05fe) (w 0x9441494dff816a 0xfec6e783fc9c03 0x682701c9cd1b9f 0x72a702c0990252))))))) (q (q (q (q (q (q (w 0x38262f78e07816e 0x2c5a705c4cd01bd 0xb241494e0d87a6 0x36966d287288593) (w 0x1d427c8d590f31 0xbb44e64d599bba 0x38461cd832a9c1f 0x299620c841514c9)) (q (w 0x383e1fd8e0f07fd 0xe561ca83a50f99 0x380c70782791a55 0x34a701c75d04f3) (w 0xa5c1ff40d38242 0x191a14bc3990662 0x369c4694e0f8d7e 0x38560fd8bea9c27))) (q (q (w 0x9aa70bc20317d5 0x1b945264e1985de 0x6420946e59522 0x10ec21a8491002a) (w 0x6420b85489c37 0x124400a800f0722 0x83c1288da68723 0x38764e686c88923)) (q (w 0x9aa3a9c7531a1d 0x19344e34cf999f2 0x2fea30bc617139e 0x1ccc2e583bd1b4a) (w 0xfec1eb8c649a1f 0x1f0c67c4da587fe 0x9c431f4cf98fe2 0x34c270fc6f50c8e)))) (q (q (q (w 0xbc453c4d3183e2 0xbd44474a7989ea 0xc6c3b74e2185e2 0x377c1a587290e4a) (w 0x388e05880d88edf 0x3672630c7cf18c1 0x1ca439687090d3e 0x326e32b8c9a9b3b)) (q (w 0x7cc6ce4e258d2e 0x1d44e84d9d8b96 0x2c42b4e279142 0x25b41cd88d290af) (w 0x152407683209c53 0xaec17c40ed8e02 0x2e2e5c581549c57 0x3042716c39b0212))) (q (q (w 0x15143144e2f8b96 0x1d663ac84689c63 0x151470d870714f5 0x1a5c5908add0d72) (w 0x2f1c1858d4c9c67 0x2f1c6634d4d875e 0x37ec1a68968998f 0x315662a819e9bf7)) (q (w 0x38d60f0821d1c59 0x2a0c29186f518b1 0x3166334869714f6 0x2bb25f4cbe91391) (w 0x120421e4aed9996 0xb4c00486c319fe 0x19645b3863f04ae 0x1640e54ccb8c22))))) (q (q (q (q (w 0x13b4271847e9c6f 0x36761de8d9c9c73 0x38ee27685a90c09 0x386271ec2df07f9) (w 0xf6c71e4e1980ee 0xc0e18182929c7b 0x16ca46ac8d51aa9 0x1bc5f14ce399c6)) (q (w 0x2036037880c97c7 0x18bc31886110ce5 0x9ac20d8683042a 0xbcc03b8bb70db6) (w 0x942154bb788b6 0x1d826aac46908c6 0x18a271fc10d01fe 0x146c720c4a9094a))) (q (q (w 0x38460848e109c87 0x1322722c1450695 0x1e5c3ae44c987c2 0x9547224107820e) (w 0xa3c1458aec8f2f 0x8d421d862e95db 0x1ccc39d899c9c8b 0x392627182a29c8f)) (q (w 0x9aa3e8c7d11a61 0xbc44dc8b630c32 0x1d2c476874f09ea 0x1fbc53f8b5e8c33) (w 0xbc43cc879b0e9e 0x392e210877c94ff 0x129c304858d0b9d 0x393607081a1032e)))) (q (q (q (w 0x107a727c2030c1d 0x168c5a04e51873a 0x193c2108c1a9683 0x33e40aa4c1b843a) (w 0x15a450f4e538f3a 0x72c6ff80a89cab 0x158450f4dff87ce 0x5247044e5793da)) (q (w 0x2f2635c8bc89cb3 0x39460eb83dd1ca1 0x287a72dc2f10f0d 0x165c29c4e5d86a6) (w 0x286c22e8a630a46 0x37e43738a230f2a 0x1e433b8c9702aa 0x25140888c1b140e))) (q (q (w 0xd644cb445d92c6 0x287c22e8e5f83d6 0x298c5dd852288bb 0x288c3ca8a1b1777) (w 0x7ac67d815514fe 0x155437f8359132e 0x17542ef88fb0292 0x44460d8a0708ba)) (q (w 0x251403c855b13ba 0x287c1ae8a1f12c6 0x168c2918a2288bb 0x2db450d853b0b2e) (w 0x1e543cc8a6311da 0x306c5038e5f02aa 0x1e42ad89dd0222 0x258c22e835d128a)))))) (q (q (q (q (q (w 0x19dc5a0445d943e 0x2eec3ca45238222 0x1e460d8155140e 0x4444e5835d128a) (w 0x251247dc96313ba 0x23ec50d835d1472 0x277408885231446 0x11044e589630ab6)) (q (w 0x23ee3998e328a47 0x272c22e8e5f0a45 0x4440a7445d943e 0x287c2b2845c8a47) (w 0x230c72b89fb1cba 0x230e4bf89ed1caa 0x1a424a2c6510ee1 0x7b4301449f893e))) (q (q (w 0x272e6a886d6932f 0x1d824eec28f02e1 0x27b623f8133026a 0x14f24fdca951561) (w 0x7ec4cc4a0796a6 0x277600b89dc9437 0x28e60b8837d0e51 0x30a41494b418e0e)) (q (w 0xeec3944bbb94fa 0x3d42aa84591776 0x2d0400880f102de 0x122c0fe820513ba) (w 0x14ac3838c730b6a 0x7f639e85e70abe 0x277634f83bb0e59 0x3d42aa84591776)))) (q (q (q (w 0x2d0400880f102de 0x14ac242848b0a3e 0x3d45dd84589683 0x3d6245801102de) (w 0x3d40b8837d1311 0x12142a8892714fa 0x183c5a08beb0e0e 0x16d439e8c730abe)) (q (w 0x50c51c40f58bce 0x31cc38380f50aaa 0x1cf42f385b50a56 0x2d45ed8d9481eb) (w 0x292c372834a82df 0x11640b7851f14be 0x5240e5855500b2 0x1214245816d07ce))) (q (q (w 0x304407a416d8a56 0x157c639870702da 0x179c2da873d0c1e 0x3d60fe8561125a) (w 0x3d40b6c35913e5 0x5be2ab89e281eb 0x15b44f941718ac2 0x9aa0b8c17113aa)) (q (w 0x87403c88990576 0x16d62b08a1683fb 0x33aa372c4d50ddd 0x2f6a156c62b055a) (w 0x23f207ec40301fa 0x100e1f381d506b2 0x3ae0ce80eb02ed 0x37446d38ae3056a))))) (q (q (q (q (w 0x1cf42e289fd040a 0x1a946fd42b5978e 0x29f439e872d124f 0xcb24fec3e5178e) (w 0xd343178969042a 0x157c4e88421141a 0x106c49387270dea 0x1e444fe859717a6)) (q (w 0xad469e81550f2a 0x3d439e84030ac2 0xf841f3816d02e2 0x1cc1f28bc714fa) (w 0x238c0ef8bd6856b 0x44403985970b8a 0x11043578bae87c3 0x106c61c86d50c5a))) (q (q (w 0x274411f8bb309f2 0x289c179855f04d2 0x1cb460b8a830d06 0xcac5ab838d042a) (w 0x37b4506879100e6 0x23b43a7873d0222 0x26221f2c3e10e96 0x77c09888e3077a)) (q (w 0x1e640aa8151039e 0xad4039873d07ca 0xd344b483e10222 0x5c41aa816d0ac2) (w 0x134452f8dde87cb 0xef430781cb0e52 0x4c447e88e30bda 0x5440e781d503be)))) (q (q (q (w 0xf841f2879502aa 0x1cf41a689690222 0x228415a807302e2 0x306a0efc16d0ac2) (w 0x1bbc33942b58222 0x377c5dd8dc105a6 0xebc1dd8bc70802 0x1cb407e8a910e4a)) (q (w 0x274415a8a0d0d46 0x17ac2af854f116a 0xd540b8873d0c1e 0x25a407a8d47040e) (w 0x158449681df069a 0x4445eb40f582da 0xf9c72c40fd80f2 0x274407e81d111fa))) (q (q (w 0x17142e088e30abe 0xd344b480f50b2e 0x24b40b881df040e 0xd544a5816d0ac2) (w 0x274207ac16d0ac2 0xd346c740fd8abe 0x285c3288a270e7a 0x5c4299855f13a2)) (q (w 0xd544a588c901ea 0x27446c8816d0ac2 0x252c46480f50abe 0x3d60b6856106aa) (w 0x38020b6c5ed0c1d 0x5c63088647041e 0x3d42ba856313e5 0x14e20efc98501eb))))))))) (q (q (q (q (q (q (q (q (w 0x1e740878155004a 0x81e41a8a63107e 0xebe0a581430825 0x7ac17383a11a11) (w 0xc5469c834a8777 0xf963a6872c87c3 0x100630886590c7d 0x13f2201c6631ab9)) (q (w 0x3e227ec2e305ca 0x1b56296831d0286 0x6d239ec4f9176d 0xe6c0814927829a) (w 0xcbe197887e9313 0x40a4fec6590c59 0x13dc56f4a39873a 0x2b8e0f38b1494bf))) (q (q (w 0x255c4978cd31189 0x190a5a0c95916a6 0x2fe25d7c20f0426 0xd7c4254bb38cd2) (w 0x24b4009800d002e 0x2eee17887e4976f 0x2b6a454cbb71151 0x4c65f4adb8d2e)) (q (w 0x17925dbc213041e 0x1a8c31745e5905e 0x2f5e0828c3c905f 0x10c25f5c4ed0f4d) (w 0x10c6109820d0cd6 0xf425fcc4cb08b1 0x1e321e8c213041a 0x354c3b84c118096)))) (q (q (q (w 0x2db463d83fc8ee3 0x2732614c1eb05e2 0x2eec3b84c3d884e 0x5c00688589777) (w 0x30a43f24c738026 0x190432386670882 0x83c009800d002e 0x2eea63dc8a90426)) (q (w 0x3400b86490cce 0x2eee45481eb0026 0x1abc5dd8b7d175d 0xa243638c7318f6) (w 0x316c4724bbb925a 0x84400b83dd1096 0xf4c1078013001a 0x4c00b800d107a))) (q (q (w 0xd644de42119776 0x2434009800d002e 0x4c006884b0422 0x392c6cb4211802e) (w 0x34ea41ec4f50b46 0x84c10789250cca 0x5c36389bd0512 0x84448a8013001a)) (q (w 0x8463c88ba6841f 0xa260f582f118a1 0x83c49085611239 0x12c425280e0841f) (w 0x12043614665887a 0xbd40f383fe91cb 0x2eee0f38cae9243 0xd2a269c4d308ad))))) (q (q (q (q (w 0x26f2639c14907ce 0x5c0068013041e 0x83e0a48bb88027 0x26f263dc5611379) (w 0x7ac657c8670ad2 0x12242478c7b0f3e 0xed263dc0130906 0x32fe548872d1b92)) (q (w 0x199c40889710fc9 0x21643578ac70802 0x20dc5288ad90e62 0x209427a86031066) (w 0x177c2b2855b1026 0x31ec00984150832 0x299220cc8ef07ba 0x1e7a333c8590cce))) (q (q (w 0x122424784190ac2 0x199a20cc0130906 0x40460846678026 0x19445b68b4f02a6) (w 0xbc461380791bf2 0x1f0c56c86670fca 0x180c41f88370f3a 0x1e7c409882509ea)) (q (w 0x15842ea85650ab6 0x10640d181490aaa 0x122420a848f081a 0x31ec00984170906) (w 0x120c65789bd1096 0x1036009848f0912 0x1066080810f0eb9 0x190c31f82d30d85)))) (q (q (q (w 0x1e7e03c8ce68ccf 0x122420683591055 0x212c0098483091e 0x19bc575440d937a) (w 0x123c20689ee8fcb 0x204e00984830912 0x2ad431782ab1741 0x20ae1528bb4904b)) (q (w 0x113c38085930031 0x9c0aa484b8c22 0x14a4586402782a6 0xfac1f048ef9946) (w 0x1e445fb43e1925a 0x2ad60418e2294cb 0x1c6638c8ac317cd 0x1bb2561c3a303c2))) (q (q (w 0x7b458a4ba189aa 0x1886310826a962b 0x2ed627685a70c09 0x38b2608c44f1791) (w 0x134406b4c7b83c2 0x1a6431444d181c2 0xc9c58a4caf8cd2 0x11c0a9432789ee)) (q (w 0x16c12b4b1580d2 0x17242dd800e80b7 0x4e60f7813899cf 0xf260cc83c90341) (w 0x10f401980370341 0x342639586f50c5e 0x27f2404c4e51011 0x17c470d49fd8c22)))))) (q (q (q (q (q (w 0x354e512883e9aa3 0x19c03c84a10851 0x5540c38539188e 0x1e6c3c78a9d17c6) (w 0x76c619410b8216 0x1e9c6328c5c8853 0x176427684e31016 0x20fc61281bd0c0a)) (q (w 0x1e6c3ce8a3f0fde 0x1a423c7c5a30f2a 0x2dfc246871319ae 0x168c27684f509c6) (w 0x123651f8a6310a2 0x1fc40de83d507f9 0x31942468605107e 0x6f62d18a3f184a))) (q (q (w 0x20d430285d91c71 0x4d43ae8761037a 0xa846048c270ed6 0x6f62d181eb0f1e) (w 0x255c246c56512b5 0x38f421387cc8f1f 0x56c222800e97c7 0x180c518876a82b7)) (q (w 0x309616c80be888b 0x2dea619c6b11ac9 0x15a41b54b7b80f2 0x335e16b829298bb) (w 0x22b200dc5bd0035 0x363e0f58d5d8ad2 0x36826c8c5130fbd 0x21946ee4d958a26)))) (q (q (q (w 0x4c4003486589ee 0x36861ae894e9b2f 0x295a6e0c5df015d 0x16945ea89b50836) (w 0x1e3c03c896b1ae6 0x1b1c0f18da1125e 0x295e468814d1a5e 0x169452b875712cd)) (q (w 0x1e3c03c814d1a5e 0x23440f18da1125e 0x35ce2ad895a94af 0x256c52b855b12b1) (w 0x257a52bc95b1aba 0x35cc4ac4d5d966e 0x298c5908d5d1ae7 0x181455388350d5e))) (q (q (w 0x13d46d0892f0ca2 0x2cda6aec78f12ce 0x363c6ae4dd194c6 0x24bc4b382f112b6) (w 0x2c540134d5d9b42 0x23140aa8b4f0a6a 0x254c456807903d6 0x24bc17884f50ca2)) (q (w 0x2b6443587c30f3a 0x256c63e856910c6 0x13d43288a5702f2 0x9e6d0892f0f1e) (w 0x2d344dc806b0885 0x256a5a6c4f50ca2 0x30743014d8f9b1e 0x201c47687f11072))))) (q (q (q (q (w 0x1f2c3fc8b4c983b 0x254c2cc85a116a6 0x35cc4af845b12c6 0x1ac45908d8f183a) (w 0x13d46ae80270d5e 0x24bc4b382f10f1e 0x2c0c13440279b42 0x1a0c16e823f0c36)) (q (w 0x197c37486f10c8a 0x369c2e6801a8c37 0x6e48286b90d76 0x191427084c70921) (w 0x131e32f87330c36 0xf4c3f88c350e4d 0x2e7c1a588070d06 0x11042a880d1167a))) (q (q (w 0x257c6698b53098e 0x25641f98c5d08b6 0x368449780790ab6 0x1bd42b488ad03d6) (w 0x1ccc00d8ac70dfa 0x256c52b80270cbe 0x6c590896b0f1e 0x25ac52b80270e66)) (q (w 0x186c2708b40804f 0x2e7c56084410ffe 0x329c60b86830b2e 0x257c6698b53158e) (w 0x197c5d5801b12b2 0x5e446a845b1a1e 0x15a4456807914ae 0x25ac01389510e6e)))) (q (q (q (w 0x3684497878f12b6 0x3ec1008b968037 0x2b0450388910b2e 0x298c4b3845b10de) (w 0x1cb42cb877a898f 0x5e446a84c70d06 0x26e43ff8b2109ea 0x22b403c8a570ca2)) (q (w 0x9c4a887370ad2 0x24bc3c7895b12d6 0x256400d89671b42 0x25645a9895b0ab6) (w 0x1e3c22d8b210ab6 0x165c560461b92b6 0x1ffc26386830e5a 0x156c4ac8b4116a6))) (q (q (w 0x295c0bc88d508b6 0x254439b8569115a 0x24bc4ad896b004e 0x6c4b384f51b42) (w 0x21a45e744c78f1e 0x2dac1418b2719d6 0xd64665844116fa 0x131c30886590ab6)) (q (w 0x194427a861b0d5e 0x22b403c801b12ce 0x116c01389510ad2 0x1e3c4ad8da1125e) (w 0x256a00dc96112d6 0x6c4ae80278ac2 0x131e2d78ac28037 0x1bcc37882b319ad))))))) (q (q (q (q (q (q (w 0x106c29b461b86f2 0x1a0c41a8add14c6 0x20f452185ff12be 0x258427a801b0b46) (w 0x168c57b85fe8dd3 0x16462c88b0c8ef7 0x25623c7cae712d1 0x17c26946e98dd2)) (q (w 0x196430884010c82 0x164c386405f8ae6 0x31b2200cb0d0e02 0x17fa180c301178e) (w 0xc7c07c47cb89d6 0x21be34c8580907b 0x37dc30248d59c36 0x25ae0a4855492a7))) (q (q (w 0x2d12503c4dd1849 0x71a521c07100d2 0x1ca252bc14903e6 0x1bdc561c72b0dba) (w 0x1cc2573c6fb185e 0xc0257bc5df07ba 0x76430143018e76 0xb4c3214b038bbe)) (q (w 0x1b0c22486110cb6 0x120464546c18d82 0x10bc05284b69683 0x209e1888826885f) (w 0x388a5a6c6571821 0x10c2214b9f80fe 0x83a5e7c46308d6 0x138c2ff420f83e2)))) (q (q (q (w 0x1d0c50445ff8bb6 0x5ac5f74a098622 0x2fbe2ef8c6682d7 0x35d25c3c5bb170d) (w 0x7a46314c118b76 0x309605880dc983b 0xbfc5ed8b9916dd 0x30be2ad896896df)) (q (w 0x269a61ac43b1861 0xb5405f49a789c6 0x20d45318b0a85ab 0x319e16b86c298c7) (w 0x31b6308865d1a81 0x322e01984b10879 0xb22653ca631561 0x2ad2153c379054e))) (q (q (w 0xf8c68342c98a1a 0x2e921f1c1f117b6 0xbc463e82690d5e 0x22ec08488da974b) (w 0x7946544ccb92b6 0x10dc04e84b69953 0x4cc09a8d6c813b 0x4cc09a8b4499af)) (q (w 0x11362268d0c968b 0x2b32683c3531455 0x319c3204acd8a5e 0x1d8a687cdd90682) (w 0xb5c1a54d41868a 0x35b61288ba31abb 0x6422b8bc51a1d 0x190c1a584d506f2))))) (q (q (q (q (w 0x1bdc00883150c22 0x14bc079852d0a52 0x1aac223801886f3 0x18ac257843d088f) (w 0x37641d983370c5a 0x1bdc142800b0c22 0xcde297852d0a52 0xcdc1a083790c81)) (q (w 0x2f1422b43378c22 0x13545be81430032 0x4432186410696 0xcdc38083850e16) (w 0xde61458611062a 0x18b431584af088d 0x350409183391972 0x2c34384870b06f2))) (q (q (w 0x184414283370e02 0x131c5134337862a 0x238c4ce88c91296 0x48c683837993c6) (w 0xd341a9811d023e 0x1a0c159869b0676 0xa4c1188cb10c56 0xc54308824b04a2)) (q (w 0x319a08ec337002e 0xa4c19c862b0d36 0xc540748d6d0696 0x190c26a8337002e) (w 0x476308811d0c82 0x8c431582b30675 0xd4c0a189f2888f 0x47422382931ada)))) (q (q (q (w 0xc543088017066e 0x4c56d8928802f 0x1134209411d841a 0x111c31680371972) (w 0x5c18a86110462 0x111e1a989f2866f 0x4c4948431176d 0x18b43aa84128863)) (q (w 0x131e4098830895f 0x135611a83531379 0x12be3088017095e 0x12be25783531259) (w 0x1aaa294c4551a19 0x18ac00783b30d72 0xdc61f84390676 0x18b2297c6110826))) (q (q (w 0xa4c597852f09aa 0x18fc5d78251066e 0x12bc00b83150c86 0x135630884470a52) (w 0x9446a187230d55 0x2cbc29582930e02 0x32e421c833b001e 0x105411a862d0c56)) (q (w 0x12bc00b8315066e 0x113c22486110a52 0x313200bc44709aa 0x5c006820d07a2) (w 0x14a425784d50892 0x24a2006c611088e 0x1a8c38640178026 0x1b5219bc485070a)))))) (q (q (q (q (q (w 0x196451343398672 0x2b3a1c2c00d0cae 0x10e441743d18a56 0x238a223c235001e) (w 0x78447e838d14a6 0xff467783f9039e 0x1e423388070fe2 0x23244a589d105e2)) (q (w 0x12be20d8c8b133a 0xbc46778ac919e9 0x23244a589d111fa 0x8c41f584d5933a) (w 0xf4c257862f042a 0xd341a8834b0d46 0x111c20681430032 0x192418a861107a2))) (q (q (w 0x5c32e86590cb6 0x3431a84410cae 0x111e1c2844f08aa 0x26745dd884f1241) (w 0x1f0c1358215069a 0x11a440387f10f3a 0x274471382f309f2 0x12be18a88c91296)) (q (w 0x2282297c1270075 0x196c32484af895e 0x34220865d0cb2 0x1c040b2870c8e47) (w 0x50c296811f0ec6 0x28023b1c3150c22 0x252c4e8899d1852 0xfac0bb8a931192)))) (q (q (q (w 0xb6a0bbc48507a6 0x316c52780cf01aa 0x2e041d884b302ee 0x14bc19d862f077e) (w 0x105411a8439024e 0xd3439180a10ec6 0x196432d83150c22 0x110432b80170cba)) (q (w 0x115400686350c66 0xde451540cf890a 0x18bc0bbc68301ab 0x50c20a82350872) (w 0xc54308834b069a 0x195c00b865d0cb2 0x33c22a800d0c6a 0x5da16dc385088e))) (q (q (w 0x3432b865d0cb2 0x33e1c28447019e 0x5de11a84390c5d 0x103429689ad0e01) (w 0xc5430880cf02ee 0xe14223848508aa 0x3412067c34d05b6 0x26744718d3d05e2)) (q (w 0x5de464894b13a2 0x12ba16dc38d077e 0xb6c1e681990406 0x2f9a16dc34d0afa) (w 0x162c16d43798ed2 0xdc380833b0b26 0x18bc597852b1916 0xc543088235001e))))) (q (q (q (q (w 0x197432c865b0c92 0xe14227800d0882 0x18ba01bc447019e 0x10f4296884b0672) (w 0xc543088037081a 0xe1422a800d0cb6 0x47c06a4037819e 0x105409380d485b7)) (q (w 0x189c63c833b05b6 0x33c1a680370d06 0x5c32e8659062a 0x111c22a800d0cae) (w 0x3432c835113c6 0x33e32c89f2806f 0xde01b80d5801a 0xd2c02e813f0829))) (q (q (w 0xc5411a823107d6 0xce653f815485b7 0x39142c584b3001d 0xb6c0b94385986a) (w 0xcdc2a4862f0b92 0xd2c4258593086a 0x10540a18ca311de 0x14943bf8701070a)) (q (w 0xdc06a8455089e 0x5c18a86110c6a 0x1c3201bc00d0cae 0x149421a85490b8e) (w 0x172c1f240d58b26 0x5cc1e286a5069a 0x13642f981710e1a 0x164c2ab80d50032)))) (q (q (q (w 0x50c65188ef0aaa 0xdc00686590cae 0x184418a85250e02 0x5ce206883081ab) (w 0xcec39084b318f1 0xb6e61a82351c8a 0x191c1a584d918cd 0xcde0a582550aaa)) (q (w 0x352096c12d05b5 0xcdc09681730246 0xc5430885250e02 0x35601b800d0cae) (w 0x48e11883c10675 0xa4c0b882511ab9 0x3432b8017062a 0x3544f9412d806e))) (q (q (w 0x1b0a06ac00d0cb2 0x1caa0b8c70d0916 0x340c4f841738b8e 0x100436a42db927a) (w 0xefc09643378a5a 0x184419b43858762 0x49c2634337862a 0xcdc06743c1823e)) (q (w 0xf8426a40cf801a 0x8d411884c704aa 0x289c32d8649042a 0x196432e83510cae) (w 0x5da19bc34d001a 0xcdc19d838d070a 0x278c32d8315019e 0xd4432b8a2701aa)))))))) (q (q (q (q (q (q (q (w 0xd3400686590cba 0x33bc0eb8768819f 0x35140dd8a1a870b 0x7ac4508a010132) (w 0x52469c837903ce 0x1afc3a3838511fa 0xe3432381771702 0xc54308833b068a)) (q (w 0x289c1788037002e 0x267406a89e30cae 0xd444648079069a 0x19644e8865d1296) (w 0x33c098800d0cb6 0x188469c8dee82ef 0x4c40bb8215046a 0x289c1788649019e))) (q (q (w 0x1e41a6899d0cae 0x19744a583511192 0x3432d865913a2 0x1a0c645862e819f) (w 0x13c02a86d301b2 0x28041e086af0406 0x13d410a88e30c8e 0x2cac450823f09c2)) (q (w 0x1cf45a78ba519ea 0x1d3c476874b0fde 0x4c40a887990f36 0x1e451382f10c22) (w 0x13e07d89d11296 0xf4c3698cd107f1 0x8fc323834b0d5e 0x1d3c3a587ef169e)))) (q (q (q (w 0x1e543cc879b14c6 0x3ec51382f1062a 0x37421e882a80ab 0x1b0c072809f0902) (w 0x954058864707c2 0x238c6e481270782 0x75c0f088a111fa 0x1540aa8ddd039e)) (q (w 0x1e406780fb009e 0x267451583511192 0x18444f1894b13a2 0x195c32d8649062a) (w 0xdc006865d0cb2 0x3422027c34d01aa 0x171436186a50902 0x7ac47e8a0107c2))) (q (q (w 0xb5c1e181cf03ae 0xce202ac3150696 0x15432340cf80f2 0x49c1e0833704aa) (w 0x78447e88e30632 0x184407d80cf03ae 0x19744a58037062a 0x267432b8a2713a2)) (q (w 0x232402789f3069a 0x196c06a865906a2 0x14b419b4037801a 0xecc384833b0e02) (w 0x184401b8123025a 0x196402789f3062a 0xe1447e4037801a 0x1e401b81310292))))) (q (q (q (q (w 0xd4417888c913e6 0x252c4e88a27133a 0x197432c86570cb6 0x2252006c34d001a) (w 0xde10c8269113e 0x18a2027c855093d 0x12c456e40559c36 0x20044a240cf896a)) (q (w 0x231c10c8bc116d6 0x305406d40d5916e 0x35635788ab01aa 0x4b65be828b0e19) (w 0x2b6a0a8c1091979 0x5de34b85811992 0x83434b866b0c55 0x4e00989290426))) (q (q (w 0x3282109c5191c9d 0x336430086030b36 0x8d60b081c88433 0x5aa19bcb6f01c1) (w 0x7fc1c1416b863e 0x7ee0fd8e088673 0x2f221bcc5c51c2d 0x149c5c343838cae)) (q (w 0xece39d8500870b 0x36721e6c73b198d 0xa9c30d43e18e76 0xfe61f38a56854f) (w 0x2ee2206c67918c1 0x1cec6a6444783e2 0x12d61008b6e895f 0x1e1226ac2ef1b75)))) (q (q (q (w 0x9fc27e450185de 0x13f60f4886484ff 0x5f2193c1ed064d 0x193c30c417d84fe) (w 0x14be0888a8884ff 0x38406c82cb017d 0xe7429a8af4817f 0x2e640b484c88b17)) (q (w 0x10b443741698e16 0x186618e8c908b8f 0x186e2db85e91925 0x137a310c41b1bcd) (w 0x3c26346278a0a 0x18ce0b1815f0c5f 0x2602335c56113d1 0xf0c0d0467989da))) (q (q (w 0x10cc31647218b8a 0x196c53347238cb6 0x284164473d8c22 0x112e28c844a8593) (w 0x1c823b1ca430f91 0xc6426383c10132 0x57c65247698406 0x16d62da89ea8eff)) (q (w 0x304a3c2c14b0695 0x7bc6f1482f876a 0x212e3278cb69063 0x212a427c56113e9) (w 0x115c3334855972a 0x2c242853088af 0x19bc37d8c850fca 0x58c2db85948cdf)))))) (q (q (q (q (q (w 0x1f961778c748b2b 0x16a432c8431959 0x14ac2f8855512d6 0x280c4278a2a80b7) (w 0x227e2b489f4912b 0x554477cca70f29 0x167c2d684fe9243 0x200e21188029253)) (q (w 0x25624c0c0791465 0x7ac60349ad985e 0xf5615083d49437 0x27f24d6c5a31359) (w 0x8fc10a8b670456 0x2b64577826919ea 0xc34181422b80f2 0x24dc6978b428607))) (q (q (w 0x1e3c4a8801b11a2 0x224441d87ee91a3 0x7ac16e830f07fa 0x9c4ae8369115a) (w 0x6a1b4c78f12a2 0x20ee013895d135a 0x26b658c8e4b1069 0xe8417387830d1d)) (q (w 0x31f411588628d1f 0xbc427a8b210d5e 0x1f3c02747838ca2 0x1cc41ed8b370a6e) (w 0x298c5288ac70d5e 0x20cc1c983a10cbe 0x325c58e8967106a 0x7ac4b186e90d1a)))) (q (q (q (w 0x1e3c4a8802712ba 0x257a027c01b12b2 0x2cdc29b871315ca 0x256441d8a63147e) (w 0x18aa1d0c01b0ab6 0x1ba634d8d23161e 0x2c2434187050de5 0x27c07086e912be)) (q (w 0x14a410781f1061a 0x138427b865f1122 0x20d44d18a1b12ce 0x2414468894f0742) (w 0x6c4ac878f12a2 0x13c2ef88e90baa 0x22b44ad855b1076 0x13e013895d12ae))) (q (q (w 0x156c41d89ad12b1 0x9c4ae81eb0036 0x255c4ad878f12a2 0x13c308895f115a) (w 0xe8441a46e98a7e 0x25740f5868d0743 0x25643c78951004e 0x3172419c01b0ab6)) (q (w 0x2c7c37883eb06d2 0xf4c41d878f120a 0x18dc4b5894e86d3 0x286c27083690c6f) (w 0x17542ef88e90742 0x2544013895d1066 0x256432f86fb0f1e 0x1bc21b4c01b0ab6))))) (q (q (q (q (w 0x13dc44883030c6e 0xe845d48a1b09c2 0x24dc2ea85df11d2 0x24145628833071a) (w 0x2544013895d03d6 0x197c37d86fd0f1e 0x6c2ad89591076 0x245c64b43a18dea)) (q (w 0x155424385d509c2 0x334c068863900f2 0xd740a48c5b125e 0xe841ee894f11d2) (w 0x9c4ae81eb06d2 0x1bec37e878f12a2 0x156c4ac883b0cbe 0x2d4c382801b0c22))) (q (q (w 0x259c4ad855b12b2 0x255c02786110dd2 0x12344b0853f115a 0x9e526834a8037) (w 0x108a027c09f0ec9 0x290c0aa8153026a 0x269c604847f16fe 0xda60ec85d90cf2)) (q (w 0x2e6a1d0c73b1a6d 0x2a0a246c3110a2e 0x6c4b4453f9c4a 0xf1e26b83c68037) (w 0x2cea1dbc3b70035 0x63c3ef4637893a 0x18e605a81f10392 0x1ba62f985f11895)))) (q (q (q (w 0x29223b2c3eb12f5 0x1ba44f4478f8b76 0x2a3c5cc46e98142 0x2ea2419c1f1031e) (w 0x1c2c540831f032a 0x2c462582931022 0x27c49180b7016a 0x65637480990142)) (q (w 0x57c408814512f5 0x7c40ca81c90396 0x27c3b286e90132 0x85415b41959246) (w 0x1ba61f48b98863f 0x12de289869d096d 0x131a3b2cc630c09 0x23fa408c1290242))) (q (q (w 0x1b846d7483b8222 0x22462b089c28dc3 0x25da456c5df1819 0xd6459688d18aca) (w 0x16562f4859491d3 0x23fe0e384db0385 0x131a1a6c34d0035 0x2a5a482c14b0286)) (q (w 0x315248bc01b1672 0x164c1c4854910ae 0x23621c4c19f0dee 0x358242bc5a30b56) (w 0xf7a48bc323122e 0x1b0a1efc7c50fc6 0x10d435547e38e82 0x196430889fd0c56))))))) (q (q (q (q (q (q (w 0xcbe19789aa886b 0xf2221ac2370869 0x1aac38c84b3039e 0xe7467586831236) (w 0x42c3f744b38036 0x1e0c498410b97ce 0xa2c19083d08e33 0x95c5a58b7d1a3a)) (q (w 0x18446e5800b0012 0xa0c675425792ee 0x95c24086a30d86 0x5dc29f42578c22) (w 0x1cdc1b3836104ae 0x19643088ac70bee 0x95e40d89770ad2 0x31b4201817714f5))) (q (q (w 0x27f420d8aa28643 0x190c6a7826d11a6 0x2b1c484844f0d7e 0x22bc4ba86590c22) (w 0x2d9a136c9770ad2 0xe1c1438aa10a9a 0x34741e8852b06f6 0x184439487250d46)) (q (w 0x35bc449428798da 0x9cc39680db071a 0xb640678ae90d46 0x1c1c3618c951a3a) (w 0x17dc1368e43050e 0x25b46928611158e 0x13d44ba8569115e 0x196462e83211306)))) (q (q (q (w 0x242440d825712ee 0x302c58c426d92e6 0x260c1368597050f 0x7ac4848c5d0642) (w 0x22bc12b896d1a4a 0x206c4ba89770ad2 0x260a136c70512e6 0x22bc39983630e32)) (q (w 0x25b44b989770ad2 0x260a190c26d04ae 0x31621bdc96d0f06 0x24c41bd838782ee) (w 0x95c136832106c6 0x206c4bb8569115e 0x15844bb425792e6 0x95c190c97904db))) (q (q (w 0xe46b5425791a2 0x1c6602e81ca8a7f 0x376c00d8cfb12d9 0x95c4c3836306ce) (w 0x233445749238642 0x248e4918974925f 0x248a49bc9cb07fd 0xdec4b949239036)) (q (w 0xc842b48565115e 0x1b0a1bdc9231262 0x120425287e30de6 0x33ac01c8283087a) (w 0x21da3f1c6291b5e 0x25b410a87e30d06 0x168c6928cfb167e 0x15942ad88af12ea))))) (q (q (q (q (w 0x261c00d89770ad2 0x18441908ac704ae 0xd843f1c9230cb2 0xec40b08a4690ef) (w 0x2dec5e988d301f6 0x2cbc68e886f0836 0x1aec3fa8293062e 0x6f41bd88eb0d72)) (q (w 0x1e443b896d03d6 0x156c457897312ea 0x24244b785690aca 0x2b1c12b898712fe) (w 0x24c432c86110642 0x6f64bb87e31246 0x261c0de85a30a95 0xe1a0dec32104ae))) (q (q (w 0x370a12bc8fb1be2 0x38f45f187a709c6 0xe3c51e431783d6 0x19e460283170643) (w 0x1e443f7883f1a22 0x5543ca879b0f3a 0xc5e03c81eb0222 0xdee71e8d2b1b49)) (q (w 0x26fc18b876713c9 0x15944fa43879446 0xd7c465838713a6 0x3400d835d129a) (w 0x32a42a287bc870f 0x4fc07887d711e6 0x2052074c14301d2 0x82c2a385431042)))) (q (q (q (w 0x129451c80e9087a 0x326c1568039187e 0x1ae431584750de6 0x341ae86e10036) (w 0x3a632c8611158e 0x15e2078cacd0031 0x10ec219800f165e 0x1a6414980f10826)) (q (w 0x31a42fb80e90d36 0x19643088ac70d72 0x3400d8cfb029a 0xab40cf88da81d3) (w 0x107c1d586831936 0x150c70d829d0b26 0x15e41e985470a8a 0x14a4588805d0696))) (q (q (w 0x17dc0748255089a 0x2b1c1ae839d0d72 0x7ac0a686590c22 0x176382800d0036) (w 0x1c2c380852713a9 0x1a6c0078293165e 0x17456e8bb3195e 0x2b1c1ae86b918d2)) (q (w 0x6c67d86590c22 0x7c447a405d801a 0x2ae406b80e991b6 0x14a454680591472) (w 0x30fc10a84a50a3a 0x18ac23a86f3055a 0xa4c5b3869b0c52 0x17418e831b067a)))))) (q (q (q (w 0x1ae463485f70e0a 0x1844563835d0dc2 0x176006801b0cb2 0x17448c855b0861) (w 0x3400d865919f6 0xab45878e4c80bb 0x3c6308862b1936 0x1a6410785f110cd)) (q (w 0x22340f880f10d36 0x14a445288b7064e 0x228c45d8a390aca 0x22a437086b91156) (w 0x2ab407d8a6b0a66 0x6d400d839d0b46 0x2b1c1ae805d001a 0xd7c1c386590c22))) (q (q (w 0x13d4178893680bb 0x10cc49d89e11382 0x1e0c49e40f18876 0x21842c58ac08417) (w 0xe7445b8945155a 0xcf645c85a305e2 0x17dc66e835f0af1 0xeae44f88ca870f)) (q (w 0xa0c30881711029 0x5c60068435050a 0xa0c0b88d83098d 0xe1c0a68579086a) (w 0x2b1c2fb800d06ba 0x5c602e86590c22 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227352682521),(3,257515709381282286892631638024),(6,127008962437301),(7,119860593524869),(9,139103590490275),(10,119860593524871),(11,1966243),(12,119860593524883),(13,1474612),(19,71939646596756616936472726),(20,7674638256168252850309),(27,6004187514353126643102416340590630),(32,32038932580277570557501449),(34,86441664369572614550798343),(39,72845455256526777952116878),(42,71335183677961896652873934),(45,574474002033413920233933308063),(46,623997044324473770163573628993),(47,5192913424614001442187910292619424),(61,21761550277852453192908804),(70,1117003217700716560),(72,900812294652559497),(73,1080987069898621072),(75,8781690634858913194150),(78,71334740884036637108084869),(84,77380144655278989489987729),(85,8191075032088661450767),(86,436900846605934617),(87,4058720597062372016160),(94,557139212270719285252192338054),(95,515045321926098099812703469702),(99,1117025213370474697),(101,62870636594536924620898437),(103,1121523316177870989),(104,1121523314164293729),(105,66498779238544706425299091),(106,179611154695478739396810769494402772123636977503879192),(114,131957436063918),(116,963858840674353180),(117,4462669911486872350414054800662668),(118,5071162016309453935514758474547380),(120,2676401155207421526959085389629853572459364384),(122,139103321989303),(126,136354543099976),(129,436884902009806879),(131,8215069157966257656968425051930630),(133,18777373909228961172332419005009862681),(137,1071983720276877513),(140,4612122918172804513823),(142,139103724937379),(145,9335083925129450070164),(150,9298289548613520146631),(156,8191345248066774179987),(168,10330415388002196004872),(171,176477790969924),(173,8043748802220925706402),(174,517249969057446105599272303691146228449284),(180,66195809909387146512580765),(181,968376734893375635),(182,77379554481079565960872095),(183,136354543099988),(184,41875732759213676311531393875383689281),(185,9335178530960543686844),(186,116010960257179),(187,76473450461726246140805320),(189,1085494517078286505),(190,152464114477142015958780081212701322723377),(191,76473265944715673285705885),(192,386605299501656585157741767432309592686596),(202,8412431456273702166628),(214,136903493419072),(215,3350807),(216,19647332235236435579535368),(218,16710795288),(220,67405731857672160349945996),(221,67405731727066671241920652),(222,136904701681846),(239,139104865755329),(253,8301967182756440096913),(254,732891939054826197901163962393),(259,13023815693936053395461),(260,544759510679549850211432243333),(261,41376907172465171802667443986434105369),(263,549710363957796167558068674705),(264,1878056573507633157),(265,77380144799411771899355281),(268,479138343962291102634094280808997119688736),(271,2398355975300804935697),(272,11363649248705133256724),(274,10773348923201055662084),(277,8539511007100832527803783011704857),(282,67102393593621030745907342),(283,810742502202318980),(284,1026919682631073957),(285,1026915284316102788),(286,1026919682362613892),(288,227056533880894),(289,161631296610310),(299,5192923331459230673061209500352609),(300,1035923583082487942),(306,4058707070319363227680),(310,16711950518),(311,27808430103891370167156744),(316,122113314206249757130006560),(317,1026938374059368485),(318,596758434119235748101247860910),(319,1052283189273656539128162230280),(320,1806001728584532012),(323,34155733486841473699938324),(324,2292169806059659504054935750869000),(326,1751936540138848260),(328,794791661212977910239558238240),(329,102266259734690),(331,96725429056282854917668884),(332,1711436584655921197),(334,1126026915805282482),(336,983009019136208714960300400665),(337,519970067997303138912428745599190470869036),(339,77380144830929270763659426),(342,71335183677961894102368397),(346,3726625148993387438105),(351,1753254225954763819422961832527388271059811970501207703556),(356,61964864567030738534408327),(362,927846537203146886),(365,732933046702085125954817277960),(373,8892402627796626940069),(380,277330607695589446404865884176),(384,9335137994714264248482),(385,1085469776657268881),(389,1085473625552068770),(395,2150175604047065617430683714920473),(396,968373436358566035),(399,8707709976289488240677),(400,11363577191111498047513),(403,29319845655362830996938769),(407,37782916652444047657697300),(409,30527332484806378459922440),(410,30528513130475239671799816),(411,36557989103176568615828316027817656456),(412,8117414155484079988869),(414,288592680932086218834852636481745255211032),(419,13134550210372281212969),(420,1139531116677685405),(422,12953509940),(434,209463139803204),(436,7140101458947501073167453675315225),(440,614076294861681134167680811156),(442,299484210213223333887750577621363996172296),(444,9335137992517186986129),(445,122113314174702018944639008),(448,186930197864468),(449,1085494519158923462),(450,9224371956382870790301),(452,2799066147986894791331911815439690567355891852),(456,564567156877952006079993413780),(458,14905446626656480772125),(463,1139547059999326365),(464,626470504780333200254396809376),(469,138555176222744),(471,7932987261437885997188),(473,76473450452703651844030626),(474,1139514621251829917),(475,139101174472756),(477,2535558721303479567159450793091080),(480,1080963426908545158),(483,126457260597391),(484,5111711971772587458231506138464396),(485,1135012671898681500),(486,9335137989766461898914),(487,1135011022027219100),(488,1139534965237276850),(490,381133864946563473257242248670869387993113),(495,32038895686787773401235486),(496,76473450380641657678979229),(497,477898356109135971996419629198),(498,626472622134718654160500687036),(501,860288145685758111),(506,279805884528888644087987830792),(508,67103315957858958371430554),(512,1135031365005623451),(513,76473819441644812828483746),(516,1117015317564457119),(518,4132570614954423861292),(519,262473514794756239832910438404),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,14942245541958624911366),(526,262470492295739760873408970758),(527,4612172442925433061408),(529,15089819494548301324294),(531,14942340134597927993410),(532,11806208975237504294929),(533,11953940565911115702276),(535,71334740861516989435453573),(542,954875284611965060),(543,1026932878649892996),(545,179225630400518),(546,240188780329932554224498057238),(547,549700692145365843257385468049),(549,72846082454832482526281868),(550,8560329705973458854023),(552,8191322758109539254407),(555,594281345077933873674881400966),(556,1035941177416278150),(558,64987142326173496997847065),(566,954878033323925636),(575,15053020595190753755202),(577,923326993851793540),(579,257520848017045989605989679112),(580,932334193106534532),(582,72845197092181738700021895),(583,986377388634980484),(584,633901773564576422044139577501),(587,61147003104702867452716371966354128924),(588,14610298741271156064322),(591,13429734148748914237484),(597,4868332964281059952614886513688712),(599,626470506366834265832541364386),(601,12656108467882710424340820477130600541438099836380599489667113),(602,544751954487240799467821211788),(603,76473450412173454421926028),(607,8892375605649039736904),(609,76473450434678256271859860),(610,194071185047614),(611,131951194325124),(612,9224241334949502181530),(616,7637744768020833730696),(617,633893310308999296356407574662),(618,31434469571377318393446417),(638,29319845655362828647956497),(639,2271892347914856037619194541916176),(640,2398355975300804952081),(645,487779811128841541318787465224),(656,1878069770868924493),(657,10330559516384881221654),(660,8560329705974398378119),(663,1878047778421514265),(664,981902380739747986),(671,72846082621492610465308837),(672,62870636653085369849487502),(677,16711598164),(681,122608969900183),(704,1085497268072390852),(706,1860038329325281306),(709,126035128763687424691183637),(711,1004404982089474194),(712,1017931177758515355),(714,9224385467181551575197),(730,1884385),(732,1121514518137700424),(736,1139547060267884750),(739,1085494519158907081),(744,89464680070542517336350758),(748,12986944727088862855199),(754,262472306053458110236139733022),(767,1585320401323024457),(777,15436906723),(779,1080989268317118505),(780,8080498149338322731155),(781,9445746396065931976861),(784,8560226109437931724809),(787,72846562295392469364818062),(791,8855419053362740609158),(793,72543150154257864512987270),(795,208915598516293),(796,4888610422728648514998616997470353),(797,229252201357332),(798,131404995559591),(818,524947030216791854562606645380),(819,8855482117502896029894),(821,136904500322404),(823,343046002946020122777373060439166835654824),(828,12986944723789791436832),(829,2150098845719447346883892655210500),(830,959367336615452819),(831,871608923411475771952847912968),(832,152458630924802334858062705820768063848457),(835,1585320401255530525),(836,309519165997544756919495245870),(837,1013431426018943123),(838,12987070831177568526368),(839,4612140917726900461600),(840,13429734148748914294828),(841,13429788193594314162220),(842,307042076661112988414421516332),(852,5132043909859618804046894355202205),(853,1135039063399170220),(854,1135037413527748780),(859,3136252754899148898312),(864,8855513641600037798089),(865,131957436039342),(866,131407076245678),(868,11806353092076257017881),(870,178283314408939000453610389508),(874,968374535534575763),(882,77380144848943670346965168),(883,29319919473846178935898120),(884,7121303503895436451997),(885,77380587593335931865112749),(897,6896247071900905226262980759437316),(902,138555311210682),(908,67102725648525156399825031),(909,70126220933327874010955926),(910,14020088505352482988085),(912,76472859940697968619978892),(913,8523427210626784854149),(926,1040457422434017446),(933,3481969),(935,3481897),(936,16711860288),(937,6003850754157854623380473691291652),(938,8560320698775009263749),(939,279803768724151286813908172808),(940,257515709381291294091886379016),(941,13577312602188096856112),(942,1823994134176776196),(943,3318039),(944,1842008532686258180),(945,2150116177182228783602249391816713),(946,29319845709414272392757277),(948,5132043908952739868304146605154438),(949,10330505466592283009046),(950,3547445),(951,42540427859498684541034913448173207702),(952,2292184663456931848695686485114912),(953,3318025),(955,3318029),(956,3350797),(957,4612122919273994256444),(958,1878069770600489028),(959,557140118928181498678174949518),(960,3481873),(961,5050891988822588355237347967967257),(962,7932955736241568268423),(963,495449289687171103),(964,1932166842198753312),(965,72845418376549429549342860),(966,2435105338364073656324),(967,66196547783641049131622548),(968,3416373),(971,8523251546600273862791),(973,3514649),(974,3547417),(975,84627943648308485461057558),(976,66498484090639526938181777),(977,25692072022796618007052313),(979,262470492037476332793191841836),(980,3547421),(981,1071983720074371111),(982,3547423),(985,3252519),(987,224853215207430),(988,136903560601684),(991,169335864131637),(993,3547433),(994,1769972931565568044),(995,9335047910074916995096),(996,1783483730447679532),(997,12986944728738600443921),(998,1819512527466643500),(999,1842030525603495980),(1000,42041723999407240355317562715971682449),(1002,89464237222577360865640473),(1003,117658348167263),(1006,279807698323500492044639010848),(1007,72845455265533977341075596),(1008,53198639737299335484866695),(1010,257511175503508768520681955336),(1016,3547457),(1017,3252549),(1019,3252585),(1021,3318087),(1024,3023177),(1025,25692551678678227757473798),(1026,756683907134595081),(1028,20605326109423714648438051064108302364),(1029,14942340130748496445506),(1030,10330415394599735599109),(1031,3318109),(1032,1080981019094589574),(1033,80273342496881),(1034,1126024165952250003),(1035,257520848090832965900827885576),(1037,16711852214),(1038,871608923411475773052359835680),(1042,567044850418962585529831628948),(1043,77380144655278989489971345),(1045,1031448572636569773),(1047,76473782525628771802038429),(1048,67103463518287554891948182),(1049,3914975527847423274356054047203469),(1053,4612122914324513988633),(1054,7748474768760792842387),(1056,3416421),(1057,3481957),(1058,1441187618040832017),(1061,89464237222577361335427080),(1063,138555177050236),(1065,2271899778577775274351287710793772),(1066,30528070408621319537197064),(1067,954848891298914397),(1068,126453636186244),(1069,614081131044552415654418989201),(1070,11806208974138261053457),(1074,15680200892545407459364),(1078,1153060606586691772),(1080,1387164214124421140),(1081,107598382910851808959569961),(1082,13577312602189103489072),(1088,34156213156235533949059120),(1089,30527775301255134706008105),(1096,136904298790984),(1098,16912449632),(1100,89464237222577360865640456),(1103,138555176460412),(1107,15089819494550180372486),(1108,1335320),(1110,3579082728196763017236),(1113,548888),(1114,136354073264332),(1121,107),(1122,99135754491495030840434713),(1126,16711598233),(1128,16711753910),(1130,72846304058987637320040653),(1136,154487558414356),(1138,131957436031150),(1140,16711688264),(1142,3481929),(1143,1265567026333163540),(1151,7637807818416556556438),(1153,14020088508101866037301),(1154,1080982120351064196),(1155,954875284611965093),(1157,9335137996365679403184),(1159,176475643224084),(1160,4612194980714644938793),(1161,1139543210634780829),(1163,524933726977814206513796030486),(1165,138554573168781),(1167,186922681524277),(1168,30528513220542283947081736),(1171,16711360596),(1172,20771459326487225480858085001590751248),(1173,1477236208014221353),(1175,16711598104),(1179,279807698323392388059114111008),(1186,111225344864155832655675433),(1187,1711436585125765173),(1193,29319845686869884097708052),(1194,279807093712985176152765308945),(1202,517249969098023311461261407400700556984364),(1205,8191322758108935544991),(1208,99135643833552435346219033),(1216,240188780772654411993527296020),(1220,436884901539864605),(1227,12986944728737795022865),(1228,42540326459839134726127979782523256977),(1233,106389641527147772022104089),(1235,12986944720490987782175),(1237,1711436585125814325),(1240,309519165702428384634584989728),(1242,102762421323924269040902169),(1244,99136086640987943144554504),(1246,136349240836228),(1254,1819512527936544812),(1262,9445872508950931841197),(1263,981901280825409620),(1270,2150158270771006118226982751887364),(1271,119861130412236),(1277,1391667815899537428),(1278,1121523316177797284),(1283,131402243891334),(1284,8892402629996791210129),(1289,17614238560735380151424580822902341649),(1294,1585388571379499040),(1296,9335178533710127866013),(1298,1950105372258115613),(1302,626473226892776360596723966005),(1303,12986944728737324933137),(1304,2892057),(1306,6383316631413488566420),(1307,76473745654672370307825840),(1308,563003284097769503),(1309,29319845686869884097691656),(1310,1387155418501259289),(1311,3416445),(1312,3121505),(1314,4612172460519766851616),(1317,131401304367238),(1318,1071984270166614182),(1319,544759509646406076895413289100),(1320,3383679),(1322,981885336094474395),(1324,869299742987010207),(1325,227799103071321209012989624332),(1326,176475173322772),(1327,257520848090801439051752808456),(1328,3449141),(1329,3416405),(1330,1878047778220187677),(1332,3514721),(1333,68725181423645),(1334,1445708813008764960),(1335,2629941),(1336,3449173),(1337,382843355278901268),(1338,29319845709414273399390228),(1339,136353871994952),(1340,279803768797938281253037219872),(1341,9445872513900143747292),(1342,869299743725289634),(1344,9224371956933029240979),(1345,9445872508951536042172),(1346,7933005284632488460420),(1347,1153060609605738557),(1348,229253879201812),(1349,626466576951970530033482834068),(1352,1153060608667254963),(1353,8301958157414907936913),(1354,2793781),(1356,1253448),(1357,279804976653788186213557207060),(1358,3514709),(1359,1153060607593250925),(1360,9335052421375286984858),(1361,3579051200253008257049),(1362,111225344855152483302244369),(1363,279807698175895011507852148768),(1364,3121461),(1365,209460992057364),(1366,563000534983155732),(1367,1950076232515354632),(1368,1531279404348022804),(1369,3449113),(1370,62871558931741709610090631),(1371,240188176051521727687804821529),(1373,1387164214594281513),(1374,563000536661000252),(1375,229251731456020),(1376,229254349103172),(1377,9335178533711067709628),(1378,4612100385331395133472),(1379,9187550532977523703905),(1381,136903425990740),(1384,711652310518341665),(1385,9335097462319832735945),(1386,62871559003799854209179781),(1387,1441205211434975263),(1388,3449161),(1389,1139543212379906212),(1390,1121526065091354820),(1391,257520848090832965900962103304),(1392,2629913),(1393,11806208974137992618001),(1395,5132046386949029094871831582154940),(1397,76171182117838041390874820),(1398,9445872508950931792053),(1399,3449129),(1400,123314344747336099095494722),(1401,13134536684180303421481),(1403,1720435537305149471),(1404,4612122918174146920480),(1405,623994323909329235074650570885),(1406,5132068668962635871980456785469597),(1407,180875367579668),(1408,89464348029142593159110694),(1409,1585320400517324825),(1410,1445673074249875476),(1411,1126024165750956215),(1413,1531277205324603421),(1415,7379454324941129851014),(1417,1711436585461260333),(1418,10330505465492771381255),(1419,2398355985748044546068),(1420,12987016787981905764384),(1421,864776896871931929),(1422,4612122919274463854624),(1425,4612172442924828983328),(1426,37782916796561984512720921),(1427,3514697),(1428,2292169806059954773563903186337800),(1431,1017933926738911410),(1432,8191196642473344655502),(1433,9445818464106941358256),(1434,34155733495824480477544465),(1435,1531279404817883209),(1438,99135643779503741924089881),(1439,574473397570256365454703108116),(1440,123160269267102),(1442,14647012049144898576388),(1443,279796513545776008663348224020),(1444,136905305366640),(1445,8523404684932469547160),(1446,1085494519158989007),(1448,19647332181193240051105812),(1450,1720437186371239983),(1451,1387155418031357977),(1452,563000535318700052),(1453,4503148070659668846165739286274198),(1454,4612100396326712680473),(1455,89464679944432381115809817),(1456,105565935476894),(1457,111225344855152482161532969),(1458,12544240884268099248148),(1459,1121523316177813670),(1460,229254349103124),(1462,99136086609449551411879961),(1464,1531274456545533977),(1465,4612194980714980483113),(1466,9335097462319832473764),(1467,475423382946137693177195593753),(1468,99136086640987943144570948),(1470,131957435981998),(1471,14610298737421724516418),(1472,851279847053607069),(1473,1117010917370028164),(1474,15089945617330784911409),(1476,1261083214357930004),(1477,18135842811238431282331656),(1478,163281033789460),(1479,12138412504199987634217),(1480,27808430103891370167156756),(1481,900799097895395409),(1483,5192923328738667914020240177209492),(1484,869298643609600157),(1486,1265562078530797588),(1487,62870046294220767264604295),(1488,72846488539933675336818864),(1489,8781695141208258961583),(1491,1387164214124249093),(1493,76473745654667421163258044),(1494,3579051193653321211926),(1496,8560320698771720708229),(1497,616566985794377865346520776836),(1498,12987070831176427577376),(1499,1044962121505898659),(1501,10330469437794794242065),(1502,13614165544744260255752),(1503,8855301943827497287845),(1505,6494006103054195196039),(1507,1139516821281816738),(1509,1130533264211607716),(1510,6247616059698279057990599152410644),(1511,99143944953953997900292164),(1512,41543060570417834259477853543242899606),(1513,27808430103891370167140360),(1514,12544222866020157857817),(1515,14647097636781151133702),(1516,77380587498732848208527522),(1517,869296994543485073),(1518,123314603042287727034376258),(1519,1139540462862303411),(1520,539803519761609985081052635269),(1522,1069614349934332331267163815968),(1523,11806425149670160670752),(1524,1080990367828746281),(1525,17614238560735380225243086713983975468),(1526,3023129),(1527,1585320401322631193),(1528,1116998822943662096),(1529,53199119357155448965939336),(1530,12987016787981436035104),(1531,1387155418836803613),(1532,1035942826683719814),(1533,9445872506201683009693),(1534,16644579509),(1535,1117018059497611305),(1536,1531277205727518788),(1537,8892371093253319286929),(1538,1585320401255964704),(1540,10330559504839942021139),(1542,3579091739247865233428),(1543,13577880060690558484528),(1544,66196547657539709675143308),(1545,9335178530960543547549),(1547,1153060608063275196),(1548,187470759501844),(1549,3726625148993387438100),(1550,10330613570575056158737),(1551,1117010915759415428),(1552,990910129816895557),(1553,77380587593332631719485585),(1554,62870636594538024132509831),(1555,10330559509787811454981),(1557,77380144848956864352092305),(1558,954878033391034500),(1560,990910129817288852),(1561,20771479621279251839931340023090495532),(1562,8449599695888791535749),(1563,8523395679382683246727),(1564,99135754491495030974652441),(1565,1441220604597854240),(1566,262472608284849956900842233900),(1567,108312969494662),(1568,10330505466592283009044),(1569,1589788262325731336),(1570,9335137996365948010660),(1571,1531274456545304595),(1572,1585320401322639391),(1575,257506036793989630105254789128),(1576,257506036793989633953746812936),(1577,990910129816248341),(1579,6973283637760729841684),(1580,77380587629366377950445736),(1581,7932955736241568268447),(1583,864795044384989340),(1585,1589824000480419869),(1586,14905446628855839596585),(1587,131957436039359),(1588,8892375605650314944687),(1589,9335178518314481852525),(1591,633901773896640259143288258580),(1592,1040457421494231173),(1593,7932969247040450379935),(1594,257511175503540295367743766536),(1595,8781695141207319584934),(1597,2398315440155648008200),(1598,111225344864159681416273961),(1599,62871706577752443885592712),(1600,72845344589573134576918664),(1601,11806353092076257116189),(1603,68010120971497080356036754),(1604,9335137994716412084412),(1605,116561655931021),(1606,3910970977696532979718),(1607,98967322140813),(1610,131957436039345),(1612,887308094182588581),(1614,1153060607526084765),(1615,9335137998564367016093),(1619,1878056575655550996),(1621,8560329705974398263431),(1623,9187564042126802657476),(1625,619042261483807790925434208406),(1626,131957435777167),(1628,70126147164364328548991125),(1629,12986944727637813633041),(1631,42540427899124553931712959405897261206),(1632,131957302001805),(1633,9335178538108174434461),(1634,10330316306611035054088),(1637,963869286774013973),(1638,4503234731298638596562915014361230),(1639,1744920),(1642,77380144799411770892746909),(1643,2150098845719631791801134525636612),(1644,1585320401457225760),(1645,1711436584052072501),(1647,136903425425432),(1648,1116979029519540358),(1649,2515281262251981731506388558430236),(1650,12839492374438441771036),(1651,995412629462950021),(1652,954875284611965077),(1653,71335183677961894102401192),(1654,1121520016099434630),(1655,1441187618107940889),(1656,15089914069593136472110),(1657,2109610781212689651809977171755033),(1658,89464347903039054343864345),(1659,62870046285209169761992837),(1660,8782540869556344792471200375939080),(1661,4612122914324849532953),(1662,89471357805394803795492870),(1663,626467786025566774630070681732),(1664,1878047777884643353),(1669,93091014645392451370721300),(1672,11363487112520941248532),(1673,59847953106111429574983815),(1674,14610330271413866733609),(1675,119688268305299409180672066),(1676,1387177408666705956),(1677,3910993502291739598854),(1678,119860593524918),(1679,126458468614348),(1680,12101532538946816909380),(1682,819754098429173781),(1683,6641539518845151330325),(1684,59243416400319521383055493),(1685,14905446628856040955950),(1686,8264952076524132671509),(1687,810733705034899477),(1688,626464157218677831915835392145),(1689,17614096554156082120668585983861948447),(1690,76473450434700800018735264),(1692,1116993323573371012),(1693,8855482117502895767718),(1694,1116978479696093205),(1695,279807698175895012607363776544),(1698,1117016417478754461),(1699,1117016417277452433),(1700,1117016417612955807),(1701,76473450434699699634307231),(1703,77380587539282836839481501),(1704,69219231389185426411004063),(1705,1589817402068475933),(1706,6653432566578965862614287772098630),(1707,5111761501465225093730987721425028),(1708,279805883643345844957060694033),(1709,1085493418036633764),(1711,9150301219222755262596),(1713,279808000481105357465559973932),(1714,2535563671855448907461402672087084),(1715,1117012568047149199),(1716,12987016787981905371153),(1718,70126220964835477874401430),(1719,34154847921514998585786385),(1720,6752310067929776644246),(1723,8117288054694178029629),(1724,4888635188480499354405059534512278),(1725,59543433953165718772588552),(1726,99135754568056224505733137),(1727,136905372803172),(1728,77380587354611612617293917),(1730,10330613552982870097937),(1731,1121523316176773159),(1732,1950114167545733140),(1733,1535783001827647508),(1734,6862963503626974257287),(1736,72845344585069535083765900),(1737,1117024664284897353),(1738,77380587593332631518183569),(1739,373889326887302675329947213832),(1740,9150648037628500541540),(1741,8560329707621518287023),(1743,981897982156275784),(1745,9445872513898667016349),(1747,77380587593326032367927453),(1748,28412671639275495575904288),(1749,5030582337589516297595698359279764),(1750,5192893616968946859784893688610984),(1752,1139540462795194525),(1753,626473528865958842727098843298),(1754,549700692145365843807275499662),(1755,62569327476838052316414088),(1756,4868293345967529398097962876371080),(1758,1873533183275270192),(1759,9445872513899338244253),(1760,4058720589364582416415),(1761,240188780329932567419241570324),(1762,279803768023161519357078741012),(1763,111229919670200760267186217),(1764,8523220018653901873302),(1765,42041541452770861791971978035911262340),(1766,9335097462319832473733),(1767,1000352269977598010409617891360),(1768,1878056576125411401),(1769,9335083938325132976273),(1770,29319919473864323226796049),(1771,2292162368747832821461460438949908),(1772,619038331847659695132846284983),(1774,10330505479785952739345),(1775,1130507972356915350),(1776,10330469431197724491796),(1778,702645111263600673),(1780,77379554490089513927573649),(1781,1000289707808124493122297569312),(1782,1878056573507805204),(1784,626472924403044530714580517032),(1785,17614096554156082120668583234478899241),(1786,1265567024185417748),(1788,279803768797938268057018507284),(1790,5192923322692747408753945948192913),(1791,348491185451018102745894496329701396758673),(1793,53171412006145085557749886066492489732),(1794,66498779238544706290983045),(1795,67103020796430335752716433),(1797,67405252188283597323616392),(1798,7046949003121733664788),(1799,8523413689382341042342),(1800,1387144422915022873),(1801,633901773564526861556913553436),(1802,76473450434700800018342033),(1804,89464347903048400192700433),(1805,1031444175731146949),(1806,1000352269719303060980098236441),(1807,1130534363857469609),(1808,756683909819277361),(1809,62870046294216368882516103),(1810,76473450461726243993059496),(1811,1117002668414541833),(1812,864791194482745397),(1813,277330607695589446404731625488),(1815,9445872513898264404125),(1816,8707908163813708112085),(1818,30527775260712291088408584),(1819,67102725648525156399890567),(1821,12986944719391476154397),(1822,1441187618040913952),(1823,15089733919008555704326),(1824,1044961022799651021),(1825,594281345004146902877802709192),(1827,141304224686144),(1828,34894600577302267257705058428634787009234492309548),(1832,4612172442924828844057),(1833,8782540869556344792471200375971848),(1837,4169459609948045778975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18021c3c6ab19d5 0x67c42b871d1482 0xec6341891b0566 0xaac0cf88571639) (w 0xe1c1d8862b055a 0xd040e687d715a2 0x173c32184d909ba 0x35b4216846f0d86)) (q (w 0x3cc07b866f01de 0x15dc32c8611158e 0x15bc4fa839d063a 0x6c2fb805d06ba) (w 0x12041c340ef801a 0x1c3409682850cce 0x2b1c00680ef0e02 0xd7418e86590c22))) (q (q (w 0x11bc57540ef80ba 0x3bc24584850cce 0x18440b8844d098e 0x355a077c05d0cb2) (w 0x131c18e8d6d11ca 0x15942ad8529120a 0x19643088ac701de 0x33ec4f040ef80ba)) (q (w 0x1e0c4e940f39452 0x388459280f7929a 0x110406d80d501e6 0x1b0c3338c9505b2) (w 0xfcc56385690ab6 0x17dc2408e43019e 0x1a0c02e86110cb2 0x27f4116802d15ba)))) (q (q (q (w 0x3400d80ef0872 0x1964308848108ae 0x33e077800900ba 0x19643088cb5158d) (w 0x4b6267851a81ab 0x2b1c09680d501b5 0x3562fb86590c22 0x22aa079c0f3118d)) (q (w 0x3c20b8c3ab067a 0x7ac07b839d19f6 0x2b1c35780f302e2 0xd74315868315f6) (w 0x18440678aeb187e 0x24005805d0cb2 0x3c6006801b01de 0x2b2c2d183650e39))) (q (q (w 0x18ac34180f1113e 0x2bac57d841b187e 0x1844006801b019e 0x24005805d0cb2) (w 0x12cc45140cf81de 0x168c67d8a6b1156 0x2c92078c01b07e6 0x3c445c893b05e2)) (q (w 0x2b7411980350d06 0x10cc39180f313ea 0x15dc2b78c710aca 0x184402e80ef019e) (w 0x176006801b0cb2 0x13ec5dd8bed0dad 0xf5447a40cf85e2 0x1fc43ce81f10d92))))) (q (q (q (q (w 0xe6c1cc886b11b6 0xbc44d489370dae 0x444067889b03d6 0x384415080e881df) (w 0x3a64d4879d0eda 0x2dfc07488230a79 0x3bc27884e9081e 0x11c4007857f1b72)) (q (w 0x116c1f985f71696 0x226c0f589a9003a 0x1abc4ea8111019e 0x94428186c281d3) (w 0x226c074864308f2 0x22ec4ea8111019e 0xb43418565127a 0x1c8c56e8c8f0466))) (q (q (w 0x2b1c35786150866 0x184402e865915a6 0x236a074c00d0036 0x37403181f118f6) (w 0x128c34a40ef81b6 0x13ec06785d714ea 0xa94077889b166a 0xa545ba8215191e)) (q (w 0x136426e8b310526 0x372436180e50972 0x4443c388f5027e 0x27544d482f103d6) (w 0x184430a893d1176 0x6c08e870f0d5e 0x106c2b2831d001a 0x340748cff098e)))) (q (q (q (w 0x1964226805d158e 0x1ca2067c35d0c22 0x29a449b838d143a 0x2b42074c6d710d2) (w 0x3a40e78de516b6 0x35606a8e211726 0x1a94647802d177e 0x1abc56e89fd0d06)) (q (w 0x372c08e83f3158e 0x196402e835d001a 0xc4c06a40ef8c22 0xcc3158b750d06) (w 0x14b40778c3f005e 0x15546e587050dee 0x9441a2848109b2 0x2b1c35786430cce))) (q (q (w 0xd7402e811d07e6 0x19643088529001a 0x73c0e58ad081ab 0xd242c6876e81df) (w 0xf746e040f1839a 0x3a607482f111ce 0x13d449c8e5b11e1 0x153407780f101d2)) (q (w 0xcfc38383f30e0a 0x1a8c6e5800f07a2 0xa0c16c8ceb0d06 0x113c31e8b7d18ce) (w 0x184456386af01aa 0x341ae805d0cb2 0x22ec3c189c281ab 0x33c1ae80d5127a)))))) (q (q (q (q (q (w 0x273c18b8948819f 0x3400d89b706ba 0x27c446389e10aca 0xd7c0de88c3019e) (w 0x82c4e140cf837a 0x156c45d89f106ba 0x6f406785710ade 0x1ccc1ae8256819f)) (q (w 0x6f4006805d019e 0xd747128baa80bb 0x2cbc00740cf801a 0xa4c11b86990636) (w 0x30b46d640d599d6 0x35434d82330c52 0x22c42bc8111167e 0x31a4006801b06be))) (q (q (w 0x267c4c6890d0cb2 0x3561ac8611019e 0x30fc18e852d0539 0x263c32c86110a52) (w 0x10f414284850e1a 0x18a43158ceb0072 0x1ae42fb80d50dba 0x343088659158e)) (q (w 0x2634067899f0b46 0x1741ae81ad06b2 0x263a06ac1bd06b2 0xd6406a80e98aca) (w 0x2b1a06ac05d037a 0x3be32c861111ca 0x267c57585a31af5 0x266c4c584f5131a)))) (q (q (q (w 0x3c46e68dca81e3 0x266c4c589330ca2 0x73c0658b1a81e3 0x1e743e18155006e) (w 0x190c26e886b047e 0x372c5be86c30da2 0x33ac1c383130d06 0x17dc077812d01e2)) (q (w 0x4443088ac70d5e 0x3400d84f5131a 0x24cc03c899b0ca2 0x22c42b2898b06ba) (w 0xde32c898f0ad2 0x1104368880116d9 0x1afc67586670d06 0x24cc32880370506))) (q (q (w 0x15944c5835d09ea 0x184456386af001a 0x263c2b488b11336 0x1740de80d50cb2) (w 0xde02e898f0ab6 0x8dc240800908ad 0x2b744fe8aeb055e 0xda02ec6590c22)) (q (w 0x279a01bc1bd06b2 0x8ac43c40d58ad2 0x280c17889ab0ca2 0x27fc4c888bd138a) (w 0xd642b48561127e 0x2b742b286830036 0x356444e40ef801a 0x390c088865101b6))))) (q (q (q (q (w 0x264445e89d7138a 0xb642b0893f13fe 0x2c1c1498d9b1746 0x1a8c00787070a56) (w 0xd642b480170c22 0x15942ad8c8f0036 0x2b741578237005a 0x110432c89fd001a)) (q (w 0x1352077c0ef089e 0x271444e81110ca2 0x27fc4c888bd13ae 0x137406d8561127e) (w 0x9445df866701ca 0x159407786430c7e 0xabc11b855b005a 0x2b744fe8215191e))) (q (q (w 0xd64006801b0c22 0x3a016c6590ad2 0x44457f40e58872 0x2d7c54487ba81df) (w 0x119c2208643047e 0x44403c865101de 0x22f44eb89c505e2 0x156c49f89ff1322)) (q (w 0x196430885610aca 0x6c2b4802d0836 0x6f401b8359001a 0x3be39a89e6805b) (w 0x119a078c84f1405 0x1eec3ff82db1b0e 0x24f432880791a02 0x106c02e40f393e2)))) (q (q (q (w 0x15cc4ea89c301e6 0x22ec4f3839d0ada 0xd64006801b131e 0xdc07881bd005a) (w 0x279a02ec1bd06be 0x1c2464340f78aea 0x2c0cf81a10e0e 0x33a421e85c51986)) (q (w 0xe341cd886d11b6 0x275420d8c8b01e6 0x35dc19840f39386 0x73c46d87910b8a) (w 0x9ac6288c7b0f76 0x33fc10a8c8f006a 0x1e432880f313fa 0x15cc4ea89c30222))) (q (q (w 0x22ec4f382f10ada 0x3bc4c789f1127a 0x1844016805d01ee 0xd64006801b0cb2) (w 0x33a016c1bd006e 0x1a5c62c8df11c62 0x3432c86110e66 0x15b42ad89e680bb)) (q (w 0xcc406a8d2c819f 0xe744d5887f0eda 0x35600d899113ae 0xcba077ce511175) (w 0xe7407788f31a4e 0xe0a077c98f0036 0x16dc11a800f09ae 0x3de3858dd881e7))))))) (q (q (q (q (q (q (w 0x181c07983cb0ba6 0x3ce00686110c16 0x6c1ce8d2f065d 0x4b60fa83c8823b) (w 0x24ec4e0807918f5 0x4b408e88d91172 0x3bc1f5898f01e6 0x3542b985750ac2)) (q (w 0x85464780350526 0x32bc341869b041a 0x6c56e89fd1766 0x19646348359001a) (w 0x33c02e80f10c22 0x18ac29f8dac81ab 0x183436f805e81df 0x3ce39f85610c12))) (q (q (w 0x190c007834101ed 0x17c26983cb09b2 0x196430883c90c1e 0x270a02fc009001a) (w 0x18ec3ca8155100a 0x80c4ea88bb0222 0x73c00d838d0796 0xb74591898e81ef)) (q (w 0x1c2c07286b90de2 0x476006801b0cb2 0xd042458ced16cd 0x47414e838b0a62) (w 0x17402f81cf01ee 0x33a43418c8b0aea 0x10f4004800b0636 0xa4c2c880f30d32)))) (q (q (q (w 0x3439f80ef0d36 0x19642b98bb718d2 0xa7202fc6110ac2 0x65a079c70b0b12) (w 0x14c42e98b0706fe 0x164402f860b01e6 0x33a421e831b0016 0x3bc34d86990526)) (q (w 0x158439f8c8b176e 0x1964634800d0ae6 0x2af202fc05d0c22 0x17c4f340ef873a) (w 0x3c406a8359019e 0x1a6c1e440f380ba 0x199207bc62b1972 0x326401c82a5161e))) (q (q (w 0x55444e81cf01ee 0x1e43f4879515c6 0x34b44e28c8b0c76 0x15a42948565117a) (w 0x2374077859701e6 0x26444eb839d14d6 0x35420d805f127e 0x3400d8659019e)) (q (w 0x174078861106b2 0xd7401b81bd005a 0x1314300402d837a 0x17658286c8806f) (w 0x204a02fc64b07e9 0x26e2067ce0501a6 0x109408682110ffe 0x9e206ac64b00e2))))) (q (q (q (q (w 0x329c3f440ef884e 0x13d453a85a101de 0x20d2078c1eb0842 0x13d40788603194e) (w 0x6c69280f183d6 0xd9c4b6897f12de 0xd8c016897b115e 0x23344bb855b12ea)) (q (w 0x260c4bc88d112e6 0x3ce1ae826d06ba 0x7b46be8cf9100d 0x15844bc40f780ee) (w 0x25cc15a801b000a 0xb44bd80f31262 0x15a4457881b12ea 0x4764bb856512ee))) (q (q (w 0x22c2096c8d112e5 0x1c5209fc35f06b2 0x22ea0b8ca9d10fa 0x67e2ba81978ac2) (w 0x2ac20dec5611279 0x240a0b8c68502e2 0x82e1ce81111556 0x24ec5b985571279)) (q (w 0x82e3358b730416 0xad42b983591315 0xd64499420d823a 0x474335820b041a) (w 0x8360cf802d01e6 0x834105856d1319 0xd6401680f3033e 0xd4c00d419f823a)))) (q (q (q (w 0x67e08e819f0417 0xad44c682f110a9 0x2752106c89100f2 0x3d410681110ac2) (w 0x6f433585730036 0x15d4079802d032e 0xd4c0cf884f023a 0xad44e140f5823a)) (q (w 0x24f44f488bb13aa 0x263415a898a832f 0x15b407a419f9326 0x3d42b089f081eb) (w 0x6f643287d881eb 0x273c15a8569118d 0x156c4f0420d8aca 0x6c4a48a0b041a))) (q (q (w 0xb4079811d06a6 0x4c43b5420d93e2 0x27d45b989e88457 0xe3437b8c6a8467) (w 0x172c5f385490db6 0x332c3f6841b10d6 0x9fc5948cf901f6 0x27a427a80790512)) (q (w 0x8cc4e1827b032e 0x1d4400d82f103d6 0xd4c1af820d01e6 0x22ec0168617023a) (w 0x3cc49e811d06be 0x8ce079893c832f 0xd4c00d81110f71 0xa766f687e884af)))))) (q (q (q (q (q (w 0x1f643a78d1b0ba1 0xbc414e83fd065a 0x2a6c1cc838f1186 0x1934144806703d6) (w 0xa766c4883e8513 0x95c13d828913d1 0x6c10680f3005a 0x8cc0cb811d06a6)) (q (w 0x4741af88bb0ea2 0x1744020826a832f 0x1fa43dd8be707fa 0x106178864d043a) (w 0x414119c55b19bd 0x8ce08b823284af 0x337c2108565116d 0x1ac59442898ab6))) (q (q (w 0x22fc3268565116e 0xab645f82f1043a 0x10442082890c3d 0x6c10e81971186) (w 0xb445f864d06a6 0xd7c455820d027e 0x22fa16dc0f3023a 0x251403d42898512)) (q (w 0x17441358243058a 0x212442087c310c2 0xab43ae87b50c3e 0x193410e88b30512) (w 0x22fc119825705e2 0x3cc455820d005a 0xd7c1a9801b032e 0x47409f82db03da)))) (q (q (q (w 0x159460d88b680f7 0x1ec66788bf19be 0xd7c079802d1156 0x65c08e83530036) (w 0x6c6f6804080f7 0x834461811d06a6 0x271a020c07b03d6 0x27644d78565062e)) (q (w 0xd4c00d802d0082 0x1ec0cb88c3023a 0x3c42b289388083 0x10449a89411276) (w 0x6c10680f3005a 0x65c461811d06a6 0x15944c5404180f6 0x24cc4c9898d056a))) (q (q (w 0x6c1ac80f3005a 0x1ec0cb811d06a6 0x2f943f686c881e3 0x13d403c8cf904fe) (w 0x8ce32682f103d6 0x276411985651381 0x104088893b0222 0xd4c00d80f3005a)) (q (w 0x3c41068197023a 0x1060cb855b00f6 0x2b5a03dc55b1275 0x3c60ee85df14da) (w 0xad40cbc0050035 0x8ce2ad89d8841b 0x90e15a855b13c9 0x95e1c783d71105))))) (q (q (q (q (w 0x271415a85691179 0x4246eb427f8aca 0x15944e242898736 0x279c2ad89d7056a) (w 0xd7c1a988bd0036 0x3d402089f7127e 0x10601680f3023a 0x27dc13f855b13ad)) (q (w 0x29bc19840f3805a 0x279a07ac11115c6 0xd7449f40f381e6 0x25e4105897901e6) (w 0x4760cf88b081e7 0x27a44e182b51175 0xdac15a88e8833f 0x24c400d825b115e))) (q (q (w 0x2c5a13fc36706c2 0x3ca156c3dd03ae 0x67c49e426d84da 0xd741af83530036) (w 0x15b42b0857313aa 0x474499419f805a 0x3cc0cf826c823b 0x239c15a88f081e7)) (q (w 0x9b65c081a0833f 0x25dc2b4820d115d 0x25d4016820d92f6 0x24c216dc81b01e6) (w 0x152a197c2db06ce 0x25b41b1801b19f6 0xb6c498892f065e 0x3032096c12d01e6)))) (q (q (q (w 0xb6e2ef8103150e 0x1db41fd82971399 0x19e441187e91016 0x2f542d28a650bfe) (w 0xd244698e291aa6 0x25fc4b782db11d6 0x1c1c2bf896d03d6 0x25ec13f8421115e)) (q (w 0x24c41b18d250036 0x23444b98733041a 0x25d42b4802d01e6 0x4b44c389770ab6) (w 0x165c27e432f8082 0xc3c20188930e4a 0x1b9a19ec909060e 0x1bcc44984e100ea))) (q (q (w 0x7ac34e833d1b2a 0x387c16d88ea867f 0xcfc68e86b90be6 0xb6e0f585d50a9a) (w 0x2e445d685971c25 0x5ec37d85550262 0x242435c844f158e 0xcbc16d81eb0842)) (q (w 0x24c41b1801b1a4a 0x25ec13f896d041a 0x25d42b488af005a 0x23444b989770ab6) (w 0x3cc09689870e66 0x384a0bdc0410cbe 0x138425386bb1546 0x1a7419e86f31666)))))))) (q (q (q (q (q (q (q (w 0x3494197817b1a3a 0x8344b6893106c6 0x25d4457842104fe 0x25cc4bb855b0ad2) (w 0x4b44c3873311a2 0x197c016890912f6 0xd74096c0f30082 0x8362ef898082f7)) (q (w 0x38f410c867f084d 0x1e40f583bb06f6 0xeac15a89e484ff 0x369a16dca0f129a) (w 0x262460688cf0b2e 0x24040f581110bbe 0x16946d388ce865f 0x233a19ec9010b2e))) (q (q (w 0x18042ea8bf7041e 0x13843b688351846 0x29d44118a63111e 0x67c19e8b6509fa) (w 0x10840f58111065e 0x305a197c2b51202 0x40c606838d0b2e 0x15446e4819f0bbe)) (q (w 0x1aec12886fd0c8a 0x7ac088832f18d2 0x26bc18b8940865f 0x229218bc8c3065e) (w 0x1ca43e8838d0206 0xcbc2cb8b36865f 0x2c9c54e8d7d111a 0x2bcc07d8d2f108e)))) (q (q (q (w 0x193c00d86f51836 0x1f1c6d3432f8842 0x31a435c8c1b1a5e 0x22ac45f832f158e) (w 0x47407983171152 0xd7c1ac817b0ab6 0x197c09683530036 0x277a18bc02d0082)) (q (w 0x23ca197c5bd0b9a 0xe342a881031b92 0x1aec37e8c170c8a 0x24642488da718d2) (w 0x15543c487c0867b 0x1bec11f83451132 0x1ae42278ac70c8a 0x236419e8597065e))) (q (q (w 0x24ec0f580791c6a 0xb6c18b8cdf13b2 0x5ec2ad811d01e6 0xd4c00d835f06b2) (w 0xb4020865f025a 0xe346c08c0c85b7 0x13340cf8a370206 0x1bec2aa85d50be6)) (q (w 0x12fc5638251068a 0x4444e386b9089e 0x270448a88b703d6 0xd640bd855b023a) (w 0x4b41a9801b06be 0x3cc01680410cbe 0x1c9c65986ea833f 0x25ac0688d790d3e))))) (q (q (q (q (w 0x197c37a86fd0df6 0x4b40a480f30082 0xcbe0888c56862f 0x129c10f8c23112d) (w 0x1c1c6ef8d9f07a6 0x35e434f832f0e4e 0x4442cb821d122a 0x1a74637432f8292)) (q (w 0x25ac02d86f71b3e 0x23c418b832f01a2 0x165c60685d50bbe 0x87445b81eb0222) (w 0x270448a89c71272 0xd640bd855b023a 0x4b41a9801b06be 0x3cc01680410cbe))) (q (q (w 0x2a74623405b833e 0xfc03787db0f1a 0x16944c48d0b122e 0x268446b839b1c6a) (w 0x8740f589c10222 0x40c6e488f080df 0x305c322838d0aa2 0x369c63486bb0dfa)) (q (w 0x271c02d806f0922 0x24544e988b71272 0xb42ad811d05b6 0x197c1a9801b01e6) (w 0x1041ac835f02f6 0x1e74115405b825a 0x187447a88491af2 0x1c941c686830206)))) (q (q (q (w 0xa0c6348db3182e 0x236c2e584911b4e 0x193c03c81eb1c6a 0x27a413d87511176) (w 0x6c079802d127a 0xd7c0bd865f06a6 0x270c4fa812d0082 0x17dc2bc865f176e)) (q (w 0x4b4020805b06be 0x7ac19a405b81e6 0x3463ed887080df 0xa9c24886bb004d) (w 0x169439488db076a 0x148c098853b0b2e 0x36cc068879b153a 0x1cc44d85171846))) (q (q (w 0x1d4408881eb00de 0x24f448e89e913aa 0x15bc2b289f51176 0x6c079802d00b6) (w 0xd7c0bd865f06a6 0x9fa013c12d0082 0x1fbc41f805b9a32 0x1e6c3ce879111da)) (q (w 0x1be32787950f32 0x193c44c8b150ea5 0x1fb402d40d180f2 0x1d3c3c88b2714d2) (w 0x1bc06887bb0f82 0x1e45c580ff021a 0x15bc4e1805b8c9e 0xe7467d81eb13aa)))))) (q (q (q (q (q (w 0x27a44d4827b0ea2 0x5ec079802d127a 0x4b41a9801b004e 0x87402d419f9186) (w 0x27644d2893b1382 0x4741ce8cfb03d6 0xb40cf855b0aca 0xd641af817b01e6)) (q (w 0x4b41a9801b004e 0x6f455d405b9186 0x15941ce88b70c9e 0x6d445d813f043a) (w 0xb402d88ab117e 0x6c013835f02f6 0x1912013c12d06a6 0x6b202dc6b9089e))) (q (q (w 0x4fe02080270e82 0xb409f811d032d 0x104013874101e6 0x47612d845b029a) (w 0x4b408e835d1265 0x47602080270e82 0x474074c0e91315 0x47602080270e82)) (q (w 0x4744588569131d 0x47602080270e82 0x65a09fc35f0259 0x6f4194419f99f6) (w 0x6c1ce81ad843a 0x6f609683530c9e 0x6f4455835316ed 0x1040138741025a)))) (q (q (q (w 0x6f607985a3023a 0x6f44a0819f117d 0x3cc08e813f02f6 0x67c49c41bd805a) (w 0x4fc0bd81bd116e 0x4fe08e80f3005a 0x67e09f85b91385 0x1eec3ff892b01a1)) (q (w 0x9fa0dec21d0f2a 0x1d3c5938a690fda 0xd1c03780d10f82 0x6f43c888411a32) (w 0x8745c580ff021a 0xe7403c81eb0c9e 0x1400d823300df 0x47409f88c3005a))) (q (q (w 0x6d409f807b01e6 0x65a03dc19f027e 0x27a445d893d00de 0x474079802d00f6) (w 0x5ec493819f1186 0x90c00d406f827e 0x232c0168a0f000a 0x1ccc4e989f50ad2)) (q (w 0x160798041004e 0x1bc002835d1299 0x1040138733025a 0xb61a9812c800b) (w 0x275467d8a991175 0x1ccc079856513ea 0x116c08e8041004e 0x15bc016801b000a))))) (q (q (q (q (w 0xe740b84005800a 0xacc35640278222 0x10617a8dd4805b 0x358a037cb1312c9) (w 0x7dc5cf407b8732 0x3ce2e68a4e81a3 0x16dc08ec0150c5d 0x472096c5c30d16)) (q (w 0x26428f411d8032 0x4fe00486330332 0x1b220b8c6b10d11 0xb143b8417b8fe2) (w 0x173408e419f8576 0x1ad405741b58b7a 0x7de03c8332837b 0x35a2115c38f162d))) (q (q (w 0x2722119cd851462 0x1450a4243800a 0x9fe00288c084f7 0x2652153c00512f9) (w 0x1450242bb800a 0xc5e002894285b7 0x31fa014c3030051 0x33a194c2010622)) (q (w 0xcbe2e480a11786 0x252a19ac66118ed 0x14c5fc4317862e 0xf1c04f854101ae) (w 0x10dc608839081af 0x339c04c8c31186a 0x4ac00d433d83e2 0x7340c481ca867f)))) (q (q (q (w 0x4ae095826c8313 0x1d1c4b586f70e55 0x27720e6c57b07de 0x42414b426d8e76) (w 0x1f7c1da434183c2 0x13bc23543458142 0xefc00d43478c6e 0x8be117801a86a7)) (q (w 0x4ba19dc33b0035 0x49c00d412f8646 0x47e08f801a824f 0x6a1a7c34f0035) (w 0xc5400d435186a2 0x8c6118801a862b 0xdba1afc32306e5 0xc8c1b543618646))) (q (q (w 0xd96191836c86c7 0x8f211bc323046d 0xc8c11c423d8646 0xdae1e1801a8473) (w 0xf3a1b6cb810035 0x2ff400d436f8646 0xc6618c801a86e7 0x6a1b8c3710035)) (q (w 0xc8c62f4387993a 0xe46510801a8717 0x6a1d5c4c30035 0xc8c07643b19516) (w 0xeee191876e81db 0x11721dfcaed0035 0xc8c1e443c38646 0x48e091801a8647))))))) (q (q (q (q (q (q (w 0x6a1e0c3c10035 0x1c8400d400d801a 0xf2e3b4801a8793 0x14f200dc12b0035) (w 0x144ed4025804a 0x11a21e7c9e30257 0x34a2134c2690f56 0x85c19843d1824a)) (q (w 0x54603a815087ab 0xfbe2dd85c90239 0x18c21fac00513d5 0x100e34c86f3094a) (w 0x362207c7f101dd 0x31044e844258112 0x32405583fc885b 0x3261db899c8157))) (q (q (w 0xede2c384a71169 0x10c647e82ad1191 0x131a21ac1f519a9 0x3450b443982be) (w 0x177c0564457930a 0x74e0e98c48815b 0xa144508bf117e5 0xd5e1ab898488bb)) (q (w 0xff440e85d91be5 0x7743f487ff106a 0x49408d848288df 0x49621382188237) (w 0x1df210cc3f513e5 0x11c62d18b590b16 0x27ca1d4c3a90c75 0xb841ca44758ab2)))) (q (q (q (w 0x122e34a86da872b 0x1032251c74d1a9d 0x10c3b044a7858a 0x12ce27b89968087) (w 0x381225fc5c90f41 0x130e2e583bd0402 0x7ac262c4f5015d 0x13be0888ddc89a7)) (q (w 0x682278c3db16a9 0x2a4227ec099024e 0xf941da8dc90e9a 0xe04314451d800a) (w 0xb3c32343818222 0x14b40a18554859f 0x149e27a88088a3f 0x1cb2296c117174d))) (q (q (w 0x37a2298c73906d6 0x1468f453f8bde 0x179c45a4543916a 0x193c65583168a8b) (w 0x33040ce454b8c92 0x172c60981610adb 0x1d741bd456f8e12 0x4a419e4571901a)) (q (w 0x52c1278d70867b 0x15ce7248602849f 0xbaa2bac34f062d 0x1f922bbc6610a2e) (w 0x84021457980ee 0x1e32010c46b08c6 0x2fb455240438092 0x1d5a235c2f31b0a))))) (q (q (q (q (w 0x103c435458780f2 0x103e1788c7d1a7e 0x119a0c4c0570311 0x1f2a2c4c06b0096) (w 0x90c4e8458b8bb6 0x16462b482188487 0x164e002856113f1 0xffc1eb82e70f9d)) (q (w 0x16e671e8cf107f6 0x72c0e380b11abd 0x13162628a268b7b 0x388a2e7c44f0239) (w 0x75c46445d380a2 0x9fc46441d791fa 0x23222ecc35104ff 0xd440f0c8e303c2))) (q (q (w 0xc3415b45e78416 0x1a7c298460787ca 0xaa40e646098b8a 0x388c05880530a82) (w 0xf2c2af809f0c1e 0x155c1a488a11a8e 0xd440e783f30bda 0xdac2ec81e70416)) (q (w 0x182414282830b8a 0x14e10589f30bce 0x5142f681890695 0xec41e089f30313) (w 0x2ad20e6c609062a 0x19cc23b889b013e 0x1bd41e08b750312 0x8c435281231796)))) (q (q (q (w 0x14c0e68afd001a 0x73c18a82830c12 0x17640f3820b069e 0x10e2006c5e70b8a) (w 0xf241b8819b0062 0x14e2e2836b0782 0x27cc2f6824f16b5 0x14e18a8053028a)) (q (w 0x5420a85ed12d5 0x1a7400789ef0032 0x14c46a586f70e0e 0xfcc00680530722) (w 0x82c1a78351039e 0x82c49685e70b8a 0x83c04f8198801b 0x58c24780bd024e))) (q (q (w 0x17b418c81490b6e 0x111c1a984fc801f 0x174c4de40158b7a 0x2843ef836d09fa) (w 0x7ec6a280151a92 0x5628c83150696 0x1e2c0df8d450339 0xdb404f830d009e)) (q (w 0x6628c83ed07d6 0x6427e8d390029 0x112c0508d48802b 0x14641b68639016a) (w 0x34e411a802880a7 0x35146a481fb016e 0x66a014c5190b86 0xa400a815f023e)))))) (q (q (q (q (q (w 0x56450801900a6 0x660e483430389 0xfb41f580a70035 0x82c0e780148053) (w 0x24b42ec81e70bce 0xb1c1a540158416 0x6c0dd81c101ba 0x4740508a930052)) (q (w 0x5c18a860f0c36 0x73c2df853f067e 0xfcc00687470bce 0x6200dc0150416) (w 0x131c0b185e90162 0x6c288813f023a 0xcfc33e856b0a7e 0x1d1c2f381cf0b7e))) (q (q (w 0xfcc006820b002a 0x64058800e8037 0x82c0b185e91332 0x14440b6857a801f) (w 0x82c096800f023a 0xa941b8400f802e 0x6342bd80dd041e 0x141c00c81930322)) (q (w 0x3c2f780b70a7e 0x179c1a78351039e 0x3400a8747002e 0x3e00d820b07e6) (w 0x36455a80890911 0x14fc00c815f0322 0x6628a85ef016e 0x57c0e084250905)))) (q (q (q (w 0x28416483c10332 0x64096811d0c1e 0x73c00785150c36 0x543a380170bce) (w 0x22841f9800d0416 0x28042ec81e70416 0x75c10585d903d6 0x1caa006c3510416)) (q (w 0x1214079400f9796 0x5e0028924802b 0x216200cc9bd0826 0x24b200dc92d000a) (w 0x37d46c24017802e 0x122424785428053 0xc5a00dc01b0906 0xd9c18b40538ce2))) (q (q (w 0x3ce26683b6817b 0x5a2009c0130765 0x7e4246411f851e 0x49e0f882c88247) (w 0xca2096c48111a9 0x2141e8413f8a26 0x51632781fc810b 0x214a0b4c4111005)) (q (w 0x7c4067416d8cee 0x6263748832819f 0xcda0b8c6b302e1 0x168c494418d83f2) (w 0x10627d80408323 0xcba0c9c2c3033d 0x7ac02e419b83e2 0x67e3288b2880bb))))) (q (q (q (q (w 0x682012c10f0049 0xbbc07b41bb8712 0x6fe182831681ef 0xc5a0e0c307062d) (w 0x19b418b41c5844e 0x73632e83168393 0xc5a0fec663062d 0xd5418b422786ba)) (q (w 0x8d618783168463 0xc5a13ac275062d 0xbec18b428585fa 0x22e0458316851f) (w 0xc5a043c087062d 0xd6c18b40818102 0x9c61388316854b 0xc5a122c245062d))) (q (q (w 0x93418b4247848e 0x92e1258316849b 0xc5a114c229062d 0x9cc18b422d845a) (w 0x926124831684e7 0x96213bc277062d 0x96c11d425984b6 0x8de12d82368477)) (q (w 0x8e211ec25b0479 0x96c048423984b6 0xaa612d83128123 0x23a163c25b0ce9) (w 0x96c1af408f84b6 0xbee12d83608593 0xd9217ec25b06c5 0xabc11b425b84b6)))) (q (q (q (w 0x190a157c62d0c52 0x1ac33d43058496 0x3464023815c860f 0x8743ea81451096) (w 0xa64715415d80f2 0x9da135c26b04ce 0x38214cc24b03fa 0x26e04d81bf010e)) (q (w 0x1bb2187c4190a75 0x28f41b543138392 0x2ada18bc76d071a 0x16840c3849b0942) (w 0x7c3c64329871a 0x1ea40c280e7030e 0xfc47185a5071a 0xc5c69e814f02aa))) (q (q (w 0x2672197c79d029a 0xae40618bc707ee 0x287c1c687cd012a 0x322061c01f125a) (w 0xa6c14f83f70662 0x6ac0ac83290186 0xa343ae8775065e 0x61c0c2801f01ce)) (q (w 0x5540a7803f0b4a 0x1ea418b88e31a7a 0x5343f8879d0eda 0xfc3c640c3871a) (w 0x4445b4879502aa 0x7c52d40c981ce 0x29c4585401f8046 0x7c06481850f4a))))))))) (q (q (q (q (q (q (q (q (w 0x4445b4879502aa 0x8e47480e8803f 0x32638383bd1b45 0x181430185db15e1) (w 0x147c00c82ae81d3 0x133c26c844d15aa 0x1844089865b0d82 0x362c29d40198892)) (q (w 0x142c888c082b3 0x7041428292830f 0x67e178819e8357 0xa16210884115e5) (w 0x251403582c51919 0x874178819f0ba2 0xe641c788610f76 0x11bc4d38d32851b))) (q (q (w 0x77441a864f0842 0x287c49687d111fa 0x22641838b008537 0xa6c513429f8c9e) (w 0x10842cb8599051a 0x228408a88e301f6 0x28ac327821d1c32 0x1eec50b8985073a)) (q (w 0x306c50f838f0732 0x12e41cf829a855f 0x10841468b7f144e 0x228408a88e301f6) (w 0x28ac327821d1c32 0x1eec50b8985073a 0x306c50f838f0732 0x210c3498872851b)))) (q (q (q (w 0x14dc5e7881f09ea 0x1084157828d08fa 0xe641ce87ff0c9e 0x229c3fe8bd710a2) (w 0x13b45e7428d9836 0x229c3fe828d08f6 0x306c3ff864f0842 0x287c1c7829f0b12)) (q (w 0x45c082864f0842 0x45e3ff87bb1836 0x22cc08b864f0359 0x6b61428117829a) (w 0x53466789e31532 0xa1610c85631402 0x2dfc3e48d2109e1 0x218c5eb8a5115b2))) (q (q (w 0x67c5b1806b10be 0x1a0c34b8a2709ea 0x322c04f8237001e 0x22840ff83390342) (w 0x287c0a688b301ee 0x29944718a631802 0x3ec4f185a10b2e 0xf9427a8dc6833f)) (q (w 0xa361f98a01144e 0x151214dce471505 0x4cc15f429f8bd6 0x14b46028523026a) (w 0x29a456b855913c6 0x1fc43ce87ad0eda 0x26ec50f888b1112 0x40c1cc838f07ba))))) (q (q (q (q (w 0x4a42a442af9312 0x278c15fc525086e 0x3092183c481073e 0x13406e4317896a) (w 0xc5c00d404d81c2 0xc411b43298cfa 0xa4c0b2801a8063 0xcb2197c25104aa)) (q (w 0x59441e432d81fe 0x1844116875482cb 0x363400d4331839a 0x71c0e5815f02c2) (w 0xce61cb832a866f 0x1f8219fc7f30855 0x132c37243438102 0xce01981ba869f))) (q (q (w 0x241a1a9c4cd0aa9 0x6ac3148c451216 0x2a0c53d837f0dea 0x6ae0e48697002e) (w 0x33521aac039046d 0x6fc15b435b840a 0x18aa1aec229013e 0x373a1afc6a50452)) (q (w 0x2e1423f43618eba 0x41429a802086c7 0x26404380d88043 0x284059811c81b3) (w 0x472059c04d01be 0x2ce05985110a0e 0xd96176807119ad 0x1d721b3c0b70a85)))) (q (q (q (w 0x1f221b8cd2b0a5a 0x4d45a286cd108a 0xc8448f80251812 0xd721bfc111052e) (w 0x12a428d435d8d4a 0x27c07084d1056e 0x27c0df80e0856f 0x51c689438983e2)) (q (w 0x93622a824d0102 0x20c00d84730a3d 0xb4412c40838112 0xb460ff87a08113) (w 0x15c04443918236 0x226035841c80af 0xec6238839d1b79 0x1a020a3c14708a1))) (q (q (w 0x21c26343b380ea 0x2841a143b78102 0xf0619e85430036 0x1c6422c43c983e2) (w 0x48461843cb878e 0x11545bc801b0836 0x149448285550882 0x26c0db80da87a3)) (q (w 0x6de0948c3481b7 0x25aa196c32d02b9 0x386c61840d781ae 0x32041b380de87cb) (w 0xef4413436783e2 0x8d41b343f78e76 0xd9c28485428823 0x2f3a209c2351902)))))) (q (q (q (q (q (w 0x17cc10744158ff6 0x1a8c3528349023a 0xf14393411d802e 0x5c65f44198dee) (w 0x63c6c88542884b 0x2d410781c30be6 0x5241da83c507da 0x63e00b834903e2)) (q (w 0x2dc02785f31b69 0x5c0f881490a12 0x17ec2dc8af0809f 0x16e423f43ed8bb6) (w 0x10ae2eb84ed0bfa 0x322c4128031001d 0x3e39581a10dea 0xc6231808908d1))) (q (q (w 0x322c1da811b0341 0x195c2c08c690a52 0x22600b869d0c22 0x1a5c04489070b01) (w 0x854042408995b6 0xf4025841704ce 0x14dc20d841d08be 0xc422085550a3e)) (q (w 0x4f42ea85d70856 0x5dc044411b802e 0x3442e683908113 0x63c1a481950a86) (w 0x5c04488f7009e 0x150c0b088fe81a3 0xef41a489130742 0x251209ec01703e6)))) (q (q (q (w 0x23220cac6b305c2 0xda2133c227054a 0x1fac3f78ab314d2 0x176c35884d286d3) (w 0xe8635887dc8723 0x15f220bc5691181 0x14cc2fb8227054a 0x289a21cc45b083b)) (q (w 0xdfc291427b84f6 0x1fc43ce876d14c6 0x180c373883f106a 0xd8a1bfc1eb0222) (w 0x1ec057826509d2 0x285a03dc22b162e 0x1d2c36d8683084a 0x17e407783630fda))) (q (q (w 0x23f40a4807b0bb6 0x90c2b289bb0e9a 0x17dc1f985970456 0x10e446185a10b32) (w 0x2742225c1eb0222 0x1a0c1d0444d844e 0x30c13c872d1016 0x7ac301883f0fe2)) (q (w 0x374c50643a19376 0x83c3c884090442 0x228413c82950fd2 0x13a427d880b0f4e) (w 0x88600b89bb1186 0x176c07783630521 0x1d3447e82210742 0xf6c22685651376))))) (q (q (q (q (w 0xfcc2cb844b07ae 0x230c2d085990bee 0xa460f581110872 0x1ec12185651375) (w 0x7ac14885df07ba 0x230c2d085990222 0x159c46442918872 0x90c226c5650897)) (q (w 0x289a121c4390522 0x10e412189cf0aca 0xa4615389848487 0x1db414b42438486) (w 0x7c420942a78fe2 0x89c4be443980c6 0xd242094227800a 0x77445088fd0116))) (q (q (w 0x2612209c1cf03da 0x10e44504451844e 0x3a221ccddd02aa 0xa5c3d387cf09c6) (w 0x1e743c887ef107e 0xd2421c87950f36 0x287c1eb83dd11fa 0x5ea074c1111376)) (q (w 0x180c03a883f05ee 0x109c27187d30dce 0xe6469587a70f8a 0x1b1c074822b0f46) (w 0x1d608889bb143e 0x283434b835d02fd 0x107422840e9802e 0x7ac20988c882f7)))) (q (q (q (w 0x2341b388a08827 0xffc42e82dd06cf 0x1e9c678863b0fd2 0x287c2d0859915e2) (w 0x107606381111376 0x23445083891af1 0x180c50b84eb0496 0x5c2ed8053107e)) (q (w 0x924071801a88b3 0x316c3af813708bf 0x148c5ef89cd007e 0x1e7406182a702aa) (w 0x22d434e842f08b2 0xd24063841d0972 0xf741ed88fd0292 0x26ec50f83d307ae))) (q (q (w 0x104c0bd844d0222 0x11441218597044e 0x2bc46788b1688c7 0x13ac35780ae88d3) (w 0xff416e82f70dda 0x22d422c869d0fe2 0x1b1c0a48349018e 0x176c25c80530826)) (q (w 0x13ac17b878688b3 0x116447e837f097a 0x2c5c1cc87c50fa6 0x287c36384690bb6) (w 0x118c115845b1376 0x104c0bd844d0222 0xbde2288243044e 0x31c16e82e306cd))))))) (q (q (q (q (q (q (w 0x2a1434e842e85c7 0x14f420d847902b6 0x18c01f813701c6 0x1fac5318ab302aa) (w 0xb8c364805d0fd2 0x104c0d18349018e 0x14e00b811100a6 0x1e1c12586af0669)) (q (w 0x177c1bf817d142e 0x2bc40d7805311fa 0x1b1c2d085990b2e 0x8ac22d89bb143e) (w 0x14e22681110826 0xabc47e834905c5 0x13ac45080e900bb 0x1ad4057873104ca))) (q (q (w 0xae41da80530bb6 0x5ec226846305ee 0x165c11384510826 0x99a074c0170486) (w 0x104c2d0859900ea 0x99c4c24075930a 0x5fc37a835e82f7 0xed450686970e56)) (q (w 0xc7c55f41af802e 0x70434f8795014e 0xd246bc8439116a 0x444125805b0292) (w 0x118455740a7802e 0xb0457b80af1116 0x23f42ef836919de 0x287c0bd8111014e)))) (q (q (q (w 0x26141ed84131376 0x1d415c8a17076a 0x1d600b80e90c92 0x31c04684111141) (w 0x1e3422f8c5a811b 0x1e74061852317be 0x1b9c41f806500da 0x10bc04684eb0c06)) (q (w 0x12e42ed88b50d3a 0x23f41a480c7083a 0x26ec1e983d707ba 0x113408885970826) (w 0x29e03a89d1130a 0x195458b8cf11099 0x104c3638a1f014e 0x2744226811101d2))) (q (q (w 0x17413240a780ea 0x6bc2ed86b50e62 0x29c15c83db00a6 0x1d44e88985089a) (w 0x3a432485970826 0x5246ef8dbe80a7 0x23f41a48985116a 0x1d3426285df00bb)) (q (w 0x17203ac5f707e6 0x1abc633807507ba 0x91c3218641089e 0xfcc2cb874d1a9e) (w 0x364c30886490bee 0x14c07489d1142e 0x5c251405d802e 0x232404584aa80eb))))) (q (q (q (q (w 0x113c16682d91142 0x19040e781ed03d6 0x1d4123805d0c86 0x27446c98a170c22) (w 0x19242fb83f30b2e 0x1b5a02ec05301d2 0x1acc3a583b5153e 0x11a41b187ed0572)) (q (w 0x8ac2ed85f901de 0x16842cc859700f6 0x1bf41a5408b802e 0x285c224824b060a) (w 0xf4c1ee88fd0292 0x261422681110116 0x19242fb83f30e9a 0x289c4dd8a1f01d2))) (q (q (w 0x112a029c05d00a6 0x89c02e805303d6 0x389c6cb855480a7 0x102445a8c03089e) (w 0x35e202ec9d10692 0x23f44e68149052a 0x5c50f810307f6 0x33c44e681bc814f)) (q (w 0x29e12580a70732 0x20fc3f88a1703fa 0x138c416880f0c06 0x287c67185b30bb6) (w 0x13c1e440c39376 0xdd2074c67d046a 0x27444508e2709ee 0x1aec1f88dde82f7)))) (q (q (q (w 0x28b43768b830e12 0x22d434e8513060e 0x285c0fe824b00b6 0x8d407488fd0206) (w 0x7ac2bf85d702f6 0x278c2ae88c907e6 0x6f6160840c835f 0x3c40578399071e)) (q (w 0x23f42ef83dd0206 0x13b450b805d0487 0x30c23d8493093a 0x1c3c4e88985035e) (w 0x23240f5852502f2 0x14c4f186c70aba 0x29c50b40c38b2e 0x203c301883f0fe2))) (q (q (w 0x26142ed84e3105a 0x26ec50f8ce30b66 0x22d41a48242814f 0x261450b824b00b6) (w 0x1b1c23d849309da 0x1564061864913a2 0x278c2ae88c903d6 0x2d846ef41af80a6)) (q (w 0x68c0818a2d1b66 0x20ba121c01707e6 0x6c141854b0dea 0x90c47e867d1af2) (w 0xc1c0968b83141a 0x92c02d88b50d3a 0x29c2bf8985142e 0x27440618649035e)))))) (q (q (q (q (q (w 0x7ac0bc870f0ab2 0x14c4f1855d1192 0x4cc3ae405b802e 0x29e6e780450366) (w 0x40c56c84151a55 0x131447e88370d66 0x287c2ea840919b2 0x30e2498a2709ea)) (q (w 0x20dc3fd8ad9179d 0x177c0818b031bd6 0x25aa0d7c4f503d6 0x23f41a481b38b9e) (w 0x124c24e80c3035e 0x287c0bc839119c6 0x27440f585251376 0x15744648a27142e))) (q (q (w 0x5ea061c70f13c6 0x338c00d85db049a 0x1c3c2cb8493060e 0x23244dd8a1f02f2) (w 0x6ca0d7c9e30aba 0xd2433e81af0812 0x261406183dd11fa 0x23240f58525142e)) (q (w 0x16c02989e30aba 0x18426d85f48187 0x1154126808107a2 0x30c440881290296) (w 0x26145e7824b0836 0x1fc456c82790ff6 0x5ec41f8837142e 0x11f42bf85d70c06)))) (q (q (q (w 0x165c4e884f50186 0x23240f58a1f0bee 0x289c02989e30aba 0x1534550406180b6) (w 0x204400d83e502ce 0x91c321844f08aa 0x285c198861100ea 0x274403086491b26)) (q (w 0x278c292805b0ab2 0x14c2fb83f30b2e 0x156c02983ce80b7 0x156c1e7405380b6) (w 0x914138827c80b7 0x205458b83d31bbe 0xe2c56140618c26 0x15418986f50d8a))) (q (q (w 0x92468940558392 0x15403040758102 0x156471839b07e6 0x1541258e0d18b5) (w 0x27403a801b063a 0x5ec34e8513046a 0x17c42f9854d0a9e 0x23f40f285d50812)) (q (w 0x333c08489851312 0x316a02ac8e30736 0x2741e9801b063a 0x1860bd8b170a26) (w 0x1d621389cd162d 0x1b8c158808701b5 0xc745268bdf0036 0x22d41dd8c5b1542))))) (q (q (q (q (w 0x5ec58b806107a6 0xa540e0869f00ea 0x92c61b844f1af2 0x5244b58a1703fa) (w 0x333c084898500aa 0x7941cd89bb143e 0x262447e83f30a4a 0x1562ac801711c6)) (q (w 0x602030c76d1c21 0x53c083877701ce 0x1e743d482a704f2 0x20fc03480710fe2) (w 0x35bc0f286030dce 0x20627a839b0212 0x2744040890f01dd 0x287c66785590212))) (q (q (w 0x278c0f2839b1376 0x278c4718055144e 0x222c1ed857280ab 0x1d40308b17107e) (w 0x285c1258d79052a 0x4244e889850292 0x26ec50f8ccf0ab2 0x1b1c32481e50736)) (q (w 0x5c471898911fa 0xfac12583ba80c3 0x262447e8985183e 0xcc4308835f0e9a) (w 0x15644e88a171b26 0x192447185f707e6 0x278c02a8061002e 0x238c2d285a90b3a)))) (q (q (q (w 0x237a02ac0530b2e 0x14c1e780050b4a 0x14e02a855b00aa 0x389c37380fb1861) (w 0x1bcc27084a50a26 0x1562ea84090d42 0x71414c802f1861 0x15461b801b0252)) (q (w 0x19f40a48d790382 0x333c0f589850496 0x23f42928a1703fa 0x1564017c0171472) (w 0x17dc1f985970e92 0x168c4f185ab11c6 0x22d202ac0531456 0x93400d4061857e))) (q (q (w 0x102402082bf1142 0x18400d40418baa 0x25ac61b8385089e 0x19f42928ddf0082) (w 0x18aa020c24b0292 0x28343088229039a 0xfac20f86830d0a 0x285c00b804107a6)) (q (w 0x7ac51c88fd130a 0x289c4f1839d199e 0x168c2d588e300aa 0x10602985971456) (w 0x1042ad85a3079d 0x10400280531432 0x2d3409688b48083 0x1f5461a8a0c80a7)))))))) (q (q (q (q (q (w 0x1e3401e8b150036 0x1dac0aa80fb01fe 0x26ec5778ab3101a 0xb9c092405580f2) (w 0x30ec1ff837b1c7a 0x19f402a87eb106e 0x7ac51c88fd130a 0x27444dd8a1f073a)) (q (w 0x278c4718559199e 0x168c2d585a700b6 0x354202dc5970082 0x33e441f40758be6) (w 0x203c63280f08103 0x21e67185b309c6 0x2bc07886510379 0x11ec24e84ed102e))) (q (q (w 0x305c31f409d87ba 0x33ca057c74d058e 0x30e1ee8787094e 0x1f0c3d6804519f9) (w 0x2bdc022c7b11116 0x30c16f81bd0f8a 0x193c10e80af0d8e 0x7ac50f85f7141a)) (q (w 0x274403c83f3142e 0xe3c1cc838d07ba 0x9444c240af8206 0x18443a686471a9e) (w 0x17dc1f980af00a6 0x13642278017142e 0x11f42bf85830bea 0xe641c7809d010e)))) (q (q (q (w 0x287c2fb81a30206 0x238c29981eb1376 0x16c51585d5142e 0x1044e880790b2e) (w 0x3ec3ef8d30815f 0x2e2c0f880a10a26 0x2834327821d02f6 0x7ac53c8a2700a6)) (q (w 0x5c1a489d100f2 0x37e425b8a2681b7 0x28425f80fb0a8e 0x14c51340ef83e2) (w 0x41e3278651141a 0xe3408380ef02f5 0x23f41a4840901b6 0x238c0f589d1015e))) (q (q (w 0x16c51585d5142e 0x2be2ac85970082 0x3c617884f501e1 0x1f1457b821d0089) (w 0x14c16f81bd141a 0x41c0788a270186 0x21c23e857f0b06 0xf741cc838f013a)) (q (w 0x287c02d85df0206 0x1e429981eb1376 0x10450b855913a2 0x23147298806808b) (w 0xbc427a8c310836 0x1e40f58a271022 0x36c1c680ee810f 0x7ac0bd8c030a86))))) (q (q (q (q (w 0x30dc1a48107010e 0x2762ac89d10a4a 0x338c249849d00b9 0x2742eb85f90bb6) (w 0xd2461b8107010e 0x15644e8804511fa 0x1042cb8a17015e 0x14cc0f589bb143e)) (q (w 0x238c02d8a2b0a4a 0x1fc43ce8570808b 0x5fc11e860680bb 0x2f9c5134087876a) (w 0x28343cd8adb0fde 0x2e2c71a8155042a 0xe6c0f589d100f2 0x11450b85590212))) (q (q (w 0x11602d8a2b0082 0x184432b86970701 0x2f9c1c6828c813b 0x1fbc04e8a270ca2) (w 0x1e6c5068a630e96 0x10b415a87950f32 0x4440f585f713a2 0x261411088fc813b)) (q (w 0xe841eb83dd07b6 0xfcc2cb874d00f6 0x28ac4dd8a1f0bee 0x16842cc81eb00b6) (w 0x278c2d288e30222 0x278c04e8a27008a 0x165c02d8a2b008a 0x103a03dc041142e)))) (q (q (w 0xfcc3a6808b0e5e 0x16844dd8a1f0bee 0x17e451385a511c6 0x278c08881eb00f6) (w 0x10402d8a2b008a 0x1cf416984a280f7 0x289c03d8bff0226 0x169447185f707e6)) (q (w 0x1144f18a17013a 0x165c020805b1456 0x1884199407b802e 0x4440f5821d14e6) (w 0x117 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,257515709381282286892631638024),(6,100609676443681),(7,2821365532222111227716827901162580808235917353),(9,9335137994714801250492),(10,626459623230327427493937692812),(11,163),(12,2676403882784222319239738964812512095822585897),(13,9798992004),(15,132044846211443892887748190919455863414807),(16,67963434172373460583078148600001634325),(17,16710697024),(18,1531270604227944453),(19,309519165702374330993159348249),(20,30528955852333008231235601),(22,1135037413527748797),(23,23386791817767824331442759411652847489357613277224),(24,446468079780808867878734050117595882135570),(25,2799066147986894791331911963036175998576132229),(27,4058720597063177322528),(32,7932536851990615334952),(33,2619734912536380850180),(34,614083247107102778363883200537),(38,7674638256168252833927),(39,72845713664078841734471825),(41,74962293187207959471120597),(42,4694644460956812871805581199450174383695577113),(43,126455045546025),(45,7932662954981084110901),(46,71946615370704290883761966548881915910),(47,279804977834523933116106801160),(48,614084758449376228123637686405),(55,517249969199440316075822910370519823327278),(58,8449613206687674048671),(61,614090802967262346091063320601),(64,7159948101264211158555420273057800),(65,8191322753160126275721),(66,7231862353554964619397),(67,1551071084547872993900597982802362682792286093583254462505),(68,344405803003166405584720026600471738425497),(69,315816600507775887025205896943898076717081),(70,614091105309866124841918464016),(71,7379382251952721133609),(72,900803498022608937),(73,1080987069898621072),(75,8781690634858913194150),(77,7674624745369370665000),(78,344406966077640429927686587916053182226457),(83,239478553862198823068477049721445096407767843881558020),(84,77380144655278989489987729),(85,3568489495869432145972232978303389259463270408),(86,436895895179730969),(89,4868335443787030466444542472159367),(94,16711688232),(95,515045321926098099812703469702),(99,1117025213370474697),(100,1153060607526183069),(101,62870636594536924620898437),(103,544757999522153730336105742449),(104,189339092537736885632238066148643342364211740987392030),(105,66498779238544706425299091),(106,34155881083305463101202437),(107,2564887904300109642599874577517408548455424145),(108,62870046285209169761968168),(114,1031444175261311109),(116,40047415470692786307509481039243386920),(117,4462669911486872350414054800662668),(118,5071162016309453935514758474547253),(120,4169401049958750429215),(121,136354408931537),(122,210469453936931386624741416977),(123,2109610781212800345787967090106385),(126,136354543099976),(129,436884902009806879),(133,18777373909228961172332419005009862681),(137,1071983720276877513),(139,69124886197237511982585935963206623273),(140,4612122918172804513823),(141,5160821994237138445644482155934151157630932760708158164130811765782079179360118841362),(142,5132043912580033989117679601164433),(143,8080543201829485658269),(145,8892235973166648926343),(147,7564070381167729320071),(149,16711843924),(151,7822104116319625445429),(156,8191345248066774179987),(158,626470505592003451394198839446),(159,8892253987565024190600),(162,89464237222577361268318233),(163,8191322758109539328135),(168,10330505473189151449105),(171,176477790969924),(172,3726656680787848798228),(173,8043748802220925706402),(174,284377895766299539827196684444626906325016880376594436),(178,7748474770410060284051),(180,3136297812335899353094),(181,968376734893375635),(182,277331515718263861816842534956),(183,136354543099988),(184,37783101327077308130410554),(185,9335178530960543686844),(186,116010960257179),(187,76473450461726246140805320),(190,152464114477142015958780081212701322723377),(191,76473265944715673285705885),(195,2039832),(196,477901982886594815883943747725),(198,4462645154196358469107155039518856),(199,626470505591985433147398660241),(200,2535578531065224425210870703341584),(201,279805884528803071295477833760),(202,13577312598339336134697),(203,1026874044844417049),(205,4320660857819920334203549620772977),(207,94314214332766556491158124393959141387224549066169859762096982507932526870549),(213,5192923329040936284947638702899240),(214,5030416421886591587968828628705321),(216,19647332235236435579535368),(218,1139542661952815261),(219,8449599695888791609477),(220,67405731857672160349945996),(221,341682879392931493082508766533165083951244),(223,97318390079528),(228,132506789388328),(230,128108608659496),(233,1585320401322631197),(235,1116979579207557153),(239,139104865755329),(240,1116978479695929377),(251,30528070408617470642561044),(253,8301967182756440096913),(254,132506789404712),(259,13023815693936053395461),(260,544759510679549850211432243333),(261,16711606324),(262,240188175608624209742031691796),(263,549710363957796167558068674705),(264,1878056573507633157),(265,77380144799411771899355281),(268,214),(271,2398355975300804935697),(274,10773348923201055662084),(275,2039848),(276,125905692565544),(277,2398355985198288732180),(278,125905155432488),(279,95118829854772),(280,12953509928),(281,34155733486817281222803473),(282,132503030603816),(283,774709854475821097),(284,1026915284113858601),(285,1026915284114505769),(288,227056533880894),(293,127005875298344),(294,8523364123394603802664),(295,7932924208295196221575),(299,3726535069304258691113),(300,1035923583015108649),(301,1116998272918396969),(306,4058707070319363227680),(308,446499651663900788226638423720145010892808),(309,34713964567058121642165622660210844466789243551752),(310,1139543211641413805),(311,27808430103891370167156744),(313,11074084904),(314,11879391272),(315,8560081975006121230376),(316,122113314206249757130006560),(317,1966192),(319,1245208),(320,1806001728584532012),(322,9150274166832625000489),(323,34155733486841473699938324),(324,34155880939179279103795225),(326,500937685973619976815002565254289507754025),(327,97318524297256),(328,182),(329,102266259734690),(331,96725429056282854917668884),(333,9335137994716076277824),(334,1589826197356093460),(335,1117016417613045964),(336,983009019136208714960300400665),(337,519970067997303138912428745599190470869036),(338,12282175528),(339,15975173130948329078804),(340,8855301943827497320489),(342,2398346974699022655508),(346,3726625148993387438105),(347,326708294684930341953505692676495208751240),(349,16711680064),(356,1116998270905131049),(359,8781690634857772212399),(360,66498484090637877402304657),(362,927846537203146886),(365,16711975012),(373,8892402627796626940069),(380,277330607695589446404865884176),(381,1116992773346992169),(382,864791194214244393),(384,9335137994714264248482),(385,1085469776657268881),(389,1085473625552068770),(391,122416283436329225825755142),(394,12282388532),(395,36557989103176568615828316027817656455),(396,968361341596360756),(400,11363577191111498047513),(401,5111711971772292256281481385705525),(403,29319845655362830996938769),(404,2453371926978828033736139050865492362819371140),(406,284377895766299539827196684444626906325022927824805892),(407,571983612852525207852974039172),(408,1040457422299242536),(409,30527332484806378459922440),(411,4503165401215386987793049950797956),(412,1387177408666705940),(413,846774597487591476),(414,532378599793567362925697572997),(415,14647165200672710238212),(416,96725429056282854917644313),(417,53198639737299335484858408),(418,42041723942457465297727444645611544721),(419,940933566386292390880713711624),(420,1139531116677685405),(422,12953509940),(423,9445818463005751959728),(424,12282175540),(425,7933045822529713258646),(426,887303695665373225),(427,16644579481),(429,77380144799411770893017245),(430,76473007546182902513541160),(432,435580207154340540889419202633322809311236),(434,153825243599987664419887988331581316194313),(437,139100905775156),(438,851275997957562420),(439,1135011021691519029),(440,419245490366274176847365094384573421338630),(441,16644579380),(444,9335137992517186986129),(448,841870561897736548819130556441),(449,1085494519158923462),(451,1153060607525888052),(452,62870525909568882736169000),(458,1000289707807975867736719171613),(463,1139547059999326365),(468,1878069767647240212),(469,76473450434668909953187892),(471,7932987261437885997188),(472,37782510914149167978160176),(473,18610672720312785016853357644136726537),(474,1139514621251829917),(475,1080944184649654312),(479,9445872508950931791924),(480,2431073904870263988886923507941674731149860904),(481,64987142326133364151984153),(483,126457260597391),(485,569519521055222926080761659551),(486,9335137989766461898914),(487,1736788),(490,11363464594522804396052),(495,32038895686787773401235486),(496,76473450380641657678979229),(497,477898356109135971996419629198),(498,69219120722232883017269396),(502,53171270007003705034274081559728791593),(503,1080985420899664029),(506,2040022),(507,9335137974922853458065),(508,67103315957858958371430554),(512,1135031365005623451),(513,77380144830940816575168676),(516,1117015317564457119),(523,136904634458136),(524,9445872506201548628125),(529,15089819494548301324294),(530,5192923327529852774867304413634710),(531,14942340134597927993410),(532,11806208975237504294929),(533,435579043897374348013737594402126755700777),(534,84633957858827069777190932),(535,71334740861516989435453573),(536,74959230671817182565277716),(538,77380144799411770892738717),(542,954875284611965060),(543,1026932878649892996),(545,179225630400518),(546,240188780329932554224498057238),(547,549700692145365843257385468049),(555,16644874292),(558,614076596539639133972722679824),(565,279807093712985176152027070481),(566,954878033323925636),(568,15385147560759206092853),(570,16644743369),(575,15053020595190753755202),(579,257520848017045989605989679112),(581,4103505915361082502196378114310708401317216300),(584,633901773564576422044139577501),(587,61147003104702867452716371966354128924),(588,14610298741271156064322),(591,13429734148748914237484),(593,42041865998560108220135749176211554461),(599,626470506366834265832541364386),(601,12986944728737325260817),(602,544751954487240799467821211788),(609,9335011874131072393349),(612,9224241334949502181530),(616,7637744768020833730696),(618,31434469571377318393446417),(631,84627943648315083336130577),(639,2271892347914856037619194541916176),(640,2398355975300804952081),(645,487779811128841541318787465224),(654,2821370977903279595266290591946532188113313942),(655,999917328065290387),(656,1878069770868924493),(657,10330559516384881221654),(659,2515298597341651348065471051612188),(660,8560329705974398378119),(663,1878047778421514265),(673,14631420108),(681,122608969900183),(694,594282856124500891624589729946),(695,5132043909859360477579414403801245),(698,12281348136),(699,72846562322402519974977681),(700,257513593465923039463133675537),(704,1085497268072390852),(706,1860038329325281306),(707,279803768724151291762180300820),(709,1585320401323024401),(711,1004404982089474194),(712,2039961),(713,16711868512),(714,9224385467181551575197),(730,1884385),(736,1139547060267884750),(739,1085494519158907081),(754,262472306053458110236139733022),(767,1585320401323024457),(772,9335137992513898651700),(780,8080498149338322731155),(787,72846562295392469364818062),(819,8855482117502896029894),(830,959367336615452819),(831,871608923411475771952847912968),(835,1585320401255530525),(838,12987070831177568526368),(839,4612140917726900461600),(840,13429734148748914294828),(842,307042076661112988414421516332),(852,5132043909859618804046894355202205),(859,3136252754899148898312),(864,8855513641600037798089),(865,131957436039342),(874,968374535534575763),(883,29319919473846178935898120),(884,7121303503895436451997),(897,6896247071900905226262980759437316),(909,70126220933327874010955926),(926,1040457422434017446),(933,3481969),(935,3481897),(937,6003850754157854623380473691291652),(940,257515709381291294091886379016),(941,13577312602188096856112),(942,1823994134176776196),(943,3318039),(945,2150116177182228783602249391816713),(946,29319845709414272392757277),(949,10330505466592283009046),(950,3547445),(953,3318025),(956,3350797),(957,4612122919273994256444),(959,557140118928181498678174949518),(960,3481873),(962,7932955736241568268423),(963,495449289687171103),(966,2435105338364073656324),(967,66196547783641049131622548),(968,3416373),(971,8523251546600273862791),(973,3514649),(974,3547417),(975,84627943648308485461057558),(977,25692072022796618007052313),(979,262470492037476332793191841836),(980,3547421),(982,3547423),(985,3252519),(987,224853215207430),(991,169335864131637),(993,3547433),(994,1769972931565568044),(996,1783483730447679532),(1006,279807698323500492044639010848),(1007,72845455265533977341075596),(1016,3547457),(1017,3252549),(1019,3252585),(1031,3318109),(1032,1080981019094589574),(1045,1031448572636569773),(1048,67103463518287554891948182),(1053,4612122914324513988633),(1069,614081131044552415654418989201),(1082,13577312602189103489072),(1088,34156213156235533949059120),(1098,16912449632),(1107,15089819494550180372486),(1110,3579082728196763017236),(1114,136354073264332),(1121,107),(1136,154487558414356),(1142,3481929),(1143,1265567026333163540),(1160,4612194980714644938793),(1161,1139543210634780829),(1168,30528513220542283947081736),(1187,1711436585125765173),(1193,29319845686869884097708052),(1194,279807093712985176152765308945),(1205,8191322758108935544991),(1208,99135643833552435346219033),(1216,240188780772654411993527296020),(1220,436884901539864605),(1233,106389641527147772022104089),(1235,12986944720490987782175),(1240,309519165702428384634584989728),(1242,102762421323924269040902169),(1244,99136086640987943144554504),(1246,136349240836228),(1270,2150158270771006118226982751887364),(1277,1391667815899537428),(1283,131402243891334),(1284,8892402629996791210129),(1289,17614238560735380151424580822902341649),(1298,1950105372258115613),(1303,12986944728737324933137),(1306,6383316631413488566420),(1308,563003284097769503),(1309,29319845686869884097691656),(1311,3416445),(1314,4612172460519766851616),(1317,131401304367238),(1319,544759509646406076895413289100),(1320,3383679),(1322,981885336094474395),(1324,869299742987010207),(1326,176475173322772),(1327,257520848090801439051752808456),(1328,3449141),(1329,3416405),(1332,3514721),(1333,68725181423645),(1336,3449173),(1337,382843355278901268),(1339,136353871994952),(1340,279803768797938281253037219872),(1341,9445872513900143747292),(1342,869299743725289634),(1344,9224371956933029240979),(1354,2793781),(1358,3514709),(1363,279807698175895011507852148768),(1364,3121461),(1366,563000534983155732),(1368,1531279404348022804),(1369,3449113),(1375,229251731456020),(1376,229254349103172),(1378,4612100385331395133472),(1386,62871559003799854209179781),(1388,3449161),(1389,1139543212379906212),(1391,257520848090832965900962103304),(1392,2629913),(1393,11806208974137992618001),(1395,5132046386949029094871831582154940),(1399,3449129),(1400,123314344747336099095494722),(1403,1720435537305149471),(1404,4612122918174146920480),(1409,1585320400517324825),(1417,1711436585461260333),(1418,10330505465492771381255),(1419,2398355985748044546068),(1420,12987016787981905764384),(1422,4612122919274463854624),(1427,3514697),(1434,34155733495824480477544465),(1438,99135643779503741924089881),(1440,123160269267102),(1442,14647012049144898576388),(1443,279796513545776008663348224020),(1444,136905305366640),(1446,1085494519158989007),(1448,19647332181193240051105812),(1451,1387155418031357977),(1452,563000535318700052),(1453,4503148070659668846165739286274198),(1454,4612100396326712680473),(1455,89464679944432381115809817),(1460,229254349103124),(1462,99136086609449551411879961),(1464,1531274456545533977),(1471,14610298737421724516418),(1473,1117010917370028164),(1476,1261083214357930004),(1477,18135842811238431282331656),(1478,163281033789460),(1479,12138412504199987634217),(1480,27808430103891370167156756),(1483,5192923328738667914020240177209492),(1484,869298643609600157),(1486,1265562078530797588),(1488,72846488539933675336818864),(1493,76473745654667421163258044),(1496,8560320698771720708229),(1498,12987070831176427577376),(1501,10330469437794794242065),(1502,13614165544744260255752),(1505,6494006103054195196039),(1510,6247616059698279057990599152410644),(1511,99143944953953997900292164),(1512,41543060570417834259477853543242899606),(1513,27808430103891370167140360),(1516,77380587498732848208527522),(1517,869296994543485073),(1518,123314603042287727034376258),(1519,1139540462862303411),(1520,539803519761609985081052635269),(1523,11806425149670160670752),(1524,1080990367828746281),(1525,17614238560735380225243086713983975468),(1527,1585320401322631193),(1528,1116998822943662096),(1530,12987016787981436035104),(1532,1035942826683719814),(1533,9445872506201683009693),(1535,1117018059497611305),(1537,8892371093253319286929),(1538,1585320401255964704),(1540,10330559504839942021139),(1543,13577880060690558484528),(1547,1153060608063275196),(1548,187470759501844),(1549,3726625148993387438100),(1550,10330613570575056158737),(1551,1117010915759415428),(1552,990910129816895557),(1555,10330559509787811454981),(1557,77380144848956864352092305),(1560,990910129817288852),(1561,20771479621279251839931340023090495532),(1562,8449599695888791535749),(1563,8523395679382683246727),(1564,99135754491495030974652441),(1565,1441220604597854240),(1566,262472608284849956900842233900),(1569,1589788262325731336),(1570,9335137996365948010660),(1571,1531274456545304595),(1575,257506036793989630105254789128),(1576,257506036793989633953746812936),(1577,990910129816248341),(1581,7932955736241568268447),(1585,1589824000480419869),(1586,14905446628855839596585),(1588,8892375605650314944687),(1593,7932969247040450379935),(1594,257511175503540295367743766536),(1600,72845344589573134576918664),(1601,11806353092076257116189),(1604,9335137994716412084412),(1610,131957436039345),(1615,9335137998564367016093),(1628,70126147164364328548991125),(1629,12986944727637813633041),(1632,131957302001805),(1634,10330316306611035054088),(1638,4503234731298638596562915014361230),(1639,1744920),(1645,1711436584052072501),(1648,1116979029519540358),(1649,2515281262251981731506388558430236),(1650,12839492374438441771036),(1655,1441187618107940889),(1656,15089914069593136472110),(1658,89464347903039054343864345),(1659,62870046285209169761992837),(1660,8782540869556344792471200375939080),(1661,4612122914324849532953),(1662,89471357805394803795492870),(1664,1878047777884643353),(1672,11363487112520941248532),(1673,59847953106111429574983815),(1674,14610330271413866733609),(1675,119688268305299409180672066),(1676,1387177408666705956),(1688,626464157218677831915835392145),(1690,76473450434700800018735264),(1693,8855482117502895767718),(1694,1116978479696093205),(1695,279807698175895012607363776544),(1698,1117016417478754461),(1699,1117016417277452433),(1703,77380587539282836839481501),(1706,6653432566578965862614287772098630),(1709,1085493418036633764),(1714,2535563671855448907461402672087084),(1715,1117012568047149199),(1716,12987016787981905371153),(1718,70126220964835477874401430),(1719,34154847921514998585786385),(1725,59543433953165718772588552),(1727,136905372803172),(1730,10330613552982870097937),(1736,72845344585069535083765900),(1737,1117024664284897353),(1740,9150648037628500541540),(1741,8560329707621518287023),(1747,77380587593326032367927453),(1748,28412671639275495575904288),(1749,5030582337589516297595698359279764),(1752,1139540462795194525),(1755,62569327476838052316414088),(1761,240188780329932567419241570324),(1762,279803768023161519357078741012),(1764,8523220018653901873302),(1768,1878056576125411401),(1769,9335083938325132976273),(1775,1130507972356915350),(1776,10330469431197724491796),(1781,1000289707808124493122297569312),(1782,1878056573507805204),(1786,1265567024185417748),(1788,279803768797938268057018507284),(1790,5192923322692747408753945948192913),(1791,348491185451018102745894496329701396758673),(1793,53171412006145085557749886066492489732),(1794,66498779238544706290983045),(1795,67103020796430335752716433),(1797,67405252188283597323616392),(1799,8523413689382341042342),(1802,76473450434700800018342033),(1805,1031444175731146949),(1806,1000352269719303060980098236441),(1811,1117002668414541833),(1815,9445872513898264404125),(1819,67102725648525156399890567),(1821,12986944719391476154397),(1822,1441187618040913952),(1823,15089733919008555704326),(1824,1044961022799651021),(1827,141304224686144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c34b8db11169 0x228428b808b141a 0xf745a0838d043e 0x4442fb81a30206) (w 0x2832057c6610892 0x2e0c04584790866 0x22842aa85170106 0x26141c6821f15ce)) (q (w 0x1124088810307ba 0x21a061c09d0cc2 0x1a74050842f0fbe 0x22840f88c03116a) (w 0xfcc30a821d09aa 0x21e00b8349018e 0x28342e383830a85 0x21e2248349010e))) (q (q (w 0x21c47e80af0185 0x21e04e81110bee 0x10bc0ce815f0035 0x22d434e80a1024e) (w 0x2be28b834903e2 0x1a5c2e38db10a85 0x145c0458a0d0706 0xf741c6821f1142)) (q (w 0x198422481110206 0x1b9c1ed8a128117 0x1cc10f82570732 0x4440f582ef01ea) (w 0xd142a140c3843a 0x31c60180af03e2 0x2dfa063c0170692 0x1b9c32984eb0fee)))) (q (q (q (w 0x31c45080730186 0x26ec50f808b11fa 0x1b1c22d811103d6 0x21e50b8087013a) (w 0x2acc0638bbb1141 0xfb42ef87eb11fa 0x26ec50f807b010e 0x238c08885a10b32)) (q (w 0x278c50b809d0b4a 0x10402d8a2b008a 0x333c4f140458b2e 0x6b44e8407b808a) (w 0xc940cf8834810f 0x180c1c68399071e 0x13d4328853314f2 0x14d40438a0d13a2))) (q (q (w 0x10402288c900f6 0x96a045c05b1456 0x5c09d86a30a3a 0x113c35f82ce813b) (w 0x102445a8139199a 0x34c414580b5013a 0x5c30883490276 0x201c0358cf8813b)) (q (w 0x17745788021114e 0x27447e81dd0116 0x3dc4508087141a 0xfcc2cb80fb0a6a) (w 0x28ac4dd8a1f0bee 0x238c02288c900b6 0x194403d82f10b4a 0x289c4e884f50082))))) (q (q (q (q (w 0x20e43a5828c8043 0x17dc53c8603071a 0x1ae51384f50ca2 0x1e443a58d110915) (w 0x22e17887e90fda 0x2f9c1fe83d919e1 0x1ac2ee8af10116 0x26ec50f859703ba)) (q (w 0x194417885a10b32 0x28ac60d8a2709ea 0xfb42ed808a8187 0x16842cc89bb143e) (w 0x94c251408b944e 0x338422a807f1a26 0x1ac0f688a1013a 0x30c47e813b0116))) (q (q (w 0x13d40108c1b141a 0xfcc2cb89d10ca2 0x16c51580410bee 0x169447180451192) (w 0x159c00b8a2700f6 0x8650b80451192 0x228435782ef0f0d 0xe341688e4105d6)) (q (w 0xe4081843d046e 0x2b6c32b86970b02 0x28ac0438a0d0c22 0x8da035c0fb0a66) (w 0x16040078039078a 0xa145068adb0d2e 0x28ac03588fd03de 0x165c2b380fb0a66)))) (q (q (q (w 0x114464805b0082 0x3e03d85a511c6 0x2bdc0ff80d11309 0xfb425986af1142) (w 0x20d44428e4105d6 0x2afc21e82370fd2 0x1a5c2c082150072 0x28343088adb0cae)) (q (w 0x287c02089d11836 0x232402d8a2b1376 0x16944718533008a 0x842b3800f00f6) (w 0x3e50b80451192 0x860028111082d 0x64c02587b715e1 0x37145a38dc30982))) (q (q (w 0x105c27a82f103d6 0x2fa42ad83cf0042 0x26cc50880411392 0x15940078005142a) (w 0xd543144039801e 0x1a5c53d86f5188a 0x306c5028d7f008b 0x237c6d382830042)) (q (w 0x27242ad83cf0b4a 0x286401c87330aca 0x1402d80410b2e 0x112007c017001e) (w 0x27e2010c7330cd2 0xe600780050b6a 0xd72020cae119dd 0xd415b4045878a)))))) (q (q (q (q (q (w 0xd0c0af83b70036 0xa0c0f88d31033a 0x5c04f81bf078a 0x2eec5708ae2806b) (w 0x17c406b820e8097 0x16e00b81f10a56 0x1e8a035c1110559 0x5bc500407b87ba)) (q (w 0x150a03fc00f0072 0x17b40fa84351a6a 0x34043ca40878e72 0x21c0eb81550117) (w 0x322453d838d0e0e 0x274403c82b5141a 0x1ce446481110abe 0x32040eb8b88813b))) (q (q (w 0x80c11a85ed053e 0x44427788a106f2 0x14bc3ca40c39192 0x6ac50684210186) (w 0x1ce404e855f13a2 0xb2204ec5331192 0x34601c80c787e6 0x1fbc05581491309)) (q (w 0x2ae3cc879b0f02 0x34ec33385531ad9 0x1a8c0e6861117be 0x1eb405340d78496) (w 0x29cc41182230fe2 0x35c50684211562 0x37ac40785b10b06 0xa7c58b8493071a)))) (q (q (q (w 0x28042cb85d50bd6 0x4444dd8a1f001e 0x27441ee8a270e1e 0x9da053c039130a) (w 0x6c6cd822d1762 0x73430885291a76 0x1dfc00d40d78496 0x6a06cc0d9183e)) (q (w 0x80c26880b30132 0x1fb43a584968167 0x36e1ee8cef04ca 0x285a059c3b70165) (w 0x17b406c40ef8072 0xe2414940d983ea 0x6740af8161076e 0x2dc1da85430142))) (q (q (w 0x9346a380d9016a 0x36600b834903ea 0xbd427784f90155 0x3644508e2703ce) (w 0x274451385ed03ea 0xa3c0df86a88157 0x113c28f80b301ae 0x4ba059c017116a)) (q (w 0xedc00a80bf0012 0x37200ac0a10902 0x2fc1a5827505aa 0x540088143063a) (w 0x351c05984810142 0x53a008c2030496 0x1ffc108879d168a 0x1fe46728bcf100e))))) (q (q (q (q (w 0xa043e287c91052 0x5629382ed05ca 0x4cc3c883711a01 0x2d443f486b3026a) (w 0x108400a8cef01b6 0x2a0406b8a0d1b26 0x26ec50f857f0e0e 0x5e405389d10e1e)) (q (w 0x289c08883dd0456 0x2ac0eb88fd130a 0x274068855f01de 0x165c0078a011192) (w 0x13ba00ac03900fe 0x4445082f50082 0x75c0538985002a 0x274407780ab11fa))) (q (q (w 0x27451380d10abe 0x5e40078a010b2e 0xe4464807f0a66 0x228404584ee8023) (w 0x64200ac9d1073a 0x221423287310976 0x1061ce8d010ffe 0x10420d84211b31)) (q (w 0xf4c15986ed0d5e 0xc740af8c5b033a 0x9cc031801b0882 0xe2404d809f0e36) (w 0x287c0a4820f0496 0x3044e885ed1376 0x9340fe82350a32 0x7d42af801501de)))) (q (q (q (w 0x1b1c2cb800f1402 0x232403f80111456 0x261400b80d10072 0x232408884310072) (w 0x44515807f073a 0x73465c40158072 0x8a437a819900b6 0x16540b181bf013e)) (q (w 0x26146a3820f0a56 0x9c6b78a0d1142 0x7d42af860f13a2 0x3c50085970bda) (w 0x232403f81110a66 0x289c0688a2b073a 0xe400880150e8e 0x1ea00ac01707e6))) (q (q (w 0xe7400a88fd03ae 0x232403f80111456 0xd940aa40118072 0x1e541fd83ff029e) (w 0x158c00840158fd2 0x4600780391402 0x17b4013c2ad11f9 0x238c46481090736)) (q (w 0x23f41cd806a8083 0x1e5427788a11c2a 0x27442d78a2b1a02 0xe6c2ab855f13c6) (w 0x4402088e31192 0x165c01c800f1402 0xc746b68d3a8083 0x92c06b81cd0c22))))))) (q (q (q (q (q (q (w 0x26140a48a0d142e 0xe6c4fd832a80b7 0x16c013406b8212 0x157c4f189d100d6) (w 0x2324084839b0aae 0x3c500801111c6 0x158c06880390082 0x3e00780391402)) (q (w 0x1f0c3b68a3f02b9 0x20fc41a810d01fe 0x13dc51786e7088a 0x25ec15a88c08023) (w 0x9b4010800506b2 0x8c15d83cf017a 0x862cb855b001e 0x27e400285a31431))) (q (q (w 0x156c0108023879e 0x7646fc4021800a 0xe647c80278bbe 0x17cc0e5855109bd) (w 0x150c16582cd0126 0xfa4351840b1bfa 0x3246a781f30e5a 0x165c46f8017077a)) (q (w 0x10600285650e6e 0x141ac803912e5 0x15940208b490222 0x156c15d83cf0b4a) (w 0xaec05e800f0042 0x3ac5cb4021801e 0x281201cc72d1982 0xf3c2b289c9056a)))) (q (q (q (w 0xaec01080bd000a 0x14460800f0ab6 0xf52010c00513f2 0x156c0114041874e) (w 0x383a010c0050042 0x22d450b844f04a2 0x2fec0648d4f0d46 0x165c4ce83bd182e)) (q (w 0x124404b4023802e 0x244c45a86bd142e 0xef460b80c9079a 0x31cc01c405b802e) (w 0x2fc440882011786 0x33044aa81bb1142 0x874327805b144e 0x1c244e88023141a))) (q (q (w 0x38bc2ac86830df2 0x165c1de80c917f6 0x8e007899d1402 0xebc1a78353095d) (w 0x2f34383843b1c36 0xa6c34b830114f6 0x5c292800f0b2e 0x17544b588fc8073)) (q (w 0x2db46fc80270882 0x1e444768039144e 0x1e40aa87950f32 0x3c4ce847513a2) (w 0x7dc4e840398a4a 0x42401c8a0d0ab2 0x280401188e303c6 0x844c280211192))))) (q (q (q (q (w 0x338c476867e8047 0x175c2ed8799106e 0x165c6fc815500aa 0x1e429989bb143e) (w 0x5fa01cc0270ca2 0x2c4127805108ba 0x4740678bdf0f0a 0x19f401c81e91142)) (q (w 0x9c47e83e703e6 0x5e4513870f0b2e 0x2744007899d077a 0x6a028c0170ab2) (w 0x19f403a83e5028e 0x20e458188fd0692 0x30d420d89b911da 0x165c02880fb1862))) (q (q (w 0x13d432880790a4a 0x146513855913a2 0xc5c6ef84a902e5 0x72c20480a10336) (w 0x22845f880cf0162 0x19f42b7803903d2 0x23f41f3814903e6 0x289c3878597004e)) (q (w 0x3c4ce83bd02f2 0x5c028855913a2 0x106c5c789b88073 0x283401c80fb1862) (w 0x274403c865100a2 0x261451385970ab2 0x8c72388c91402 0x355201cc021001e)))) (q (q (q (w 0x25ac3f988ed0882 0x23f42ea84990f32 0x13d40138df902aa 0x11d44e880790ca2) (w 0x14cc4dd8a1f0c2a 0x109c1ca40278a4a 0x1e46fc8c511716 0x15644e8810903c6)) (q (w 0x9c5068bff043a 0x4240f189bb143e 0x16a44c288c911c6 0x391c513803911c6) (w 0x84500800f0046 0x7cc1f4840a8047 0x14611889848073 0x1ae007805b933a))) (q (q (w 0x1ee4088c350035 0x1fe52c8409066d 0x8e010802300d5 0x1caa045c02100d5) (w 0x24e38481610ada 0x1b0203fc09f00fd 0x25e50b811309ba 0x6c2358be11141)) (q (w 0x2f4434186a7080e 0x1bfc39587290f2e 0x285c224896b0dee 0x57c2be809717fe) (w 0xf9c0a483f90396 0x177c47e81f30692 0x232408885970baa 0x278c2d288e3077a)))))) (q (q (q (q (q (w 0x289c0458985133a 0x840078a010046 0x1ac434a4097802e 0x97412f8d3f0db6) (w 0x1db43a58b57042e 0x180c373883f1072 0x381c45a409b8222 0xd241f381490812)) (q (w 0x20c67b409d8402 0x137438f84c9065e 0x2f6c1848bd909b2 0x6436086bf0702) (w 0x44c308873d0cb6 0xa843ca8a63142e 0x13a45bf809d11fa 0x27446e9809b09c2))) (q (q (w 0x1c3c4dd8a1f1bf2 0x2cd44508201077a 0x5c30a8a270222 0x2746e9857c8033) (w 0x228400c81d911fa 0x289c4f18111166a 0x180a00cca011192 0x57c42d4083853a)) (q (w 0x24c0508bf1033a 0x228410083bd013a 0x23f46fa82a08127 0x13842748b7f0126) (w 0x3c4ce85970106 0x16842cc89bb143e 0x289c59a85a511c6 0x4445068c1b13a2)))) (q (q (q (w 0x27428680928107 0x274404181d911fa 0x228400c8a0d1836 0x22c4c28097166a) (w 0x3c4ce8597144e 0x232408885a10b32 0x8c4f185a511c6 0x228200cc0211402)) (q (w 0x29f41fb80298052 0xa6c5068051130a 0x4442cb801904da 0x169447183bd1192) (w 0x2674500802313c6 0x6600b800f0042 0x57c06986e9038d 0x8e00b81f30282))) (q (q (w 0x1ec03786851419 0x218c0e58059032a 0xf9c0a4896b10f2 0x2744011898500aa) (w 0x177c47e81f30ab2 0x165c2ea85fb0bb6 0x26ec50f800f133a 0x16ac471859b0b4e)) (q (w 0x28ac2d189e30a4a 0x232400c806b144e 0x70a041c0211402 0x325401c80b90316) (w 0x1d43238c310d86 0x184412a84550be6 0x165c03d8a17186e 0x238c33e81f30a4a))))) (q (q (q (q (w 0xf9c2d189e30b56 0xe60a4800f133a 0x102c06780b107c5 0x24444aa838d1142) (w 0x28345ff8685043a 0x7cc1f381490072 0x278c007899d0b2e 0x289c2d588e30b46)) (q (w 0x142c6184039802e 0x3ec03c865109ea 0x9e23a802713a2 0x1f745a286b116fd) (w 0x274427a80d5088a 0x28345ff86850ab2 0xe447e81d9004e 0x287c2cb8083130a))) (q (q (w 0x278c2cd85a71376 0x1ac5138a2b0b46 0x280446480190e8a 0x389c52f40278042) (w 0x32a01cc9d11142 0xf1c5fc80390402 0xf2a03dc0090882 0x25ac1f38c37028e)) (q (w 0x11d40db801b130a 0x20e01181f30a4a 0x1f0c3b6801d0659 0x1d6402c88070036) (w 0x21e422081cb1872 0x1544b583e70292 0x287c03c864f130a 0x87447e85251376)))) (q (q (q (w 0x8c0418a0d14ee 0x17ec2ef88fd03e6 0x26742cb85d50bf2 0x238c2d189e3001e) (w 0x17c461b401d8b56 0x25aa02cc52500a6 0x28418b40839c6e 0x22e00b81f30a26)) (q (w 0x30c202cc059142d 0x6c090802300ea 0x18202cc1b700b2 0xfe40e5816309ae) (w 0x26141f3814912d6 0x285a030c1f30a4a 0x1494030801b186e 0x168c4f185ab11c6))) (q (q (w 0x1862cb800f133a 0x8e401d8d910121 0x6e42ac8b990772 0x7cc09480a5086e) (w 0x7a4008403b802e 0x228453b801180e6 0xec00d808b00e7 0x26ec50f80610812)) (q (w 0x1ac00e8059141a 0x278c2d588e3004e 0x232400c8a2b0b46 0x165c500800f133a) (w 0x12c4076403b8042 0x66437c86fd0812 0x57c0b580f90046 0xec09081410cfa)))))))) (q (q (q (q (q (q (q (w 0x3c4ce859703e6 0x278c29285ab11c6 0x280400c8a2b0b46 0x115450b40238042) (w 0x18945fc8ba08077 0xc2c02983e50c46 0x59430c8c310802 0x6c090831d0daa)) (q (w 0x6dc5c185550076 0x14e00b852508ea 0x1aec27084050ddd 0x1554220807b15be) (w 0x16600b8b9908b6 0x28fc3a78d1904d5 0x1dac3ca87990f22 0x121401680590262))) (q (q (w 0xc447028099149e 0x193c00888a10402 0x3c4ce859700f2 0x1b1c29289bb143e) (w 0x283410e88fd03b2 0x168c4f181290016 0x29dc51585ab11c6 0xb651585a313c6)) (q (w 0x186409f8d6701bd 0x80418884e10242 0xe456f801b011e 0x110401d80790c9e) (w 0x2e0c2ac855513a2 0x165c0298a0d005a 0x16ac471800f133a 0x742d189e30a4a)))) (q (q (q (w 0x26140ec802700d6 0x2804464802311fa 0xb601080191456 0x285c32b86110a51) (w 0x13343764039930a 0xf94311862509b2 0x186461884010616 0x48418e86d502ca)) (q (w 0x6dc5c180390036 0xe600b89850a4a 0x2641d6858f0331 0x4a400582011c0a) (w 0x2e4dd8a1f00e6 0x11fc3e08a69134d 0x43407f8e3f0ea6 0x26ec50f803d0666))) (q (q (w 0x193c03c821d03b2 0x17d426d8e0a8077 0x6c04781210c32 0x228410083110076) (w 0x26ec50f845b0022 0x232447e89851706 0x28340058a771402 0x165c011802d0072)) (q (w 0x166c2d3800f133a 0x168c4f185ab11c6 0x28ac013806b003a 0x8450088c90032) (w 0x238c2d7816e8017 0x3c4ce81df1456 0x4bc6d540118016 0x21d200cc3b90176))))) (q (q (q (q (w 0x762f284c1177a 0x85c3c883390f4d 0x4443cf8c4f0f2a 0x23b4134402180f2) (w 0x1acc61940238e9e 0x1f0c1618b5e804f 0x1b64440886b07be 0x1f645898339004e)) (q (w 0x13e400e802310f6 0x287c4508a4b05e6 0x16b42cf81111376 0x63200ec65100f2) (w 0x351c1dc8dab0056 0x74107809903f6 0x28ac2fb85970012 0x5241f381cb03be))) (q (q (w 0x26741fc8163040a 0x5c47e8985001e 0xcdc00c801a8013 0xfe40e5815f0012) (w 0x165c47e83e70292 0x44102806b144e 0x2614005800f133a 0x2600b89e31192)) (q (w 0x1b2c51f8947004d 0x1e7c010879505d2 0x1acc3588d17168a 0x6632885ad0b3e) (w 0x7601584050341 0x1ecc010cb8d19f9 0x6468b80010436 0x194403c81110d62)))) (q (q (q (w 0x66388832a8003 0x1e44013c74b0da2 0x194408887950f32 0x221c3b680268057) (w 0x6a40d387311116 0x444015879f085a 0xce2013c65108b6 0x1b3c3d3806f1552)) (q (w 0x1b4a015c2e105d2 0x1e643c8874b0032 0x6632881110f2a 0x4d45a2821b0041) (w 0x1ecc01580190f3e 0x401384e51a2e 0x1e432880090003 0x289c03589bb143e))) (q (q (w 0x16b42cf88c90222 0x26740ef8a2b13c6 0x155c07e800b001e 0x260058a170c22) (w 0x287c03c86510001 0x278c2cf81111376 0x1b040898a168003 0x23f4249800113a2)) (q (w 0x17ac2f6829f0aae 0x289c03588c90012 0x3c4ce81df1456 0xad40b740018016) (w 0x23240008a0d01fa 0xbea000c06b0016 0xe02004c16307f2 0x47c53182930d36)))))) (q (q (q (q (q (w 0x26142168c690f2a 0x228400488fd03aa 0x4441ad8213116a 0x28345a686110cae) (w 0x1d0c2ab89e3056a 0x6600b89d11192 0x10b43ca8a630701 0x1bcc18888a103aa)) (q (w 0xa7c47e850f0d32 0x195c30880190bda 0x44415a8a0d142e 0x1ac008855713c6) (w 0x43a1855f13a2 0x3c2cb899d1192 0x600585610016 0x400783571339))) (q (q (w 0x6000814d030e 0x228471384f71475 0xe9c3e4400b93a2 0x39c3b1400f872e) (w 0x254c0aa82bd06ee 0x320c1a0818507fe 0x460f5839b0212 0xf0414783b517b1)) (q (w 0xd2401a820f0be6 0x6600b81f10b96 0x23f400c8cdb1455 0x1d343ae80e30266) (w 0x7ac4dd8a1f04f2 0x20d451f883f0fe2 0x280451389d11346 0xfc0388001133a)))) (q (q (q (w 0x7ac005895302aa 0x1db43d4801111c6 0x268c41f87f10f3a 0x26744e88a2709ea) (w 0x450f89bb1402 0x285c198801a8033 0x23f402f867d141a 0x1a40a981350092)) (q (w 0x43407f8e03007a 0x238c4c281eb0032 0x1e743b687a90022 0x13d44d1883f0fe2) (w 0x28044ce89d1144e 0x460008a1f1376 0x298c0088b7113c5 0x44e889a3106a))) (q (q (w 0x46500899d144e 0x15644f18c1916e1 0x66000839b0212 0x9e45fa84270c01) (w 0x1e6c3ce87ef107e 0x298c41a8d688043 0x4dc0018c4700fa 0xe01f87730ebe)) (q (w 0x1fa453180250e05 0x148c01f800304f2 0x4440f5802102aa 0xe08881eb115a) (w 0x20d41038a630e05 0x11d400189e2804b 0x4513801108b6 0x1444ce89bb143e))))) (q (q (q (q (w 0x30f2001ca011192 0xd0464186011c76 0x1e743c887ef107e 0xe6c0f587950f36) (w 0x1e94530832a8023 0x1c43c680e7030a 0x446f08155007e 0x4241cd81eb1312)) (q (w 0x238c4dd8a1f0002 0x28044648051133a 0xd24074402793a2 0xb0409983b28057) (w 0x1e741fe814f02aa 0xe6401b883f0fe2 0x40c1ee85df17de 0x176c5f5402d83d6))) (q (q (w 0xf6c1eb82a70bae 0x2b1443f8b1d15f2 0xac515839d0e2e 0x4005802d11fa) (w 0x1b1c0f589bb143e 0x10c232402d93a2 0x20dc3ce8ad9183a 0x389c65d84f7107e)) (q (w 0x26ec0d1802b1142 0x54a015c98513a2 0xb041d987c9168a 0x20fc3f8879d19de) (w 0x2fbc1cc838f006e 0x7ac08183dd0bbe 0x172c610802a806b 0x22842dd80e88057)))) (q (q (q (w 0xe7457c84f7005e 0x23f40158a2b0e92 0x3ec08680ff006a 0x26ec50f8001005a) (w 0x1b1c500899d03d6 0x9c2be898513a2 0x9e46480510006 0x15644f18c190a75)) (q (w 0x4244ce839b0002 0x109c0be8e1c8057 0x1814602858b092a 0xa5c19085390c02) (w 0x1e4453187ef107e 0x7ac3ca879b0f3a 0x109c70e402d8222 0x13cc06287f1054e))) (q (q (w 0x311c30086051046 0x194036878d004a 0x234016852302aa 0x287c00081a30692) (w 0x116c36381eb1376 0x9667d8a2b0222 0x94016c8ad11f9 0x42ac89e30222)) (q (w 0xac471899d03d6 0x28044648003004e 0x161c4e8400380a2 0x78c0848559004b) (w 0x2804464800111c6 0x121a013ca270006 0x13d403c802518a6 0x2f7a015c9d10ca2))))))) (q (q (q (q (q (q (w 0x28463983290952 0xf8c4c2809d0336 0x130c0678c1f0162 0x7640f488fd1142) (w 0xef42e5802b039e 0xc50088c90002 0xcfc68a402b802e 0x2b644d88cf5068e)) (q (w 0xe5c19287c3147e 0x43441f8835106e 0x9458c848715f2 0x194427a8079143e) (w 0xfbc25a402f93a2 0x5c1f180cd016e 0x17c407983e4806b 0x37450680fb0be6))) (q (q (w 0x244455680b5041e 0xe345cc83b90312 0x5241f380350816 0x7a447e88a105f6) (w 0x1d1401781cf03b2 0xc000802b1456 0x28040138533144e 0x9e2ac80171192)) (q (w 0x2da400f87950a45 0x2da200fc1e30222 0xbe4f1802b8222 0x208c04a87a90305) (w 0x1e3429d877901ce 0x1a1c302806717ba 0x309c291815517ea 0xe940178795106a)))) (q (q (q (w 0x78c0888233003e 0x450f89bb13c6 0xbc63181d2805f 0x280451389e30002) (w 0xd604e82fa805f 0x14346e9809305f5 0xd645080350b9a 0x4441198025005a)) (q (w 0x2804513800113c6 0x2674013802f11c6 0x15f201cc8c90006 0xe40ec88fd006a) (w 0x44f181110466 0xbc4718a01144e 0x2324001899d004e 0xe60ac8a0c806b))) (q (q (w 0x1b0c639811304b1 0xbfc18d80b70162 0xf9c2058bdb07c6 0x5c10082fb0292) (w 0x23f40ec88ac8077 0xe342be80390076 0xd451587451076 0x278c08882331142)) (q (w 0x238c5008a270002 0xc4ce8027005e 0x194404040279192 0x274401280791346) (w 0x1564012c2f103d6 0x28040018a27004e 0x42a017c0011192 0xaa201ac39b0512))))) (q (q (q (q (w 0x72c06f809f05ae 0x2dc28184df1b6e 0x7c445a840902b6 0x374c01c403b802e) (w 0xb41a4803a807b 0x5540988063007a 0x26ec50f80210a46 0x33ec515802507e6)) (q (w 0x238c08882331142 0x289c50081eb006a 0xbc4f180030002 0x37fa010c0271192) (w 0x26740fc82fb0292 0x2fbc0088e4711fa 0x1e741d4883f1456 0x26040aa85d50f2a))) (q (q (w 0x44e8800b00f2 0x8400189bb143e 0x23240848a0103c6 0x2e4718559002e) (w 0xf8447e81d90419 0x5140b64011802e 0xce43898bb50f4e 0x28fc3a7883f0082)) (q (w 0x1e543cc879d0f22 0x26040aa85d70bb6 0xf9c17d402580f2 0x172404540278152) (w 0xcf400d80830812 0x19f4027814907ce 0x2614017c1f30a4a 0x9401ac1e91142)))) (q (q (q (w 0x28ac36389bb143e 0x8400589d10022 0x44648a010006 0x23f40ec80248077) (w 0x27440088a2b0076 0x23244dd8a1f0002 0x8436380031402 0x464ce85590016)) (q (w 0x9630284e30855 0x1e6c3ce87ef107e 0x1e401dc98102aa 0x287c000803d93a2) (w 0x442ac81eb1376 0x460018a011192 0x150c0e584d70aa9 0x1543c785c90812))) (q (q (w 0x181457c8837071a 0x68c4e885250002 0xfe4c281490cfa 0xfc27b802f1141) (w 0x274407d898507ce 0x26741f08a2b03e6 0xbe4ce8035002e 0x30c47178033087d)) (q (w 0x391c1de829b193e 0x1192019c9130b96 0x1a4423d84ed0886 0x3c3fe8145093e) (w 0x4d45a28e3f10a2 0x1e743e18ad90ed6 0x291441f8837074e 0x4342ef8bef0232)))))) (q (q (q (q (q (w 0xcc51581d900f2 0x44e8802f11fa 0x3ec36389bb143e 0x310c5f7400f933a) (w 0x1564007402f83b2 0x94300400f9402 0x19f402a87eb106e 0x287c00085cb130a)) (q (w 0x68c4e881eb1376 0x138c3f8842a804b 0x1c5c57c8b1d10fe 0x40128a2b073a) (w 0x27440f589bb143e 0x20fc09a805c804b 0x23f40f58bef005e 0x44e88079004a))) (q (q (w 0x3c2ac89bb143e 0x2324005801101fe 0x2e01080031402 0x78c08888e10859) (w 0x9c0148a0c801f 0x68c00f838d0026 0x400781111376 0x29ac5158e47133a)) (q (w 0x278c00188c91402 0x23f2008c0210016 0x23245008011015a 0x3c00c800b13c6) (w 0x278c50080030002 0x15f2007c8c90016 0x52409e40118016 0x5b2009c2fb07ce)))) (q (q (q (w 0x181460284950bb6 0x20fc29c87130d1a 0x1e543ce8a63147e 0x38456a807e8033) (w 0x18c28b8311027e 0x36140aa81311142 0x5c0f981110a46 0x1e546f68018804b)) (q (w 0x1b1c4dd8001004a 0x6641d83a70222 0x1abc17c82bd0e61 0x85411b857704c6) (w 0x356c11f825900c6 0x102463980b5027e 0xfe418e81c30baa 0x1eec442898507ce))) (q (q (w 0x287c0008a0d0056 0x2b5409186c71192 0x216c0a0815f03e6 0x228428b899d0622) (w 0xaf41608730804b 0x8fc031826305f2 0x17542048c73027e 0x22144c283f9063a)) (q (w 0x9410e8ded0f76 0x145c188885b02be 0xe9c00c81e91142 0x4c515883b072e) (w 0x843638003143e 0x2c4f181111402 0x267400788e31192 0xac41a40118022))))) (q (q (q (q (w 0x400888fd17de 0x232400589e31402 0x26ec50f803c8023 0x2ba009c1eb0222) (w 0x63c0278019873e 0x9602589851142 0xa6088800116d1 0x228400c804f1309)) (q (w 0x941c687951b0a 0x33ec51580010026 0x7ac01680290222 0x44400788e30022) (w 0x4010800b13c6 0xe0018a011192 0x389c662400b8aae 0x18d462d400f9142))) (q (q (w 0x444470401192d6 0x15c1a540138002 0x661e3896b0dfe 0x2d6c27c8d7b1055) (w 0xf9c0e582cb17e2 0x5c30883f902c2 0x1d2c60780228043 0xbcc27c853b103e)) (q (w 0x7407040258ca2 0x2c46a38d450036 0x22840fd820f013e 0x1844010840b004a) (w 0x72c0af81630032 0x19442f683e707f2 0x7600b820513a2 0x1cc4389858502e1)))) (q (q (q (w 0x206454e8a5110fa 0x6a40d381a50a76 0x1e7c098801d11fa 0x26ec4c28013085a) (w 0x238c513803900f2 0x2ab41cb838d14d6 0x4464811113a2 0x77c515800b13c6)) (q (w 0x4e4ce805b0006 0xdb200ec0170525 0x5c0bf4021802e 0xa600b8b5a804b) (w 0x83a015c017088d 0x5c181402d802e 0x4c2af8002802f 0x3745038a088027))) (q (q (w 0xaac201402f809a 0x6400e85430022 0xdf42c68a5502ea 0x7ec0e381cb06de) (w 0x17b41f380270c1e 0x228447e85190622 0x54409881cf03a2 0x2da43ca879f085a)) (q (w 0x1d0c0ef800102f2 0x2614001899d0026 0x278c15a8a0d0222 0x16c46489d10016) (w 0x22d45a680188023 0x52400484350396 0x4c3a185ed07ce 0x278c15a8a0d130a))))))))) (q (q (q (q (q (q (q (w 0x16c46489d10016 0x267400888e3040a 0x238400740098006 0x278c08880010182) (w 0x2447e88c90016 0x765a68a16801f 0x81434c80a1005d 0x3512013c3110a32)) (q (w 0x9c14f8213003a 0x4c3a1800f1142 0xad45068003133a 0x23244e8800b13c6) (w 0x2400888e300b6 0xc3a004c0030abe 0x1fa413c832b152a 0x1e540aa806916d2))) (q (q (w 0x42ab89e316d2 0x274400189bb143e 0x232408481e1144e 0x3e00488e30736) (w 0xb2008c16f0005 0x228447e80450bda 0x45b48d6f002a 0x2400189bb143e)) (q (w 0x285a009c8c90222 0x3c2e288c90156 0x297200ac0090006 0x1d743d78279044a) (w 0x554604806900e2 0x23f447083990222 0x44c28013002a 0x289c00489bb143e)))) (q (q (q (w 0x4446481110c2a 0x540eb89d1001e 0xd82007c0090022 0x1fc409a813300e2) (w 0x208c1ee8b9117a6 0x5429c88fd03ae 0x2c4f181110842 0x244dd8a1f0002)) (q (w 0x283451389d11192 0x2d744f1400f801e 0x3c51585570027 0x232400480030002) (w 0x1bcc11a88a0801f 0x17043ca850509de 0x155c4f181ab1a02 0x2400187390d2e))) (q (q (w 0x3c0e489d11192 0x28ac0058012802b 0x232400080150017 0x4e00488e30736) (w 0x27444da8a251045 0x4c50680111192 0x46004800111c6 0x17142ab87390355)) (q (w 0x2400180010016 0x4e008800f1192 0x4442108b9d0185 0x2324000855713c6) (w 0x283400580090006 0x400780110026 0x2e4e888c90012 0x157c00580c70011))))) (q (q (q (q (w 0x640e540038006 0x2e1ab80028013 0x1574001400f933a 0x4e2ae89e28023) (w 0x18042ff87e90855 0x7946318b690eca 0xa944c24015822a 0x5400940198006)) (q (w 0x274450f89bb0002 0x6450088e3001e 0x159c00185630006 0x20c445a40138006) (w 0x1a5c6d840158812 0x1064015401d941a 0x6d422785f30aaa 0x8a013c11d084a))) (q (q (w 0x32ec55388390d5e 0x194427a807703da 0x1d34013402385e2 0x22841f98013130a) (w 0xa1450686110046 0x450b8a01144e 0x46a013c0030276 0x1fc43e18a7115b2)) (q (w 0x1dec43f88790bb6 0x2d6408289850e2e 0x26ec0138a2b073a 0x194427a8013143e) (w 0x8c450855d13c6 0xc1428a0d0c22 0x450b8a01144e 0x8c07888fc8047)))) (q (q (q (w 0x27440078a271402 0x4ec00a40238032 0x28340448984802b 0x15740f78023142e) (w 0x45a013c0030026 0x6400180011ba2 0x9c017ca0113a2 0x2674001855d13c6)) (q (w 0x98423240278016 0x110420d84e10062 0x28d42aa86310de6 0x15fc29581630d36) (w 0x287c20488b50056 0x1a64615402b85ba 0x212015c2dd0056 0xc8c4de84ad0f7e))) (q (q (w 0x1bcc00b830d02d6 0x5434c85130142 0x1db401583b107a6 0x1c5c2ff874910fe) (w 0x2d34082813b03de 0x14a423888350ffe 0xe7419388a1130a 0x28044ce8b5901f6)) (q (w 0x4c2ae89e30002 0x195c3088a2b0006 0x278c0178a0d142e 0x2c4ce80270aba) (w 0x8c00c89d10006 0x39423682ea8017 0x18fc6348581004a 0x5dc56d8697003a)))))) (q (q (q (q (q (w 0x28ac1c686af130a 0xf7451c8103006e 0x184432b81dd0bbe 0xbc5068b4d141a) (w 0x4c000801113c6 0x23f40118a01142e 0xc2b1800f0016 0x7a001c0030ace)) (q (w 0x268446b839b1312 0x7ac143400b916e 0xd644be400f8222 0x3c00289950023) (w 0x14460855b0256 0x260a48008801f 0x2854002800f1391 0x142b089f9000a))) (q (q (w 0xc2b480030002 0x3c2b28002801f 0x281415a89da801f 0x562ad80028027) (w 0x4600180050021 0x265200bc2b512f5 0x4600180050022 0xea00bc01712e9)) (q (w 0x7ac4d989db0222 0x14461801980f2 0x225a00ec55b044e 0x40c02588f1031e) (w 0x274c5d582fd071a 0x27040058cfb0222 0x156c11383f3003a 0x2e00288c10b26)))) (q (q (q (w 0x1400b83c30031 0x5400082270016 0x272400780030022 0x27e200ac003000a) (w 0x5400180050aae 0x2c0028012802b 0x5400289c9044e 0x440008003001e)) (q (w 0x159400180051182 0x600185910006 0x41fa400393e6 0xd2404340018006) (w 0x54c02184668007 0x3e4f685e48017 0xd32008c00108ad 0x41a840138002))) (q (q (w 0x5e000822e802b 0xc5200cc0010675 0x41b5401d8002 0x8e000820a803f) (w 0xdca010c0010041 0x418c40258002 0xae0008196804f 0xeaa017c001070d)) (q (w 0x41df40318002 0xd600086088067 0x15d2006c0010019 0x76c2bc40018002) (w 0x2ec2298626806f 0x1d6a01cc5ef0d72 0xbc4677403b89ca 0xfe2b0899c807b))))) (q (q (q (q (w 0x4600880230521 0x54464802b0001 0x565008011130a 0xac4604023844e) (w 0x8c00285690022 0x108c0d84023802a 0x167c6b2847f0726 0x8c4fc402b8b5a)) (q (w 0x1610c8015000a 0x82411d40158ac6 0xb6c50640238062 0x171400140318022) (w 0x86400a827e8007 0x1062af8004802b 0x34f40f080791241 0x2672021c14d13a2))) (q (q (w 0x44c240458576 0x8a024c0050ac2 0x108403c86b701f6 0x278c01989d103ae) (w 0x7c01a8561005e 0x1ce40a685570b8a 0x10c4f1401f8022 0x8e2ab85610062)) (q (w 0x17dc44a8031003e 0x7e002855f0092 0x157c00f80030045 0x142fb88950092) (w 0x1142b081de8007 0x17dc44a80150006 0x193c0004003800a 0x7e2af898513a2)))) (q (q (q (w 0x25c2001c0030431 0x55c214402389ce 0x8c151402f8842 0x1fac1628a5115b2) (w 0xdc21482650fce 0x8e1ee803105de 0xce4e888ef0859 0x8c08785e3001d)) (q (w 0x142fb8501043e 0x25c2011c3dd002a 0x294456c8731097a 0x1f2461d87e70fd6) (w 0x1e409a8b450056 0x902015c3dd0d1e 0x1c3c98191097a 0xd6018842102a6))) (q (q (w 0xac68b82df1b51 0x1e40188035168a 0x3c003402b87ba 0x43c01585e30322) (w 0x167c2d680230066 0x1e44dd80050bee 0x1a3c4e88421002a 0xb14132400f8062)) (q (w 0x1d743e48c6518ea 0x9bc1ee8135168a 0x8e5e98101021e 0x2b043e487e91c79) (w 0x2b141c9868f168a 0x148427f402b87ba 0xac0a980070f2a 0x43c01185e30bc2))))))) (q (q (q (q (w 0x2b145e9802f0726 0x17dc34783dd001e 0x5403c89bb000a 0x10401889d10842) (w 0x4c4ce81d70002 0x534002855713c6 0x26144618003002a 0x1e002856111fa)) (q (w 0x68401c80a30035 0x372401080291b56 0x7401980fb142e 0x165c006800503ea) (w 0x155c4f181490bda 0x142af8001004e 0x1404023878c801f 0x35146d540238af2))) (q (q (w 0x8c450804f005a 0x26ec2f68ac5071a 0x68c012899d001a 0x157c4e8800103ea) (w 0x62011c005130a 0x6c0108029002e 0x316c004879704a2 0x43c080802307a6)) (q (w 0x10840078bd301f6 0x42af89d100f2 0x742f6802703ea 0x142ab89e30292) (w 0x2614012899d001a 0x1e742af842c8013 0x16bc38b887f0002 0x244718d3d0746)))) (q (q (q (w 0x155c4ce89e3001a 0x140a68985004a 0x5400280070ac2 0xc400f80310006) (w 0x8640028561000a 0x2c9c005400384f6 0x1f0408781010f36 0x1e45af8421168e)) (q (w 0x278c11f804113a2 0x23f41e9855718b6 0x2ffc178803d07fa 0x7400a80030002) (w 0x26ec5068985001a 0x12003c011000a 0x5a459e40098aae 0x278c2168421162a))) (q (q (w 0x444e88a0d0012 0x1044e88b5f0076 0x1d2c0008bff05e2 0x1fb456c8aef1566) (w 0x5400180070fd6 0x15840088985001a 0x2612000c219000a 0xfa001c0050ac2)) (q (w 0xc00980050002 0x432 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h59 h63 h64 h92 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z817,(R Z4138 u60 60),Z817,Z817⟩,(R u92 Z1633 92),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z173,Z3880,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z463,Z3982,Z463,Z463⟩,Z1217,Z2043,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z692,(R Z4060 u27 27),Z692,Z692⟩,(R u85 Z1484 85),(R u37 Z2278 37),Z3395⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z901,(R Z4157 u60 60),Z901,Z901⟩,Z1726,(R Z2567 u58 58)⟩,⟨⟨Z288,(R Z3915 u60 60),Z288,Z288⟩,(R u21 Z1084 21),(R u37 Z1912 37),Z2795⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,Z1282,Z2062,Z3192⟩,⟨⟨Z723,Z4079,Z723,Z723⟩,Z1515,Z2340,Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3776,(R u1 Z91 1),(R u1 Z91 1)⟩,Z942,Z1765,(R Z2642 u123 123)⟩,⟨⟨Z353,(R Z3933 u51 51),Z353,Z353⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R Z2853 u127 127)⟩,⟨⟨Z551,Z4026,Z551,Z551⟩,(R u92 Z1372 92),(R u108 Z2144 108),Z3308⟩,⟨⟨Z765,Z4103,Z765,Z765⟩,Z1544,Z2369,Z3514⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,Z1008,Z1837,Z2679⟩,⟨⟨Z405,Z3957,Z405,Z405⟩,Z1189,Z2011,Z2889⟩,⟨⟨Z647,(R Z4043 u51 51),Z647,Z647⟩,(R u92 Z1433 92),(R u108 Z2255 108),Z3327⟩,⟨⟨Z789,Z4120,Z789,Z789⟩,Z1580,(R u63 Z2398 63),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4143,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u92 Z1651 92),(R u108 Z2472 108)⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,(R u85 Z1065 85),(R u101 Z1894 101),Z2767⟩,⟨⟨Z471,(R Z3986 u27 27),Z471,Z471⟩,Z1222,Z2047,(R u121 Z3138 121)⟩,⟨⟨Z698,Z4066,Z698,Z698⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z922,Z4163,Z922,Z922⟩,Z1735,(R Z2588 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3921,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1934 101),Z2802⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨⟨Z731,(R Z4083 u43 43),Z731,Z731⟩,Z1519,Z2344,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1799,Z2647⟩,⟨⟨Z378,(R Z3937 u60 60),Z378,Z378⟩,(R u85 Z1157 85),Z1983,Z2862⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,Z1381,(R Z2168 u122 122),(R Z3313 u127 127)⟩,⟨⟨Z774,(R Z4107 u51 51),Z774,Z774⟩,Z1548,Z2373,Z3521⟩⟩,⟨⟨⟨Z150,Z3831,Z150,Z150⟩,(R Z1014 u28 28),(R Z1843 u44 44),Z2684⟩,⟨⟨(R u65 Z434 65),Z3964,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1195,Z2019,Z2906⟩,⟨⟨Z654,(R Z4047 u60 60),Z654,Z654⟩,(R u92 Z1440 92),(R u108 Z2259 108),Z3335⟩,⟨⟨Z795,(R Z4125 u43 43),Z795,Z795⟩,Z1587,Z2412,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z4148 u51 51),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121)⟩,⟨⟨Z192,Z3901,Z192,Z192⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2776⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,Z1228,Z2052,Z3178⟩,⟨⟨Z706,Z4070,Z706,Z706⟩,Z1503,(R u101 Z2320 101),Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,Z1752,(R Z2593 u122 122)⟩,⟨⟨Z331,Z3925,Z331,Z331⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u63 Z2814 63)⟩,⟨⟨Z512,(R Z4018 u27 27),Z512,Z512⟩,(R (R Z1314 u28 28) u58 58),Z2112,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z743,Z4088,Z743,Z743⟩,Z1532,Z2353,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,Z1809,Z2666⟩,⟨⟨Z388,Z3944,Z388,Z388⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R Z2880 u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4035,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1423 92),(R u108 Z2205 108),Z3318⟩,⟨⟨Z778,(R Z4111 u60 60),Z778,Z778⟩,Z1552,Z2377,Z3545⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R u92 Z1024 92),(R u108 Z1849 108),Z2692⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2025,Z2910⟩,⟨⟨(R Z665 u69 69),(R Z4052 u27 27),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u92 Z1445 92),(R u108 Z2265 108),Z3351⟩,⟨⟨Z805,(R Z4129 u43 43),Z805,Z805⟩,(R Z1603 u127 127),Z2421,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,(R Z4152 u51 51),Z896,Z896⟩,(R u101 (R u65 Z1704 65) 101),Z2560⟩,⟨⟨Z284,Z3907,Z284,Z284⟩,(R u21 Z1078 21),(R u37 Z1908 37),Z2791⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,(R u121 Z1271 121),Z2057,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z719,Z4074,Z719,Z719⟩,Z1511,Z2330,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z931,Z1757,Z2633⟩,⟨⟨Z343,Z3929,Z343,Z343⟩,Z1129,Z1958,Z2838⟩,⟨⟨Z539,Z4022,Z539,Z539⟩,(R u92 Z1328 92),(R (R Z2139 u41 41) u44 44),Z3304⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,Z1540,Z2361,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,Z1814,Z2675⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R Z2884 u64 64)⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,(R u92 Z1427 92),(R u108 Z2251 108),Z3322⟩,⟨⟨Z784,Z4116,Z784,Z784⟩,Z1561,Z2386,Z3568⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,(R u21 Z1044 21),Z1867,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z455,(R Z3974 u51 51),Z455,Z455⟩,Z1206,Z2030,(R u121 Z2941 121)⟩,⟨⟨Z671,(R Z4056 u27 27),Z671,Z671⟩,(R u85 Z1475 85),(R u108 Z2271 108),Z3380⟩,⟨⟨Z811,(R Z4134 u51 51),Z811,Z811⟩,(R (R Z1628 u28 28) u64 64),Z2437,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4139,Z818,Z818⟩,(R u92 Z1643 92),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z174,Z3881,Z174,Z174⟩,(R u85 Z1060 85),(R u101 Z1890 101),Z2753⟩,⟨⟨Z465,Z3983,Z465,Z465⟩,Z1218,Z2044,(R u92 Z3096 92)⟩,⟨⟨Z693,(R Z4061 u27 27),Z693,Z693⟩,(R u85 Z1487 85),(R u37 Z2285 37),Z3397⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,Z4158,Z903,Z903⟩,Z1727,Z2570⟩,⟨⟨Z290,Z3918,Z290,Z290⟩,(R u21 Z1085 21),(R u37 Z1913 37),Z2796⟩,⟨⟨Z495,Z4002,Z495,Z495⟩,Z1288,Z2063,Z3193⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,Z1516,Z2341,Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3778,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z962 u27 27) u51 51),(R (R Z1791 u43 43) u51 51),(R Z2644 u123 123)⟩,⟨⟨Z365,Z3934,Z365,Z365⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R Z2856 u127 127)⟩,⟨⟨Z554,(R Z4027 u51 51),Z554,Z554⟩,(R u92 Z1373 92),(R u108 Z2145 108),Z3310⟩,⟨⟨Z771,(R Z4104 u43 43),Z771,Z771⟩,Z1545,Z2370,Z3515⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,(R Z1010 u28 28),(R Z1839 u44 44),Z2680⟩,⟨⟨Z406,(R Z3958 u60 60),Z406,Z406⟩,Z1190,Z2016,Z2893⟩,⟨⟨Z648,Z4044,Z648,Z648⟩,(R u92 Z1435 92),(R u108 Z2256 108),Z3328⟩,⟨⟨Z790,(R Z4121 u60 60),Z790,Z790⟩,Z1582,(R u63 Z2402 63),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4144,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1656,(R u108 Z2474 108)⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,(R u85 Z1066 85),(R u101 Z1895 101),Z2768⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,Z1223,Z2049,(R u121 Z3150 121)⟩,⟨⟨Z703,Z4067,Z703,Z703⟩,Z1496,(R u101 Z2310 101),Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,(R Z4165 u60 60),Z924,Z924⟩,Z1737,(R Z2589 u122 122)⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,(R u85 Z1107 85),(R u101 Z1935 101),Z2803⟩,⟨⟨Z504,(R Z4011 u60 60),Z504,Z504⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨Z736,(R Z4084 u43 43),Z736,Z736⟩,Z1525,Z2345,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,Z1800,Z2659⟩,⟨⟨Z379,Z3938,Z379,Z379⟩,(R u85 Z1158 85),(R u101 Z1985 101),Z2863⟩,⟨⟨Z558,(R Z4031 u60 60),Z558,Z558⟩,(R Z1393 u123 123),(R u108 Z2198 108),(R Z3314 u127 127)⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1549,Z2374,Z3522⟩⟩,⟨⟨⟨Z151,Z3832,Z151,Z151⟩,(R Z1015 u28 28),(R Z1844 u44 44),Z2685⟩,⟨⟨(R u65 Z437 65),(R Z3965 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,Z2020,Z2907⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,(R u92 Z1441 92),(R u108 Z2260 108),Z3337⟩,⟨⟨Z796,(R (R Z4126 u43 43) u51 51),Z796,Z796⟩,Z1591,Z2413,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4149 u51 51),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2537⟩,⟨⟨Z193,(R Z3902 u27 27),Z193,Z193⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2777⟩,⟨⟨Z476,Z3993,Z476,Z476⟩,Z1230,Z2053,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z707,Z4071,Z707,Z707⟩,Z1504,(R u101 Z2322 101),Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z1754,Z2626⟩,⟨⟨Z333,Z3926,Z333,Z333⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨⟨Z513,Z4019,Z513,Z513⟩,(R u92 Z1315 92),Z2117,Z3301⟩,⟨⟨Z747,(R Z4089 u51 51),Z747,Z747⟩,Z1533,Z2354,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,Z1810,(R (R Z2668 u51 51) u60 60)⟩,⟨⟨Z389,(R Z3945 u27 27),Z389,Z389⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R Z2881 u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4036,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1424 92),Z2214,Z3319⟩,⟨⟨Z781,Z4112,Z781,Z781⟩,Z1553,Z2380,Z3546⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,(R u92 Z1029 92),(R u108 Z1853 108),Z2698⟩,⟨⟨(R u65 Z447 65),Z3970,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2026,Z2911⟩,⟨⟨(R Z668 u69 69),(R Z4053 u27 27),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1446 92),(R u108 Z2266 108),Z3357⟩,⟨⟨Z806,(R (R Z4130 u43 43) u60 60),Z806,Z806⟩,Z1606,Z2426,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4154,Z897,Z897⟩,Z1712,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z285,(R Z3908 u43 43),Z285,Z285⟩,(R u21 Z1079 21),(R u37 Z1909 37),Z2792⟩,⟨⟨Z486,(R Z3997 u43 43),Z486,Z486⟩,(R u121 Z1274 121),Z2058,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z720,Z4075,Z720,Z720⟩,Z1512,Z2332,Z3437⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z932,Z1758,Z2636⟩,⟨⟨Z344,(R Z3930 u43 43),Z344,Z344⟩,(R u21 Z1130 21),(R u37 Z1960 37),Z2839⟩,⟨⟨Z545,Z4023,Z545,Z545⟩,(R Z1339 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3305⟩,⟨⟨Z757,(R Z4097 u60 60),Z757,Z757⟩,Z1541,Z2362,Z3509⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,Z1818,Z2676⟩,⟨⟨Z402,(R Z3951 u43 43),Z402,Z402⟩,Z1180,(R u101 Z1999 101),(R Z2885 u64 64)⟩,⟨⟨(R Z639 u5 5),(R Z4040 u43 43),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u92 Z1428 92),(R u108 Z2252 108),Z3323⟩,⟨⟨Z785,(R Z4117 u51 51),Z785,Z785⟩,(R u63 Z1562 63),(R u63 Z2390 63),Z3569⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,Z1214,Z2031,(R u121 Z2942 121)⟩,⟨⟨Z677,(R Z4057 u27 27),Z677,Z677⟩,(R u85 Z1478 85),(R u108 Z2273 108),Z3384⟩,⟨⟨Z812,Z4135,Z812,Z812⟩,(R (R Z1629 u28 28) u64 64),Z2439,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z819,(R Z4141 u51 51),Z819,Z819⟩,(R u92 Z1645 92),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1891 101),Z2764⟩,⟨⟨Z469,Z3984,Z469,Z469⟩,Z1220,Z2045,(R u108 (R u92 Z3097 92) 108)⟩,⟨⟨Z694,(R (R Z4062 u27 27) u60 60),Z694,Z694⟩,(R u85 Z1488 85),(R (R Z2299 u41 41) u61 61),Z3399⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z4159,Z906,Z906⟩,Z1728,Z2573⟩,⟨⟨Z291,Z3919,Z291,Z291⟩,(R u85 Z1103 85),(R u101 Z1932 101),Z2797⟩,⟨⟨Z496,(R Z4004 u51 51),Z496,Z496⟩,Z1305,(R u121 Z2093 121),(R Z3205 u122 122)⟩,⟨⟨Z725,Z4081,Z725,Z725⟩,Z1517,Z2342,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,Z1796,(R Z2645 u123 123)⟩,⟨⟨Z372,Z3935,Z372,Z372⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R Z2858 u127 127)⟩,⟨⟨Z555,Z4028,Z555,Z555⟩,(R u92 Z1375 92),(R u108 Z2154 108),(R Z3311 u127 127)⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,Z1546,Z2371,Z3517⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,(R Z1011 u28 28),(R Z1840 u44 44),Z2681⟩,⟨⟨(R u1 Z408 1),Z3962,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2017,Z2897⟩,⟨⟨Z650,Z4045,Z650,Z650⟩,(R u92 Z1436 92),(R u108 Z2257 108),Z3331⟩,⟨⟨Z793,Z4122,Z793,Z793⟩,Z1584,(R Z2404 u43 43),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4145 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1659,(R u108 Z2479 108)⟩,⟨⟨Z186,Z3895,Z186,Z186⟩,(R u85 Z1068 85),(R u101 Z1896 101),Z2770⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,Z1224,Z2050,(R Z3155 u127 127)⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,Z1500,(R u101 Z2311 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,Z1750,(R Z2591 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3923,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z2804⟩,⟨⟨Z505,(R Z4012 u60 60),Z505,Z505⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨⟨Z741,Z4086,Z741,Z741⟩,Z1529,Z2346,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,Z1801,Z2660⟩,⟨⟨Z382,Z3940,Z382,Z382⟩,(R u85 Z1159 85),(R u101 Z1986 101),Z2865⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,(R u92 Z1421 92),(R u108 Z2201 108),(R Z3315 u127 127)⟩,⟨⟨Z776,Z4109,Z776,Z776⟩,Z1550,Z2375,Z3524⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,(R u92 Z1017 92),Z1845,Z2686⟩,⟨⟨(R u65 Z440 65),Z3966,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,Z2022,Z2908⟩,⟨⟨Z660,(R Z4050 u27 27),Z660,Z660⟩,(R u92 Z1442 92),(R u108 Z2261 108),Z3339⟩,⟨⟨Z797,(R Z4127 u43 43),Z797,Z797⟩,Z1596,Z2415,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z4150 u51 51),Z883,Z883⟩,(R u101 (R u65 Z1698 65) 101),Z2541⟩,⟨⟨(R Z270 u5 5),Z3903,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u37 Z1906 37),Z2778⟩,⟨⟨Z478,Z3994,Z478,Z478⟩,(R u121 Z1265 121),Z2055,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z717,(R Z4072 u51 51),Z717,Z717⟩,Z1506,Z2325,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,Z1755,Z2630⟩,⟨⟨Z334,Z3927,Z334,Z334⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u63 Z2826 63)⟩,⟨⟨Z517,Z4020,Z517,Z517⟩,(R u92 Z1316 92),Z2135,Z3302⟩,⟨⟨Z748,(R Z4090 u51 51),Z748,Z748⟩,Z1536,Z2358,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,Z982,Z1811,(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z396,Z3946,Z396,Z396⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z2882⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4037,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1425 92),(R Z2222 u123 123),Z3320⟩,⟨⟨Z782,(R Z4114 u43 43),Z782,Z782⟩,Z1556,Z2382,Z3564⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,(R u92 Z1032 92),(R u108 Z1855 108),Z2699⟩,⟨⟨(R u65 Z449 65),(R Z3971 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2028,(R u121 Z2939 121)⟩,⟨⟨(R Z669 u69 69),(R Z4054 u27 27),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1455 21),(R u108 Z2268 108),Z3372⟩,⟨⟨Z807,(R Z4131 u43 43),Z807,Z807⟩,Z1608,(R Z2432 u127 127),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨Z898,Z4155,Z898,Z898⟩,Z1723,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z286,Z3909,Z286,Z286⟩,(R u21 Z1080 21),(R u37 Z1910 37),Z2793⟩,⟨⟨Z488,(R Z3998 u43 43),Z488,Z488⟩,(R u121 Z1277 121),Z2059,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z721,(R Z4076 u60 60),Z721,Z721⟩,Z1513,Z2333,Z3439⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z933,Z1760,Z2639⟩,⟨⟨(R Z349 u69 69),Z3931,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),(R u37 Z1961 37),Z2842⟩,⟨⟨Z548,(R Z4024 u43 43),Z548,Z548⟩,(R u92 Z1369 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨Z763,(R Z4098 u60 60),Z763,Z763⟩,Z1542,Z2365,Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1819,Z2677⟩,⟨⟨Z403,Z3952,Z403,Z403⟩,Z1182,(R u101 Z2000 101),Z2887⟩,⟨⟨(R Z643 u5 5),Z4041,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1429 92),(R u108 Z2253 108),Z3325⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,(R u63 Z1563 63),Z2391,Z3570⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,(R u21 Z1050 21),(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z460,(R Z3978 u60 60),Z460,Z460⟩,Z1215,Z2034,(R u121 Z2943 121)⟩,⟨⟨Z678,(R (R Z4058 u27 27) u51 51),Z678,Z678⟩,(R u85 Z1481 85),(R u108 Z2275 108),Z3385⟩,⟨⟨Z813,Z4136,Z813,Z813⟩,(R (R Z1631 u28 28) u64 64),Z2444,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z823,Z4142,Z823,Z823⟩,(R u92 Z1650 92),(R u108 Z2462 108)⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,(R u85 Z1064 85),(R u101 Z1892 101),Z2766⟩,⟨⟨Z470,(R Z3985 u27 27),Z470,Z470⟩,Z1221,Z2046,(R u121 Z3137 121)⟩,⟨⟨Z697,(R Z4063 u27 27),Z697,Z697⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R Z4162 u60 60),Z921,Z921⟩,Z1729,Z2580⟩,⟨⟨Z293,Z3920,Z293,Z293⟩,(R u85 Z1104 85),(R u101 Z1933 101),Z2799⟩,⟨⟨Z502,Z4008,Z502,Z502⟩,(R (R Z1309 u25 25) u28 28),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨⟨Z730,Z4082,Z730,Z730⟩,Z1518,Z2343,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z1797,(R Z2646 u123 123)⟩,⟨⟨Z374,Z3936,Z374,Z374⟩,(R u85 Z1156 85),(R u37 Z1974 37),Z2859⟩,⟨⟨Z556,Z4029,Z556,Z556⟩,Z1378,(R u108 Z2158 108),(R Z3312 u127 127)⟩,⟨⟨Z773,Z4106,Z773,Z773⟩,Z1547,Z2372,Z3519⟩⟩,⟨⟨⟨Z149,Z3830,Z149,Z149⟩,(R Z1013 u28 28),(R Z1842 u44 44),Z2682⟩,⟨⟨(R u1 Z417 1),Z3963,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1193,Z2018,Z2900⟩,⟨⟨Z651,Z4046,Z651,Z651⟩,(R u92 Z1438 92),(R u108 Z2258 108),Z3333⟩,⟨⟨Z794,(R Z4124 u43 43),Z794,Z794⟩,Z1585,Z2409,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4146,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2485⟩,⟨⟨Z191,Z3900,Z191,Z191⟩,(R u85 Z1069 85),(R u101 Z1898 101),Z2771⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1227,Z2051,Z3158⟩,⟨⟨Z705,(R Z4069 u43 43),Z705,Z705⟩,Z1501,(R u101 Z2317 101),Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1751,(R Z2592 u122 122)⟩,⟨⟨(R Z326 u5 5),(R Z3924 u27 27),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z2806⟩,⟨⟨Z509,Z4017,Z509,Z509⟩,(R (R Z1313 u25 25) u58 58),(R u121 Z2109 121),(R u63 Z3231 63)⟩,⟨⟨Z742,Z4087,Z742,Z742⟩,Z1530,Z2348,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,Z1808,Z2663⟩,⟨⟨Z384,Z3943,Z384,Z384⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z2875⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4034 u27 27),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1422 92),(R u108 Z2203 108),Z3317⟩,⟨⟨Z777,Z4110,Z777,Z777⟩,Z1551,Z2376,Z3525⟩⟩,⟨⟨⟨Z155,Z3861,Z155,Z155⟩,(R u92 Z1020 92),(R u108 Z1846 108),Z2687⟩,⟨⟨(R u65 Z441 65),Z3968,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,Z2023,Z2909⟩,⟨⟨Z663,(R Z4051 u27 27),Z663,Z663⟩,(R u92 Z1444 92),(R u108 Z2263 108),Z3341⟩,⟨⟨Z804,(R Z4128 u43 43),Z804,Z804⟩,(R Z1601 u127 127),Z2417,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R (R Z4151 u51 51) u60 60),Z894,Z894⟩,(R u101 (R u65 Z1703 65) 101),Z2554⟩,⟨⟨(R Z272 u5 5),Z3906,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R u37 Z1907 37),Z2790⟩,⟨⟨Z479,Z3995,Z479,Z479⟩,(R u121 Z1268 121),Z2056,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z718,Z4073,Z718,Z718⟩,Z1507,Z2329,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z930,Z1756,Z2632⟩,⟨⟨Z335,Z3928,Z335,Z335⟩,Z1128,Z1957,(R Z2829 u51 51)⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4021,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R u92 Z1325 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3303⟩,⟨⟨Z752,Z4095,Z752,Z752⟩,Z1539,Z2359,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,Z983,Z1813,Z2674⟩,⟨⟨Z400,Z3949,Z400,Z400⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,(R u92 Z1426 92),(R u108 Z2250 108),Z3321⟩,⟨⟨Z783,Z4115,Z783,Z783⟩,(R u63 Z1557 63),(R u63 Z2385 63),Z3566⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,Z1038,Z1856,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3973,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,Z2029,(R u121 Z2940 121)⟩,⟨⟨(R Z670 u69 69),(R (R Z4055 u27 27) u43 43),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1461 21),(R u108 Z2269 108),Z3378⟩,⟨⟨Z808,Z4133,Z808,Z808⟩,(R Z1627 u28 28),Z2435,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R Z4156 u60 60),Z899,Z899⟩,Z1724,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z287,Z3914,Z287,Z287⟩,(R u21 Z1082 21),(R u37 Z1911 37),Z2794⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u121 Z1280 121),Z2060,Z3186⟩,⟨⟨Z722,Z4077,Z722,Z722⟩,Z1514,Z2335,Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1761,(R Z2641 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3932,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1132 21),(R u37 Z1962 37),Z2851⟩,⟨⟨Z550,Z4025,Z550,Z550⟩,(R u92 Z1370 92),(R (R Z2143 u44 44) u58 58),Z3307⟩,⟨⟨Z764,Z4099,Z764,Z764⟩,Z1543,Z2368,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1005,Z1822,Z2678⟩,⟨⟨Z404,(R Z3954 u51 51),Z404,Z404⟩,Z1187,Z2009,Z2888⟩,⟨⟨Z645,Z4042,Z645,Z645⟩,(R u92 Z1430 92),(R u108 Z2254 108),Z3326⟩,⟨⟨Z788,Z4119,Z788,Z788⟩,(R Z1574 u27 27),(R u63 Z2392 63),Z3598⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,(R u21 Z1052 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z462,Z3981,Z462,Z462⟩,Z1216,Z2035,(R u121 Z2944 121)⟩,⟨⟨Z681,(R Z4059 u27 27),Z681,Z681⟩,(R u85 Z1482 85),Z2276,Z3394⟩,⟨⟨Z814,Z4137,Z814,Z814⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3653⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
