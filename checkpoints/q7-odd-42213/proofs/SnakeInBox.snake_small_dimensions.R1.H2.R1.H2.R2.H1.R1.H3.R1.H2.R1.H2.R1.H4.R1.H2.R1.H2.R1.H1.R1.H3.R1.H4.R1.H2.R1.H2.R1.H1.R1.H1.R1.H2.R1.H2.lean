import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 127007486173319) (lf 139104127590573)) (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 123709085573265) (lf 16577650871)) (node (node (lf 99516339626117) (lf 15771959336) (lf 99516339626117) (lf 99516339626117)) (lf 6863008549520194945170) (lf 53332555767885) (lf 3211543)) (node (node (lf 51131384569883) (lf 136353669906516) (lf 51131384569883) (lf 51131384569883)) (lf 1126004372998078618) (lf 128108474179749) (lf 3195211))) (node (node (node (lf 1409359877) (lf 9663963152) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 12175328519692063703106) (lf 62129722499121)) (node (node (lf 927837190414786694) (lf 123155906297886) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 12544200348022960848916) (lf 139105000063196)) (node (node (lf 47832447000599) (lf 136351522422836) (lf 47832447000599) (lf 47832447000599)) (lf 12148048020) (lf 139103053652125) (lf 3490079)) (node (node (lf 122608365609119) (lf 138553498501216) (lf 122608365609119) (lf 122608365609119)) (lf 4228243487) (lf 128108608413863) (lf 3539287))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 6241755149) (lf 2023603)) (node (node (lf 5570224147) (lf 1335363) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 103367511432038389123694614) (lf 1024065)) (node (node (lf 118208171532423) (lf 13087801408) (lf 118208171532423) (lf 118208171532423)) (lf 1107989974220161174) (lf 123710025195679) (lf 3162411)) (node (node (lf 88521357631641) (lf 16913358972) (lf 88521357631641) (lf 88521357631641)) (lf 12953567392) (lf 7584161893) (lf 3375461))) (node (node (node (lf 1122313) (lf 10201423896) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 14027448463) (lf 2023543)) (node (node (lf 46731190542357) (lf 1335408) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 123159665344664) (lf 3293443)) (node (node (lf 10805780629) (lf 15033983072) (lf 10805780629) (lf 10805780629)) (lf 66524816023605) (lf 15101304993) (lf 3408183)) (node (lf 8264866511433774596240) (lf 6778560517) (lf 136355080077480) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1035945575395639430) (lf 7584211047)) (node (node (lf 918828892453732493) (lf 136349911810076) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925295) (lf 1728595) (lf 2056315)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 68725718556749) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 126458199326806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 1044961022799544484) (lf 3342667))) (node (node (node (lf 2483200005) (lf 100065222246416) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 1695939) (lf 958547)) (node (node (lf 114910844559497) (lf 10604118046) (lf 114910844559497) (lf 114910844559497)) (lf 1062946280693858444) (lf 12544308438262509764628) (lf 16980476124)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 93694038668630720082395158) (lf 6510338139) (lf 3227941)) (node (node (lf 18144022470681) (lf 15301738596) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 9076870067985174806694) (lf 3244381))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 13758931085) (lf 1859763)) (node (node (lf 14161191059) (lf 14362001443) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 9076798001593970114710) (lf 925793)) (node (node (lf 7896026205551489900690) (lf 125357211287616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 35737953558581) (lf 122610245099679) (lf 3309867)) (node (lf 106113677910169) (lf 565315) (lf 7047258153) (lf 3506533))) (node (node (node (lf 2751537159) (lf 138548666662936) (lf 2751537159) (lf 2751537159)) (lf 89464347826477860678565896) (lf 16040845519) (lf 8121147447)) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 6241869851) (lf 3449251)) (node (node (lf 17044376608787) (lf 1925315) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 417827) (lf 1026937276964839618) (lf 1007723) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 5436383241) (lf 7449927727)) (node (node (lf 25840603766799) (lf 92369580261406) (lf 25840603766799) (lf 25840603766799)) (lf 3288703013) (lf 6107619411) (lf 16980599003)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 93091568007182266614972436) (lf 139103322218715) (lf 3244315)) (node (node (lf 990879889489084564) (lf 136353804124246) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570810909) (lf 57731273482279) (lf 3473749))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 11275624488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449485359) (lf 1761367) (lf 778303)) (node (node (lf 100615582834835) (lf 125356540198966) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407757334) (lf 6510338127) (lf 3260711)) (node (node (lf 53328528793625) (lf 15435956326) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299262110) (lf 7047274597) (lf 3408225))) (node (node (node (lf 11208302727) (lf 105563317338136) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 5436465223) (lf 8121131093)) (node (node (lf 7748434236364146507923) (lf 15301640227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 16711950551) (lf 8389533761)) (node (node (lf 10330320810210796666888) (lf 12885819456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953558569) (lf 1843297) (lf 3309875)) (node (lf 123708011454623) (lf 1614019) (lf 8121032745) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 7583965263) (lf 7986798679)) (node (node (lf 83417800140907063963435012) (lf 11274838056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 55531981545509) (lf 3350935)) (node (lf 1466531) (lf 5839118407) (lf 2056427) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 1477237857751449608) (lf 131407344681134)) (node (node (lf 113811198713999) (lf 10603749406) (lf 113811198713999) (lf 113811198713999)) (lf 7315365933) (lf 8043744303020015894674) (lf 8389501021)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 12148162724) (lf 139103322218701) (lf 3522845)) (node (node (lf 1302559) (lf 15033262176) (lf 1302559) (lf 1302559)) (lf 4362592311) (lf 108203214782563847118798918) (lf 3408215))) (node (node (node (lf 11074183301) (lf 9664552976) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 5436448781) (lf 679987)) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 12617996332616565440534) (lf 14093861976347205419070)) (node (node (lf 100615985488019) (lf 12214730806) (lf 100615985488019) (lf 100615985488019)) (lf 135802505322663) (lf 6376054863) (lf 3408169)) (node (node (lf 53328528777233) (lf 1925232) (lf 53328528777233) (lf 53328528777233)) (lf 4362477601) (lf 62129454243881) (lf 3195235))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 31339370061861) (lf 7449731143) (lf 8389566517)) (node (node (lf 29139004465171) (lf 1925155) (lf 29139004465171) (lf 29139004465171)) (lf 91882494649641645491191824) (lf 15101239449) (lf 3195139)) (node (node (lf 10330428900450345582600) (lf 14228676692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136297) (lf 12986944728738600452128) (lf 3473717)) (node (lf 123708011454621) (lf 5704884293) (lf 136904835899561) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 13087506460) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915941000) (lf 7583965261) (lf 16712130775)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 53332555817045) (lf 3490067)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325107) (lf 107598678058756990325784612) (lf 3457353)) (node (lf 55528357437477) (lf 6912794631) (lf 68726792429645) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 127008023044231) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 123709085556881) (lf 2039929)) (node (node (lf 117108525670533) (lf 11275206696) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 68725987057749) (lf 3277079)) (node (node (lf 51131384602653) (lf 138552693194836) (lf 51131384602653) (lf 51131384602653)) (lf 35738222026805) (lf 130307497435301) (lf 3244363))) (node (node (node (lf 2483101701) (lf 10939924496) (lf 2483101701) (lf 2483101701)) (lf 25841275035655) (lf 1695949) (lf 7583965233)) (node (node (lf 26939175854089) (lf 125354929586206) (lf 26939175854089) (lf 26939175854089)) (lf 11611185293) (lf 12544308438262509879316) (lf 16980590828)) (node (node (lf 47830836371475) (lf 138550545711156) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 8265136760400524181660) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 9076870068535266394310) (lf 3359067))) (node (node (node (lf 1543577607) (lf 85772107743256) (lf 1543577607) (lf 1543577607)) (lf 127005338427527) (lf 15906513101) (lf 2056419)) (node (node (lf 82814444134824463330082835) (lf 1597603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745419407) (lf 14430134471) (lf 991345)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (lf 1107986125593821334) (lf 123710025162959) (lf 3195179)) (node (node (lf 88521357631633) (lf 16643981424) (lf 88521357631633) (lf 88521357631633)) (lf 106115624206496) (lf 62129454227497) (lf 3391845))) (node (node (node (lf 1140924423) (lf 15771828248) (lf 1140924423) (lf 1140924423)) (lf 89464347790445215167578120) (lf 14966972615) (lf 991351)) (node (node (lf 29138736029701) (lf 16643981347) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 136353804877976) (lf 3326211)) (node (node (lf 10268876937) (lf 15301640259) (lf 10268876937) (lf 10268876937)) (lf 31339638497305) (lf 1013431976714698912) (lf 3473719)) (node (lf 1335331) (lf 55531042086981) (lf 893035) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 5436399685) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532067) (lf 5839167571) (lf 1024123)) (node (node (lf 7822230220957885309074) (lf 105565196386356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93089501971846011145191444) (lf 51132995575837) (lf 3473689)) (node (node (lf 85837127663781805736230924) (lf 14362173526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977629) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 1794255) (lf 958515)) (node (node (lf 6493974569610265067656) (lf 136350046027806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 14832803989) (lf 1007711)) (node (node (lf 84022336846697872777953286) (lf 116560447045686) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93696104730989123407855654) (lf 53332690001999) (lf 3309861)) (node (node (lf 18144022470673) (lf 136354743648356) (lf 18144022470673) (lf 18144022470673)) (lf 106115691307167) (lf 1908841) (lf 3277149))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 15906611405) (lf 1728691)) (node (node (lf 10403111059) (lf 14362632278) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 15101255893) (lf 925761)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 122609976598687) (lf 3326251)) (node (lf 123705863954585) (lf 581699) (lf 8121098345) (lf 3539301))) (node (node (node (lf 1140924421) (lf 86871887822876) (lf 1140924421) (lf 1140924421)) (lf 128104984289447) (lf 8781650092566125265038) (lf 974951)) (node (node (lf 46731190509573) (lf 98967321215016) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 6376087635) (lf 3482023)) (node (node (lf 32437673631771) (lf 917571) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 15504023779) (lf 3244349)) (node (lf 811043) (lf 954875284410613892) (lf 1941739) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1477237857751449668) (lf 7449731119)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 5839151123) (lf 16980598971)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025196665124454420) (lf 139103053766869) (lf 3277083)) (node (node (lf 990879889489084556) (lf 138552827412566) (lf 990879889489084556) (lf 990879889489084556)) (lf 95509714830349899919687708) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 1679437) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 65427317907527) (lf 8255299679)) (node (node (lf 87421443301511) (lf 126456051843126) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730988573316399126) (lf 6510338079) (lf 3309863)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 860289795624386718) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 31339370061863) (lf 6376005711) (lf 8121131061)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 15101255833) (lf 8121098337)) (node (node (lf 10330428900450345598996) (lf 136352327729216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558553) (lf 6510338141) (lf 3375413)) (node (lf 106113677893785) (lf 1630403) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 1677860873) (lf 98966515908636) (lf 1677860873) (lf 1677860873)) (lf 1044931881915957412) (lf 5436465169) (lf 7986798647)) (node (node (lf 99516071190675) (lf 13087604776) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 14967087323) (lf 3178765)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 8254890043) (lf 59930162274341) (lf 3547567)) (node (lf 1859747) (lf 6912860231) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 83572547584016) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 1477237857751433224) (lf 7584211053)) (node (node (lf 113810124955783) (lf 13087522846) (lf 113810124955783) (lf 113810124955783)) (lf 90673421238059478307602444) (lf 1744981) (lf 8389369917)) (node (node (lf 47830836387863) (lf 12080472116) (lf 47830836387863) (lf 47830836387863)) (lf 12148162708) (lf 139103322218653) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 15772418144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341815) (lf 108203214782563847118798886) (lf 3424599))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 100616656707719) (lf 6241755205) (lf 111830139851395718072385586)) (node (node (lf 3422724115) (lf 12885426211) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 12618104422856248672278) (lf 1024121)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 135802505322647) (lf 52232641437727) (lf 3457321)) (node (node (lf 53328528744465) (lf 16643981419) (lf 53328528744465) (lf 53328528744465)) (lf 106115691323553) (lf 8121032807) (lf 3228003))) (node (node (node (lf 13355901063) (lf 123155503644696) (lf 13355901063) (lf 13355901063)) (lf 31338833158153) (lf 7449862223) (lf 7852564565)) (node (node (lf 46731190509587) (lf 1335403) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 16711852185) (lf 3227907)) (node (node (lf 10268893333) (lf 14362001475) (lf 10268893333) (lf 10268893333)) (lf 66524279136281) (lf 15101321437) (lf 3506485)) (node (lf 106113677861009) (lf 6778626117) (lf 136355080093924) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 7584096337) (lf 16712130743)) (node (node (lf 99516339658901) (lf 125355600674856) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 53332555816989) (lf 3522835)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 107598678076773038304034852) (lf 3490121)) (node (lf 29139809902597) (lf 56630687948871) (lf 110016824881924623630434348) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 963883583311200390) (lf 1067481769849749676)) (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 123159329751184) (lf 13872496543863466164280)) (node (node (lf 117110136348821) (lf 136350717116456) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 53332555767837) (lf 3375385)) (node (node (lf 85835946946058649289785356) (lf 123159664394326) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064504349) (lf 1062977070778040516) (lf 3260747))) (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1679555) (lf 111225344864161882050265136)) (node (node (lf 44531361882121) (lf 126454441230366) (lf 44531361882121) (lf 44531361882121)) (lf 15906218149) (lf 12544308434414017740820) (lf 16980590812)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 30239992635415) (lf 1826911) (lf 3244321)) (node (node (lf 8191210140627843072142) (lf 15301697636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691405471) (lf 9076870068535266394278) (lf 3440987))) (node (node (node (lf 2617319431) (lf 86871619387416) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 14832738501) (lf 2056403)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 14967038151) (lf 991329)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (lf 1107989974220062870) (lf 123710025162911) (lf 3244331)) (node (node (lf 106113677910173) (lf 16912449648) (lf 106113677910173) (lf 106113677910173)) (lf 106115624206496) (lf 8121032805) (lf 3424613))) (node (node (node (lf 22541666164743) (lf 10201464856) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826474012186542088) (lf 16040714439) (lf 8121147495)) (node (node (lf 46730922074117) (lf 16644333688) (lf 46730922074117) (lf 46730922074117)) (lf 797232803100295312) (lf 6376104027) (lf 3350935)) (node (node (lf 10805780617) (lf 15302418532) (lf 10805780617) (lf 10805780617)) (lf 66524279119913) (lf 1859683) (lf 3506487)) (node (lf 303139) (lf 55531042021381) (lf 909419) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 4765294601) (lf 62129856897071)) (node (node (lf 1171471) (lf 10603487262) (lf 1171471) (lf 1171471)) (lf 1053944579064430754) (lf 6107603027) (lf 1007707)) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 93091568025198314593337380) (lf 68725718556701) (lf 3490073)) (node (node (lf 121506840682645) (lf 15772336214) (lf 121506840682645) (lf 121506840682645)) (lf 33538661785629) (lf 1062977070777794724) (lf 3391829))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1794243) (lf 974931)) (node (node (lf 7674566190327676371080) (lf 138549069316126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 14295802005) (lf 909407)) (node (node (lf 84023517546408279781031942) (lf 117659958689846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93696104730989123407855638) (lf 6510338135) (lf 3211559)) (node (node (lf 18144022437905) (lf 138553766936676) (lf 18144022437905) (lf 18144022437905)) (lf 105015911309471) (lf 62129454243941) (lf 3342685))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 26940786663461) (lf 15906480269) (lf 1126035161941164210)) (node (node (lf 14161207443) (lf 15033172003) (lf 14161207443) (lf 14161207443)) (lf 26941189333009) (lf 16711868629) (lf 794689)) (node (node (lf 31337759301641) (lf 12885778496) (lf 31337759301641) (lf 31337759301641)) (lf 31339772813337) (lf 1008928926708908190) (lf 3457325)) (node (lf 106113677910161) (lf 680003) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 10469269532) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289445) (lf 1712209) (lf 974935)) (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 6376087579) (lf 3514795)) (node (node (lf 50029859676187) (lf 1597552) (lf 50029859676187) (lf 50029859676187)) (lf 66524279021593) (lf 8634112179769926238370) (lf 3277117)) (node (lf 1351843) (lf 1026932878448541828) (lf 1958123) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 12101532530699875680264) (lf 110620845065368920025317422)) (node (node (lf 113809185431687) (lf 100066161770526) (lf 113809185431687) (lf 113809185431687)) (lf 7315267629) (lf 14698602707) (lf 2072701)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025198314593222676) (lf 139103053766813) (lf 3375389)) (node (node (lf 990878240020267148) (lf 125359358771296) (lf 990878240020267148) (lf 990878240020267148)) (lf 95509714830349899919622172) (lf 61029808365607) (lf 3539285))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 6241787981) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 52232641372183) (lf 8255168575)) (node (node (lf 100615985504407) (lf 12214689846) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 6376087639) (lf 3326247)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 66528037642343) (lf 3539297))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (lf 26940786663433) (lf 7449747535) (lf 8389566565)) (node (node (lf 29138736029715) (lf 15435874339) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 16711868569) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 138551351017536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023607) (lf 6510338129) (lf 3391797)) (node (lf 123705863938201) (lf 1859779) (lf 128108608659625) (lf 3506535))) (node (node (node (lf 2751602697) (lf 100066027552796) (lf 2751602697) (lf 2751602697)) (lf 1044928033423917192) (lf 53331750412305) (lf 7986667575)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 9224371956933029675162) (lf 3244301)) (node (node (lf 120407194837147) (lf 16913031292) (lf 120407194837147) (lf 120407194837147)) (lf 3959840795) (lf 107598678076773038304280644) (lf 3375433)) (node (lf 1351717) (lf 6912925767) (lf 68727060930661) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 745549) (lf 62129856946257)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 11879686309) (lf 51132995510293) (lf 114852565098911132447113276)) (node (node (lf 30238247673863) (lf 15772057652) (lf 30238247673863) (lf 30238247673863)) (lf 99517749035156) (lf 139103053717709) (lf 3408159)) (node (node (lf 86441664369572614550765582) (lf 15033303136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228309039) (lf 108203214755541699262988326) (lf 3473751))) (node (node (node (lf 13221798021) (lf 9664593936) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 5167947789) (lf 2056439)) (node (node (lf 1812127763) (lf 12886237248) (lf 1812127763) (lf 1812127763)) (lf 11879702671) (lf 12618104419007622332438) (lf 1024113)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 6376054815) (lf 3506473)) (node (node (lf 53330676293657) (lf 16644923512) (lf 53330676293657) (lf 53330676293657)) (lf 106115624206496) (lf 7047274537) (lf 3309923))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 31339370061833) (lf 14027448519) (lf 7852564533)) (node (node (lf 46732801122323) (lf 1925283) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783057) (lf 16711950489) (lf 3252619)) (node (node (lf 10805780631) (lf 14362894422) (lf 10805780631) (lf 10805780631)) (lf 35737953542185) (lf 15101321377) (lf 3522869)) (node (lf 123708011454617) (lf 6778691653) (lf 128108541542568) (lf 3342701))) (node (node (node (lf 684626317392527492) (lf 117658213859356) (lf 684626317392527492) (lf 684626317392527492)) (lf 483373) (lf 6510223377) (lf 16577781975)) (node (node (lf 99516071190661) (lf 126455112319016) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 68725718605909) (lf 3178773)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 16845889723) (lf 128108474425509) (lf 3539273)) (node (lf 55528894308389) (lf 56630687883271) (lf 110016824868412175078228012) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 1035941177349128326) (lf 1957999)) (node (node (lf 918828891648401540) (lf 10469900316) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 123159329734800) (lf 16712122600)) (node (node (lf 117110136283269) (lf 138549740404776) (lf 117110136283269) (lf 117110136283269)) (lf 31339638464533) (lf 68725987057693) (lf 3408153)) (node (node (lf 85837127537679366701088780) (lf 125358687682646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570860085) (lf 1062977070778040484) (lf 3293515))) (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (lf 30239321546759) (lf 1794253) (lf 974965)) (node (node (lf 82209907429036952849072136) (lf 10604077086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 102762974726246480931749908) (lf 139105000063196)) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (lf 34638307581975) (lf 53332690034775) (lf 3178789)) (node (node (lf 1318945) (lf 15772450916) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 9076843046387410583718) (lf 3178845))) (node (node (node (lf 4764803079) (lf 10200834072) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 15906480325) (lf 2056371)) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 14430036119) (lf 991297)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 123710025097375) (lf 3260715)) (node (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 12953452704) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 1677795335) (lf 136349643374616) (lf 1677795335) (lf 1677795335)) (lf 89464347826477860678582280) (lf 13893165199) (lf 8121147479)) (node (node (lf 46732801155093) (lf 16912449571) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 8255152219) (lf 3416479)) (node (node (lf 720660063086346376) (lf 15435874371) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279119897) (lf 6913040483) (lf 3522871)) (node (lf 319523) (lf 125908377182341) (lf 876643) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 7047012361) (lf 7449927759)) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (lf 1417261) (lf 5704933395) (lf 1007675)) (node (node (lf 7822230220957885309060) (lf 13087703092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93091568025198314593337364) (lf 105181121531399715726917660) (lf 3522841)) (node (node (lf 720662262378037388) (lf 14362214486) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 1892455) (lf 3424597))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 1925339) (lf 974899)) (node (node (lf 7674638247921714299016) (lf 11274616867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719375) (lf 990909030104334484) (lf 909375)) (node (node (lf 87421443301523) (lf 123157516910646) (lf 87421443301523) (lf 87421443301523)) (lf 93696104703966975552176150) (lf 53332690001951) (lf 3227943)) (node (node (lf 35736342749209) (lf 15435915366) (lf 35736342749209) (lf 35736342749209)) (lf 105015642808479) (lf 66527500755045) (lf 3318163))) (node (node (node (lf 10134560903) (lf 100065759117336) (lf 10134560903) (lf 10134560903)) (lf 31338833174565) (lf 1695823) (lf 8121131109)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 14430150809) (lf 8389533793)) (node (node (lf 31338296188937) (lf 15772155968) (lf 31338296188937) (lf 31338296188937)) (lf 66524279136309) (lf 1004422578034032798) (lf 3178801)) (node (lf 123705863954577) (lf 811075) (lf 7584161833) (lf 3408231))) (node (node (node (lf 1677795333) (lf 10940022812) (lf 1677795333) (lf 1677795333)) (lf 128104447385737) (lf 6510223439) (lf 974903)) (node (node (lf 46732801122309) (lf 105564391079976) (lf 46732801122309) (lf 46732801122309)) (lf 3959873587) (lf 8255135771) (lf 3547567)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 1876069) (lf 3326269)) (node (lf 1368227) (lf 1630279) (lf 1925347) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 1477237857080344584) (lf 131407143362735)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 4094009381) (lf 14430134419) (lf 68727732019293)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 99517816152213) (lf 139103322218709) (lf 3440925)) (node (node (lf 990879889489035404) (lf 126458870415456) (lf 990879889489035404) (lf 990879889489035404)) (lf 1564735) (lf 56631493189671) (lf 3359063))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 7315529805) (lf 811059)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 7449468943) (lf 12618104422856248672326) (lf 7449862207)) (node (node (lf 100615582834823) (lf 15772074038) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 52232909938719) (lf 3375401)) (node (node (lf 53328528777241) (lf 917611) (lf 53328528777241) (lf 53328528777241)) (lf 35738356260897) (lf 7584161895) (lf 3162467))) (node (node (node (lf 11208351879) (lf 116558433779736) (lf 11208351879) (lf 11208351879)) (lf 31338833174537) (lf 6375989319) (lf 8389566549)) (node (node (lf 46730922074131) (lf 15436374118) (lf 46730922074131) (lf 46730922074131)) (lf 62125695639569) (lf 16711950549) (lf 3187075)) (node (node (lf 10330428900450345598984) (lf 14227767363) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772715033) (lf 6510321697) (lf 3424565)) (node (lf 106113677893777) (lf 1613893) (lf 136904835915945) (lf 3539303))) (node (node (node (lf 2751668233) (lf 105563585773596) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957384) (lf 6510223437) (lf 16712130791)) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 1810525) (lf 3457297)) (node (node (lf 102815008776339) (lf 117661971955796) (lf 102815008776339) (lf 102815008776339)) (lf 8254873627) (lf 107598678076773038304280612) (lf 3408201)) (node (lf 29140078370853) (lf 5839052807) (lf 62129722662989) (lf 3375481)))) (node (node (node (node (lf 872488965) (lf 86871082516496) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 745551) (lf 7584211025)) (node (node (lf 927828394321764486) (lf 117658348077086) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879686285) (lf 12544308438262509879364) (lf 139105067180253)) (node (node (lf 47830433718279) (lf 12080513076) (lf 47830433718279) (lf 47830433718279)) (lf 99517749035156) (lf 139103053717661) (lf 3440927)) (node (node (lf 105014166282391) (lf 136354475212896) (lf 105014166282391) (lf 105014166282391)) (lf 4228309023) (lf 108203214782563847118569510) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360903) (lf 7315628109) (lf 2023651)) (node (node (lf 3422740499) (lf 1597475) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 12618104422856248573974) (lf 1024097)) (node (node (lf 100615985488007) (lf 12885450816) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220161190) (lf 123710025195735) (lf 3522857)) (node (node (lf 87046201075363972919820304) (lf 16912449643) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953567408) (lf 66528037642341) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 126454038577176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57728186064937) (lf 16040730831) (lf 7852433461)) (node (node (lf 29139004497941) (lf 917539) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 136354475983060) (lf 3260675)) (node (node (lf 10268893321) (lf 15033172035) (lf 10268893321) (lf 10268893321)) (lf 35737953542169) (lf 15101305041) (lf 3359031)) (node (lf 123708011454609) (lf 5704818693) (lf 136355080093864) (lf 3285391))) (node (node (node (lf 756688309476966532) (lf 123155772080156) (lf 756688309476966532) (lf 756688309476966532)) (lf 483375) (lf 7583965201) (lf 16577781943)) (node (node (lf 117110136316053) (lf 11275165736) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 51133398294557) (lf 3162391)) (node (node (lf 51129237069845) (lf 14227996756) (lf 51129237069845) (lf 51129237069845)) (lf 12550824091) (lf 130307766132901) (lf 3162443)) (node (lf 55528088969221) (lf 127008023109831) (lf 139104127590605) (lf 3506553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd124e4c3f5096d 0xd0219ec33d0c82 0x834190434585ea 0x272e24584ba841b) (w 0x273632f831b1241 0x12e24e7c8070f85 0x1e5c25cc4bf0c5a 0x12fe0ab87050de2)) (q (w 0x112404349d18a5e 0x2756073830e93a7 0x1e5a4ebc2e90cbe 0x276e3ba89d99022) (w 0xfd42de84170972 0x167431b832e93bb 0x1bac37687d30eca 0x8a425c879d0f3e))) (q (q (w 0x1bae33a83f50b7a 0x1c14376c8110ebd 0xba40a9832d13bf 0xcaa4f1c0e713c3) (w 0x814140839d0442 0x1b5c36e87270e8a 0x19bc00386d50db6 0x279e090815293cb)) (q (w 0x10c24f4c9d90e09 0x12ea4f5c5470a82 0xcb24f6c62f0c72 0x128a4f7c12705d2) (w 0x3f400d49f18916 0x204440749f381e6 0x4bc099801a901f 0x19d409384bc825f)))) (q (q (q (w 0x1f7c39841338916 0x27d631886b88e63 0x22b24fbc6a1138d 0x27e64d0895503a2) (w 0x27ee1d283ab0519 0x1e2a4fec5670b31 0x254a4ffc7971022 0x28064cf88ab03a2)) (q (w 0x1c5a4fac9f50b31 0x2282501c7570ff6 0x1292502c1dd0392 0x1fb431d4a0793fe) (w 0x1fec3ab47ed8de2 0x282640287428eaf 0x1f4c505c7e70f39 0x283e3768752941b))) (q (q (w 0x1ae2508c6350af1 0x1ba63e886e9102a 0x1ec43e8c8070f19 0x254c2ec89489427) (w 0xd3c1884a1591de 0x62c5018312942f 0x13bc1bb816e9433 0x13be3fd878e86ef)) (q (w 0x1e3e0c584a70e2e 0x21aa509ca130ab1 0x1c040954a1b83a6 0x13b42748558943b) (w 0x287e320831a89d3 0x285a510c2df0519 0x18ac1854a1785d2 0x3fc4c0430b862a))))) (q (q (q (q (w 0x191c35143159242 0x289610783189447 0x10843a487af0f0d 0x1afc4e34a278502) (w 0x28ae17c831a9453 0x6a516c6c910c9 0x18a42544a2f81f2 0x13dc35244a18942)) (q (w 0xa04372874a8953 0x1d5440387f88e97 0x28ce349828c9463 0x1d5251ac29d0519) (w 0x25c400d4a37900e 0x1ecc3ad4a3991ca 0xc4451ec7931477 0x1f9c3c84a3f894a))) (q (q (w 0x15e42528a418f8e 0xc4c31c84a69487 0x291e3d98792948b 0x242a524c65f147d) (w 0x251a525c91503ba 0x2282526c1d503a6 0x1aa20e0c1d50382 0x1f443fc41d58be6)) (q (w 0xe94150828c949f 0x20443e64a518756 0x13d252ac7c114a7 0x1b0c4ce44f58d22) (w 0x2966361895094af 0x129252dc6cb1385 0x1d241404a5d8c72 0x297e36589028e93)))) (q (q (q (w 0x146c3524a6191de 0x299631e86a494c7 0x226e447889b0035 0xc6a533c6810685) (w 0x4c400d4a6985ea 0x74c1e34a6b826e 0x28be0838a2e94db 0xef2537c3990655)) (q (w 0x29ce1608a718572 0xc3a53ac52d096d 0x1fec3cd4a778c72 0x1d440d4a79902a) (w 0x29f63fa86da94f7 0x12ba53fc0070e8a 0x29f43c14a8189ee 0x1a1a53ec421000e))) (q (q (w 0x2a162d08a838cee 0x29d2543c2f50639 0x1bc43cb8a898cda 0x1e3440387769517) (w 0x2a3e2ff8586951b 0x692548c2e90655 0x7f42bc4a93834e 0x1b8e37286e2952b)) (q (w 0x127c372c6350ae9 0x1b9e373878d0f86 0x1d9454bc7b30f3d 0x28ae07a8a2a9533) (w 0x29a254dc2fb0519 0xd144264a9d8202 0x1a443264a9f909e 0x141407684a29543)))))) (q (q (q (q (q (w 0x17242bc4aa38cbe 0xf744a44aa583fa 0x2aa633a84b6954f 0x2aae49885f51271) (w 0x12e2554c48b1551 0x19d44f74aad9532 0x2abe54c832e93df 0x2ac609082e90972)) (q (w 0x1dea4e8c11b13a1 0x2ace39e877b8f66 0x56455ac6ef0e1d 0x2ae60e283c6956f) (w 0x21ca55dc3dd093d 0x1b6c0034abd81c2 0x1c1c0ac46db8dba 0x128c4ff8a748dbb))) (q (q (w 0xefa53ac48b0cda 0x128a55fc2c10572 0x105a560c3110c72 0x245a561c0770b92) (w 0xf744984ac587ba 0x90454d8340958f 0xbd418c4ac983de 0x1cfe377873e9597)) (q (w 0xa323b3c6ef0ecd 0xba41884acd8472 0x1d72567c0e7069a 0x29fc1404ad18dde) (w 0x2b4e1098aca94ff 0xa0256ac47b0825 0x1dc20b47458e8a 0x2b662e489a895af)))) (q (q (q (w 0x1f923c1c7830841 0x170420947e58fce 0x201c3834adb87ba 0x273c3bb47558eaa) (w 0x2b7e01c831a95bb 0xc42570c03100fd 0x278a571c65f01ce 0x278e3378119073e)) (q (w 0x1c2c572c7e70ef1 0x2af60738abc95cf 0x1292067c0cf0601 0x1cc4124ae9951a) (w 0x18042c34aeb80ee 0x19bc08c833095db 0x2bc63e8870695df 0x1b5636b86d5000d))) (q (q (w 0x1cea36bc39f15dd 0x2bce3858aef8fce 0x279c57ac9e90979 0x2bde24586750242) (w 0x12f257cc48b1511 0xea41e04afb955e 0x2bfe08884b895fb 0x54a580cad115c5)) (q (w 0x2b8a581c4a315e2 0x23b2582c1e503d2 0x23ba583c92506d2 0x2c1e583835306ae) (w 0x7d40fe85891291 0x27460d889d09613 0x1e520bac1750861 0x18bc19446ef8dde))))) (q (q (q (q (w 0x46c44a43298662 0x2c2e364891e8663 0x2542586c6c9131d 0x1d541884b0f8d92) (w 0x2ac2589c1591623 0xf9c2c44ab18cea 0x2c562d0868687cf 0xcba58bc0e302b1)) (q (w 0xc3a378c6f10ebe 0x55a51dc70d1476 0x141453a4b1995ce 0x12643264b1b8cbe) (w 0x2c6e0768b1a963b 0x1d7c58fc8110e6d 0x2bee33a8afa8ebf 0x2c862bb8a410945))) (q (q (w 0x12f2050c2c30141 0x2a6633a83331532 0x158a066c0cd0931 0x283c1874499834e) (w 0x2ac61a68ab09647 0x6940d1846702e9 0x161a0bac3d313d6 0x105a0d1c589088e)) (q (w 0x20443e044679566 0xc4431b857693d7 0x1fec3ae87c5164b 0x1d7640688090ee6) (w 0x1f161cf81271531 0xc6c06280390035 0x7bc17a88099596 0x562406c05d07a6)))) (q (q (q (w 0x1dc2e7826715e6 0x2ca61ff84e0964f 0x173c595c07704cd 0x40414e8218965b) (w 0x76418d8319078e 0x2cc635e893c965f 0xf1c1df81d10765 0x86414e8283050a)) (q (w 0x247a599c31b0072 0xea44494b358d7a 0x2cde088811b067a 0x14f459cc60913e9) (w 0xe5c1d488931677 0x11fc41381df0782 0x1dd440a87d50832 0x1e7c40887fb0f66))) (q (q (w 0x2cdc25e87970f36 0x19c424583f5123e 0x134426b89131222 0x242c48c85bd00ee) (w 0x2cbc0844b3d86c6 0x2b2c01c80c50426 0x2cfe17a828d0636 0x17bc4b480cd0c99)) (q (w 0x51a066c5f1085e 0x2cfc4b4c0170026 0xe9c26884d7019a 0xbd433d83a90746) (w 0x2cee59d8896819b 0x2d063388397075a 0x2cea5a1cad30519 0x25445a08b43075e))))))) (q (q (q (q (q (q (w 0x20543ea8417154e 0x20443fd87b30eea 0x12f43cb879b0f3e 0x250c338848b07ea) (w 0x44426884d7128a 0x2cee4a788bd072e 0x2d061fa853d0971 0x12f45a1c6350b31)) (q (w 0x16f403b8b3a968b 0xd0c19f80cd1296 0x92c33d8b3d05ea 0x1af449c4b3b8296) (w 0x21d25a4c93d168f 0x7640a88b4b81c2 0x14344f84b4d834e 0x15fc18c4b4f81c2))) (q (q (w 0x3140844b518d46 0x27ec29e889496a7 0x20a431882e10d72 0x24e4304847f0b32) (w 0x2d561e083c7072e 0x2d360e883311699 0x21d438786ef169d 0x1bbe32b81d9169a)) (q (w 0x1f545a68b550831 0x1ecc3828775102a 0x1e6c3cf88110ff6 0x19c449b88b90f2e) (w 0x1c3e268892d07ea 0x1a8c323829d0631 0xf1c4fd8b4d8542 0x22540e88b558782)))) (q (q (q (w 0x24f438784bd0236 0x135c495848b168e 0xfd433889371172 0x542387c4d1125a) (w 0x46c0d48b4113d2 0x15841e089fb112a 0x146c06982a510ea 0x1a8c352831b0632)) (q (w 0x134449689371172 0x2d6610989fa96af 0x2d6e18c83c11666 0x2d225aec47f0831) (w 0x1dc3874b4996ae 0x2c1c5abc9330b7a 0xd8c1258b3b1212 0x1af44e14b3b86ae))) (q (q (w 0x2b2a5b0c9c716bf 0x6c56fc2f515be 0xea419e8139027e 0xf025b1c97111ca) (w 0x3140848b6583b2 0xbd419e831b15be 0x13dc34c89f696cf 0x16cc32d85770946)) (q (w 0x84c06989ab0ace 0x2b2c18d81f5054a 0x128a2d9c2f50c7a 0x2cfc1a146998a1a) (w 0x20443c587c10b66 0xa3429e84bb0f2e 0x122c5b383a3074e 0x26f40a5824b0936))))) (q (q (q (q (w 0x46c33882f511ca 0x16ce4a98b631156 0x2044382807702a1 0x18244e149f78f2e) (w 0x2da64fb8b4096cf 0x5b45134b6b8236 0x1af44e34b6d82d6 0x34c5b589b296df)) (q (w 0xc6c08288890352 0xd5c49d8b7185ea 0x2dce1b683631242 0x41444481a916d1) (w 0x22aa5b4c31b01a6 0xd5c49d8b6316e2 0x26041b683631242 0x24844d989530b66))) (q (q (w 0xdb459d893b06c6 0x2bc40a84b7186ae 0x2dde1088aca96eb 0xe9c51c8b79851a) (w 0xcfc0a2813d0746 0x2dc44c886810686 0x254c490893b05ea 0xd8c59d89bd11ca)) (q (w 0x28e259dc35706da 0xd0c0a2813d16ee 0x23944de83a7051a 0xbd433f833f0746) (w 0x272c53c86b896e3 0x20fc0d689f694f3 0x27dc4e54b779396 0xa04504872c96f7)))) (q (q (q (w 0x98c0b582b7046a 0x1cf40ce819b0d72 0x1ecc319871f102a 0x1c2438684bb0ff6) (w 0x26ec0d4815113ee 0xade29e866d11c6 0x4140558b771301 0x172415b888903b2)) (q (w 0x104027805500ee 0x34c06289ab028e 0xa74151831b0426 0x19b429e8acb03ea) (w 0xa341478b711322 0xea41d183a71156 0xd0c19f8111072e 0x248449d82f50cfe))) (q (q (w 0x52c4de88e512a6 0x33419f40418b1e 0x432504c2f5056f 0x2dde17a8b7189ae) (w 0x2df614182850761 0x19dc2e9856b0b4d 0x2df410c8aca96ff 0x2ddc19f8b71019a)) (q (w 0x5240a380130012 0x19dc0a5824b018a 0x2c1a5b8c1990962 0x5225bbc90b150e) (w 0x2e06543831d05f2 0xf041d183a70519 0x1e2c2528abd03b2 0x2b1432d87971022)))))) (q (q (q (q (q (w 0x245c488848b1396 0x135c5c0891d1212 0xd8c0a5824b16ee 0x2e0e08884b106ae) (w 0x2e160058009028d 0xc6c17c82f50291 0x5265c289690436 0x209c0ec8085032d)) (q (w 0x127c23f8abd09ee 0x1dd43c5841b094a 0x196c03b87971022 0x244424589cb158a) (w 0x247c48b85c309ae 0x4441b18b771702 0x92c0a584b10292 0x92c5b881491706))) (q (q (w 0x12c40cc896916fe 0x21629e866d0296 0x22544498a09112d 0x86e0e883c08293) (w 0x19dc19f82f51216 0x28263bb841a92d3 0x92c4b4821b160d 0x2a3420d496986c6)) (q (w 0x11fc5bbc4a516e3 0x1dc190882901a6 0xa74170848b0cb6 0x135c1e3892b158e) (w 0x24c449c89fb0b86 0x22e44848b07126e 0x2e061ab83630496 0x242c4a78b790035)))) (q (q (q (w 0xeb41d78941117a 0x2e041d48139027e 0x5245bf8969033e 0xd8c1ab8677010a) (w 0x2e02042c24b0296 0x5261258b0703a2 0xea41a182f51215 0x2145bf89690292)) (q (w 0x6424b4c3630cee 0x34c55e84f703b2 0x20443c584a5093e 0x122c562865b0f2e) (w 0x10ac48889cb02f6 0x186426b866d0a7a 0x2cdc48b88930592 0xbec2d4891d1216))) (q (q (w 0xd0c32482fd05ea 0x2de65bf8677067a 0xeca5bacb750949 0x19241bc85a90592) (w 0x6a40708b749703 0x2cbc5c083c096eb 0x1dc5ba887503b2 0x24ac563848b0cb6)) (q (w 0x24c444a811b09ae 0x2de445c8909160e 0xd8c125808512d2 0x2165bf867706ae) (w 0xd0a4b4c4d11259 0x244c15bc2f5056e 0x13444a24b7989a2 0x19dc0a58b791703))))) (q (q (q (q (w 0x92c1b1835712d2 0x2cec020808516f3 0x1061ab836d06c6 0xc6a59dc4d11225) (w 0x86c0a58147018a 0xbd402c83371707 0x14342504b8589a2 0x1f9c35487911326)) (q (w 0x21f41ee873b0ac2 0x2cbc4c38263078e 0x84c0fa829d01a6 0xa34565831b054a) (w 0x2e141a282c10746 0x135c2d5897700ee 0x92c2688687131a 0xbd433d81ef043e))) (q (q (w 0xd8c59d8b81170b 0x132c4c04b878082 0x2e2e56f89209713 0x196c1ee8a110949) (w 0x1f0c2658981171b 0x1ce43f388070f22 0x26ac2e482630e76 0xa34565821303ea)) (q (w 0x87c1a282c10746 0x34c34089bd03de 0x16409e8a38971f 0x29a45c58077171e) (w 0x17d44e14b8b9242 0x2e462ae84c8971f 0x2e1c4a98b8b1321 0x2e1e020836d06c6)))) (q (q (q (w 0x25c45b98245145d 0xbd41d488ab0636 0xdb40f783631242 0x2dec0d383c696e7) (w 0xa740698b731302 0x19b429e8acb0636 0xe8c455828d0236 0x26f40f782c10752)) (q (w 0xdb41b1892105ea 0x16417a8b8296e7 0xbd41a089530962 0x2e2e517831a9707) (w 0x2d041318b1f0f2d 0x22ac08d80770b7a 0x87c56581f50436 0x27fc2514b939366))) (q (q (w 0x19fc5c94b959396 0x254c4908b731706 0x2e1c020836d06c6 0x2d3e32b8b4e96e7) (w 0x544354811b1159 0xf1c1d481a70ac2 0x31414e82a5068a 0x2b7c18d81090432)) (q (w 0x135c0a580e1169e 0x2e4e17a8b2f0cf6 0x12945cbc0d30635 0x220432d83dd1733) (w 0x1f9c3c8870b1726 0x87c03b82630e76 0xbd42e98b2f0b56 0x92c1248acb03ea)))))))) (q (q (q (q (q (q (q (w 0x7bc33d8abf0d0e 0x46c44e4b938916 0x1c2c1d481a702a2 0xa743f38345078e) (w 0x864069873b018a 0x2b7c18d82630212 0x2b2c0fa8b9300ee 0x2afc12485d3165e)) (q (w 0x7bc10f814b0496 0x135c34385ab05ea 0x10bc58e4b938cf6 0x84c2be828d0be2) (w 0x2b2c18d8109165e 0x19ec26b868705ea 0x16411f83450746 0x2e4c0088009002a))) (q (q (w 0x12c40f7814b0496 0x1ecc3ea423f8cf6 0x1824217c79f0b3e 0xea4449811b1682) (w 0x248a2bec3f50ce2 0xf5c2c54b1d966a 0xa842ee89dd1727 0xa3408d8071053a)) (q (w 0x224c413853d0d0e 0x7440ef864905f6 0x92c1df83c10682 0x2e6e48c891d0cf6) (w 0x1a1c2d5857d123d 0x2e6c2bec67b06c6 0x92c48c824900b2 0x2afc1b181ef043e)))) (q (q (q (w 0xb8423f88269737 0x7643ba83c70836 0x2dd43cb88731022 0xf7432d848b1396) (w 0x247c48b891100ee 0x1a1c2d585d309ae 0xa3408d866d0a7a 0x19ec1d483a31126)) (q (w 0x122c5ba491d923a 0x245c48883dd0cb6 0x46c34385d309ae 0x21cc449882700e2) (w 0xf040ec81d103be 0x8fc55f8b9b123a 0x2e6e33d81ef06c6 0x2a9c5cec65b0949))) (q (q (w 0x18242cf4b9f9292 0x254433883f51743 0x1f345cf85d31296 0x1cdc3f388110f22) (w 0x122c03b82630e76 0x1a1c2d584d71286 0x34c56581f50cf6 0x242c10f82f50636)) (q (w 0x1045c38b731736 0x283425e473b86c6 0x2d5c4844b738b3e 0x24ec1258b0706c6) (w 0xc625abc35706da 0x2e1e14282f70432 0x24ec4b481490765 0xc825d1c35706da))))) (q (q (q (q (w 0xf0414e81d90212 0x2e1c1468ba3077e 0x2afc12380110012 0x19dc34385d309ae) (w 0x24dc0f7814b16ae 0x92c58383631212 0x1cec1ab836d1276 0x19ec15b40418082)) (q (w 0xadc11f8b84856f 0x54211fc14b0496 0x24ca39dc41915ce 0x1c3e34385ab0e1e) (w 0x12f2599cb330631 0x46c3bcc7791416 0x5245638895082e 0x1dc245870f0ba6))) (q (q (w 0x1a1c2d584d71256 0x24ec4b4890907de 0x5261b1835706da 0x19dc49980771691) (w 0x524505c63d0c82 0x24ec4b4866d1212 0x5261b1835706da 0x1f3a5a4ca0b0d0d)) (q (w 0x1a9449e4b57900e 0xf0432385610dde 0x1dc38785d31666 0x2d2450584d71256) (w 0x22e448489690292 0xdb41b1824b1276 0x2e2c59f414986ae 0xd0c1d183a700b6)))) (q (q (q (w 0x1bbe17a83d3067e 0x17241ee846704c5 0xa344c082131356 0xc6c1d181f5145e) (w 0x90440683450632 0x92c377821f00ba 0xbd41e983ef0296 0x1dc11f88e5137a)) (q (w 0x3d40808a3888cf 0x34c250850d1112 0x16c02e83428e1f 0x23944de86ee901b) (w 0xe9c26383448ddf 0x119c20486ef0492 0x23941e9814b0496 0x119e17a880d047e))) (q (q (w 0x2b2c06280391471 0x1862377c2f50636 0x2b7420b496988ca 0x5241b684669417) (w 0x183c3088a2688cf 0x2e1631a859c9693 0x2da2233c4670081 0x16cc45589810236)) (q (w 0xf4c204805d16c6 0x8fc4c889b305ea 0xdb4233867f0d02 0x2cf202ec0410292) (w 0x1040a48b3b1736 0xdb41b1805d1242 0x119e3bc8416847f 0x245c48883dd0916)))))) (q (q (q (q (q (w 0x16ac2e984d7166e 0xfbc59d86871736 0x248402081490cf6 0x8fc1b6836300ba) (w 0x22d448e414980ee 0x19b40a4423f874e 0xd8c02e89211676 0x276c20b405d86da)) (q (w 0x122c55384668293 0x119c5c5894288cf 0xbd41a18111117a 0x119e583867b1216) (w 0x174c3bcc56b0b49 0x173c202846508ce 0x20341e983ef00ee 0x19ec1b1890b05ea))) (q (q (w 0x92c583836d12a6 0x2de44a8866d0962 0x19ec58a836d12a6 0x174583836d12a6) (w 0x1022233c0410496 0x203423383d309a2 0x242c583867b05ea 0xdb4020805d12a6)) (q (w 0x12f2020c24b06c6 0x19c41fa89f113fe 0x18e4260405d8916 0x10263b1879d0666) (w 0x119e02084dd10a1 0x2d6a260c6bd10d1 0x2476422880d83a2 0x92c3048b73024e)))) (q (q (q (w 0x8a433888631092 0x1f542ce4b15909e 0x2cde3cf86370f66 0xd2c4268b1510c9) (w 0x16f4320867b109e 0x135c42b848b07ea 0x1a1c26e84d110b2 0x2cf63048598962b)) (q (w 0x3b41c8850d1489 0x2d8e35e8864948b 0x14f4304842f096d 0x10be33883a9108a) (w 0x149440d81df0ac5 0x12dc236847f09ee 0x1e2c3ce84190946 0x1f4c40887e70eea))) (q (q (w 0xc1c5d0848b0f9a 0x93c12d8acb109a 0x216433883f503ea 0x93e26b885709a2) (w 0xf1415c82e10519 0x98c03a881b03be 0xd0419e873705f6 0x2dcc3e681111022)) (q (w 0x212421786090b3e 0x96e33883f510c6 0x11fc40d81df0781 0x1e5c40887750832) (w 0xc1e19e8111097a 0x1ecc40a87d51671 0x12dc3cd879f0ff6 0xe5c1d488450a7a))))) (q (q (q (q (w 0x95c183442f8ce2 0x197c54f4257843e 0x96c5b9824f0222 0x2194217860904ae) (w 0xfd458a85ab0646 0x134442c848b0ce2 0x2112127c4d710ae 0x19c45b981270436)) (q (w 0x182443242578916 0xfd42d5825704b7 0x95e11484d710ae 0x19c425e8b371531) (w 0x219435184c0860f 0x2d6c1e386470542 0x49c42281d113f6 0x213412b8397060e))) (q (q (w 0x93c42782290696 0x216442b83f50916 0x16ac12584d109ae 0x93e4318849162a) (w 0x95e2d5825b0b3d 0xe7c093853d0811 0x95c3e987e7123a 0x8a443188490496)) (q (w 0xd2c42683f5109e 0x19e433d8859109e 0x2c5412786410cc2 0x95e35e88e8849f) (w 0x15d212dc7b30f91 0x17cc35144099482 0x13063ce84b6885f 0x1e323e9c7e70fa5)))) (q (q (q (w 0x2b14252481596ae 0x2c7c3e6491d8916 0x23c0488a7e8f9b 0x66c0ce816b02d2) (w 0x137412740918356 0x26c20b5c4670082 0x137442f41ab8d7a 0x5ae020816b049f)) (q (w 0x87c30383ef0b51 0x11fc1318625082a 0x1af44c7426380ea 0xa3417083c6882b) (w 0x1e443ac8a4488cf 0x2a7e35e89a8948b 0x1f1a58ac61b0d71 0xb844fd4b1f8fce))) (q (q (w 0xc6a59bc3c1078e 0x34c59cc6a50c8e 0x2d5e24f84a509ee 0x7d4323842f0af5) (w 0xf1a217c3210636 0x112c2b086050542 0xf1a5adc6a30d4a 0x17cc14e86a90ac2)) (q (w 0x7d401c857b0432 0x10bc5ad86470632 0x2d5c3c987b30f92 0xf7432d86bd10d2) (w 0x219442b848b10ba 0x135c42c85ab0ba6 0x19dc12584d10d0e 0x15ea5b4c8631092))))))) (q (q (q (q (q (q (w 0x204c3e4853d162a 0xea440387b3108a 0xf043c68793072e 0x122c27b8561093e) (w 0x119a58ac66d0cb6 0x206c0ef83c1074e 0x1ce43bb87e304c6 0x17cc2bd87c3100e)) (q (w 0x1a243498b150d52 0x218c4248b5b0c86 0x7f432d83dd10ca 0xdec146426390ba) (w 0x6441e082bb053e 0x34c0ec83c7032e 0x127c252884309ee 0x1f1c3f38791148a))) (q (q (w 0x98c43485f50af6 0x21741ee865b03fa 0x174c43288570916 0x1a1c26b88590b56) (w 0x218c424867709a2 0x169a131cb69109a 0x213a14fc21f07de 0x2da4426834b04c6)) (q (w 0x1040b584dd10a2 0x98e5c284bc82d7 0x1fda233c6bb10d1 0x146c08447c393b2) (w 0x2400886a50a2e 0x1f8e1d1828c8f8f 0xbd459783c10426 0xcf2522c1d91596)))) (q (q (q (w 0x2192404c2f51012 0x2cbe4338b158d86 0x2da633f80c50689 0x2de60b58041165d) (w 0xf02527ca4f0945 0x162c4d54b8583ba 0xbd402882469717 0x2e2a5cdc31b02ce)) (q (w 0x1ddc20d83d707ba 0x195c4f8878d100e 0x173c03a847f0a1a 0x1a8c4e1883f138e) (w 0xa341e382a105c2 0x191c32482f7062e 0xc0c18a80d3137a 0x134c4c880fb1112))) (q (q (w 0x1a944e3431783ba 0x18ac4f884f70a1a 0x1ecc3c587650666 0x272c3cb879f1022) (w 0x22ac1be81270a7a 0xf1c14e89fb051a 0xc6433a89bd072e 0xc54069893b062e)) (q (w 0x264407d88890606 0xf1a18ac1dd09a6 0xe8c146879f853a 0x92c5cd83151596) (w 0xb044de821f03ba 0xcdc02c8246862b 0x1b0c49c4b8b8582 0x17ac35189c09737))))) (q (q (q (q (w 0xa7414685f18be2 0x1aec4e0cacb078e 0x263a5d2c1dd1747 0x18242cd4ba787ea) (w 0x2e6c1d18ba49753 0xb045c5831506b2 0x2b2a18ac24b170a 0xe9c3cfc28d0f3e)) (q (w 0x20225c5c98d0746 0x2e2c404c33d026e 0x26444ae8359125a 0x2e9626981dd1717) (w 0x2e8a404c9591011 0x24ac40483a3074e 0x2e94245898106b2 0x2702404c4d903ba))) (q (q (w 0x1aec1d383a303ba 0xe8c4de879e9747 0x1e7e0ee8ba3074e 0x12f42bc89eb0f2d) (w 0x27ae2b383f507ba 0x1e7c19e815b0635 0x24da3cfc31505ea 0x2b249bc9bd06b2)) (q (w 0x22c1728431012a 0x2562ff85110abe 0x1a9407e816313e6 0xdf418d8b330d46) (w 0xaec5a6828d05ee 0x77435d893d078e 0xaec51a49299252 0xc8417b83c7146b)))) (q (q (q (w 0x24a407d8ba38636 0x24a60ee824b06b2 0x34c07d86991111 0xeac18b4ba58cae) (w 0x59c02985a6862f 0x84c097801b0bc2 0xbe418b83210422 0x77412586410c92)) (q (w 0x1a8a029c9fb12e2 0x28d41be86a5012a 0xf1c18c82bb169a 0x1e2c5d289c71666) (w 0x14f44e587971022 0x77440688ab024e 0x24ec33a84d91302 0x27cc0b180fd01f6))) (q (q (w 0x14c1d9409592e2 0x25417b83c70576 0x24a45d181dd0496 0x1e7c5c2893703ba) (w 0xf02029c3151012 0x2d8204ac1dd1252 0x22ac4fd83c7169a 0xf041cb8307024e)) (q (w 0x24ec1fa85bd0452 0x24dc02980951366 0xc5440481dd0f3e 0xc540ee84d31716) (w 0xe8c34a89c080a7 0x192418c4095874e 0x58e23f841a825f 0x26ca108c6e3000d)))))) (q (q (q (q (q (w 0x1d420d43158452 0x1b8e1cb83c0862f 0x1e7e1d38a71067d 0x20262e685c71351) (w 0x2564e380950781 0x2712406c2450685 0x5ac02949298d86 0x7741e34053876a)) (q (w 0x14e02982cb126f 0x22a24f9c2d71061 0x29a538c939024e 0x85418e408f811e) (w 0x127c0bf819a9667 0x1fec3c5871f094a 0x12ec3cb879b1022 0x5fe32d848b07ba))) (q (q (w 0xd0a3cbc2c5067d 0xb0617a83450582 0xa323cdca5b12a5 0x18f43498b858582) (w 0x2e9635d89549717 0x24e25d5c5670b35 0x2ba420b4bad8d96 0x2ec615c833c975f)) (q (w 0x13745d9ca5912a5 0x159c2ce405380a6 0x137452d4bb587ea 0x2ed2029c05306d6) (w 0xa943544bb58ce2 0x314084828d0a2e 0x7641d183a70072 0xf1c1df831b0632)))) (q (q (q (w 0xb5c4324bb785ea 0x2eee0ef8bb99036 0x21445dec2cb078e 0x2efe0298b7906da) (w 0x19b430483f516e5 0x16402d808496e7 0x3145b9801b1296 0x122c56f831b12a2)) (q (w 0x134426b89451286 0x97c428894112a6 0x2efc0298b7904a6 0x2712042c11105ea) (w 0x20da5e0c84105ae 0x25fa5e1c9b105ae 0x263a5e2c82f05ae 0x2e0c19f49f393e6))) (q (q (w 0xe9c59f4b8385ea 0x219c24d8b830746 0x1ba45d54b3f937a 0x17e45b646e996ce) (w 0x6740cd8577055e 0xfc431a871f0f92 0x12e425d87fb0f66 0x5444fb87090e1a)) (q (w 0xa3c10989ab0caa 0xe8c1d3853d051a 0xcfc45581a9072e 0x41402c813f1112) (w 0xc6c18c86ef01a6 0x92c3368b3f1302 0x26ec433811105ea 0x2edc4e388e312de))))) (q (q (q (q (w 0xefa157c2cb137a 0x51437747098596 0x1c2419d82af1322 0xabc06683be855f) (w 0x96412e82cb0496 0x2efc0298b7904be 0x15c0554085810a 0x1af44a8405180a2)) (q (w 0x336064864c8157 0x252c122856b0036 0x46c10c837d16e6 0x250444b8b7d0762) (w 0x201c2368a08855f 0x2e7c03f878d016a 0xa8c1098051154e 0xabc1d681cf051a))) (q (q (w 0x122c4a882d71056 0x134426b89451286 0x29a40698adf0632 0x97c12e82cb0496) (w 0x14c4288b7904a6 0xbd41a18345129e 0x2efc4a9867b0582 0x2d7c04a4051810a)) (q (w 0x14f43368b7b034e 0xbd408d831b01a6 0x26cc0d48b6a839f 0x28bc08282451112) (w 0xc6c06981cf1302 0xea4455897105ea 0x96c2bc41cf8e12 0x2dd40a886350e1a)))) (q (q (q (w 0x1aa212dc1a90cb6 0x25604a89c70ac2 0x1ecc3e48b8f0af5 0xf7432d870f0f26) (w 0x445228108855f 0x84c4d58095055e 0xc6c18c8039054a 0xbd44de83a3051a)) (q (w 0x126c1258709074e 0xd0c0e789911712 0x1ba204ac86705ea 0x28bc3e389c70d16) (w 0x16cc29e89ab1302 0xc644d989910426 0x19fc34083390636 0xa3404a863d0cc2))) (q (q (w 0xea41d183a71156 0x219c17a8709072e 0x22a204ac971137a 0x5442bd811b0bea) (w 0x201c3d987070f92 0xf74252878d0f26 0x20d20e7c48b0cae 0x27ca157c9a905ae)) (q (w 0x2f045dc82af039e 0x2f1410c82a50d52 0x42400882490ba6 0x69c0ec81df0ac2) (w 0xc6c18c83c701a6 0xb0426b83a915be 0x19ec2688687068a 0x2140288095056e))))))))) (q (q (q (q (q (q (q (q (w 0x974165824b05ea 0x2de4129825f04b2 0x2142028cbbf00a6 0x27ec1e24085960e) (w 0x20a416b8938812b 0xd5c16583c703be 0x2de40288085177a 0x422028c0530496)) (q (w 0xcfa042c0110012 0x9660a381cf80b2 0xda412ec6cb10c9 0x206a028c05300a2) (w 0x7c418c405388fe 0x146028825f83da 0x239415bc4dd1091 0xcee361891e8673))) (q (q (w 0x248a2d9c05106ca 0x15ac2c546e98d76 0x1c3e2d489b28e13 0x1c7e32f80ed0d31) (w 0x128a387c3ef0e1d 0x24438d88110f16 0x13dc28d888901da 0x238c4b789bb0d52)) (q (w 0x20fc5b7848b0cbe 0xa3414782e10542 0xe5c1d183a71386 0x26f429e83c70782) (w 0x24841ae895303ba 0x4d4455811100a2 0x16cc4b88a6b003a 0x2462b585a2803b)))) (q (q (q (w 0x16cc00e84d91301 0xe9c5d883c4803b 0x1c6e2458b94851f 0xf744d987091355) (w 0x106420d83f507ae 0x27c43c688070eee 0x13dc28d888901da 0x11fc5b7865f0d52)) (q (w 0x13644c085cf00ea 0xa3417082a1107e 0xf041d18a351386 0x7414789bd078e) (w 0x24841ae895303ba 0x106200ec5b300a2 0xea419e478d93b6 0x7426989908f27))) (q (q (w 0x1c8a00ec4dd0b66 0xd6448445b38ee6 0xd2c49d47239242 0x7426e872306ca) (w 0xdb4490401d80a2 0xd8c433436d909a 0x247a1b6c36d06ca 0x1040ef882705ae)) (q (w 0x1c8e02883691216 0xf1411f857d1231 0x94c16583571212 0x21341b4890b0082) (w 0x1c8c028801d06da 0x2cec028801d109a 0x106028801d06da 0xd744288bbb02d5))))) (q (q (q (q (w 0x1041b1805106da 0x5ac16583c7003a 0x1441b6835d10a2 0x76020801d06c6) (w 0x22d41b283630671 0x24f200ec051003a 0x162a020c8ad024e 0x17ac35140518c86)) (q (w 0xf0418d8ba30c8e 0x2d3451986a482d7 0x94e1ee89ac847f 0xce601a82a30431) (w 0x2821b6c03713a5 0x7b419c40a180ae 0xc060f883008673 0x15b2203c3d3080d))) (q (q (w 0xf4c202456d87aa 0xfa61e883e8880b 0xfb21f5c3d107d5 0x7bc12343ed87a2) (w 0x9260f78248848f 0x18122bec5ed0c31 0x7b410c45eb8bd6 0x85e0f682168433)) (q (w 0xd1210ec1ed0439 0xdfc06746058cf6 0xdfe33d8686819f 0x25a230cc1ed1469) (w 0x3ec18d45ed8bda 0x17f62f185fc8e47 0x8c22fdc5e30bf5 0x79c11a423183ce)))) (q (q (q (w 0x8ce0f38232846b 0x1852179c1e905e5 0x179c2b446158bca 0x8160f282048ad3) (w 0x275a103c1e5040d 0x194c50b47fb869a 0x253e32f8ace9283 0x27224b4c5b11769)) (q (w 0x19444e649718ce2 0x274e3378a6e939b 0x2d024ebc65d1549 0x195c34c49db8236) (w 0x278e1a689e28d33 0x1d724f9c67f1591 0x71c0ba475d8cba 0xa2e1458b8682eb))) (q (q (w 0x27d24fbc1cd166d 0x16dc5b949f58cd6 0x285e2f28b489413 0x27aa12dc0e104b5) (w 0x7944f249eb8ce2 0x1b86370800693cb 0x1a36cc6d9000d 0x1be406140078dbe)) (q (w 0x30e37d80c28dbf 0xa0237cc7410501 0x1d1c14046fb8e86 0xa6e3a6829a8503) (w 0x1082179c75105e5 0x1e0421047418efe 0x1d1e3c284208e87 0x10823a6c7870841)))))) (q (q (q (q (q (w 0x1e8c27844218f12 0x13c63d284f08ea3 0x15a23bfc7bb0ad1 0x1ee42b447818f7e) (w 0x1e1e3de85688f0b 0x18ea2b4c7b70ad1 0x1fcc31d47898fde 0x18ee3f8863a8f47)) (q (w 0x1e223a8c8110ea1 0x1f9c37b4789900e 0xa6e3f3829a8def 0x1c82386c7b30e19) (w 0x1ecc36f47218f66 0x1c663b987188dbf 0x1bfa061c7730185 0x200c37c46ff9006))) (q (q (w 0x1d0640187408df3 0x1b622b4c8030ad1 0x201437d46d9900a 0x1d0e40287428df7) (w 0x1ca23b9c8050f09 0x1fd439747298fea 0x1dfe3fa877e8e5f 0xa02003c7df000d)) (q (w 0x1f7c3a342818fbe 0x1b863d786e08e8f 0x1cd23a6c7af0e99 0x1dc43b747358ee2) (w 0x10a6214801a8edf 0x6a1e8c3d10035 0xf4c00d4771917e 0xf561ea801a87a7)))) (q (q (q (w 0x6a212c4250035 0x23cc00d442d885a 0x1e964b2801a8f0b 0x6a3d7c9590035) (w 0x25b400d47b392ea 0x1ee64ae801a8f6f 0x6a3ddc8550035 0x243c00d47bd92c2)) (q (w 0x1f7e416801a8f7f 0x10c200dc8790035 0x230c21840198032 0x3e00784308fcf) (w 0x1f9a00ac0150861 0x7cc2b6443191ba 0x33e0f880ce8adb 0xf523b8c1e30ee1))) (q (q (w 0x7ac3c043d583e6 0x1e1e0f587868f03 0x1dca2b4c1eb0ad1 0x7ac3bf477383d6) (w 0x1e1645887848eff 0x1eba3d2c8d30f49 0x23a43d947af918e 0x1ede47087b68f67)) (q (w 0x1eea3dcc8cb0f71 0x233c3de47bb9092 0x1efe45a87be8f7b 0x6a3efc8230fbd) (w 0x27cc19e401b90de 0x1fbe2d889ea8fcf 0x15ea3f8c1fd1649 0xbac53f47f383fa))))) (q (q (q (q (w 0xc3c0fd87f585da 0x6451c48038616 0x20164de800f002a 0x8f4403c67f0b4d) (w 0x208e3b3832c9023 0x20b61cf834f13dd 0x246242aca31061d 0xfdc36d486f87ea)) (q (w 0x21e625d84b90926 0x22fe48f86091231 0x26c2461c6671395 0x15da46ec5af0b7e) (w 0x23ce3188759163e 0xf0416e82e10fc5 0xe418c47e3878e 0xa2e14582f7121f))) (q (q (w 0xf045a682bb051a 0x65a4acc16b078e 0x29f24aec3210672 0x12824b0c48f091a) (w 0x2bc4250496581c2 0x3844bac15912db 0x7d42bc49eb8a0a 0x127c06986350642)) (q (w 0x17aa4f9c65b0942 0x273c4f94a2f854a 0x112c51749f38fa2 0x1a8c35283190897) (w 0xc3a51ac63d0c82 0x291651b87d114ba 0x1aa435282a11465 0x8941158a7e9467)))) (q (q (q (w 0xe4152821894bb 0x1a9432383190636 0xa2c18d4a6b8d52 0xb74146428b85ee) (w 0x44c36d42e185c2 0x1824114859a94df 0x7941304a7d8ace 0x13e42104a7f83ce)) (q (w 0x26f4170883e954b 0x1c3814ac991ca 0x1f6c2fe412d825a 0xbc419647db8e9a) (w 0xd02583c113159f 0x2cde0a18b258752 0x26aa59dc68105ea 0x75259fc5cd0b86))) (q (q (w 0x18b41964b4189ee 0x1f4437684a30c72 0x4640a987070e0a 0x2d9e34986a49693) (w 0x70e41581c310ed 0x29f25b5c2290b39 0xf7420d4a7d8cde 0x159c59e4b6d80ee)) (q (w 0x7ac2bb88d096e7 0x4745374b7983ca 0x2dee03b815694df 0x207a5bec1f51595) (w 0x28e25c1c1d7038a 0x127a09dc13b0282 0x17ea0a0c3cd0792 0x2e1e2f187410fb2))))))) (q (q (q (q (q (q (w 0xb6616c86f90e9d 0x99214ac2950bf5 0x1b9a3a7c1e703ca 0x16722fcc5f907c6) (w 0x2c7c3fe46e78096 0x19942b386850aee 0xf8c4b046658c9e 0x5060a084a30942)) (q (w 0x1a12373c0490dcd 0x2ad44004b898c5a 0x2e563428157171f 0x15d221bc4370529) (w 0x1dc1324ba38ace 0x10ec21f857a9763 0x2ede32386a4976b 0x10fc2ba4bbb863e))) (q (q (w 0x2efe2f986a0977b 0xf425e0c0770831 0x1dc0ac4bc7807a 0x2f2e23e841a9793) (w 0x128a5e6c02904c9 0x2202060c0d70182 0x543d24bcf81c2 0xd123d2c00f0032)) (q (w 0x2bcc1344bd18d02 0x7140bd4bd382b2 0x2f1e0f68bc697ab 0x15d25ebc1f50af5) (w 0xa325ecc5e30bce 0x543dc4bdb8516 0x26364c68019001e 0xefa5eec3a7077d)))) (q (q (q (w 0x8ac2ce4bdf8752 0x2f8e10f826497c3 0xc525f2c48d093d 0x2b9420d43158b52) (w 0x55c23e8be78e16 0x2fae114826497d3 0x55a4f5c3dd13d5 0x277c36b4bed8e1a)) (q (w 0x270a36bc11902ae 0x8625f7c6c90d8a 0x9925f8cacb15be 0x88c1334bf395e6) (w 0x2fde3b387d697eb 0x2fe60ab89df0651 0x14a629885290f05 0x2b625fdc9cf17b1))) (q (q (w 0x1b345874ad98b9e 0x2ffe28e801497fb 0x4225f1cbe30685 0x75c1e34c01831a) (w 0x4441f784c89807 0xc6c0ab84170c96 0x27cc06987070eee 0x25fa602c3dd12ea)) (q (w 0x2fbc2668c078d92 0x302e35f89c49813 0x1b244d44c0d8d92 0x29ac27b8c05181f) (w 0x301603b824b181a 0x27ae4d489eb110d 0x1a1c2d58c051811 0x1a8a602cbef0cf2))))) (q (q (q (q (w 0x1562225c6470896 0x13dc23e89f30f62 0x25640eb8a6b107a 0x23844f589c507ba) (w 0x1b2435f89a91372 0x1a1c2d580771812 0x92c5fe8c050a4a 0x2c3a4f5cbef0cf2)) (q (w 0x1b244544c05837a 0x27dc41e4c098362 0x30243648c119372 0x27ac0dd8c0504be) (w 0x6400a87b693d7 0x1bb41964c059372 0x7c455084309813 0x91a1eac3d507a6))) (q (q (w 0x91e2d385a3058a 0xc6a2b6c5ef0ad9 0x2fdc19445ef921e 0x304e08c889e921f) (w 0x2c3260ac75f04c9 0x117c2be4c1793d6 0x2f2e0398bca9833 0xcba60dc0e10d31)) (q (w 0x1d143708a6f045e 0x11442cc4c1d8e92 0x7d418e445588aa 0xf9407284a0983f) (w 0x30763398c1c9843 0x22a065c0cb02f5 0xbe05880b3005e 0x2414058c6c31205)))) (q (q (q (w 0xaec5a682e49847 0x1aec4834c25878e 0xb041d88340984f 0x30a617a863d0d26) (w 0x27d2615c4dd1845 0x19fc4064c2d872e 0x129c319869c901b 0x1f2458f8a471016)) (q (w 0x134447b44a78aea 0x30be35e89029017 0xf7420b4c31920e 0x30d636489029867) (w 0x2dca615cc2b11f2 0x16fc4814c378fa6 0x294435145bf91f6 0x1662528cab90782))) (q (q (w 0x230a305c60b07e6 0x160410c4c39824e 0x19fc1244581807a 0x1b2447c4c3b8586) (w 0x30fe2e58902987b 0x272a612cc250781 0x2a142d24c4193b2 0x196c55d4c438b46)) (q (w 0x174c2b585849577 0x1e5e1648796988b 0xbd433d81cf0c09 0x2be05781e0839f) (w 0x9224b2c3dd12c9 0x1643c24c4780b2 0x31261a0833f018a 0x19dc2e9856b1885)))))) (q (q (q (q (q (w 0x312e03981509887 0x19dc626c5d30d0d 0x12e45068598989f 0x75c17083c698a3) (w 0x10640a684b898a7 0x1a820a6c77b152e 0x28342ce4c558c8e 0x3166336871a98af)) (q (w 0x16c462dc3dd1485 0x29a262ec65b0ace 0x317e17a85ef1892 0x2d12630c07302c5) (w 0xf1a5a2c9d914a6 0xa145a683b303a2 0x3840a84c638506 0x764412887100e6))) (q (q (w 0x30ac42581a703be 0x672632cc3511f2 0x1fc05681a9011a 0x1f1c2f7808b10e2) (w 0xde428c855f0a36 0xaec170823f06fa 0x31940b583c7184a 0x272c3d08ab50b66)) (q (w 0x318c4fd88910a7a 0x19b44588901072e 0x134447b81210646 0x30ac4258c3511f2) (w 0x1c1429e8c4080ff 0x7446328891015b 0x8fe3368c3511f2 0x174c47d83dd16ed)))) (q (q (q (w 0x1fc618437991fa 0x212c090823f0782 0x23e426888f71856 0x8fc1e3407f986a) (w 0xe8c44886190236 0x19ec5658c5f0752 0x134447b807f11da 0x23e4615884b1202)) (q (w 0xa945c2407f986a 0x1a94354863d0d26 0x15846138b779596 0x1fc482835b11da) (w 0x24044588c2b1096 0x4240628c3511f2 0x17bc61a88f903b2 0xd6c4768a6905ea))) (q (q (w 0x212c47a807f120a 0xe8c30c4b859856 0x2e141e083c7184b 0xd6c4768acb1202) (w 0x212c47a807f120a 0x135c47c407f9856 0x2b2a5c2c07f186a 0x1dd420c4c25984a)) (q (w 0xd6c26b89049883 0x23e4615884b11da 0x145c3544c63986a 0x135c4828c2718cb) (w 0xe9c1d1828d054a 0x22c44808c631596 0x309e61a88f900fe 0x241c62f851714c9))))) (q (q (q (q (w 0x24141ad86bb11da 0x30ac4258c27170a 0x1fe03f8c3511f2 0xf1a0cdc1810335) (w 0x316411f84f71466 0x240426888f70236 0x23d4073865f1162 0x241461a88f909ae)) (q (w 0xea444883a706ce 0x1fc475834d11da 0x30bc4838c2b1096 0x8fc29e880a847f) (w 0xd9c4828c3511f2 0xd3447683a91122 0x30ac425807f11d6 0x102620484a4847f))) (q (q (w 0x44419e821f1741 0x19c44ec8a53097a 0x2d760398b5c970b 0x31025d0c1df0fc5) (w 0x11fc1bc83f5170a 0x122c5d0882500e6 0x1a1c47b89030b56 0x197c073823f09a2)) (q (w 0x23b433d84d711ea 0x23ac1b3834d120a 0x212c458890100fe 0x298461a88f91856) (w 0x8fe2458a0880ff 0x12821bcc6e50949 0x16b42bb490187ba 0x13ac2514b858ace)))) (q (q (q (w 0x7a419544eb89ca 0x48425e4c2783ce 0xf041bd86189857 0x1bb43fb437b878e) (w 0x317e2b5864c985f 0x6dc282896d02a5 0x1354429496d81c2 0x319e06f815298c7)) (q (w 0x1a1a634c46d0ac5 0x14142504c6b8b56 0x11ec4b54c6d81c2 0xf2c2d58c6f8826) (w 0x30aa638cae50792 0x31ce33a83cd0796 0xc8263aca3d061d 0xdec1904c77841e))) (q (q (w 0x31e6076830e86f7 0x2daa545ca8b0ee9 0x12ba5b5c3cf0796 0x160e28b8c650b06) (w 0x25aa353c51f0d4d 0x208c3d04c7b8d86 0x1e2c4ec8af89047 0xf2c26a849f12b6)) (q (w 0x2a5263ec3c9079a 0x1f2a54ac3cf0792 0x32061888c7f95a2 0x320e3f68753061d) (w 0xba408c834d0659 0x25cc35e896a990b 0x32161cf8c84990f 0x255c63980e7140d)))))))) (q (q (q (q (q (q (q (w 0xf3426884d712b6 0x7f46404c898792 0xd5c4f54a95952a 0x134426a895f10a6) (w 0xba40738a9493d7 0x27ac429890d06ae 0x23c44b1865b09aa 0x16ac49385d70ba6)) (q (w 0x2b524f5c4cd12ae 0x214a54ac3c90796 0x1f543bd84d515ae 0xf241e588f116d6) (w 0x2d5c4864ad58b56 0xf3425280e716d7 0x17644b1865b0792 0xf2c61b8c630f22))) (q (q (w 0x25ac2ec89630b56 0x255c4f5896715aa 0x27ae4938c87099a 0x25aa56ac6790d0d) (w 0x27ac56a4c378b6e 0x318e1f5858893d7 0x27ae493866f13d5 0xf341e58c710981)) (q (w 0x322442944c18cea 0x195c35f895f09ba 0x12941738b9698e3 0x31cc3cc87d10f12) (w 0xf241e684dd10a6 0x195c3458675079e 0x31f2486cc71121a 0x24344af84e10a06)))) (q (q (q (w 0x24364ab895b0cae 0x130629684c10d0d 0x2daa638c95b0cee 0x25cc1e483cd1912) (w 0x214c63987990fa2 0x258a5b5c95f09ba 0x31c45b5865b189a 0x256c33b8957121a)) (q (w 0x135c260895e921b 0x13064ad8677121a 0xf3432f80e70949 0x27ac260490d8792) (w 0x16dc59e44c1924e 0x1f4c33a83cf0796 0x13744298c730f3a 0x55a4abc95f12d6))) (q (q (w 0x1d9c4e94b3d80e6 0x13044ab896696d7 0x249e49389eb12b6 0x255e1e683cb1511) (w 0x30dc1e483cb18dd 0x256c4ab879d15ca 0x13044b389eb12af 0x31ec4b744c1924e)) (q (w 0x1e22260c4c1124f 0x171c34249eb85d2 0x1a122e3c66906b2 0x15ac2c44c378ca2) (w 0x14fe29f84f498df 0x2dca638cc750949 0x12b418e45ad8b5a 0x2bc40aa44ad8b12))))) (q (q (q (q (w 0x74c07d819096e7 0x31f63fc868498e7 0x249c260867f1899 0x13544ab895e9903) (w 0x259c63d896f09ba 0x2a2c54a49579902 0x258c1e683cb0b82 0x20443cb85ec92c7)) (q (w 0x255e4ab896292cf 0x258e2ba84f7177d 0x25aa545c3050f11 0x13cc2a6495792ae) (w 0x1b1426a896e89e7 0x257a4abc95712b6 0x249e493895709ba 0x15324abc23d0685))) (q (q (w 0x5dc1c0454d884e 0xe0617a8b9682ef 0xcba54ac0e713cd 0xafc2be4bbf93da) (w 0x83c17b831898f7 0x288616d8a209903 0x105a643c67f067d 0x32264b483f504a2)) (q (w 0x322e1cd839d144d 0x8c2646c03d042d 0x323e2cc859d056a 0x182a408c56b1021) (w 0x189c196460b8b6e 0x3bc10846278c56 0x643dd4c9181ba 0x1eee431800f002a)))) (q (q (q (w 0x14fe28884950a7d 0x218e2dd85cb1361 0x324e1b386530d09 0x19d464ac9ed0659) (w 0x325e4ec86ed0242 0x39c443851f12fd 0x3c6024c9981be 0x6a46334c059372)) (q (w 0x15409a809e9937 0xc3a02ac0a1067a 0x1754408409f8fea 0x204632186a28feb) (w 0x2764197804d0979 0x4a440087f70ece 0x327e33788b6993b 0x231454b848b1855))) (q (q (w 0x137426b8765108e 0x235446689d307ea 0x7a40f386770d9a 0x2a5c4e54ca18cea) (w 0x19d44f781270eca 0x54c5c786849947 0x329e26888cc994b 0x12e23f7c48b0fdd)) (q (w 0x32a61fa8969141a 0xa32655c6bd11bd 0x9b434982a517ba 0x12ac35286a914d6) (w 0x78c53486871596 0x2352136c67b11b2 0x14f44688bdd9952 0x9dc46485d90bae)))))) (q (q (q (q (q (w 0x4440f3804f028a 0x79c2eb8bdc809f 0x14f433d868717bb 0x32be36588de995b) (w 0x2332658c0fd1665 0x32bc45d4cb38d9a 0xa2a65ac3a7195f 0x23441da83b1195a)) (q (w 0x232409f888d0222 0xc6c0628771028a 0xec665a8adf05ea 0x424027818d14d5) (w 0x22ec1368c25078e 0x223409b83370762 0xc6c0628771027e 0x13e46c8adf05ea))) (q (q (w 0x1dc42b6837d0199 0x82411d823d051a 0x19ec17a88d903c6 0x237c36488cc819b) (w 0x30a41e38b770ac2 0x3345ed829d0332 0xc6433d804f0686 0x236465a831b15be)) (q (w 0x2c9a1d8c2f503c6 0x6d41b488df05aa 0xec4446456d83ce 0x15b445d83a90d46) (w 0x3d4079886d108e 0xa9445780d30ee2 0x13c1a180cd17b6 0xc6456f831b0cf6)))) (q (q (q (w 0xbd40f188d9196a 0x2ddc0b08c008763 0x23640f1826d078e 0x9b617a831b15be) (w 0x42436684d71199 0x15b617a831b15be 0x22ec2b684dd1965 0xa741d8801104da)) (q (w 0x13c1a180cd17b6 0xc6c56f83190cf6 0xbd40f188d9196a 0x233428d8b768adb) (w 0x9b445d856d0d9a 0x2f6c14e83b10022 0x19ec0278343019a 0x32d418c831b15be))) (q (q (w 0x13e17a81e311b2 0xa341d186cb1175 0xc64027821311be 0xbd446c81e3196a) (w 0x31456f8770809f 0x29a40278605039e 0x13c65588e6809f 0x1dc1fa89d0809f)) (q (w 0x19c41fa859c819b 0x15e2136c1eb03ce 0x7ac0f283b187ba 0x1dc616b8a7e8adb) (w 0x238c5bbc6c311bd 0x1a12027c04f17b7 0x1b144664c298cc6 0x32ce35d88e6995b))))) (q (q (q (q (w 0x9e25c7cb8f02b1 0x9043bc427980c2 0x32d65298ba88ef3 0x29fa65bc07102b1) (w 0x274a2e6c5cd05aa 0x166a4e9c1e903ce 0x30bc1974cb98fa6 0x30be0f481e70d0a)) (q (w 0x146465dc5eb0d45 0x30dc5b58800997b 0x22ec2e688de96d7 0x29fc1cb82cb078a) (w 0x1d9c39f81cb184e 0x30dc0938801111a 0x19a41ac85d1185e 0x1736328804f116e))) (q (q (w 0x19a40f481e716d5 0x172c46f435586aa 0xdf46408b5a96d7 0x7741e38a210782) (w 0x22bc5b583551176 0x22dc46c81e30b9a 0x231426e88e3009e 0xd5626988c909b2)) (q (w 0x122c1cb83f51531 0x158409088c50782 0x1a9446488d509ae 0x1a1c31e86790cee) (w 0x13c45b81e903ce 0x2ddc4718355108e 0x1a1c65088c88b9b 0x173445d835309a2)))) (q (q (q (w 0x13c45b85ab0b9b 0x2ddc4718355108e 0x13c2e688b69533 0x2ddc4718355108e) (w 0x2d6e090832e8b9b 0x1bb426888c90cea 0xd5c03b82650e6e 0x22dc0f281e903ce)) (q (w 0x238c1aa8847009e 0x231254cca9916ee 0x30be2458b6b89ae 0xfd43ea8a971856) (w 0x2354464867312d2 0x17642eb84d111a2 0x238c2e68a99115e 0x79c1aa884716ee))) (q (q (w 0x32a21aac04f116e 0x79c33b88d50a5a 0x1a1c2968bdc8b9b 0x12b427045cd8b9a) (w 0x83c343863f0c82 0x4842e688d10bb2 0x52c02788b70962 0x1f02256c355119a)) (q (w 0x237c32d856d196a 0x17642eb88d111aa 0x19e42668687118a 0x7ac0f384ad1192) (w 0x19e425688c88b9b 0x12b62e685ab0d0e 0x19cc34385d711a9 0x136c46245cd8cc2))))))) (q (q (q (q (q (w 0x1f543bd8adb1533 0x237c4b483f508f6 0x17642eb88d111aa 0x23241aa88cd03ce) (w 0x1734256884709aa 0x237a5bbc04f116e 0x1e743e9826d0b6e 0x231429683f51552)) (q (w 0x1a1c33b84db11aa 0x211c26a88c916ee 0x13c45b85cd095a 0x211a256c355119a) (w 0x12e4462812109b6 0x9b43ea8a9715f2 0x235429685bd07ea 0x1a1c33c86771192))) (q (q (w 0xd54466804f116e 0x2ec22e6c4ad115e 0x484197876315de 0x7940f481e706ae) (w 0x17342d584ad115e 0x2be602788b70cea 0x49c29780a30339 0x7240ed888d1042)) (q (w 0xefc1e38397034e 0xd54466804f116e 0xb5446f40a38596 0x99453f80a31176) (w 0x1d8c3b28aef0e42 0x12b445781e503ce 0x2be442385cd0b56 0x1c860e483c08147)))) (q (q (q (w 0xe5c44689d31176 0x28c1978c27024e 0x22dc33a81e903ce 0x28e57c8847009e) (w 0x23640f181c916a9 0x274c1cf888c93a7 0x22dc05183511176 0x211c25688af009e)) (q (w 0x272c54c4a7f95f2 0x29fc1998765152e 0x274c44681270a5e 0x211c05183511176) (w 0x7a40f3867515f2 0xd54466804f116e 0x2ea2051c4ad115e 0x235446f8a530ce6))) (q (q (w 0x305c3a785d30e6e 0x1354423807706ae 0x13c45b81eb03ce 0x12b44578355119a) (w 0x28c46485cd0b56 0x238c1aa8cac8147 0x13c64f40a38146 0xd4622383ea8667)) (q (w 0xd5605186bf11cd 0x30bc3f644ad994e 0x23522e6c1eb03d2 0x15dc5c285ab1506) (w 0x19542fa85cd0f82 0x23122e6c1eb03ca 0x135c09088d5047e 0x137434388470cee))))) (q (q (q (q (w 0x27dc446474f83ce 0xcbc3b881271042 0x9b43eb87670e7e 0x174c45788d5003a) (w 0x78c0f481e70bb2 0x1d3c2d5833311b2 0x13c45b84ad1192 0x234434585cc809f)) (q (w 0xccc05188e7009e 0x30aa027c4ad1192 0x237a199c7890f32 0x1b0445d404f809e) (w 0x13e05188e7009e 0x13e02783551199 0xd560f581e71751 0x13c47180a31965))) (q (q (w 0x28e08884c8809f 0x56204ac1c90129 0xb2c1e344ad8366 0x7940f38bb08b9b) (w 0x175c45783630e9f 0x13c459826d11aa 0x79c1a68b5a8ee3 0x208602788b303d2)) (q (w 0x1a1245dca550ad9 0x283c41049d3869e 0x13c45981e5129e 0x113415385ea9043) (w 0x29562b688d0941f 0x1f041aa88d50ba6 0x1a243c487ed0f9e 0x22cc32f81eb03d2)))) (w 0x53fc5ab009e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,15099961385),(23,515044718053547161499015979150),(32,9297978755151536250903),(39,1482787),(40,1130533264211607716),(41,684626315781480472),(42,7600914342913118437519),(46,35062649212482430412439572),(63,11274756136),(66,954848893111279751),(71,673463561658670725436381659143),(72,9076870068535266418886),(74,70729281683396361897369753),(79,28135200106132086874089517689335148245979349696516),(80,113260906021007),(81,9076798001593970114583),(85,12885925952),(86,10367601642015258042390),(87,37222603058978762911321896711393214600),(88,11275280424),(96,102762974726246477106176019),(97,130869245464505973024653331),(101,981886983952621719),(102,31133418915270957560225817),(103,100067639189659),(150,1744450650320982405170890815881220),(151,15235195044),(153,12617964806318856790047),(157,9150553421901131186296),(160,462803294968600701273789431991982708801540),(164,1544791851490902024),(166,1062183989246545999232131080217),(177,12101573076290526912520),(181,9334921795541790883988),(186,579423947990079194407487381654),(187,9224227823600260079763),(191,19608161693956502602497815978887585814),(205,5801001907481576369783034735730710),(209,1044961022799618212),(213,15436062822),(224,725165861937872926),(225,7084274891259944075280),(231,1121500773102297223),(234,16980344941),(258,10773348923201055662084),(259,10773348927599370608644),(262,99517144924293),(264,15089733908562725355524),(267,810742502202318980),(268,1026915284316102788),(269,123708011692191),(270,1026919682631049348),(280,10846928735012546469894),(281,10847144907794660253702),(282,10847144912193109417990),(287,4169428079254438199318),(291,609136625549358428175966994566),(292,1035923583082487942),(295,1121522766152777752),(297,1135032458745126981),(299,16912769137),(300,4990002658265853808802149428289682),(301,17282012679044234912215606724978196488),(302,10201079832),(303,1482915),(305,7261949424761318277198634274832406),(310,1612345848116207651),(316,1044931881915940873),(320,14794766160564486242338),(325,125356876406952),(327,869295345141809302),(330,13429788193594314162225),(333,128452353101016640017170444),(335,9076843046387409543207),(343,1026899886588960809),(347,136904298487832),(352,1107986125795221654),(364,2271892338242268744948661323317264),(368,8633945523490613641361),(377,14905230450026009223186),(384,837769598330101906),(387,2109625640725028670359478737354774),(389,11363464596172608667668),(394,41211057931422660685249863994376003623),(395,12101532530699741241361),(404,11437260579666835849238),(408,6715326459403781218327),(409,20273120547284908965784668117808857113),(412,125355601207437),(413,12080586804),(414,104465886920854),(418,1107989974220185750),(424,130306356584580),(426,13208400243661455810595),(438,108313439240333),(443,1270082716897075218),(444,7221379653189542463486212480466964),(445,8633945520740693663892),(447,16712007863),(448,12282404885),(472,107598678058756990325923876),(488,887298196832829572),(489,896305396087570564),(490,5132058759699407531524040141357188),(499,8560320698775009263749),(500,125358554316997),(501,116561924366468),(502,125358017388676),(514,117661570228358),(515,126457663250566),(516,2353026940507877405000005461770260),(522,14362320982),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,986377388634980484),(535,881489779207669332229839691844),(536,119860593524899),(539,13429788193594314203185),(549,1139536064882827429),(554,108203214755541699263078479),(563,138548666638360),(588,1013431976714698785),(592,1531274456545656852),(595,170160459457165872263389095287473587060756),(596,16980590685),(598,84626873538978432130621448),(604,1540282755446259734),(607,232759024105024499357919133704),(608,1491011),(628,12986944727088527310875),(629,12544308439912179998740),(631,3449173),(632,126941712488478997090025498),(633,1008928926910234782),(634,9335052421375286984858),(660,14610298741271156064322),(671,1139534415481462938),(678,1008928925903593630),(692,1751956336851836994),(694,13134604255219359064099),(702,16040706222),(704,1049447026616762533),(705,76473007712838082515738772),(726,13208400243661388685382),(729,3547423),(735,1026913082138239016),(739,13872496542762947502121),(742,12953321521),(757,130307430383788),(758,16040648878),(759,12148162693),(760,1925244),(764,1032479775975983161420953591885),(765,13429788193594314162220),(766,13429788191944442740780),(770,1121500773102297238),(773,13208400243661388660815),(778,13503521126143398363182),(780,1053947328648847525),(787,11437508280944943357974),(797,129359564235807841105625138),(818,36573991008493446671826980),(844,12544348966810663755796),(851,1139548160517644445),(874,14351864145614343290884),(875,16926990787607296603267080),(876,14499438098204019703812),(877,14647012050793696116740),(878,15347943288499343622152),(879,129660319644891343849947155),(880,14942159955973048942596),(881,12953321535),(882,107598678076773038304157764),(883,108203214755541699262603271),(884,138550545686580),(885,31133308234806516242522134),(886,3383607),(887,9150409318807683252344),(888,124825944559043676800860182),(891,3481873),(892,14352044302795457003554),(893,14499618255385133416482),(895,3186967),(900,1062976521021980836),(902,3514649),(903,614092617205122999913261350983),(908,3547421),(909,292188911588520833979833827348),(911,12544348966810663952413),(912,106115624067225),(913,99517748977817),(916,3252517),(919,3252519),(920,3285287),(922,3350823),(925,257515709270439689015296950280),(927,3547433),(928,14352044320389790793794),(929,14499618272979467206722),(930,14610298719827390726178),(931,14794766178158820032578),(932,14905446625006743552034),(933,15089914065743839068194),(934,14942340130748496445506),(935,10920940896786378416153),(936,124826092304153396034289690),(938,2531609),(939,3449141),(942,943342954769967026144683524116),(943,2548009),(947,3547447),(951,3350845),(952,886454537826511703987678634009),(953,1769970735361318978),(956,74357719601440902503391407),(957,3514697),(959,1787985133870800962),(960,1837524729771876418),(961,14610298737421724516418),(962,756685010740740136),(963,1819510331262394434),(964,126035018231867610875183154),(966,1544791852162007048),(967,19275672131039408277628379748389519372),(969,869295344537821334),(971,1108016912255041711),(973,16644571256),(975,9076667379610442653856),(977,130568490055422470280331314),(978,8634103167071704154212),(983,954843394345042004),(985,1134987379439861884),(987,80273342496880),(988,963850593599782998),(989,981897982155882520),(990,1008886589873487968),(991,810728206269186100),(993,3088727),(994,26297162157928486757777439),(995,9335178524909135634567),(998,2941225),(1000,3416405),(1001,3481959),(1005,2515288693821595319438654726225964),(1007,657604719426961424),(1009,8633945521840339550353),(1010,3481969),(1011,8634116662475879710870),(1014,124826092412252981700476978),(1015,35062649253014827058888726),(1016,59156893081821415007425470384019152916),(1017,881448370804924729786653646889),(1018,1040457421293019305),(1021,11363577188362450542617),(1025,28135200106132086874089517689335148249828580032518),(1026,1117012568181407864),(1027,8560329705973257527462),(1028,125352446599209),(1029,1121520013548372008),(1030,1040432131183132807),(1031,3383679),(1032,16980476131),(1034,2941269),(1040,4353823461295970869273),(1041,103669742742809814099181590),(1046,11437526309087281061919),(1066,113945538413550667857018900),(1073,15436030057),(1079,1035926876180766772),(1084,8052963399303364416781961557884932),(1101,711649014467035166),(1117,13245284719661616373795),(1119,126455917699124),(1121,12618117933655130808342),(1134,126451958227045),(1145,93394057986749173678776356),(1152,1531279404817883156),(1158,1531270607046877209),(1159,13245041498890371907606),(1166,841868142127126952721036771348),(1171,1253443),(1172,16912449657),(1179,123708011577497),(1184,11363739315200122454036),(1191,11363577185613537116185),(1195,9076838516396282683542),(1196,626468390451434466762393141408),(1198,68916889100670197430460564),(1200,2150145892881844370974053398265860),(1201,7221164292122016912313637610954820),(1202,12544240884268098887705),(1203,609138741206458775315808665769),(1204,1612345298226176038),(1206,29319587378422851043532822),(1208,1540287703718486098),(1210,227806659411186194648897060872),(1222,981902380337037398),(1248,477901076967092444546320302204),(1252,12618104427804520800338),(1253,12618104422856248696854),(1254,1116990574055825493),(1255,3416421),(1256,29319661174406345270697992),(1257,113643491687329514817773621),(1258,762606126184779812882075762713),(1259,13134536697924198768681),(1260,3383639),(1261,1540287703248265241),(1262,31133308234813112372609032),(1263,2547993),(1264,2393477854722759352341153754300436),(1265,3136194219649335025689),(1266,28317776298905680239081928889019472716925268705284),(1267,84628017358724685541613588),(1268,2810137),(1269,1032478869355459468289500438581),(1270,1540282755446104086),(1271,93694961032856553415680031),(1272,12544308438262644121620),(1273,126037194884609667079249988),(1274,945894392933638166542572634174),(1275,1053948426549715089),(1276,9297884160865784561694),(1277,8633945526239057166495),(1278,108203214782563847118823494),(1279,2810197),(1280,9150310206077084893214),(1281,2531613),(1282,869283249036984350),(1283,12654988898856275050516),(1284,4169428079254236872726),(1285,1607842246274088968),(1286,2941271),(1287,15906668685),(1288,107598678058756989319151652),(1289,12581116359116990316576),(1290,8597047495454515265576),(1291,274853821881965740856030101538),(1292,19275672069133640936976286897315938316),(1293,7121168378863580069916),(1294,118476722705714804257079302),(1295,16577372308),(1296,8633945523490613698722),(1297,16980476083),(1298,125906229543081),(1299,2150158270771006118241827568320546),(1300,138555109081185),(1301,12147990675),(1302,10201341976),(1303,130307430383781),(1304,3088693),(1305,9335106464567996563618),(1306,139104798671029),(1307,3416373),(1308,1116972980930379896),(1309,84931318742799567664070676),(1310,2793781),(1311,2352969988615760595349256127414292),(1312,2924885),(1313,2353017036080758018233946767392788),(1314,1032477054749028743806328414228),(1315,3514709),(1316,210474592166826171374978236436),(1317,6641553030194527731764),(1318,725165861937872960),(1319,13909367499717016698900),(1320,626473226376073843717709226141),(1321,3383655),(1322,13135108664974895652899),(1323,15033376864),(1324,12885893184),(1325,16643981377),(1326,17614360195764927671581866039235985412),(1327,11274821672),(1328,12886278184),(1329,139104999973021),(1330,16980566236),(1331,968374537145335958),(1332,12282405012),(1333,1139536064815734952),(1334,106114684526745),(1335,119988322814686348131360772),(1336,819742001116930071),(1337,106114617499808),(1338,35062427851553545898213396),(1339,93091568128783305247465492),(1340,302093036956018501051574894614),(1341,684626310949175305),(1342,108203030288100962368675881),(1343,621521163950246133898278486051),(1344,959382182505381981),(1345,16712007911),(1346,136904701436071),(1347,100617461989524),(1348,1540284404713799750),(1349,8458066897759923964227587458506773),(1350,2793801),(1351,9335097462319832735908),(1352,93696104730989123407880230),(1353,8191210140077483212833),(1354,693272719272588296477942743065),(1355,3514711),(1356,136899466002467),(1357,8633900483645847994530),(1358,100617461932165),(1359,15301845092),(1360,9335160511064878760114),(1361,12544222866021097578525),(1362,1010191112170177323790292844610),(1363,1026926273861558336),(1364,12617996332616766767159),(1365,1026920778988101686),(1366,1400671166997774358),(1367,103669742715787666243502102),(1368,28412966809694825110355993),(1369,2695465),(1370,3547417),(1371,15975132587005468377096),(1372,106114684543133),(1373,1531279404817883218),(1374,810733700538114069),(1375,12953444519),(1376,6896781871368011090961970130878484),(1377,12101519014403300991001),(1378,1026919676791791668),(1379,1026920776303419446),(1380,9150454357554480742416),(1381,12282405028),(1382,70730683680981960566825122),(1383,93696104730989123407626259),(1384,3547445),(1385,125906363785389),(1386,16712007895),(1387,12101532525202183102489),(1388,15301681193),(1389,12101573074642400837702),(1390,2924873),(1391,12282404997),(1392,756695457309204614),(1393,93090424309049696622772249),(1394,3481929),(1395,2695449),(1396,12138480064792407605268),(1397,92368640614409),(1398,9335097462319832473764),(1399,3481897),(1400,2793753),(1401,2433305),(1402,10367601642015057035286),(1403,215427259092119380839597547540),(1405,215426352397754669868924583958),(1406,106115154313375),(1407,1540314091997552710),(1408,130869356172006858332340249),(1409,2352987320683521464206593913700372),(1410,11363577186163292921881),(1411,93696104730989123407650835),(1412,574472489769213077312093102117),(1413,12080390196),(1414,14362091606),(1415,12885696576),(1416,84931318724783519685705748),(1417,2352898179328105678217057820377096),(1418,10201538584),(1419,84626873647068671813681157),(1420,12138209819673881657352),(1421,3579060210201176481821),(1422,16912908340),(1423,3481957),(1424,19275996696640531701791571590420660244),(1425,93998262389909286474366996),(1426,9076667379610442522774),(1427,279791375611042646489355722772),(1428,8523404684932469547160),(1429,89464347826477860678582297),(1430,89464679867871187450511385),(1431,16644243480),(1432,138550679838774),(1433,1031423832416747653),(1434,12080619572),(1435,9076766464300138512543),(1436,139102986346644),(1437,968380035039142047),(1438,10330428900450345598993),(1439,1117018059497611305),(1440,16979435613),(1441,108203214782563847118676038),(1442,1022574139820154865835366203414),(1443,12214837302),(1444,19275672131033363205785930835484155924),(1445,6715317451105014849557),(1446,139100369068205),(1447,12544348967910376710169),(1448,9335178529312349790386),(1449,7822122132367738052740),(1451,102768029534960086816538692),(1452,579425156510034405670633357471),(1454,12101573076290661195793),(1455,16644022392),(1456,16913465464),(1457,10201571352),(1458,123708011692189),(1459,16980345019),(1460,8523251546600475107475),(1461,136904297840675),(1462,99135754586077220890288153),(1463,138555109081201),(1464,1535784652907249672),(1465,12580931673594418855944),(1466,2352969988615760482746069625782280),(1468,13135108664975164244003),(1469,10330428905398617710614),(1470,12282404901),(1471,1121523316177813670),(1472,1121520015158984768),(1473,869283249304879120),(1475,307042983687519092713074475052),(1476,13872496542763149058104),(1477,626473528607483721824894992534),(1478,107606942200102011332231188),(1479,13909097250749998596104),(1480,74357239909522245437104278),(1481,1062975421308764229),(1482,2454463750953809414853244248834056),(1483,12148162581),(1484,102765373190302673758994500),(1485,12214804534),(1486,12544240880419607183380),(1487,102767107247278954608328724),(1488,8634089642527382847633),(1489,107598678076773038438522948),(1490,138551350992960),(1491,117655261208647),(1493,108203214782563847118823462),(1494,12214345782),(1495,287233524321834030322677874696),(1496,89464347826474012186542105),(1497,16644571200),(1498,107598678058756989990314020),(1499,16980345011),(1500,684626311486185496),(1501,1139531664151838868),(1502,881448370657337264750505599044),(1503,6937351642940008279121773044482070),(1504,12101532530699875459097),(1505,1035907085977919529),(1506,954842291477291049),(1507,108312969494662),(1508,10330428905398617710612),(1509,12101532540045589946385),(1510,732891937394475107831146151941),(1511,8412417914134711181333),(1512,968378385771700374),(1513,2109509262572796317218077564633096),(1514,65893578449967793822720146),(1515,107600485893723258083909700),(1516,13134604256868827963460),(1517,2031651),(1519,106115154444447),(1520,886400735277397600362400391175),(1521,49186425769944242720278811128732352520),(1522,12544308438262912557124),(1523,1265568675265019912),(1524,2109610779701200200777729451368456),(1525,732891939128536614101445804040),(1526,15827558634415791980552),(1527,2031713),(1528,1026921332502528168),(1529,84930876002919152781393928),(1530,732891937394506637977682247687),(1531,2941239),(1532,153521491862174761383691993096),(1533,15385107033861393260612),(1534,1572961),(1535,76473192162267170082504839),(1536,66800973678358627643179140),(1537,106114684526737),(1538,119860593524848),(1539,14227873876),(1540,124825944586065824656539670),(1541,16912351329),(1542,2064481),(1543,15301640289),(1544,869283799195582480),(1545,7895918079571503816727),(1546,93997819650028871591690248),(1547,68915449876284992429301785),(1548,16040730798),(1549,12544348966810663755801),(1550,231979223474086450316355096171151171724534633090662404),(1551,99517748903973),(1552,12544240884268098854917),(1553,16644374568),(1554,8633945526239795519665),(1555,11437512784544570728483),(1556,1693419988130267192),(1557,103367511400510442147602457),(1558,945894395922037728631644209222),(1560,16912810024),(1561,12101532542245754421256),(1562,11275083816),(1563,13872496543862660702264),(1564,103367622112502831582208031),(1565,9113515823514512384134),(1566,123156577525800),(1567,92367097765928),(1568,1855540226450571272),(1569,136905171460325),(1570,1121526065091354820),(1571,1035923583082487959),(1572,609123930057148854216512536616),(1573,10330320810210796666897),(1574,136905708331237),(1575,16711999717),(1576,2393596711475411674350242536931350),(1577,8633945523489606967441),(1578,139104060407987),(1579,103669742931986839857840166),(1580,35062317171089103640510484),(1581,287233524912201906522698317844),(1582,3800484189481279455252),(1583,9224480049372071608498),(1584,12101573076290526978065),(1585,70126147164364328817426564),(1586,139104060448981),(1587,84626873647068672082255894),(1588,1013431976714305617),(1589,16712122473),(1590,12544222866020157857817),(1591,1044962122512498852),(1592,2352969988615760613365304105779220),(1593,8117436686676624883865),(1594,103065206037019005284663316),(1595,125906229469332),(1596,762606126184779812882075762717),(1597,16040706225),(1598,15348236069760230293560),(1599,2924853),(1600,125906632220841),(1601,20273120547284908781218140492195577876),(1602,11437512780696078508057),(1603,1040435979809603750),(1604,7261914758208941015404388179845157),(1605,2150158270771006118244576951369762),(1606,887308094182588581),(1607,59488916131983744046680402108340305926),(1608,123615801299355078483943430),(1609,13872496543862660440089),(1610,6937351642940008279125071646613526),(1611,124825059254943575884357657),(1612,9335047858390890127381),(1613,84626873647068122326442006),(1614,933442456142958153619516833799),(1617,232759024658453856363122958367),(1618,2454463750953809414853244248834068),(1620,3800484194429417340950),(1621,1024035),(1623,1572899),(1624,1031423832416788613),(1627,84626873593025476285333521),(1628,128452722261108885795127334),(1629,1139548159980699820),(1630,9335178526563302613164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2452384a91575 0x13c459865f0ada 0x309c35a8aa88adb 0x1f543b38789152e) (w 0x9b41a587d70f9e 0x176446a88af07ea 0x7a42b688d10ba6 0x237c53f85ab03d6)) (q (w 0x2f6c02788b30cbe 0x15b665588e70916 0x223443681c914a1 0x23341fa87c51636) (w 0x18f433b88d509ba 0x7a40f3856d0d0e 0x13c45988d903c6 0x32ac4738bdb0916))) (q (q (w 0x9b20f1c821108e 0x176446a88d11176 0x22cc32f85ab0bae 0x15b633d8687009e) (w 0x237a0f1c1e3195d 0x16ac3b848218d92 0x1d645298aef0d0e 0x744238b050ea6)) (q (w 0x22bc41088cd09ba 0x78c45b867b0ada 0x78e02788b317b6 0x147c436456d96d6) (w 0x14b41fa8ab08ee3 0x136c45b88d5108e 0x79c343867b0cee 0x78c462804f1166)))) (q (q (q (w 0x12ba2b6c56d119a 0x147c35388218c8a 0x78c54c46a790da 0x17cc1eb86a690db) (w 0x2de42bc80d301be 0x1f3c56889cf0622 0x235432e89690fae 0x79c2ec85d711a2)) (q (w 0x22cc0f581e503d2 0x239c0f188c5009e 0x1a9e2b685ab1956 0x17cc06f87710d51) (w 0x234432e85770622 0x294c13688d50ba6 0x1ce439b8a37139e 0x7a435388af0e9e))) (q (q (w 0x13c45981eb03ca 0x78c4628cab11ce 0x21b4423856d0b56 0x1f54296814c83cb) (w 0x233423d83f512d2 0x135c46888df11aa 0xd8c45785d90bae 0x79c436884703ca)) (q (w 0x78c462804f1166 0x1e220a6c56d0b56 0x5345ed41e38d1a 0x79633f8778829b) (w 0x23220a6c66d0299 0x2c120f3c14d15aa 0x7a602788b306c6 0x7ae0a684cd1191))))) (q (q (q (q (w 0x9b60a684d51191 0x197c2d585d914a9 0x13c45981eb118a 0x1d6458f81e70adb) (w 0xd8c2e7874e8d4f 0x13c45984d5108e 0x2bbc46f814d1192 0x53635388af0eb2)) (q (w 0xf74252862d06a9 0x234446a8a53148e 0x17642eb87c10f92 0x39c0f488af0ada) (w 0x237c2d5826d108e 0x22cc0f588c50cbe 0x13e0f3814d009e 0x237c02786c311c5))) (q (q (w 0xf601e83ea809f 0x29b20a6c6631925 0x249c42941e78596 0x7ae1e7878683d3) (w 0x1e02136c3cf0efd 0xf3c2b44355879e 0xf3e1e787728ad3 0x7a221bc621086d)) (q (w 0x199c61b456d921a 0x171e32785c68d4f 0x29f23a7c67718bd 0x19743f945b98b72) (w 0x16be2d786648ee3 0x2a52332c6751855 0x197c5224773869a 0x1dfe2e48b6c8ef3)))) (q (q (q (w 0x17e23c0c5e30fb5 0x238460845f98cae 0x1f6e3388b448f0f 0x1fc23f9c6751939) (w 0x19d45df47f18cba 0x121c2118484908f 0x42c005810e890b 0x43e1b5807e8217)) (q (w 0x1fba1b5c66b0b59 0x14242fc44878cb6 0x17e61048aca8b5b 0x1fbe00480111801) (w 0x25846488aa5093d 0x105c23b846f00d2 0x214e02780ef0826 0x140627c85010841))) (q (q (w 0x21b628f81051671 0x1292446c07714f5 0x2d043b848af9516 0x1f444e78abb1167) (w 0x17141b286850ff2 0x22ee5078196916f 0xd9c42a48c58d52 0x1fb242ac6531926)) (q (w 0x80c18848c986aa 0x23465b8849e919b 0x1a1a46ac48b07ba 0x71c0bd48d98c7a) (w 0x8640ca81970016 0x145435241c78672 0x32242bc48df8d22 0x1e445298ae5163e)))))) (q (q (q (q (q (w 0x159c2458abb0f16 0x111c35448e38cb6 0x1bb44ec8846888f 0x5544f48664908f) (w 0x239e090807707ea 0x2aec2528c910a01 0x15e2486c04f0cbe 0x249e32e831118fe)) (q (w 0x29160a989e91395 0x1662528c12100b9 0x29ee2b38a5587ea 0x271253ec12102a9) (w 0x1e9253fc6c30d76 0x146c46247a5934e 0x2a560228230934f 0x2a6633883f50979))) (q (q (w 0x18a41ed85f70ae9 0xbc419745f78c6a 0x1bf40784aa5824a 0x1062078c04f0daa) (w 0x1bf61f88aa908a6 0x1a9a148c291040d 0x8323e1c8c30f86 0x1b4c4e2420d81fe)) (q (w 0x2ac65b088c38d76 0x1b4e4de86d31371 0x26f62e585c51351 0x2ac4352851317fd) (w 0x176c2d483d30802 0xf1c164816504ee 0xa2455f82db077e 0x190412f8c7709b6)))) (q (q (q (w 0xc6c17c86490c8e 0x1b4c146416581fe 0x97c26d820d02ca 0xc84104831b05ee) (w 0x14742f5416581fe 0x1aec4d086a50d46 0xc6c19086470412 0x5944cf80ff18ee)) (q (w 0x1aec4d0416589b6 0x3c00c87de841b 0x3c2144c83b002a 0xbe609081250252) (w 0x12ea289c9cf0fe1 0x289a29bc11b0a6e 0x1b4e02785350a72 0x55a3efc2eb13a9))) (q (q (w 0x285a41dc11b035e 0x13c40149d5809e 0x285e0278a5c9007 0x1a36ac04f0da9) (w 0x13c36c4007809e 0x258602789608db3 0x1b6a108c04f0421 0x13c37046db809e)) (q (w 0x1d2602787488dc3 0x1d123a5c04f0e95 0x13c37c4745809e 0x1bee02786fa8df3) (w 0x21e2140c04f0501 0x13c0a04879809e 0x4b6027812c8283 0xb62513c04f144d))))) (q (q (q (q (w 0x13c53742d9809e 0x29be0278c1c94bb 0x27a558c04f1915 0x13c648409f809e) (w 0x219c2678990809f 0x133426d8858899f 0x17644d144cf899e 0x135442b4ad58bae)) (q (w 0x136c4bf4af992ee 0xd7403f4b0590ca 0x1b84399823086bb 0x2be2118c0b90dce) (w 0x1692267c683099e 0x2be62b5823d0baa 0x29125a0c56718b5 0x26725a2c6750242))) (q (q (w 0x2d6e3658b558d9a 0x6400780150f79 0x844210499b9336 0x2db61f8841296d7) (w 0x11142234b7788de 0x1aa43488522888b 0x7f418844478d46 0x274e33489d296f3)) (q (w 0xc613b803104e5 0x278a029c05310c9 0x6cc4354b858352 0x37c43d4ba9835a) (w 0xa9c0cb4bbf81ce 0x2b360f78acc97b7 0x12da505ca0b0ae9 0x2f76331853907e2)))) (q (q (q (w 0xfd41fb804f06a9 0x287636c8a1c97ff 0x6be0d7811b1489 0x1e0a600c0b901e1) (w 0x2a6a293c52b0a4e 0x19ec19e8341046e 0x197c1c58c78846f 0x30461ec8b6a9537)) (q (w 0xcb24abc67f12ad 0xba433a834d0242 0x14f408d84ba983b 0x1f445604c278cda) (w 0x30ae40087f915a2 0x161a617c1fd1852 0x2acc134403d807a 0x7f41344ab38836))) (q (q (w 0x14342fa84a698b7 0x2a42253c65f0722 0x1b244cd4c5f8452 0x31fe1148bf898f3) (w 0x552645c0e702a9 0x18dc52a4c91956a 0xcfc6238340993b 0x327e3868c9a988f)) (q (w 0x4844234ca18eb6 0x329e09084b8908f 0x16a41a383ef15fd 0x32342c24aff8cfe) (w 0x7403f4c8d8b0e 0x13fc28587829957 0x2a0a656c6db01e2 0xc242504caf8bae))))))) (q (q (q (q (q (q (w 0x32ce17a833e8613 0x98a65ac6db0a51 0x1d12131c3fd0252 0x187453d4cbf8e52) (w 0x190418c4cc195b6 0x2cae1b48b2a9987 0x17c64dc86bd0be1 0x8fa4dcc3f506d5)) (q (w 0x9a211fc2290242 0x29743a24cc583ea 0x329e2968ca6998f 0x2f961ee84fd17c9) (w 0xb460fc82d104d1 0x332608a80d702a9 0x1b6c29a85390f05 0x333629c84209997))) (q (q (w 0x1b6a3efc36f0fbd 0x842667c745044e 0x1cb2668c115023e 0x1cb411946fb8df6) (w 0x335628d86a899a7 0x284266bc3dd13e5 0x47c0aa4a1187ba 0x12c6004cd980ca)) (q (w 0x122c33387c3096e 0x7a435387f713b2 0x15c16182489803 0x1d1c3d5850e8587) (w 0x33761f1849e99b7 0x1fb266fc3dd0949 0xea41a24ce18d1a 0x24f44aa88ad0cfe)))) (q (q (q (w 0xab411a4ce3936a 0x422672c26504d2 0x339e5348acb0072 0x9a2674c6bb0a1d) (w 0x1940aa4ceb80e2 0x33be35d89be99db 0x12f4026c04d04c9 0x33a2032c11f00ca)) (q (w 0x2f62674c7410f4e 0xdec0c74cf187ba 0x15bc190833903b2 0x9f41794cf38be2) (w 0x9ec11a4cf5840e 0x3394148820704ce 0x9ee3638a58840f 0x272267bc1a70b99))) (q (q (w 0x122c3fb89d90cce 0x18f42d349c98d4e 0x24f43c988ac99f3 0x33f639a8ce499f7) (w 0x228267fc07702a9 0x81a680c1c503b2 0x1b64370872d0e56 0x34161ec84209a07)) (q (w 0x99a683c6c3136d 0x552148c2650522 0x122c25284bd081a 0x342e15a82669a13) (w 0xa061ca82810ed9 0x242a3b6c1830615 0x12c42714d0d8d8e 0x1a0c271c49b0296))))) (q (q (q (q (w 0x333629a8ccc9a1f 0xd1a688c3f10841 0xf0c31e8a3314e6 0x94a689c5f10d4a) (w 0xcec2b78d1594d6 0x257607d895c9a2f 0x128c27b86bb1a2d 0x1a9c3fc87d1094a)) (q (w 0x81a68bc6510916 0x1d043c187270e5e 0x346e07d8a689a33 0xc963f683250521) (w 0xd543938735040d 0x139c68c45698ad2 0x340c05f85690fda 0x1cac27383248ad3))) (q (q (w 0x33f41aa432586aa 0x2daa2cbc2650b2e 0x267239ac3df07e2 0xfc42b44cfd926e) (w 0x122c333865107be 0x1a9c400873f0fee 0x2724206804b0876 0x1a9c3fb89d9096e)) (q (w 0x15a63e1848b0cce 0x1cd410886e10649 0xfd4206848b07be 0x15a421d804b024a) (w 0x12dc400873f0ca2 0x199c35387f713b2 0x343c0f487c30916 0x1fe43e884a3094a)))) (q (q (q (w 0x345c24586a70ca2 0xf043498618864b 0x1a941e385698632 0x1c8c4428699137e) (w 0xb9c363894d03ba 0x21844cc891b0fda 0x343c19285e90bce 0x1fe43e884a309ee)) (q (w 0x199c35387f70ca2 0x2492192c5f10916 0x289a34cc8771a36 0x1fb24e4c3fb044a) (w 0x74c4ae437386e6 0xc96362832492bb 0x295a34cc69910a1 0xc9400e8d178d8a))) (q (q (w 0x2e2e2f88b8a864b 0xa3268cc2450b4d 0xd0c1d183a703de 0x2f5a68dc5f10682) (w 0x2f5e3548bbb0be6 0x3ac27f850b16d5 0x2f360108bcc9a3b 0xa6010802904d1)) (q (w 0x347e2f485e70fd9 0x122c690c65116ad 0x3496534893c9a47 0xc0c19280d30d76) (w 0xef40f68b589a4f 0x1044fc832112ba 0xc8c61c86bb1116 0xb2c69184671a4e)))))) (q (q (q (q (q (w 0x34c6878c010052 0x1f0c192849d09ee 0x1cfc181827b076a 0x27643fc87d11002) (w 0xef62f886a70fee 0x2d66245849d1a41 0x2d644df83f11a39 0x12dc02583bd0a1a)) (q (w 0x1fdc05c87d113b2 0x199c35387c30ff2 0xc9468781e90916 0x7452b43bd8606) (w 0x1b0c30a43bd877a 0x2d6620f868d0d72 0x5aa5d2c6c71749 0x24bc0ee8c0184be))) (q (q (w 0x2c52690ca69109e 0x24dc26f4d239a1e 0x59c0ee899689bf 0xae403082290b52) (w 0xb941348261057e 0x137c165829d05c2 0x7d4320864905ee 0x348c12f83210636)) (q (w 0x12c424d86831a42 0xc0c19280d31a1e 0x200439f87c30222 0x1fdc4ec84b707de) (w 0x9ec24586670d4e 0xfd467242b98be2 0x94a126c24d09bf 0x934148856f0d76)))) (q (q (q (w 0x4440ee816700c2 0x1f4424f88010e7e 0x12dc02586510ff2 0x199c35387f713b2) (w 0x93610687c30916 0x7d435d8a870081 0x7740b3806104d2 0x1a9c400873f0222)) (q (w 0x28740cc824d041a 0x1cac36c872d0606 0x12dc02584670dc2 0x1f0c245866713b2) (w 0x10635387f703d2 0x1cd4110832716b1 0xf741ec83f50522 0x1f8440788010e7e))) (q (q (w 0x12c370872b0422 0x1a9c3fb89d9096e 0x1843e1848b0cce 0x1f0c08881dd02ce) (w 0x33bc24587d1093e 0x83432886a70ff2 0x9ec15c84670082 0x2e43e8849f0056)) (q (w 0x194435387c30ff2 0x34c68781e90916 0x1061de8303064a 0xd644a38d210419) (w 0x34c020801d021e 0x1066878303064a 0x6660fb83890615 0xc2a106c0411a19))))) (q (q (q (q (w 0x2532126c1f70526 0xe6c5ac42b98d8e 0xfd44f2873504fe 0x8440fe81f70fc2) (w 0x1d9c17481251282 0x12c407880115a2 0x199c3fb89d9096e 0x128c252843b0f86)) (q (w 0x1fe43e8848b0ca2 0x2ffc67043258d4e 0x122c1ee83d90e6a 0x10dc13443bd81ba) (w 0x1fb45ff81fd0af6 0x106c21a850f09ce 0x59c03083bd093e 0x34c2458877149a))) (q (q (w 0x13c3ee87ad01da 0x7a432882e90d8e 0x200439f81111a1e 0x1dec3fc89cf0fa2) (w 0x276425b804b0ffe 0x1fdc15c87c30916 0x83610686670d4e 0xae601583dd1a05)) (q (w 0x1ae411484590c29 0xe6c177868f0656 0x10419d427f84fe 0xc2c14c85fa886f) (w 0x344a22cc1fd0fe2 0x7ec1924467976e 0x342a324c941064b 0x1d141d086b90562)))) (q (q (q (w 0x139c0fb87ed05d6 0xfd439a8ce506aa 0x1cfc3618459081a 0x203c4e7880115a2) (w 0x194425184a50876 0x1f7436d87f90fa2 0x12c36c872d0422 0x1a9c3fb89d9096e)) (q (w 0x28743e1848b0cce 0x276425b804b03d2 0x122c33386a70fee 0x191c68d42b18f86) (w 0x180435289390c7a 0x1b0c22cc6a91352 0xbb418881fd09cf 0x2b443e181110562))) (q (q (w 0x128c27b86951002 0x1fe43e8848b0ca2 0x139a526c6a71a0e 0x1f0c0888a4d07ca) (w 0x194425184f7094a 0x1a9c3fc87d10916 0x250468f832487cb 0x199c32883e505d2)) (q (w 0x2b443fb81e90916 0x59a192c6a71002 0x1b0c14a43e583ba 0x18467282690b5e) (w 0x200439f83e307ca 0x127a14ac7dd0d4e 0x19440fe82951166 0x1fe44e787d10916)))))))) (q (q (q (q (q (q (q (w 0x116214ac6950d4e 0x3b436188870a36 0x3bc36c872d052a 0x12c069804f01ba) (w 0x1a9c3fb89d9096e 0x1f0c088848b0cce 0x22da14ac1e9064a 0xef21f2c65107ba)) (q (w 0x122c1748d1f03d2 0x9fe361827e88b3 0x139e17481f713c9 0x16be3f686890d49) (w 0xa4c130822906aa 0x9fc273830d072a 0xf9422c849f09ee 0x1dac14a82e91a3e))) (q (q (w 0x37402786db0fc2 0x348c19280ed01de 0x1d9c68781e90ca2 0x1f444008ad10e7e) (w 0x12dc025880f0ff2 0x199c35387f713b2 0xed434a87c30916 0x162a14ac43704f6)) (q (w 0x7f427343258c02 0xa5614a8a5687cb 0x10de14a80410dd1 0x2bf2158c6bb0561) (w 0x1aec49e88ad13f2 0xe52091c123076a 0x33944e486bb09fe 0x1d1437c872f0ed2)))) (q (q (q (w 0x9a417582ad049a 0x94188830b04ca 0x2004568873f03f6 0x1fdc4ec84b70096) (w 0x129421d87c30cce 0x1f4424586510946 0xac222cc6a70ff2 0x2e941da84590246)) (q (w 0x48e67787c303d2 0x1fb421a868d0f05 0xef45ff849f0836 0x7740b3806107e2) (w 0x34c24589a110d2 0x7a407780dd0db6 0x19440fe83050d76 0x1ffc3bd87d10222))) (q (q (w 0x48c5d2804b19de 0x1fe43fb89d9096e 0x199c24587c30d4e 0x59c03084de8563) (w 0x1aec4d0886903ba 0x1b643968ba50562 0x48c06980ef01ba 0x200439f811103d2)) (q (w 0x122c4ec84b70096 0x199c35387f70f86 0x200456886488247 0x83443442b18d4e) (w 0xa5467781230562 0x83668781e9086e 0x20c3d9809300bd 0x13dc0c8819702e2))))) (q (q (q (q (w 0x103403a849f1082 0x9a41308061043e 0x7741da83950526 0x21a4456888b041a) (w 0xf9418686bb1342 0x1b6c3f0876b04fe 0x34c07680ef009e 0x30e417481250562)) (q (w 0xa5421b8cef0246 0x203c25b83ef0096 0x1cfc56887d113b2 0x1fe43fb81110ece) (w 0x194435387c31002 0x343c0f4848b0cce 0x741b289148097 0x242a020c0410096))) (q (q (w 0x1b14020404b8d32 0x99c15a86248083 0xfc43a0405f859e 0x20e21d850f0f4e) (w 0xfc41fa874d03d5 0x5c60f587ec8247 0x83616982cf0e89 0xae2130c43f0bf9)) (q (w 0x21aa13fc3f5081a 0x2502149c8ad0a36 0x221214ac0ef03f6 0x1cd2158c9990a36) (w 0x21aa15cc3d907ee 0x11c026430d8396 0x1240218264809b 0x2bf2026c04d097a)))) (q (q (q (w 0x254449c88a9140a 0x1b1c296853d10ca 0xcfa21bc0411a1e 0x106222cc1f103de) (w 0xe3418544df80d2 0x1b0c21b44e783ee 0x12f409286d4886f 0x10ec28780830f4e)) (q (w 0xf9409286de8bfb 0x1d9c3ff83850302 0x199c3fb8d1f052a 0x128c174830f0fe6) (w 0x1fe43e8848b0ca2 0x1a9c4008ad11282 0x14b42fe418186ca 0x128c25284eb0302))) (q (q (w 0xa544ec87f90fa2 0x1fdc68f880115a2 0xba43f986510cce 0x6061b2848b0d4e) (w 0x8a462f86b70b3d 0x14d429c8d048bfb 0x13c24582e91a3e 0x1ad4464464983d2)) (q (w 0x1a66197832d0452 0x10d434c84b50825 0x192424f84e50a1e 0x1dec3fc87d10ece) (w 0x194433387f70ffe 0x60402787ad01da 0xba43f988010082 0x10dc1b2848b0d4e)))))) (q (q (q (q (q (w 0x1042968d0f03d2 0x2ed4272850e8303 0x127c1f18ccc8c93 0x122c1748d1f0c92) (w 0x13c3d680ed03fa 0x140466e464983d2 0x1b6c324852b0a4e 0x7f44a080dd009e)) (q (w 0xa5468f87f30302 0x199c328843705d2 0x10468781e90916 0x1f444008ad10fee) (w 0xd9435387f9139e 0x4ac25e41818d76 0x108438184570a76 0x7a4245804f000e))) (q (q (w 0x105a14ac0dd01de 0x167a1b2c3f700d2 0x103410344378452 0x2fc103c4bd1532) (w 0x33f4432440d8422 0x9a416586c312a2 0x1eac28781850772 0x154c0f482690e8e)) (q (w 0x9c179837506e2 0x1034001802d004a 0x1d34210872b0e66 0x1cfc4ec81e90cce) (w 0x10ec27588010e32 0x1fe43e884a3094a 0x9e24586510d4e 0xb4012873119c9)))) (q (q (q (w 0x2fc0958a1d0e06 0x116c29d84bd0b32 0x7a4333802708ae 0x1cfc52989d90c6e) (w 0x1fe43e884a51002 0x9e328848b0d4e 0x137a05fc72b19e9 0x2fc3a6845708a6)) (q (w 0x9c0028001009a 0x128c25284eb0876 0x1ffc39f87d10ef6 0x194435388010ff2) (w 0x27640f4848b0cce 0x24bc5658914804f 0x6162968040817f 0x694049809b00a9))) (q (q (w 0x4dc4508a050752 0x29a407987bd0a7a 0x216c4978947122a 0x1042928d0f030a) (w 0x32c4087801d0302 0x343c42d8995122a 0x14b402ac01d0302 0x6040208d0f004e)) (q (w 0x61402a402785ce 0x341c01387f70d4e 0x18240b8402785ce 0x10c20c40938d66) (w 0x26e22b8453097a 0x1a414880490979 0x26c3a6872b07ee 0x30941e3409b8002))))) (q (q (q (q (w 0x25446738a050782 0x1b0c48f89390be2 0x5f424d8211016e 0x26c2108cdb0a7a) (w 0x276468f877b0876 0x128c33381e90fee 0x1fe43e884a509d6 0x1ffc400873f0ca2)) (q (w 0x16ba05bc48b0d4e 0x9409584bd0b2e 0x1c0405b8003005a 0x10ec04d87430a7a) (w 0x1fdc4ec8d1f0ef6 0x128c27b866703d2 0x1fe43e884a509d6 0x1ffc400873f0ca2))) (q (q (w 0x30ea001c48b0d4e 0x69467d834500ae 0x25544fc83a9026a 0x248c434893d115a) (w 0x1b1c292853d0006 0x343c0208181004e 0x2452001c0410a72 0x7402a892f05ea)) (q (w 0x10429681810006 0x1cac39982068007 0x9fc25e40278172 0xac0f4848b143a) (w 0xf6404d874d004e 0x9e0f4848b0056 0x9a02ac0db1a39 0x253401340b79236)))) (q (q (q (w 0x9e06980b71a42 0xf1405484610141 0x59c2b1833d034a 0x242c52583a9026a) (w 0x245442689091126 0xbd460f804c8143 0x12c492894d00aa 0x127c27b80a11a42)) (q (w 0x199c32886c7004e 0x34c29281e90916 0x1fe43e888010e7e 0x1ffc3bd87f713b2) (w 0x14e429a853d0d4e 0x9c6928922804f 0x29a448a402781a6 0x343c013801d125e))) (q (q (w 0xc06981810082 0x1fb2001c0410a5a 0xcb409180278d6a 0x84409282f1097a) (w 0x26c1ef85390842 0x7a4333891b0097 0x2764400873f0ece 0x13ac3ff877b0fee)) (q (w 0x194425184a50876 0x1a9c3fc87d10916 0x49456740a186b2 0x9e17880270153) (w 0x7ac01383df0421 0x9413240b78916 0x43e5528211005a 0x10840878229016d))))))) (q (q (q (q (q (q (w 0x7a4245809b0e9a 0x24da05bc53913b2 0xb9c0e586a50ad2 0x347c4cc88a7129a) (w 0x28436380b710c2 0x200439f87670cce 0x13ac3ff877b0fee 0x128c252843b09ee)) (q (w 0x1fe43e8848b0ca2 0x17c429e83590d4e 0x2844df804a8143 0x128c25284eb0876) (w 0x7a424586670ca2 0x1f44400873f0ece 0x1dec3fb89d90ff2 0x12e1ac86a70ffe))) (q (q (w 0x85a050c0210835 0x17c414640b78c02 0x81e2f889fa82e3 0x5d210bc5f10fcd) (w 0x17c430c41758be2 0xa362f889f684ff 0x2562007c5f1001d 0x17c43f142f38be2)) (q (w 0xee62f88a3286eb 0x52170c5f105c1 0x17c400c40158be2 0xdee2f8837a8033) (w 0x3092206c5f11741 0x17c4629445b8be2 0x137e2f88a2088c3 0x8da04ac5f10129)))) (q (q (q (w 0x17c456642378be2 0x25340e5816a8a77 0x236c4308999114e 0x7ac1ec874c8aa7) (w 0x247c2a982b9004e 0x1d9c3fb81e90916 0x14e429a80d31002 0x1a9c025853d0d86)) (q (w 0x7ae328866706b2 0xbe4050c4350141 0x7a448d8d1d19b6 0x2ce409480b90d2a) (w 0x1fdc4ec8667097a 0x12c06987ff0ef6 0x14e429a8d0f0302 0x1f4424f84f70082))) (q (q (w 0xc1ac86a70ff2 0x1944245824b0d2a 0x336c05080f085f3 0x2860f4836500aa) (w 0x14e429a87ff0ef6 0x1a9c3fc87d1093e 0x154c328848b06b2 0x12c069853d0d8e)) (q (w 0x1040c086950006 0xa6a2b4c24b1a1e 0xe4c20d825504a2 0x10fc21a876f0e96) (w 0x1a64110839b0882 0x2ec55280a919b6 0x199c2a9856901b6 0x1d9c3fe87f703d2))))) (q (q (q (q (w 0x14f43ff877b1002 0x60402580d30d8e 0x127c29c85351a1e 0xd6435387f90fa2) (w 0x194424586950006 0x92c02082f9096a 0x28435880a88177 0x122c24f80bb1236)) (q (w 0x20043b386670ca2 0x1ffc3bd87f90fa2 0xc02583590d4e 0x14d434a8d0f0302) (w 0x2ee12580410a72 0x34c12ac5531a09 0x7a401580b90422 0x7ac25e81290676))) (q (q (w 0x2764333848b0176 0x12c1ac86a70fee 0x343c0c080030a7a 0x14e429a86950d8e) (w 0x95205dc24b0082 0x14d406986c70a7a 0x294c131810f0a72 0x1d9c0f487f713b2)) (q (w 0x12c05d82290cce 0x1cfc68780410302 0xc1ac86a71002 0x60419d824b0d2a) (w 0x154c48d410f8496 0x127c5e680f100aa 0x8a45528263021e 0x1b1c06985390176)))) (q (q (q (w 0x1944245804b0a7a 0x7a40c080410cce 0x200439f87671a1e 0x294c4ec87f90fa2) (w 0xc1ac86a70fee 0x104296824b0d2a 0xbbc1b940bb8496 0x43e125818481e3)) (q (w 0x2e60f480b91439 0x61612586bb0005 0x1e0c108826d004d 0x14d429c809b0842) (w 0x194424586bb137e 0x343c0f481810cce 0x1d9c05d824b0082 0x1fdc4ec88010e7e))) (q (q (w 0xd6435387ff0ef6 0xae1ec802b030a 0x60466d80db0141 0x1ffc3bd8d0f03d2) (w 0x1fe43e8849f09ca 0x104328848b0d4e 0xb8404a409b8496 0x5cc01a82a3010e)) (q (w 0x97c63981970642 0x10cc285888b1246 0x255445689f90136 0x60468786bb10d2) (w 0x43c06980bb0496 0x1f44015849f09ee 0x6141ac86a70ff2 0x10429c86510916)))))) (q (q (q (q (q (w 0x92c020853d0496 0x14343918884806b 0x246c68f89bf05ce 0xac24f803510c2) (w 0x1a9c3fc87f70fa2 0x1944245818506b2 0x92c0c08d0f0cce 0x744422402b8176)) (q (w 0x21fa01aca0510b6 0x2a6204ac1d303ba 0xa4403081670222 0x2f3413186d50e4e) (w 0x1cfc4ec8a53154a 0x1a9c40087f70ece 0x14f44fc83590452 0x43c35d800310d2))) (q (q (w 0x199c24580d30056 0x343c0f481810082 0x1efa015c0bb0496 0x12c001409b801e) (w 0x343c015852d0d76 0x1b1c12581810082 0xce41bd818e8007 0x348448a402b8642)) (q (w 0x14f4502404b9342 0x5ce1ee80028177 0x86414180bb1381 0x245402580390516) (w 0x24bc05f885b119e 0x343c00e810f128e 0x15bc12581810082 0x127a05dc6bb0006)))) (q (q (q (w 0x1a9c3fc87d102e6 0x2ee328848b0176 0x1b4a0c2c25f05e5 0xbbc19481f9073a) (w 0x4a43f98227009a 0x1fe43e88aba831f 0xc24580bb0b8e 0x15bc68a8ac48177)) (q (w 0x6942c782c283d7 0x4d41d48ce319f6 0x29ac434893d115a 0x2bf44494219806a) (w 0x86601a82191212 0x1a9c3fc87d11731 0x24944a382f51956 0x14f40f582191216))) (q (q (w 0x343c328848b0a5a 0x92c02085250302 0x13dc35d80030ade 0x15425241eb8176) (w 0x12940c780548433 0x2574445850b1a2a 0x199c328848b10d2 0x13dc35d856f03d2)) (q (w 0x1cfc3b383590176 0x27643fc87d11002 0xc0f585c70fee 0x92c68780410a72) (w 0x13dc001856f14d6 0x2ed20c7c24b0176 0x1545528cdb04a2 0xd9420d891d0142))))) (q (q (q (q (w 0x24542b1846d158a 0x199c3288035031e 0x149468781e90302 0x139427b86bb0ade) (w 0x20043b383590176 0x1dec3fc89cf0fa2 0xc0f585c70ffe 0x10429c853d021e)) (q (w 0x34c5eb40558496 0x242c4aa8173094a 0x1fe43e889cf00aa 0x2ec27b81eb0b8e) (w 0x92c0c086510916 0x271202ac6bb0006 0x1b1c02a40a185aa 0x1fe44e78cf080ab))) (q (q (w 0x14b44cc8cab0d4e 0x92c020800300aa 0x71444340038ca2 0x71440e404192a2) (w 0x30a02ac1c3039a 0x293c64940bb82d2 0x242c42880c381ce 0xd3c3f9410f8ca2)) (q (w 0x114c209416985d2 0x27fc54c417388ae 0x21fc0e8886a8303 0x5404d418f9a02) (w 0x3b404a409b8032 0x643c241c39496 0x72450d41eb801e 0x32043498cbc84ab)))) (q (q (q (w 0xb6c5a684df0772 0xe8c26f4263878e 0x323a136c3c70782 0x11c25e429b8dce) (w 0xa8e2ea8c6e808f 0xb0e1c183890e91 0xbe642d80e71229 0x15e21acc3f70979)) (q (w 0x39c48f43738ace 0x3b4426437b90ca 0x21721c1cabd1086 0xd621c9c91701ce) (w 0xc3443f43598252 0x205453d41c18382 0x5c006889a861b 0x11062fa857a887f))) (q (q (w 0x225222bc11b1935 0x6a4652455383a2 0x15a633383670236 0x5c22cbc20f1595) (w 0x9b21d6c3af075a 0x205425243af83b2 0x171e3238a628b5f 0x2e2061c6510185)) (q (w 0xd6c3e140b981de 0x5400d45f18242 0x213a00dc00f0032 0xae410c46199696) (w 0x13fc328848b07e2 0x2ee17680ba8433 0x222324c2df077d 0x22601f85ff0c02))))))))) (q (q (q (q (q (q (q (q (w 0x5c20f5c01503d5 0xbd44ab46b38746 0x1ade00180b08d6b 0xc6a2bbc5f30aed) (w 0x154c49745c78b8e 0x1b4e534892e8aa7 0x69236fc1ed1595 0x17cc59046e9872e)) (q (w 0x1a94351856709ee 0x1c060e8826c8df3 0xf1c381c2df040d 0x77468b47218e42) (w 0x1ace1d386b28e47 0x98a391c7231a45 0x345c53f873184be 0x1ade52c86b70e46))) (q (q (w 0x1c8e3cc87d116ad 0x8ca35bc6b70675 0x8420b4735856a 0x30423a3c3df094a) (w 0x394108476b87be 0x10c20b476f81ae 0x1fdc4ec83f7097a 0x1d1a3c2c7ff0ef6)) (q (w 0x1ffc3bd87f90fa2 0x78e1aa81e28e8f 0x19fc3fa85ed15f1 0x1ade36386b68f4f) (w 0x18dc5c3838d0625 0x1e545688a430af6 0x1eae2528791163e 0x1eb64a588d70e01)))) (q (q (q (w 0x1e4c32386a51749 0x1b1c3d6823d12ae 0x12405c47bf826a 0x294c3ed84a50b3e) (w 0x104c3bb87750fa2 0x1efc2b183f508da 0x1ab4454899d0396 0x1944245814b0d86)) (q (w 0x14b429286b70cce 0x219205cc4f70a7a 0x324c43247bf81ce 0x1efc25287d10ff2) (w 0x199c328848b0d86 0x1c8449247dd8d6e 0x225449781cb0d8e 0x1f7405c87e39172))) (q (q (w 0x254205cc53d0a5a 0x1f9e11e87dd8f26 0x1f9a3f9c3f50f5a 0x1f723f3c1350d86) (w 0x1f9c3d6859f043e 0x22a44ce81350fe6 0x1b0c29e852d0cce 0x1c0442247dd8d5a)) (q (w 0x1f74087884910b6 0x30c29e852d0606 0x1a9c1b0878b14a6 0x127c3e887f90d6e) (w 0x199c328848b0172 0x24940e58720821f 0x22e444a892f109e 0x1fe43538361021e))))) (q (q (q (q (w 0x2e4061849f0fa2 0x1adc33386510916 0x59a05cc53d0a5a 0x43e06980ed0382) (w 0x21141b0c70110a1 0x1840b347dd9092 0x1e1414a84350836 0x1dec252849f01a6)) (q (w 0x1fdc3ff87d113b2 0x1a9c09a81cb0ff2 0x348c47688f91122 0x122c05c8d0f00fe) (w 0x1adc00186670ca2 0x2e629a853d0a5a 0x1b0c470870112a1 0x1b0c45441358d8e))) (q (q (w 0x295c09a853d052b 0x14f429687e30a5a 0xd864248360826b 0x94016876d162d) (w 0x19441b38d0919a2 0x108424e86b70cce 0xf2429c85350876 0x1f444008ad1156a)) (q (w 0x324c3fb89d90ff2 0x216a353c6b70cce 0x336c36386a70fba 0x14d429e852d0876) (w 0x4d405c83c90a72 0x1b1c1b0476d8d76 0x14f4422852d10b6 0x199c35b876d0186)))) (q (q (q (w 0x33a21b0c1350916 0x213c06186a70876 0x199c245813506c2 0x14e429a852d0d6e) (w 0x23ba05cc0b90792 0x1b1c47681cb15fa 0x2e469188f91122 0x2e6001852d0a7a)) (q (w 0x30e1fa8149096d 0xe0c42483af10a1 0x9b209ac30301ce 0x1b0c13d81dd11c2) (w 0xd860d9882a8397 0x4c0f78793087d 0x1a9e38088a8887f 0x2544432811b087e))) (q (q (w 0xd9c432443f8222 0x1b1c361843f0f86 0x345c05c86b70396 0xa5c10240b99736) (w 0xc05c80b08397 0x1dac10881e28163 0x108205cc3df07ba 0x1d1c2098211086a)) (q (w 0x5a43ff877b0ed6 0x14e429a83230982 0xcb425a80a90916 0x199c174834f0d62) (w 0x2c44e988010ece 0x127a0f1c6b70ca2 0x1ac405481e30ed6 0xd3c33385350a72)))))) (q (q (q (q (q (w 0xc8c260848b02d2 0x20043b387f90fa2 0x2c435b865113a6 0x2a4439a86b883c7) (w 0x10d466d868d0dc6 0x9ec08780610836 0x3bc24e86d90e5a 0x1dec40780030cce)) (q (w 0x2f7408886bb0ffe 0x1f4410c81c107ea 0x1fdc4ec8aa90ff2 0x1f0c092848b02d2) (w 0xc8c260834f03c6 0x20043b3882d0d8a 0x2c435b865113a6 0xfd405c84a510ca))) (q (q (w 0x5a4174866717ba 0x1f4419184c10916 0x2aa42f886c30ff2 0x19444e987f713b2) (w 0xd3c0f187c3024a 0x128a001c0b10d6e 0x2aa4001849f077a 0x1fdc3e889d903c6)) (q (w 0x274c0b484c10ff2 0x1adc058832305d2 0x341c33386510916 0x2c60e9826c8007) (w 0x5a60f68a871169 0x70654c8a0d12d1 0x78e44480e110cd 0x19c44fe8a0d1531)))) (q (q (q (w 0x216a10cc91910de 0x211221fc87f01c2 0x336a24ec86b01c2 0x1dac25245f18876) (w 0x1b162b38a0a8d6f 0x2bb235bc7d10d6d 0x34c521420b8416 0x1cd618c831b03ea)) (q (w 0x105a3a3cb730949 0x315c332476d80c2 0x1f0e2a388048f0b 0x2aea3eec4430ac5) (w 0x34220c0c48b0302 0x1d943e8870d152e 0xf3c66947e38ec2 0xcb41738318879f))) (q (q (w 0x1fce30081708fcf 0x2bda40ac1dd04c5 0x1874209482b87ea 0x10bc5208b56905b) (w 0x84656442f8cb6 0x2aa420b8abb02e6 0x1f244ec877b148e 0x15e409281290f82)) (q (w 0x159c1fa8b41090e 0x861ee865b0916 0x2714432868b0665 0x199443441738cda) (w 0x1f543c48a970d16 0x19b40b9836b0f9e 0xdac43241738ace 0x1e2c4ec8a530cca))))) (q (q (q (q (w 0x122c1ee83f5094a 0x2b940b143338cb6 0x1022420c79100e6 0x8442f44098cb6) (w 0x226e64887a08043 0x10ba459c121090d 0x2b94660442f81a6 0x12943c5879114a6)) (q (w 0xfd449c842f0812 0x32bc49986710ace 0x22de1ee865b0916 0x34c07085c71101) (w 0x161c01d83509193 0x190418e83518b12 0x8bc18345878c7e 0x8240b8495987fa))) (q (q (w 0x257618d832105ee 0x127a46cc8d90d49 0x189a4b1c65b12c6 0x5224e4c7050dda) (w 0x52633a835907ee 0x1daa1accbe702ad 0x205c4fa49f78a72 0x12dc3ce8a970fa6)) (q (w 0x183e1fd85390c1e 0x27e64e388150f35 0x27e44fdc00316bd 0xc4728867133e) (w 0x27fe26e899c93f3 0xf7439a4a058d7a 0x286e32d8a0d8ace 0xdfc17a85d910ba)))) (q (q (q (w 0x2d8a50ec84f10be 0x5841364a21940a 0x137446789470096 0x249440a893c8097) (w 0x1b2c02588b9125e 0x32bc5108a1d13fe 0x2e2a025c9f90916 0x17bc3528109018a)) (q (w 0x296a4fcc2f514d2 0xebc4fc4a1d8006 0x28744a949f98bf2 0x23940a5849b13f2) (w 0x15da519c003138e 0x26cc3518b1f0ace 0x128c35a8b8b0f22 0x824084865b018a))) (q (q (w 0x2b2c2f789ab03ea 0x239424d859714d2 0x254a2bbc1e305ea 0x146c2bb45978d96) (w 0x27ec4e38a3309ee 0xc245893b133e 0x28344d445778296 0x1af435ac2f51362)) (q (w 0x176432b8caf0916 0x28365a3857706fe 0x1b2c4d88a1b1351 0x176417a8caf0916) (w 0x294c4fe4a1b86fe 0x1024252861b0f16 0xfd4338856701c2 0x122c4da82531116))))))) (q (q (q (q (q (q (w 0x196c4d4461b8cb6 0x196c39a46b58d6a 0x2a9c4a58a150ace 0x176417a824b075e) (w 0xdac07085ae8e6b 0x2a9c4a5887707ea 0x27e22d7c65b0916 0x16bc4fcc2630ac2)) (q (w 0x126c25884e10c36 0x27e44d645af8296 0x1ad439a85af142a 0x32bc12580030916) (w 0x12c41bf84e10bb2 0x286c36f814b0936 0x83c2c386868b5f 0x22dc498861b8bb2))) (q (q (w 0x15dc50685af127a 0x270a025c49b0096 0x16be00185778d92 0xdfc2ec86c90d69) (w 0x1ad62d78caf0916 0x1ad439ac6c91271 0x2b40a8404b8096 0x4840f1883f00e6)) (q (w 0x69c50081d903be 0x254c40a826310ce 0x19d44fd89c7143a 0xc4cf88e50096) (w 0x196c1ee8b56815b 0xc2bb80ac8d6b 0x22de36589c4815b 0x13745ad49f98d82)))) (q (q (q (w 0x122c35a49fb815a 0x283430d89a8941b 0x48454c87990fa2 0x1b2c4fd89b110ca) (w 0x27e4657848b0936 0x20aa4fcc04b015a 0x6ac4da482b836a 0x283654f89ac93f7)) (q (w 0x267250dc4dd0159 0x292e4d08a338d7a 0x22cc0104a4d9436 0x34c173831d03ea) (w 0x122c32d833302e6 0x28341fa83230982 0x32bc24d89fb0c36 0x86526804b015a))) (q (q (w 0x186c4ca830d0d69 0x32bc4cb848b0936 0xc364cb899d0c12 0x32bc02586751436) (w 0x5fa35ac0ad0042 0x220c452853d073e 0x98c0d381d903a2 0x268c4a588d70242)) (q (w 0xcca0bfc67510be 0x10be24583dd085e 0x1f6c41a87051895 0x182409081a703be) (w 0x234c42e88c904c6 0xfd421789491352 0x32bc24d861b02fe 0x10be1078cc284c7))))) (q (q (q (q (w 0x32bc33a82630619 0x27e4056804b0d6a 0x1cc5ba40218042 0x98e60680208097) (w 0x25c432d83dd0e45 0x126c30d89b11352 0x1b242968caf0916 0x86056802104c6)) (q (w 0x327419640ad963a 0x1e843ce87670fa6 0x247a131c6751532 0x1c04449430d8d96) (w 0x2134090811b1212 0x122c45f84dd0432 0x24846578917116a 0x1b2448a42198006))) (q (q (w 0x247c186890b0432 0x144428c809a8433 0xf0430082068137 0x1c8e0e886b58d46) (w 0x224c29e839f13e9 0x2a5c3e988170e46 0x21bc42686650f3a 0x22fc364891509ba)) (q (w 0x32bc34389190c7a 0xdfc48486cb1216 0x2b448f82190bb2 0x122c0108921116a) (w 0x1f4445740218006 0x122c54c84870f32 0x2b62b383dd0cbe 0x1e2425283050af1)))) (q (q (q (w 0x86632f87d1139e 0x12da182c06702a9 0x3344210486f87de 0xc0c26e8392915f) (w 0x22ce1fb8b6a8727 0x27643868a471a11 0x8da4fcc7530eb6 0x18fc2c44237875a)) (q (w 0x286e3aa8152941b 0xfdc0a4804515f5 0x293610f832e8293 0x18241fa87db1881) (w 0x29663b38c1c949f 0x265a543c5710949 0x1a5c2ba4aa596fe 0x159c1ee80ad0302))) (q (q (w 0x2a643cc89cf0cbe 0x197c6384aa78916 0x2a8c23e8a129553 0x74c0ed8889107e) (w 0x1afc4cf4a13834e 0x2b3e0018b60959b 0x39c32f89f90ff5 0x1e52576c1210cea)) (q (w 0x17641bf4ab7956e 0x2ae36080aa95f3 0x2c5e33886751265 0x282c58ec061021d) (w 0x20b42044b218812 0x19c42b383f514f6 0x294c5728caf136a 0x94c252878b0f22)))))) (q (q (q (q (q (w 0x20b62458af9135a 0x2d2e05588b712a9 0x9b25abc5d90d0d 0x265c42f88d703ba) (w 0x210c253886496b3 0x137442483af0706 0x2dd61ee85670606 0x2e66467809504d9)) (q (w 0x2e6407684a71339 0x159c1ee8b7510b6 0x129c6578b58894f 0x27ee65789fa894f) (w 0xba41fa848b02e5 0x129c32f84dd109e 0x197c590417393f6 0x17d44ce4b2187ba))) (q (q (w 0x216c49781271642 0xfd4553811102e6 0x159c33884a70916 0x2b3c5a5802113f6) (w 0x129e2eb89b082e7 0x220a0b9c6bf02e5 0x27ee65788d7075e 0x17d455587931151)) (q (w 0x1994088811b043e 0xfd455389690812 0x27642b786710ace 0xf74252878b14a6) (w 0x1e4e073865f0916 0x2d2c3c98caf0355 0x5ce0108173159e 0x292a058c0b11101)))) (q (q (q (w 0x1e4e5678b6309ba 0x2c649888d30161 0xf023c9c6bf0f25 0xe5c1cf8aa7831e) (w 0x1f8c576832d0722 0x2d1c1748121069a 0x2d2c32f8a9f15f2 0x1e4c0738173159e)) (q (w 0xf020b9c66d0042 0x2a7e1cb8793834e 0x26d20b9c6bf02e5 0x1b244e24aab995e) (w 0x13745a3c9a11643 0x2d660b98acf10d2 0x1dca416c82d1389 0x20b449e8c1d153e))) (q (q (w 0x197c3ca8767156a 0x27e4571477381ce 0xba4090834d03ea 0x2be4343893d141a) (w 0x12941eb82530bb2 0x2d2c32f848b0ee6 0x39c3368173159e 0x13820b9c02116b2)) (q (w 0x2daa3b9c4b10936 0x8121fdc3fd07f6 0xe2618783110712 0x12f2416c4f90571) (w 0x2a6c25284a30106 0x1d9451b87d1152e 0x197c245832d0ec2 0x208c4e5408385d2))))) (q (q (q (q (w 0x2a6e65f82049047 0x1c1c3cc804702a9 0x1fd44d94047823e 0x1bc45747f587de) (w 0x2b94209841708f2 0x122c3b584a50f22 0x14f44554479822a 0x290c31b8312915f)) (q (w 0x14644024acf8cbe 0x1c844574b4b8a22 0x219c472895303ba 0xc4cf8a1d115f) (w 0x269c4444b598a5a 0x7745b1c0d301da 0x272c3cc87d119be 0x122c50e89530cda))) (q (q (w 0x219c0b980210cbe 0xc4cf8b590ade 0x22ac093893a96b3 0x254c0ee872104da) (w 0x23944cf8b59143a 0x16be2d7800310ce 0x20a0e4c1c90e41 0xd2433a85350732)) (q (w 0xd2607688888107 0x29b45acc2db0771 0x60e0c1819a96eb 0x26cc30483fb13e9) (w 0xc4c0fa802d0546 0x13fc1eb89c30306 0x2ec62c84a50876 0x122c5ba888901da)))) (q (q (q (w 0x16bc4d5896f0cbe 0x16cc1cf802105d2 0x1e643e887a115a2 0x2a5c40b879d0fa6) (w 0x9b449d81271396 0x77433687211156 0x22bc4a988e510ce 0xc0b9899f143a)) (q (w 0x146c1a48c588337 0x24ec093819b09ee 0x77439088ab04da 0x267c50e8953115e) (w 0x23940b980210cbe 0xc2bb800310ce 0x19b429e81ae8337 0x1e8456887fa835f))) (q (q (w 0x2d144e58823076e 0xba433a835f01ce 0x1a4435243498242 0xa0614b8280876f) (w 0x20a0cdc4e30335 0x1a343b543fb8242 0x1c8623e84188b5f 0x265a4ffc9ff10c9)) (q (w 0x2e666578a1d89ba 0x39c5d0c9ff0335 0x32bc42f4ba58042 0x2e963658ba4976b) (w 0x2f36253837f1265 0x24e25d2c6cd1749 0x66c253c4a706fe 0x12940da85f097af)))))))) (q (q (q (q (q (q (w 0x2ad43e881530ada 0x2a6402e87a10f32 0x2f761af865f0916 0x323c31b85670711) (w 0x1bc370872b0e66 0x2b445298ae5082e 0x12943ca878b0f22 0x47c1af865f0ed6)) (q (w 0x2f5c1fa8bdd022a 0x1a54010824b0916 0x5cc4b58ba50cda 0xfec5d085350a72) (w 0x2e9434a80211742 0xd520b9c17312d6 0x320c1ef83dd0422 0x129a1afc65f1552))) (q (q (w 0x2be44d443898692 0x12941ee893907f7 0xfd425b87990fa2 0x5cc5d083490712) (w 0x66c010865f0916 0x5ce3668ba50cda 0x5ca1c4cb991769 0x273c4b141738d96)) (q (w 0x2b43cc86890fa2 0xf74338848b1532 0x1a244b140ad8ace 0x8663e889cf0432) (w 0x25a44fe860d0461 0x159c05682190f9e 0xfd4338848b07ba 0xe4c4ca40ef81de)))) (q (q (q (w 0x18744fe423195f2 0x8643bb87cf15b6 0xe4e1ee85670812 0x1b843e787330535) (w 0x80c10c8115023e 0x2d041ee8567015a 0x19c4073865f0916 0x1db40b3429b87ea)) (q (w 0x2b410c81110eee 0xfd4245856707ba 0x183626e892e894f 0x3be12580ef0462) (w 0x8c65ab84dd1329 0xe4c118867b0c19 0x27fc0f4848b01de 0x3be1c483f50cda))) (q (q (w 0x2be409a839310b9 0xfd4077884f10b6 0x122c4ff83890cda 0x2c6058894881df) (w 0x4d62b383dd0431 0x4d40588af90e69 0xfd44b88b1b0f32 0x2c6336852d0916)) (q (w 0x32bc05886c91799 0x1544258849b09c2 0x127a058c02101de 0x165428087890b5e) (w 0x8bc4fa860f009e 0x19d432f87c5073e 0x1e643e8852d05d2 0x2a5c40b879d0fa6))))) (q (q (q (q (w 0x3741fa848b1512 0x8660e4895081df 0x1c6c27b8b7512a1 0x864454812701de) (w 0x238429681e90cbe 0x2c401086750d92 0x8458d86c9110e 0x1b244d840ef87ea)) (q (w 0x28b465780ef0433 0x8c610383c081df 0x1e6427f80bb0d6d 0x1744ac860f0f42) (w 0xe4e093839f0266 0x2d5c31e8723108a 0x210c1c1833310ba 0x8432f83030916))) (q (q (w 0xfd4424867503d2 0x137a2caccaf10be 0x76453183c70d26 0x214442d85950c1f) (w 0x165605880ef1092 0x72407683931141 0x122c26e88cf10fe 0x19d40f480210cbe)) (q (w 0x13744a3439387ea 0x3bc2ca83930c3b 0x1f9431243938162 0x1824351879d0be6) (w 0x2674349813308fe 0x183c26f88a11066 0xb8c16583f50392 0x1374467413394da)))) (q (q (q (w 0x3bc1c9861d0266 0x3bc5cc85950162 0x17645cf40b18b2a 0x1840fa82750782) (w 0xcbc0aa894f043e 0x1d9c55a8ad10fa2 0x69c3d08799072e 0x122c52284bb1046)) (q (w 0xd3409082e901ce 0x4ce38183c081df 0x12c40a5855109c1 0x12a438d42758936) (w 0xe4e33a80e70cbe 0x4ce0e88133078d 0x1f8c57b8a9f1839 0x19d4073865f07ea))) (q (q (w 0x12a6010834d0242 0x252427b8a6516ad 0x197c254833314a2 0x8405880e70296) (w 0x4cc29e88a48667 0xccc4a5899711ae 0x2c413a867501de 0x228a077ccaf0042)) (q (w 0x234a13ac89515f2 0x30b2199c8b915f2 0x137c4d483bf0c12 0x1a9431e869316ae) (w 0x205c25184f70666 0x2a5c3e881350fa6 0x122c25b87990f3a 0xfd433680e70cbe)))))) (q (q (q (q (q (w 0x226414d82748953 0xa6c19942758496 0x9d4099824b1182 0x3bc27084a90a7a) (w 0x12c4058814b0042 0xa6c50a42758936 0x9d4492893f06fe 0x84077824b0d06)) (q (w 0xf7402542758162 0x229456a88370236 0x1eb44fd837f081a 0x122c4a588d71266) (w 0x12c40a584e1195e 0x197c07782750936 0xf92025c0210162 0x2abc25d40b183f6))) (q (q (w 0x10dc3578c5e81df 0x1d9c3e989030696 0x1b2454487a10f3a 0x9d61fa866d0916) (w 0xa6e42584dd11f1 0x276452985fd096d 0xcce1a5866d0dda 0xaec1dc82b7119d)) (q (w 0x128c27b83c70782 0x79c13342b78cbe 0x43c26e806110fe 0xaec1dc410f81da) (w 0x146c55c81e78782 0x212417c88451086 0x1e2c15b80ed021e 0x44401a83330e6e)))) (q (q (q (w 0x8a41a58afb0f8a 0x122c1fa82750536 0x43e17483030096 0x197c0fe83dd147d) (w 0x265c627899484eb 0x2174627885e856f 0x122c13a82b709ba 0xcce14d834b05d2)) (q (w 0x27bc13481111639 0x1e543b3873f065a 0xb2c27b8397093e 0xf7453688c50782) (w 0xadc43f856f03fa 0xc0c24581c309ba 0x34c1a582e90cbe 0x174c46243e581da))) (q (q (w 0x217c0ec851b1506 0x34c1f282f90706 0xcce181829b0666 0x1a344ec82b91511) (w 0xc3c554835f0ea6 0xd7e336865f0916 0x2a24251882d0949 0x1d4c3ad89d9148e)) (q (w 0x3c405843e58916 0xd2c3ca878b0ece 0x18ec54b84b681e3 0xe5427c868f0572) (w 0x3c455184a3094a 0x84436a83550ed2 0xf94188829703f6 0x197c092812906be))))) (w 0xd2c13a852d0cda 0x78c48b05d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(14,15099961385),(16,6235476935654773530676),(19,562197980131838572073769046041090108874771),(20,89464347826477860678443013),(21,68915892976490217114673300),(23,515044718053547161499015979150),(24,1044931881915957381),(26,869283245211238424),(30,71335183677961896250147013),(32,725166958697775132),(35,1030001779207217815059635011591),(37,626472921746150365419855847488),(38,56830500705233119013845760232084766727),(39,15089819494550180372486),(40,1130533264211607716),(41,83572548050968),(42,725166955476254736),(46,35062649212482430412439572),(47,61150491679155904760929236365452058632),(50,465555461777269710961424467821238409175047),(63,11274756136),(65,1382790497985136106442319331859669843305480212),(66,954848893111279751),(68,42041642864809811335573355605408153733),(71,673463561658670725436381659143),(72,9076870068535266418886),(73,68629589668065069503092998497706328114),(74,869283249036984348),(77,9335065932723052249140),(79,3434472669205577010997255577311419462680887300),(80,1134975280180764713),(81,9076798001593970114583),(84,93696104843582412694151187),(85,1572989),(86,626429095750196590038491766806),(87,37222603058978762911321896711393214600),(88,421967748591690496642458695917587398803462),(91,76473302878739515617616004),(92,38091702324812003203724737907374208594411541118982),(93,1072080858955935917306779172883),(95,1008896482927362100),(96,102762974726246477106176019),(97,292185285143112390618135429128),(101,981886983952621719),(102,31133418915270957560225817),(103,100067639189659),(119,2393557092255444856395548661694486),(120,11327819767661344097076949318646738398339857047572),(133,954862087519273109),(135,2821383220921352673365621614798787371663269912),(145,262473515126851682402793218114),(150,212945636025492529259076435972),(151,15235195044),(153,1013416030373167263),(154,8458391238049774034530287644983349),(157,9150553421901131186296),(160,56494542842846765292210624021519187972),(164,2109586025132097691784088219992071),(166,1693419987324543001),(177,12101573076290526912520),(178,8265100717857529208985),(180,100616253898804),(181,9334921795541790883988),(184,102266259734690),(185,6235476935654773530689),(186,68009604521225754697244822),(187,9224227823600260079763),(191,2821357365279252961006955615188735307060609079),(192,3800484193329906098198),(193,708130115659372115451963482134),(194,9335079428127093751968),(199,869283245211238428),(204,93089686439286747905204244),(205,9150346227178059522133),(209,1044961022799618212),(213,15436062822),(215,26297272815875479358873620),(224,3800484190580791099414),(225,477899262766580139683649945621),(227,37887561966790434609303714521077227668),(228,869287647687991449),(229,10773348932546904498180),(231,1121500773102297223),(234,16980344941),(241,9150287705672744869909),(242,8781695141208258961583),(243,9335043399329806303392),(244,548888),(245,981897982156013608),(258,10773348923201055662084),(259,869299742987010207),(261,9335097462319832473769),(262,14610330271413866733609),(264,1842008532686258180),(267,1040435979809554582),(268,15435874401),(269,123708011692191),(270,1026919682631049348),(280,869289296955441311),(281,10847144907794660253702),(282,10847144912193109417990),(283,75262384554053699334561942),(287,34155954825252358869819417),(291,609136625549358428175966994566),(292,1035923583082487942),(294,93089354384380423227908116),(295,1121522766152777752),(297,1135032458745126981),(298,869283249036443676),(299,16912769137),(300,4990002658265853808802149428289682),(301,17282012679044234912215606724978196488),(302,10201079832),(303,1482915),(304,13429788191944442880044),(305,2231322579062905063606161433354262),(310,869295344739172512),(314,250089580634831885207498727444),(316,1044931881915940873),(317,1572985),(319,105015844151461),(320,307041168638452088749129244700),(324,981897982155816976),(325,125356876406952),(326,106113745019025),(327,869295345141809302),(328,49187358565167906968323662714765377540),(329,8302030215556687446044),(330,10604191774),(333,1121488672634765336),(335,9076843046387409543207),(337,1040457421158686884),(343,1026899886588960809),(344,1139532208941039644),(347,1121519459363487840),(348,262470492369558261266127536146),(352,1107986125795221654),(353,14905446628856040955950),(360,732891939054790170753278222344),(364,277330607695589446404865884176),(368,869296994543485073),(377,76472970675217152016138400),(380,8264952076524132671509),(384,837769598330101906),(386,10330428896601853558791),(387,2109625640725028670359478737354774),(388,102762089250996398223433765),(389,11363464596172608667668),(390,12080128052),(394,41211057931422660685249863994376003623),(395,12101532530699741241361),(402,9335083949869669654692),(404,11437260579666835849238),(408,6715326459403781218327),(409,189339822864777403606095628136664128495287121637449752),(412,125355601207437),(413,12080586804),(414,104465886920854),(418,1107989974220185750),(420,28412966877254317213392921),(424,8560320698774942154901),(426,224307217989731),(428,257515709196760802960007675912),(430,92363339276341),(432,7084198277837396090905),(434,12101532534548031938567),(437,1612350795918647366),(438,108313439240333),(441,107598678058758090038738980),(442,869295344269394065),(443,1270082716897075218),(444,7221379653189542463486212480466964),(445,810731503327289365),(447,16712007863),(448,12282404885),(449,810733705034899477),(452,1121489222793691160),(457,5132068628156482184644923658280982),(470,860288145685758111),(471,8301904128514037399709),(472,107598678058756990325923876),(475,16980345051),(476,1139531663883485346),(478,37726326915479277169937669319542022628786078654470),(487,30831298194869440427122694),(488,887298196832829572),(489,896305396087570564),(490,5132058759699407531524040141357188),(499,8560320698775009263749),(500,125358554316997),(501,116561924366468),(502,125358017388676),(509,1121496923871510628),(514,117661570228358),(515,126457663250566),(516,267426484283635822124312592404),(518,1013416031312691345),(522,14362320982),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,986377388634980484),(535,135805055443113),(536,119860593524899),(539,886400735498763035595321565225),(543,8264843990133075779605),(544,881451091183207301929778053156),(546,16980222149),(547,9335115473968623616156),(549,1139536064882827429),(554,108203214755541699263078479),(555,84628017358723585962909721),(556,135252682399907),(557,869299743725363377),(560,869296993536811153),(563,626464157919780220700839903382),(572,86811828281751703562154932700214952472552721965285382),(578,15034097808),(579,3800484190580992409622),(588,1013431976714698785),(590,5829873772402676318229),(592,1531274456545656852),(595,344392342987480558619876291612639660515381),(598,84626873538978432130621448),(604,1540282755446259734),(607,232759024105024499357919133704),(608,1491011),(615,136894969708568),(623,869296994543542434),(625,136345281011737),(627,93089354384378223936118804),(628,12986944727088527310875),(629,12544308439912179998740),(631,3449173),(632,126941712488478997090025498),(633,1008928926910234782),(634,9335052421375286984858),(640,123314344747336099095494722),(649,8458527408431780868292013197697044),(659,119687567288493311217205314),(660,14610298741271156064322),(667,103367511418527590241263641),(669,1040433780048076967),(671,1139534415481462938),(678,1008928925903593630),(681,7121262956101197283358),(692,2454458795566247611678402633998356),(694,186922681524277),(699,16643981409),(702,16040706222),(704,1049447026616762533),(705,76473007712838082515738772),(707,9113736533434378395812),(715,136352327729265),(726,15385147564608570695757),(727,304565289334721146537453436934),(729,3547423),(732,13208377720165559099433),(735,1026913082138239016),(739,1139534412930850964),(742,12953321521),(757,130307430383788),(758,16040648878),(759,12148162693),(760,2515281263158786803703399991230492),(763,13134590744420476936269),(764,100617462063273),(765,13429788193594314162220),(770,1121500773102297238),(773,13208400243661388660815),(774,1121496373041823798),(775,9335065917327406284957),(778,13503521126143398363182),(780,6715317487940734992405),(781,1121522215525195945),(782,1121501870599962688),(787,11437508280944943357974),(797,129359564235807841105625138),(804,106115624181929),(818,12617964804669589348377),(844,37729560787594175271162140981191099420358994108438),(851,68009198620786994378047518),(857,869299743725289634),(858,76473782494092578488844447),(866,287234733948724512387555164168),(873,1008905832266203190),(874,1751936540138848260),(875,16926990787607296603267080),(876,1769950938648330244),(877,1787965337157812228),(878,15347943288499343622152),(879,12282405027),(880,1823994134176776196),(881,12953321535),(882,107598678076773038304157764),(883,108203214755541699262603271),(884,8191075032088662097983),(885,31133308234806516242522134),(886,3383607),(887,9150409318807683252344),(888,124825944559043676800860182),(891,3481873),(892,42041906256332402384191278710606037012),(893,1328620168083259436),(894,846850122625723134857041076232),(895,3186967),(896,8301904128514037399711),(900,1062976521021980836),(902,3514649),(903,614092617205122999913261350983),(908,3547421),(909,292188911588520833979833827348),(911,12544348966810663952413),(912,12101532540045724098568),(913,76473782494110172755280031),(916,3252517),(919,3252519),(920,9335065917328211648672),(922,12214607926),(925,257515709270439689015296950280),(927,3547433),(928,14352044320389790793794),(929,14499618272979467206722),(930,1783483730447679532),(931,2352969988615760595333861085446152),(932,1819512527466643500),(933,1842030525603495980),(934,14942340130748496445506),(935,9224493560170953719986),(936,124826092304153396034289690),(938,2531609),(939,3449141),(942,943342954769967026144683524116),(943,2548009),(947,3547447),(949,262470492295739758674184388614),(951,15089819494548301324294),(952,107598382910851808959569961),(953,123155503571029),(956,126033652947595385855451156),(957,3514697),(959,12101519022650443505689),(960,307042076661112988414421516332),(961,14610298737421724516418),(962,19608222563471558884526942178773352473),(963,106113543307280),(964,126035018231867610875183154),(966,1544791852162007048),(967,19275672131039408277628379748389519372),(969,12953567265),(971,1108016912255041711),(973,16644571256),(975,9076667379610442653856),(977,130568490055422470280331314),(978,1026940575633997924),(979,1040457420286312617),(981,6227596083252399868211477493881842265179327366231535388958740),(983,954843394345042004),(985,1134987379439861884),(987,80273342496880),(988,963850593599782998),(989,981897982155882520),(990,1008886589873487968),(991,684608721716158485),(993,74961702855362755492569208),(994,26297162157928486757777439),(995,9335178524909135634567),(998,2941225),(1000,3416405),(1001,3481959),(1005,124825649627337670324174870),(1006,8744770122915042140320),(1007,762606126184793325330426667033),(1009,6308121575646999736722299201699860),(1010,3481969),(1011,767577534301336847428994129942),(1014,124826092412252981700476978),(1015,8154415732221512163463),(1016,7221300422609028972431230869250068),(1017,9335119980315284979874),(1018,74961850249144416401670215),(1021,11363577188362450542617),(1025,3434472669205577010997255577311419464090288134),(1026,1117012568181407864),(1027,8560329705973257527462),(1028,125352446599209),(1029,1121520013548372008),(1030,1040432131183132807),(1031,3383679),(1032,16980476131),(1034,76472859994752709825937561),(1040,1130524467044843668),(1041,2393557092255555563882138774683670),(1045,2089303616435029705606669183164436),(1053,84628017399257631876653064),(1056,12581188422206975320081),(1059,124825059254940277282226201),(1065,31060567273402878665893896574991126916960677601301),(1066,299617156655933670535884644372),(1073,15436030057),(1078,139102516584605),(1079,12618469227620675018834),(1084,983027758704023976657954193412),(1094,83572547723273),(1101,12654718649889257062408),(1111,614086267798441920342797058072),(1113,2150158273491163044394182490865668),(1115,16912449601),(1117,8744783632610385698964),(1119,126455917699124),(1121,16912425057),(1122,9335079442969091350676),(1124,626466576951970492645053243413),(1126,762606126775057607192802918405),(1128,287233524580101964751369175048),(1130,287233524912174886024647409672),(1132,139104932921564),(1134,126451958227045),(1135,16980336797),(1137,257522661737870855769774653481),(1139,255041945254883214720590094356),(1145,93394057986749173678776356),(1152,1531279404817883156),(1158,462801633332184016474644802299873380966406),(1159,13245041498890371907606),(1166,841868142127126952721036771348),(1171,2109620692288900960889202582781972),(1172,16912449657),(1179,123708011577497),(1184,11363739315200122454036),(1191,11363577185613537116185),(1195,1040432131183288470),(1198,815247201408401556),(1200,262468981064678267941168398340),(1202,12544240884268098887705),(1203,609138741206458775315808665769),(1206,29319587378422851043532822),(1208,1540287703718486098),(1210,227806659411186194648897060872),(1222,981902380337037398),(1229,1008926177124515936),(1235,9335079445717870420116),(1244,1612350795918647383),(1246,15301812329),(1248,477901076967092444546320302204),(1252,10367597124669789364246),(1253,12618104422856248696854),(1254,1116990574055825493),(1255,3416421),(1256,29319661174406345270697992),(1257,13872496542763148828725),(1258,33551491928950896100589612),(1259,13134536697924198768681),(1260,3383639),(1261,1540287703248265241),(1262,31133308234813112372609032),(1263,2547993),(1264,2393477854722759352341153754300436),(1265,3136194219649335025689),(1266,28317776298905680239081928889019472716925268705284),(1267,84628017358724685541613588),(1268,2810137),(1269,1032478869355459468289500438581),(1270,1540282755446104086),(1271,93694961032856553415680031),(1272,12544308438262644121620),(1273,126037194884609667079249988),(1274,945894392933638166542572634174),(1275,2150170653798582344832527269773318),(1276,6267556756439696395874404699127828),(1279,136896714637336),(1280,9150310206077084893214),(1281,2531613),(1282,136899466338400),(1283,12654988898856275050516),(1284,4169428079254236872726),(1285,287234733948715503539032981512),(1286,1112516666678870180),(1287,15906668685),(1288,107598678058756989453492260),(1289,337592178876816058962395359715393024966709),(1291,2150190453584585897409895756611588),(1292,19275672069133640936976286897315938316),(1293,11400340056725499592724),(1294,1121522761320939616),(1295,16577372308),(1296,136897587052568),(1297,16980476083),(1298,125906229543081),(1299,262470492037476332793191841836),(1300,138555109081185),(1301,12147990675),(1302,10201341976),(1303,130307430383781),(1304,3088693),(1305,15033409632),(1306,139104798671029),(1307,3416373),(1308,1116972980930379896),(1309,84931318742799567664070676),(1310,2793781),(1312,2924885),(1313,2353017036080758018233946767392788),(1314,2393557092255555536847344857432084),(1315,3514709),(1316,210474592166826171374978236436),(1317,16913268832),(1318,93697912764109926076661782),(1319,34155991790799201516044296),(1320,287233222348656069940919607316),(1321,3383655),(1322,108203214782563847118798935),(1323,15033376864),(1324,15975272215088604815385),(1325,16643981377),(1326,14647012062339038109700),(1327,11274821672),(1328,12886278184),(1329,139104999973021),(1331,968374537145335958),(1332,12282405012),(1333,1139536064815734952),(1334,106114684526745),(1335,28317776302989068642133190450579977017154502541316),(1336,819742001116930071),(1337,106114617499808),(1338,35062427851553545898213396),(1339,93091568128783305247465492),(1340,302093036956018501051574894614),(1341,108203214782563847118823511),(1342,84628017358724685071810568),(1343,2064505),(1344,959382182505381981),(1345,16712007911),(1346,136904701436071),(1347,841834289289515617164657467412),(1348,1540284404713799750),(1349,8458066897759923964227587458506773),(1350,2793801),(1351,9335097462319832735908),(1352,93696104730989123407880230),(1353,8191210140077483212833),(1354,10846928735012546469897),(1355,3514711),(1356,1540287703248683030),(1357,262473513614020486333089488900),(1358,100617461932165),(1360,9335160511064878760114),(1361,12544222866021097578525),(1362,75264081888711604423147616),(1363,869299188129841180),(1365,1135044006637437030),(1366,1400671166997774358),(1368,262470492037476332793527459884),(1369,257515709196760811757174554632),(1370,3547417),(1371,12580931677442910879752),(1372,106114684543133),(1373,1531279404817883218),(1374,810733700538114069),(1375,12953444519),(1376,6896781871368011090961970130878484),(1377,12101519014403300991001),(1378,1026919676791791668),(1379,1026920776303419446),(1380,9150454357554480742416),(1381,12282405028),(1382,136354475253880),(1383,51177387458407621515406594586446168084),(1384,3547445),(1385,125906363785389),(1387,12101532525202183102489),(1388,15301681193),(1390,2924873),(1391,12282404997),(1392,756695457309204614),(1393,93090424309049696622772249),(1394,3481929),(1395,2695449),(1396,12138480064792407605268),(1397,92368640614409),(1398,26297272793357482832863257),(1399,3481897),(1400,2793753),(1401,2433305),(1402,10367601642015057035286),(1403,215427259092119380839597547540),(1404,136904567087273),(1405,215426352397754669868924583958),(1406,106115154313375),(1407,56829324605287432133439569433671221335),(1408,130869356172006858332340249),(1409,2352987320683521464206593913700372),(1410,136896714539032),(1411,93696104730989123407650835),(1412,574472489769213077312093102117),(1413,12080390196),(1414,14362091606),(1415,12885696576),(1416,84931318724783519685705748),(1417,2352898179328105678217057820377096),(1418,10201538584),(1419,126456051982423),(1420,12138209819673881657352),(1421,3579060210201176481821),(1423,3481957),(1424,16912449633),(1425,93998262389909286474366996),(1426,9076667379610442522774),(1427,279791375611042646489355722772),(1428,8523404684932469547160),(1429,89464347867010257324916761),(1430,89464679867871187450511385),(1431,16644243480),(1432,138550679838774),(1433,1031423832416747653),(1434,12080619572),(1435,9076766464300138512543),(1436,139102986346644),(1437,968380035039142047),(1438,10330428900450345598993),(1439,1117018059497611305),(1440,287233524986002393616418635796),(1441,108203214782563847118676038),(1442,232759024658426834214059188244),(1443,16913268860),(1444,19275672131033363205785930835484155924),(1445,9335169517714511872120),(1446,139100369068205),(1447,12544348967910376710169),(1448,9335178529312349790386),(1449,7822122132367738052740),(1450,15033303105),(1451,136905708314793),(1452,9335043399329806360738),(1453,1835073),(1454,12101573076290661195793),(1455,16644022392),(1456,16913465464),(1457,5132063716900431639383953579089941),(1458,123708011692189),(1459,16980345019),(1460,8523251546600475107475),(1461,262470492037476332790507159556),(1462,12101532534548837556292),(1463,138555109081201),(1464,1535784652907249672),(1465,12580931673594418855944),(1466,76472675527305375190851737),(1467,12101532540046865457220),(1468,762606126775057607192803090452),(1469,10330428905398617710614),(1470,12282404901),(1471,1121523316177813670),(1472,1121520015158984768),(1473,869283249304879120),(1474,3136194219649267900441),(1475,307042983687519092713074475052),(1476,13872496542763149058104),(1477,76473819180408546650243222),(1478,107606942200102011332231188),(1479,13909097250749998596104),(1480,74357239909522245437104278),(1481,1062975421308764229),(1482,2454463750953809414853244248834056),(1483,12148162581),(1485,12214804534),(1486,12544240880419607183380),(1487,102767107247278954608328724),(1489,107598678076773038438522948),(1491,117655261208647),(1492,711654505246302225),(1493,108203214782563847118823462),(1494,12214345782),(1495,287233524321834030322677874696),(1496,89464347826474012186542105),(1497,16644571200),(1499,16980345011),(1500,684626311486185496),(1501,1139531664151838868),(1502,881448370657337264750505599044),(1503,954848886466486293),(1504,12101532530699875459097),(1505,1035907085977919529),(1506,954842291477291049),(1507,108312969494662),(1508,10330428905398617710612),(1509,12101532540045589946385),(1511,8412417914134711181333),(1512,968378385771700374),(1513,2109509262572796317218077564633096),(1514,65893578449967793822720146),(1516,13134604256868827963460),(1517,8744747577974843482260),(1519,106115154444447),(1520,886400735277397600362400391175),(1521,49186425769944242720278811128732352520),(1522,12544348983854369562709),(1524,2109610779701200200777729451368456),(1525,732891939128536614101445804040),(1526,15827558634415791980552),(1527,2031713),(1528,1026921332502528168),(1529,84930876002919152781393928),(1530,732891937394506637977682247687),(1531,2941239),(1532,153521491862174761383691993096),(1533,15385107033861393260612),(1534,1572961),(1536,1139516820744831124),(1537,106114684526737),(1538,119860593524848),(1539,14227873876),(1540,124825944586065824656539670),(1541,16912351329),(1542,2064481),(1543,15301640289),(1545,7895918079571503816727),(1546,93997819650028871591690248),(1547,68915449876284992429301785),(1548,16040730798),(1549,12544348966810663755801),(1550,11437373172956055117849),(1552,12544240884268098854917),(1553,16644374568),(1555,1540278906819698713),(1556,1693419988130267192),(1557,933441851864529297840772775956),(1559,20106926453282933114327372554335232020),(1560,16912810024),(1561,12101532542245754421256),(1562,11275083816),(1563,13872496543862660702264),(1566,123156577525800),(1567,92367097765928),(1569,136905171460325),(1570,1121526065091354820),(1571,74357424264358147099312296),(1572,609123930057148854216512536616),(1574,136905708331237),(1575,16711999717),(1576,2393596711475411674350242536931350),(1578,139104060407987),(1580,35062317171089103640510484),(1581,732891939054749636707565772808),(1582,3800484189481279455252),(1583,767558491468922935149192454185),(1584,12101573076290526978065),(1585,70126147164364328817426564),(1586,139104060448981),(1587,84626873647068672082255894),(1588,1013431976714305617),(1589,16712122473),(1590,12544222866020157857817),(1594,103065206037019005284663316),(1595,125906229469332),(1596,1008926177124515953),(1597,16040706225),(1598,15348236069760230293560),(1599,2089241710667984241938749456564232),(1600,125906632220841),(1602,11437512780696078508057),(1603,1040435979809603750),(1604,7261914758208941015404388179845157),(1605,84627943571747290721992712),(1606,71335183677961894102401192),(1609,13872496543862660440089),(1610,6937351642940008279125071646613526),(1611,124825059254943575884357657),(1612,9335047858390890127381),(1613,84626873647068122326442006),(1615,129659360427713059084247062),(1616,93391585839274183843061782),(1617,232759024658453856363122958367),(1618,2454463750953809414853244248834068),(1619,12618009843414642122777),(1620,3800484194429417340950),(1621,15100870713),(1623,16711999657),(1625,1107989974220185766),(1626,262472608284849956897687650308),(1627,84626873593025476285333521),(1628,128452722261108885795127334),(1629,1139548159980699820),(1633,16577372324),(1634,89466598545432033873960968),(1635,2150098843603716468584700197396484),(1636,84628017489329624021360648),(1637,262472003526792244403747471364),(1639,17613609726801645310645872814238875652),(1642,139104060448925),(1643,15385399766187703500885),(1644,84628017358716988490416135),(1649,623976489227750945065361915934),(1650,49187399129987718734583325122975825926),(1651,7822243745500931227794),(1653,732891937394506634678811959313),(1654,84626873593021627793309703),(1656,13134604256868827963477),(1657,68009198611779245032243301),(1659,12952412193),(1660,9261310487124506099878),(1663,10330428905398147923988),(1664,869283249305419806),(1667,991339),(1672,123314344715807602564980802),(1673,5131994381678839567990076715827350),(1675,1835129),(1676,74357498236005667501957255),(1677,9076667379610442629270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4418782810621 0x14141cd839d0f42 0x3c438d88231396 0x14b4174866d0cbe) (w 0x11dc20d40f18696 0x1bf434683bd0842 0x27643f68ae51512 0x197c245878b0f22)) (q (w 0x49602782e90cda 0xd7e4418c4f1101 0x1ae436482210c29 0x1d84409868d0656) (w 0x140424f80b90ed6 0x1e3425b40b98fc2 0xe5c05c83f108de 0x59c03081250782))) (q (q (w 0x19b432f848b04aa 0x34c1a5852d05d2 0x49c08880dd01da 0xd542708129009e) (w 0x13c2a884b10936 0x243205cc1e90252 0x1f444ec877b0dfa 0x9a439c87370e7a)) (q (w 0x59c03083c70596 0x34c1a5848b04aa 0x2e41ee81fd01da 0x7a408881270252) (w 0x126c258855109c2 0xe7c12a83c08173 0x138405c8823072e 0x30d41a580f101da)))) (q (q (q (w 0x126c19985510a5a 0x7a402586950962 0x2e608782e90cda 0x1872078c2cb04d1) (w 0x2e4087c851161e 0x2ee40298ab28173 0xf7400e840d111a 0x174c42e84e103fa)) (q (w 0x1a1c424849b10be 0x79c1e341258cf6 0x59e0ec851b0253 0xc0c1c18a2d05f2) (w 0x7f45a041e79092 0x14d43c042558cbe 0x18940fb83d90a72 0x1fa413484a5096e))) (q (q (w 0x1dec39f87d113b2 0x10643be87770eea 0x21945dc80530c12 0x10341fa888d04aa) (w 0x79c516885b003a 0x2124425884f024a 0x7a434a848b0962 0x24ca029c66d0cbe)) (q (w 0x4963438a830cf6 0x20f423e807511a9 0x74c462837509ee 0x1cd4364888711c2) (w 0x3b4069865f0ade 0x24cc2e9893083cf 0xe561eb88d08667 0x1d440883bd8b16))))) (q (q (q (q (w 0x11ec41b860109ee 0x26c41ba86b30772 0x9fc60785d311ae 0xf0415d83330746) (w 0x79c1af8a6d03a6 0x14c07681250cbe 0x30d424580b90096 0x11fc46a41e78096)) (q (w 0xdd427b883300ea 0xadc2e988c5133a 0x265c43f88cf125e 0x13740f3829b012a) (w 0x49432f80d301da 0x79e05c804b00a6 0x24e4199c07502c5 0x22e443a84611052))) (q (q (w 0xc5e23e831686bf 0x7bc44384611079 0x18f41af83430d92 0xd7e18b86930c8e) (w 0x2f40b686ff0255 0x1eac2fd87510fb2 0x5f422384330d92 0x1a8c35484f706be)) (q (w 0x2b3c2f982990c62 0x126c0fe877113ae 0x2b442a881e90d2a 0x2c7c572878b0f2a) (w 0x197c1ee84a50f22 0x2ddc1fb8c350222 0x27645728a890976 0xf74252878b0f22)))) (q (q (q (w 0x14b4336865f0916 0x26a42e989b08257 0x4ae092812b0d92 0xccc41981db06e9) (w 0xf74252879115ca 0x26544ce88cf125e 0xa6c50e85d309ba 0x122c09281e70256)) (q (w 0x12c05c80530cbe 0x25c409a87988257 0x20442c541358916 0x1acc13f860103b7) (w 0x29b40e983c10746 0x24e44d4888711c2 0x1f44572885307ae 0x25c448187990f3a))) (q (q (w 0x14b409a83f50d92 0x19b432f81e90916 0x4ac02580b900a6 0x298c43a413581da) (w 0x79e31e867b125e 0x14f44088b930185 0x9fc450860100ea 0xe8c1d486b31066)) (q (w 0x2654061c3c106ea 0x23e443f84a714da 0x70c26e88cf125e 0x122c06980ed026a) (w 0x2e4029866d0606 0xf0209ac12b0096 0x29b40e983b9074e 0x13dc49c888711c2)))))) (q (q (q (q (q (w 0xfd43648b1b14ea 0x12c05c80530cbe 0x29b20e1c1350256 0x19b404a887f0186) (w 0x15fc0444095919e 0x31543de83c505c2 0x4c40ae815b05f6 0xcf419f815f026e)) (q (w 0x13dc1eb821f072e 0x128c252859f13ea 0x2a5c3e887d3102e 0x122c25b87990f3a) (w 0x2bf2044c8cf0cda 0x22429e88a1006a 0x2674304809502fa 0x23e43438255132a))) (q (q (w 0xfd430684dd0cf6 0x14c09581350386 0x2e432f804b0916 0x226587894680a7) (w 0x1dc2029c053021d 0x158427040959482 0x2124426816b1672 0x30e58589148173)) (q (w 0x2ce4190844b0635 0x288a095c4dd0186 0x30c190831b0afe 0x4ae26e86870256) (w 0x247c36484dd1229 0x126c05c812b143e 0x158453540b98962 0x2d34103412b85e6)))) (q (q (q (w 0x4d61e383c10263 0x15444248845006a 0x213c1cb8cb2806b 0x167c21b89f5043e) (w 0x1e7454b87d3102e 0xfd401a853d096e 0x174c432885f0c12 0x12c434384e10256)) (q (w 0x56e336884b1092 0x138450481270069 0x217c427822910ca 0x21340ad86770cf6) (w 0x30a01ac4b11096 0xbdc5a8415b830a 0x97c5a681710d26 0xaec0ad80c302bb))) (q (q (w 0x58434383c1078e 0x238c48c415b89ba 0x28d448b8ac511d6 0x1ad4093889282bf) (w 0x30c11481dd1412 0x22d448c8909123e 0x86415b40c391d6 0x29c41148306830b)) (q (w 0x28220e1c9031272 0x23e44508229024e 0xfd40e186c9125e 0x1ad41e08397030a) (w 0x30c12f84dd02c2 0x1a9427b815f0ade 0x19ec33b863d0916 0x2e401a80c382b6))))) (q (q (q (q (w 0x14c025848b0936 0xb145bf4035821e 0x3162029c57d080a 0x14b40908b450aae) (w 0x291205cc0e70cbe 0x24e2087c11b0362 0x56e364891f0172 0x1294128857111f5)) (q (w 0x2b443e88155129e 0x1e6454b863b156a 0x272c07786890f42 0x122c09082e90726) (w 0x1dca0afc0e70cbe 0x5862a880350296 0x2e20c2c2e10785 0x6ec65b40b9869a))) (q (q (w 0x22a40208afc8387 0xa661b1807e84ab 0x272c31b8cb90f39 0x22fc114812101de) (w 0x19b424589191212 0xc1e1ab87348537 0x9241afc0c50685 0x6343f782830212)) (q (w 0xbcc5f88adf14d6 0x63612f82f514d2 0x92613a86371485 0xf964988ac703fa) (w 0x39c32f848b02be 0x4843f18c1c8867 0x9d221bc0e70cbe 0x9d617480e70916)))) (q (q (q (w 0x7dc382874b0d31 0x112e03b894f02aa 0xe7413a87e313f2 0x48417484370736) (w 0x39c32f866d0916 0x39c32f848b07ca 0x8cc10086fa87cb 0xcbc4a7839b073a)) (q (w 0x1e543b38ad1183a 0x122c1ee84a50292 0x484073865f0cda 0x9440aa414985d2) (w 0x3bc3d0894f156a 0x48417489cb13f2 0x8ce073865f0916 0x2dfa128c89b1395))) (q (q (w 0x12dc13283ef043e 0x1d4c3ac89d915de 0x9a4397820c894f 0x181c31244a999ca) (w 0x1b6c2d185f3041a 0xf7c1f7840b0d52 0x27c425284b709ee 0x1cfc3e889d90fd6)) (q (w 0xbac25487390e6e 0x197c24584a715c6 0x47c119856b0b1e 0x39c03b8251022a) (w 0x91c4ec886e894f 0xfac25280090f16 0x7d42c48a8f07ae 0x15ac1198939094e))))))) (q (q (q (q (q (q (w 0x19b4245849b0866 0x13e626080e70cbe 0x27e41cd839d0895 0x48417484370fc6) (w 0x39c32f866d0916 0x168c1628c18886f 0x13dc1f7856316fe 0x1f444ec89f1097a)) (q (w 0x122c0aa87070e0a 0x15ac073865f0cda 0x47c25a84788897 0x24e42a980770896) (w 0xf942b784e1086e 0x149429e85390a6a 0x52c258849b09f2 0x11e626080e70cbe))) (q (q (w 0x11e42e983e50865 0xf3c31d43e58cda 0x1a2454b8045073a 0x94407788230ade) (w 0x122c0af83931396 0x484073865f0cda 0xa5c54d404585d2 0x253c037839b073a)) (q (w 0x27e42e9844b183a 0x2bb40a488fb0fc6 0x149429e889103a2 0x23e44768121008a) (w 0x39c32f866d07ca 0xea410d40458b1e 0x7f41ee82488293 0x524451815f8cbe)))) (q (q (q (w 0x86e073848b0236 0x2c9a032c06519c9 0x20d415782350366 0x10341fb840b00be) (w 0x7f44d488d30f02 0x1d0c273872d00ca 0x128c25e843b0be2 0x2bbc3f2856d094a)) (q (w 0x14d451b87d113b2 0x1c1c382870b0a72 0x1dc10d815504a2 0x197c33686950916) (w 0x17e191858f01ce 0xf7441288410949 0x22c448188fb081a 0x1a1c2e984e100be))) (q (q (w 0x122c258849b008a 0xa64073865f0296 0x17e21b8232808b 0x9a457182eb0419) (w 0x17a032c73f15a2 0x226c54c405f8cda 0x27d43ef8a16841b 0x205c30481f70b3e)) (q (w 0x24e456880650fa6 0x12dc3d0879d152e 0x2ebc1ef86db0cda 0x45408f865f07ea) (w 0x130402f8077041a 0x1daa10dc48b01ce 0x2ebc10d85390a6a 0x1dc106811f022a))))) (q (q (q (q (w 0x17c499821b87ea 0x39c32f848b02be 0x8ce26080450532 0x209434983970309) (w 0x1cc35281a7183a 0x83427b8af70fc6 0x23b40908a5107ea 0x122c11988fd1162)) (q (w 0xa64073865f0cda 0x7341ba4185808a 0x46c29e82508467 0x15bc2ee42358cda) (w 0xabe0a488a48493 0xea44fa86091151 0x5640d383c1072e 0x2a5c55a87d3102e))) (q (q (w 0xfd425b87a10f3a 0x8d4336848b055e 0xbb40498624855f 0x103415c840b1786) (w 0x19b424588d71362 0x98410685350cbe 0x1d043a684e70fb2 0x128c25e843b0be2)) (q (w 0x27643f2856d094a 0x1c143858a370fa2 0x1a5424581550e0e 0x39c03b865f0cda) (w 0x1daa049c5350a72 0x12d45d782618792 0x14d4049811f022a 0x1dc12482af0a72)))) (q (q (q (w 0x122c258849b09c2 0xa64073865f0296 0x1160c28687008a 0x1cc11a81491121) (w 0x22c447c840d104a 0x39c14c8185008a 0x30044d38abc808b 0x29ac55e409381a6)) (q (w 0x3134049856103b2 0x1dc5b9891c8127 0x196c2b789090242 0x92612f812a830b) (w 0xca20c2c56f030a 0x87c02c80570dd2 0x12f41f78b7f048e 0x1c140e886ed13b2))) (q (q (w 0x9440aa88930a4a 0x1dc2e9856b046a 0x122c48489170242 0x174c09540578cda) (w 0x61402b825f0d0e 0x4840e040578126 0x16648c89090452 0x2464484823f123d)) (q (w 0x5ac2b08b38830b 0x706069818504be 0x2422157c0770419 0x5721e4c91911ce) (w 0xf3e0ef83c705ba 0xf1c1e083ab02b9 0x8fc454415d83a2 0x574452889507cb)))))) (q (q (q (q (q (w 0x4ac1e7888d046a 0x7041e4825f0d0e 0x12c424d84e100ae 0x15e022814b0916) (w 0x2244304839f04c5 0x174c0ae88fd1206 0x23b434381210256 0x15c47588b111f2)) (q (w 0x24ba02bc0450916 0x1fc0aeccab06ae 0x2b94199405780ae 0x196c25288270f22) (w 0x245c562891f081a 0x24c2e98249116a 0x1e7c1dc40938d0e 0x146c0ec83c70c8e))) (q (q (w 0x29a40b4887314c6 0x224a0b4c0d301c2 0x33545a941c18292 0x2b7c109857f1a36) (w 0xbd45348acb031a 0x1dc04982350382 0x1a1c0a5848b0936 0x84c359409382d2)) (q (w 0x4ac56f8c4902d3 0x22c417a8a691596 0x32ac049418d91d6 0x11402b84e1031a) (w 0x12c258849b02c2 0x56a022c0350296 0xd402582990606 0xa6a02bc0450cf6)))) (q (q (q (w 0x69c35a40938a5a 0x56e49988a5168a 0x8a438d862b01dd 0x1cd4077c48b0242) (w 0x13dc069810f02b6 0x97c352831b146a 0x190431e866d0126 0xc1c296867b0cee)) (q (w 0x15c022867b006a 0x69c35a88908127 0x28d40698a45021e 0x22c4476831b0242) (w 0x15c04988eb00fe 0x19b401a804b0a5a 0x11433d86410c7a 0xa6413a805e80af))) (q (q (w 0x24c40fe86f88127 0x197c24580931266 0x6a4522409381ce 0x56e336811b0a7a) (w 0x39c32f848b0435 0x15bc02f89330982 0x19ec33b863d0126 0x12c01a8299008a)) (q (w 0x2b609080ac8127 0x74405686b511f5 0x4841c9853d1122 0x22c447c88ed11fa) (w 0x18f401a804b0126 0x15c022867b0cee 0x28d402c89168127 0x16633d86770916))))) (q (q (q (q (w 0x69c0388bf313cd 0x228414686b51066 0x34c0fa80ef0a7a 0x1a9418d831909ee) (w 0x233c4cb89150452 0xe7c41140ad8cda 0x8d445241618a7a 0x1dc2b080d30d6a)) (q (w 0x246446b86a50636 0x1ad429e83e4831b 0x13dc2b080d301de 0x61412f86a50636) (w 0x19b402c80ad031a 0x19ec33b86410c7a 0x158435a889480b3 0x1a9451a80e102b6))) (q (q (w 0x24240f3892f1172 0x19ec31e803500b2 0x5740498057008a 0x11433d80350096) (w 0x56c448405980ae 0x158443880d30d6a 0x1a94531831b146a 0x23ac03f88b111f2)) (q (w 0x190402b809300b2 0xd402580450c7a 0xcfc55f8c46808b 0x166297810e80af) (w 0x1fc2049c4e71005 0x122c0af40ad83aa 0xd414c80e711de 0x942077c0450096)))) (q (q (q (w 0x2b8a087c66d00ee 0xf5c15c8b0905da 0x174c2b584a5097a 0x1c144a587d113b2) (w 0x14d40aa820d0e0e 0x24fc24589f9021e 0x252433680e70cbe 0x31344a5415b80ee)) (q (w 0x1e2c4ec84b707ea 0x15ac58484a682bb 0x12941eb89510ba6 0x252449f88ef02ba) (w 0x12c14c866d01de 0x197c01a80e7008a 0xdbc18741858916 0x167c4fa8637142e))) (q (q (w 0x1f4c40b81f70b32 0x1e7454b8ad100ca 0x18241fa84b70f42 0xf7c36d81851296) (w 0x122c4a8815d094a 0x47c49f866d0cbe 0x252403b815b022a 0x12c14c88ef01de)) (q (w 0x196022803501ce 0x14d425a876b175d 0x47c08a80650a72 0x122c077807702b6) (w 0x39c32f893f11de 0x11402580350532 0x34c2e3894680cb 0x242c01a80e110ee)))))))) (q (q (q (q (q (q (q (w 0x2544364804500ca 0x1dc5b940ef808a 0x24920adc48b173e 0xf6415c8123004e) (w 0x174c25284bd06fe 0x1c144a587d113b2 0x1dc0aa820d0e0e 0x14d40ad856f0fc6)) (q (w 0x19b449f848b021e 0x24945268b7e804f 0x174c25e837f07de 0x1c144a586ed13b2) (w 0x252403b8155041a 0x3bc013862b0cb6 0x12c47780350916 0x251a013c66d008a))) (q (q (w 0x1cfc5d840ef8d92 0x13dc32d84a30f2a 0xa9410986a91292 0x34c10f8acb03ea) (w 0x18145348343075a 0x46c492889705ea 0x122c01381110242 0x22f402588ef006a)) (q (w 0x9e02280651216 0x12c0138cab01dd 0x2542013c04512a2 0x19ec4a58925047e) (w 0x11447780270cee 0x26da013c04b006a 0x102201ac0270d92 0x12e4d2804587ba)))) (q (q (q (w 0x174c47f82af135d 0x1144d28b5700cb 0x179c2f1848b0d0e 0x3be26e886101ce) (w 0x46c49a8149114d 0x43e26e88610242 0x34c07082b11671 0x269430d80648247)) (q (w 0x126c3438123008a 0x21842f385e30916 0x1964cc810f09ba 0x43c03280ef1235) (w 0x9c4a680351332 0x2694070804480cb 0x183c5ab8861110a 0xd44cc8cab09ba))) (q (q (w 0x236c2f1848b00ca 0xd6013894d0bce 0x12ec2cd83270d71 0x1163cc87cf1026) (w 0x30a032c65f13d5 0x128c32d89a5041e 0x190418d8cc301a6 0x246c35284f70fa2)) (q (w 0x198433d893500ca 0x18f424585e90bce 0x229c0d382308187 0x16646d8059168a) (w 0x26941ab820f11fd 0xa94251865b00b2 0x287c661886101a6 0x1a9435184f70186))))) (q (q (q (q (w 0x1143e880651236 0x17942f4848b0a5a 0x26bc330863d0bce 0x11633d89350cee) (w 0x122c03287cf14a9 0x1662f385e50bd2 0x29e2061c1d10461 0x30c453853d073e)) (q (w 0xa9426e88610242 0x16448d8cc30d46 0x26bc49a80451332 0x18f433086770cf6) (w 0x17a42f2894d006a 0xc42013c02711b6 0x31ac01340358162 0x5542078664808b))) (q (q (w 0x19dc2e089b080b3 0x2c602280270b62 0x862077c24f132d 0x16dc481410f8cee) (w 0xf14171881a8247 0x16ba0adc1a70372 0x127c227806501ba 0x3014117859114ea)) (q (w 0x148428a87c509ee 0x221c45487d116ea 0xba458d81c90f32 0x238449c8a890cbe) (w 0x186c2db83f5123e 0x16f40918a2d181e 0x9c245849b021e 0x11433d84c10cc2)))) (q (q (q (w 0x16dc4ff40658162 0x19dc013806501de 0x28d448c4065808a 0x19ec33b89330172) (w 0x27641a680588163 0x1e543c58919156a 0xf7447e84a502fe 0x298c44180e10b92)) (q (w 0x24cc09080b1132e 0x19dc31e80270916 0x1940a580450cf6 0x9c2d8865b0ade) (w 0x22945c2891880b3 0x173c47e87230c36 0x265c53188831362 0x24cc46b89a3021e))) (q (q (w 0x19ec33b863d0936 0x2bda05cc5bd0163 0xe5c2c983c1034e 0xd343f18c1d065e) (w 0x39c32f812105d2 0x3be2db893881bb 0x2c433d866101ba 0x9c022806500b2)) (q (w 0x43e51a891681bb 0x43c51285b7123d 0x37432080270246 0x19402c80b10172) (w 0x254202cc045004e 0x19dc4a580270b6e 0x26da022c04500b2 0x16ac54189af0b6e)))))) (q (q (q (q (q (w 0x582013c027008a 0x9c2bb4045824e 0x141444440598006 0x112032ca1303a6) (w 0x2e633a80b185d2 0xbcc4908b6302bd 0x1644cf801d03ba 0x2394433848b0ade)) (q (w 0x9c001819b120a 0x11fc27b839481bb 0x20fc1dc858b00ea 0xa3415d8601053a) (w 0x23941e083c70186 0x26ac24580b11156 0xc0cd8905003a 0x13dc1de410f8cbe))) (q (q (w 0x1acc1dc8601053a 0x11fc1e083c70576 0x24ec206883f00ea 0x122c32f89c3021e) (w 0x26ac336856b11ca 0x774001819b120a 0x1143158c58821f 0x22ac27b853d024e)) (q (w 0xaec061893b0772 0xf045a680d308b6 0x43c490893702d6 0x1644cf801d03ba) (w 0x239443380dd0cda 0xc0cd89051366 0x2dc2c44045804e 0x146c5ba40598b0a)))) (q (q (q (w 0x3760fa82a2816f 0x12940c183d70626 0x2dc44480ed0e36 0x1e642d98ad10fa2) (w 0xe7c17489cb0f42 0x22bc455893b024e 0x24144d581c904da 0x7744e185cf0b82)) (q (w 0x219c2458577133e 0x19b432f802711ca 0x26ac2e089c2816f 0x26cc05b8044821f) (w 0x173c4e140b7804e 0x5762bb899e8247 0x23940918905102a 0x9c43380b71242))) (q (q (w 0xd3c05840b7808a 0xb6c1df40b18cce 0x16fa0b0c7a70d66 0x1444352417f9012) (w 0x14ec13941838d22 0x3204107820b09be 0x58449c41858ad6 0x72410588a90162)) (q (w 0x26f443288e10ad6 0x23840c240b18b56 0x16ac058891f137a 0x17442e5890310c6) (w 0x26da022c0b7008a 0x1144dd80030b96 0x14b40324045804e 0x19624581dd133e))))) (q (q (q (q (w 0x22ac49d853d1945 0xe5c47282070d66 0xf5c2c689aa8163 0x11fc27b88d111aa) (w 0xa8456486a900ea 0x32ac0588285053a 0x270c2ef86c9133e 0x122c03283c1078e)) (q (w 0x16f4125865f0b1e 0x2c62db89c280cb 0x11403289050336 0x19601388671376) (w 0x24ec455812704c5 0x2d3422d8397040e 0x77449b8cab0782 0x270c30486c9133e))) (q (q (w 0x16f412588e50916 0x24140588020816f 0x1140328921016e 0x19601388671376) (w 0x11403285bb0005 0x17e43598c868007 0x1aca022c2f5047a 0x2d641e140658bf2)) (q (w 0x72c3fd40b1872e 0x4cc45440b7929e 0x6161d4845882c3 0x268a0c6c6c311c1) (w 0x57a0cdc9a90b6a 0x9c271415f8b92 0xe0138bb30006 0x1b344ca40278d9a)))) (q (q (q (w 0x332466584b68373 0x1f4455a89d9008e 0x19b424587950f16 0x7060da8ab6808f) (w 0x12f425b811f13ed 0xbb415c866d0916 0x1c1451b89d9061e 0x6d427f81590e0e)) (q (w 0x66440141c98cbe 0x72e5ad80028333 0x26a20e9c6cb0005 0x74c48141e78d96) (w 0x86e34987f28433 0x8c635086431919 0x86e352821b0d51 0x2dfc029805b02e9))) (q (q (w 0x79412085ff0c2e 0x22a449c8231075a 0x174c0d7805f0506 0x26dc4d488650436) (w 0xc1ae84b111c2 0xfac02c40538a36 0x14a0bac00900bf 0xc1ae815f03a6)) (q (w 0x72c26e81cb0916 0x1de40e489f080a7 0x6d40ac87070fa2 0x221c432838b00ee) (w 0x1b2c32f89b712d6 0x1aa20e4c00309ba 0x14c0e441d38c02 0x14e0e5800306ba))))))) (q (q (q (q (q (q (w 0x122c0af81e70005 0x14d44ec897082bf 0x27c40cc850f0ea6 0x1b6c02382c30f52) (w 0x4541ec83df0dc2 0xaac1068baf023e 0x86c2de83f500ee 0x26dc4b589b110ca)) (q (w 0xc34a848b11c2 0x1b2c0be815f0cbe 0x13742a8851b0006 0xd740e580530392) (w 0x1b2c1bd40478006 0x137402380538006 0x11e0018a5f0396 0x1c1202cc3d700b1))) (q (q (w 0x146c10d415f992e 0xc023830c8333 0x72652d8002808f 0x17da0f3c06904cd) (w 0x194c4e9420d8b82 0x2a633a80a88463 0x14da11ac3cd12c1 0x1974466423f8922)) (q (w 0x93e3388a7a8493 0x2f92131c67318bd 0x195422042758cb6 0x2ee06c80ba8537) (w 0x257206cc5cf0665 0x197c61542a184be 0xaae1e582b88547 0x3142157c6df1381)))) (q (q (q (w 0x196c52142b98ce2 0xb0e06f85688577 0x5020adc1b702b5 0x16c464441418cb6) (w 0x93e2d8824e85e7 0x29f2131c34b04c5 0xf745ce430780ee 0xeb406283408627)) (q (w 0x2b7c18d82130212 0xc9e17a867b1596 0x1aa2199c51b14d5 0x146c565835d8afe) (w 0xe4e36589b086f7 0xe5643286c910b5 0x26a444381c10625 0x122c2e983330d96))) (q (q (w 0xdfc001836900ee 0xc9c45441c18396 0xdec365814b11c2 0x126c1bf81c10bba) (w 0x72c0018369035e 0x26ba0d7c003175a 0xfbc15589a516fe 0x189c332821f094a)) (q (w 0x276418983290152 0x1c1429a87d10dda 0xc1c47382510e0e 0x1dc0d783990242) (w 0x19b4001848b06d2 0xc26e825c8153 0x26c2054c1cb0152 0x8620d7c5cf0b7a))))) (q (q (q (q (w 0x1e8a054c0470152 0x20c3b385e90bce 0xba432f8349183a 0x13041cc866d0916) (w 0x20e09086cd0646 0x5cc2f185e70095 0x7065ec81728097 0x276458f8665081e)) (q (w 0xc4c3a3878b0f22 0x48424583dd0cb6 0x16c4092421986a6 0xdfc077812484a3) (w 0x24d2077c00302e6 0x12a077c0ef06fe 0x12e24585ab0bb2 0x1a5407780830619))) (q (q (w 0x942041c0030096 0x2662077c0030096 0x2192128c9b70d92 0x15441c442ab8b6e) (w 0x137443081730556 0xc05480830396 0x1704013899c8107 0xc4c3c88b1f0382)) (q (w 0xc24583dd0cb6 0xc24d861b0372 0x16c410c885e804f 0x2c7c0e0800301de) (w 0xf7432d83130f22 0x20aa077c0030916 0x21744d1888106a6 0x18f453180ef1262)))) (q (q (q (w 0x1a1c1bf84dd195e 0x12c041861b004e 0x9e24d80030152 0x12e31e8647068d) (w 0x722041c5410f85 0x32ac5e44027804e 0x2fdc2ce40a9920a 0x6e6378870481df)) (q (w 0x19d43c2863715f5 0x243c2dc41c18242 0x232442e42198452 0x1a4c15281c68557) (w 0x298c46f86a91776 0x1b2c44341c78a36 0xc3612e800301c2 0x34c0e384dd0006))) (q (q (w 0xc9e02381cb004e 0x34c2e38a690c31 0x158c0d38bf88693 0x1694231845d043e) (w 0x91a1a9c6170b46 0xd4c00a801907aa 0xc655839900ee 0xd4e090851b0646)) (q (w 0x158a1bdcc150651 0x8a41c943898902 0xe6403b81af06f6 0xc655812106a6) (w 0x18f4322864311be 0x66412e8a5f14c6 0x7d410a85ff0afe 0x146c5dd86a903da)))))) (q (q (q (q (q (w 0x34c1a4830d0006 0x11c00181cb004e 0x11e0e584dd064e 0x72212ec25d10a1) (w 0x14c0134047808e 0x14c26e81ca80a7 0x217c070888280a7 0x5cc0908860861b)) (q (w 0xc3415585b1090e 0x298c18e861903ea 0x1a1c1bf863d0c82 0xc01380d309ba) (w 0x72c657849b0c36 0x1f3a013c04700a6 0x93c32d83dd17f6 0x5cc2f289af134a))) (q (q (w 0x186c65780270b56 0x11c029849b0006 0x1b1c00140278392 0x174461f4003804e) (w 0x14e5b38170808f 0x1a920cdc8dd0335 0x7f458941c98c86 0x23e44ca891500ee)) (q (w 0x28dc4e780ac8397 0x45450d8310815b 0x28dc28942ab85da 0xc7626b899c85db) (w 0xd264e1832792fe 0x251a1a9c4d712fd 0xdee001894309ae 0x2f4c5e288c70819)))) (q (q (q (w 0x25ec4bc81fd00ee 0x2bbc02684a88727 0xbac382870b13b2 0x72c0ac862f0c72) (w 0x266432e81fd00ee 0xc1c984d7132a 0x1dc05686dc809b 0x24c4495892f0a2e)) (q (w 0x1032026c003009a 0x6a4417889d030a 0x1ce407841858366 0x21ec28d80ad078e) (w 0x25e40fe8077030a 0x2282078c1a712f6 0x6cc0d488330466 0x147c0944185919e))) (q (q (w 0x135c467818510fe 0x24ba078c1a701e2 0x134078892b09ae 0x3c6001832706f6) (w 0x267a0e5c51f0d51 0x2cfc05640a98152 0xb741dc43279356 0x18843b842dd8786)) (q (w 0x1d641f08b1f0836 0xbac39683110db2 0x9a42548ce5022a 0x1ce43bb8cd902aa) (w 0xc9c32e81fd0e0e 0x1dc4b789bb1356 0x7bc1a1437b8b9e 0x25c0d2439383e2))))) (q (q (q (q (w 0xa9410e40978a8e 0x1692018c2730062 0x1a940e4864712ce 0x87628b823d0cfe) (w 0x8f628b851b10f5 0x9ce1c2838d0e91 0x21e4248820d0f05 0x1cc40f420d8976)) (q (w 0xef6175830e8733 0xd21e4c65d16f1 0xe6c25d86290926 0x89c19184c10a5a) (w 0xd61748675065e 0x173c20b800900b1 0x16941f78465080a 0x15ac2e98b7f0692))) (q (q (w 0x1262004c677132a 0xf6c459405988da 0x4a21a4c41b0832 0x1acc16e43cb83b2) (w 0x65c5ed836d079b 0x76466a86a51042 0x154455343cf8a3e 0x138411e83ca87ab)) (q (w 0xf9643d88c71286 0x2f6c10382dd06d9 0x233c450818f032e 0x1c140ab418f90fe) (w 0xcc6090833086db 0x10161ce82211521 0x92210bc6b3042d 0x13ec1a440e981d2)))) (q (q (q (w 0x10642ac83e107e2 0x172403a847d062e 0xd3464f876480eb 0x27ba124c127183a) (w 0xc5e1cf8127155a 0x3252204c0ad0e0d 0x20043fb876713b2 0xc62207c6670d0a)) (q (w 0x1cc41f44338412 0xa0c14283b2886f 0xece1a5807e850b 0xf22124c39f0491) (w 0x1acc02b44418eaa 0x6dc50d83c88897 0xd464b445981be 0x1c1451b86ed13b2))) (q (q (w 0xab416c40358e0e 0x934132807505d6 0x2bbc57287b50792 0x1c1c3858ab5146e) (w 0x9365728bc080eb 0x5645e982ab00e9 0x17240fe865d01be 0x147c352407580ee)) (q (w 0xab658c84188557 0xae43d086af14b1 0x159c2d883f5194e 0x3ba16cc1210a5a) (w 0x3be57d832f0c6a 0x169a175c409060d 0xc58243c9949a 0xf5c5f4883c8813))))))))) (q (q (q (q (q (q (q (q (w 0x22ec25781a703ae 0x2b6403b82eb01a6 0x147c0e582ab0c8a 0xba44d48459110e) (w 0x48437544598242 0x14b401a830688b7 0x1a4460240358242 0x86c15585ff0c2e)) (q (w 0x37c0e98887191a 0x310c2b580351932 0x116422d89b10ba6 0x26dc29683b30812) (w 0xd6481895111c2 0xd2203ac1b700e9 0x11f406a80e3047e 0x20f417689d915ca))) (q (q (w 0x75c38387050e16 0x4a42f9815707e2 0x72c08d81b113a2 0x1d444382550a3e) (w 0x254447089b712d6 0x934385407580ee 0x6dc41e815908fa 0x22a412a823301be)) (q (w 0x174c4d88ba7019a 0xa6403b80751352 0x136c34388650b56 0x240c01a89390cf6) (w 0x14b436488e112a2 0x2d6c5f784b10cda 0x192411b40358aa2 0x221c0ad8c6680eb)))) (q (q (q (w 0x18f460e82ab072e 0x1e845ab8767156a 0x4841a68ca71352 0x26c42588ba705b2) (w 0x2544204814b195e 0xd4364855116b6 0x1d2066cbef1616 0x44408d88a90752)) (q (w 0x124c05d407591c2 0x1cb411986d91152 0x1bc0398a95107a 0x25ac06f815100ce) (w 0x2ee55a893911c2 0x75c41e80730e41 0x184457280bb110e 0x32a415c87a10f3a))) (q (q (w 0x16ac2b380750972 0x9b41bf83fb034e 0x2e9c20480cd1272 0x23844a88caf1362) (w 0xd4125852d0d92 0x15442588b5b1616 0x1554156403597de 0x4841fa80770dd6)) (q (w 0x18e4077407586ae 0x28bc35140bb8382 0x356255835c819b 0xc6c19086470199) (w 0x336535851d0956 0x19ec565816900ad 0x6bc03a893905ea 0x6dc0668c4f1362))))) (q (q (q (q (w 0x23844a88903110e 0x136c36686c9145a 0x15e01a886d17de 0xb1c2268443015d) (w 0x17ac13783bf0756 0x10cc18c84df02e2 0x1aa409486470d26 0x28d4343825f0d4a)) (q (w 0x176425588d880eb 0x191c65d40af98ee 0x12ac150831b0506 0x59443680750a3a) (w 0x1b244a880af00eb 0x2fbc01a80570d9a 0x1dc41d40358aa2 0x14f41cf840e80af))) (q (q (w 0x57c05440af824e 0x2a629e81a9073e 0x2cf2057c35b015d 0x14f418b40e38366) (w 0x49e124888881df 0x2ea0adc3f50571 0x295c4cf40bb8242 0x2ea0b2c03502bf)) (q (w 0xfd405d41698452 0x76446241c18452 0x2b406980df110e 0x29ac48f41d39352) (w 0x193c34287f903a6 0x145c48189a910ca 0x1b0c0bf8cab0cce 0x8fe0b2823789b2)))) (q (q (q (w 0x3192126c517076d 0x93460282558bfe 0x9ec11f824d8d86 0x8dc13d423f82ca) (w 0x30c454423782ca 0x194c43288e1015e 0x444689426f923e 0xa860ac8155034e)) (q (w 0x34c06f83cf110d 0x9bc49c86b30542 0x247c6498801156a 0x18044708cab0cce) (w 0x1dc023864718ca 0x219448185170d4a 0x8a45d380ba84df 0x160c5dd40bb8962))) (q (q (w 0xa8628b86a50c8a 0x185c12184010b51 0x2ec22589388487 0x3e421482431362) (w 0x11c13782a1020e 0x18f4323869302e2 0x319435281c90c02 0x199c48188e110ca)) (q (w 0x1b0c28b84d91956 0x59411f823704f6 0x8de2488b6a8177 0x247c49c82c30d4d) (w 0x58211fc8e1110e 0x1b0c4d4864f015e 0x59405d84d9162a 0x24e41d7823e82c3)))))) (q (q (q (q (q (w 0x8fe18186530d86 0x2e2c51a80f904b1 0x1942fc8a690e02 0x247c49c86a505ea) (w 0x145c0b0823f0d86 0x2ec25884d9162a 0x1960c689bd02ca 0x1a9410786470631)) (q (w 0x7440588c1c82c3 0x2bc40088a90ece 0x247c3298c93047e 0x136458a86670d86) (w 0x2ec0328161031a 0x192057c1650a2e 0x1692032c165049a 0x5c443186170472))) (q (q (w 0x18f434989bd0c02 0x16ac63286a50392 0x145c032818d015e 0x19613d80bb02ca) (w 0x168a057c6750381 0x241410c89b30bc2 0x219c09089ab1956 0x190c31e89c309b2)) (q (w 0x22ac1cf846308d2 0x1a9434888050a8e 0x2c603281650a2e 0x191c21985eb18c9) (w 0xf1a05dc5170d4a 0x239405884df0aba 0x1a4c4e186cb12a6 0x1940b285170d4a)))) (q (q (q (w 0xf2c06f88888163 0x219c472892105d6 0x168a0e0c9051956 0x2804200856308be) (w 0x41c07c80a91472 0x17ac1528bbb01a6 0x704436888918ca 0x24142f080af1366)) (q (w 0x18f44d589531956 0x1a9434888050c86 0x2802054c8670a2e 0xf1c093c1d9024e) (w 0x2a426f80bb1242 0xd435286930162 0x136443388e50a2e 0x5944e186cb12a6))) (q (q (w 0x31ec2d240a980ca 0x5c41038a730786 0x72431e86930c06 0x2bc35289b318ca) (w 0x219c47285170bc2 0x32ac0e8842309b2 0x153c09980b1920a 0x270c365895311ca)) (q (w 0x108c03284b102ca 0xdb205dc0a9084e 0xe7c4448c970352 0x1dc455886d0a7a) (w 0x26ac28b80b10382 0x32ac26c88670242 0x2c8c60e40b1920a 0x110c09385628383))))) (q (q (q (q (w 0x1364433803518ca 0x254c05485170176 0x59403289c30d96 0x293c387873a8177) (w 0x1cc23f8abf0592 0x137c41f8171077e 0x69c0ef860301a6 0x72451a8b390d26)) (q (w 0x2484352873118ca 0x48405480b10176 0x136443388e50a2e 0x5944e186cb12a6) (w 0x188c5e040a980ca 0x1f5439f877b04d2 0x1dc4dc83f50fae 0x37c1e788888163))) (q (q (w 0x7f4058837b01a6 0x24ec4d588e50a2e 0x254c26c88670152 0x59465589c30d96) (w 0x248205dc065120a 0x145c05d812794d6 0x58a05dc06502ca 0x2764572820d07c2)) (q (w 0xc9c093420d939e 0x1c2c1f8820c824f 0x54439d87070e0a 0x26cc022892101be) (w 0x46c039847f149e 0x2804444883f0a7a 0x9b41d781a703be 0x26ec4b780350176)))) (q (q (q (w 0x219c4d5866d11ca 0x270c365895309b2 0x194054893b02ca 0x9245008128808b) (w 0x145c01a83cb1112 0x254c26c886711ca 0x24840b289c30d96 0x33142c440a980ca)) (q (w 0xf5c2b286230e6e 0x27740ad8a4f0fb6 0x149404188ab0236 0x182448280771956) (w 0x444233408387ea 0x158c1d4846d149e 0x270c4728a011156 0x16425f40bb92a6))) (q (q (w 0x2ec29e811b149e 0x163c1fa85df0106 0x32ac0228517006a 0x1b2c26c886700ee) (w 0x19448281651386 0x90430b8afe80b3 0x1a440b886b3100a 0x1a9430086470d26)) (q (w 0x115c38289d918ca 0x32ac43388e50a2e 0x2012041c53d0ad6 0x40c3488a390486) (w 0xaac1e7821b01ee 0x19fc2b588e50a2e 0x280428b81288177 0x26cc05d88890106))))))) (q (q (q (q (q (q (w 0x2484054893b00b2 0x136402288e5006a 0x5944e186cb12a6 0x16449d408380ca) (w 0x5c412189b3015e 0x41c51c8601100a 0x72431e86930d22 0x1a9415080f918ca)) (q (w 0x11447285170106 0x59465584d910ce 0x59412a8065120a 0x4cc4554059808a) (w 0x23941fa80ef0107 0x33e2054c34d12a6 0x764155821b14e6 0x924077888907de))) (q (q (w 0x15ac1a688e50a2e 0x26cc2ea80bb8106 0x136443388e50152 0x145c4a981611242) (w 0x1cec52787f48153 0x46c06f807308fe 0x77c5008889107e 0x239413683af034e)) (q (w 0x2a449d40f792a6 0x1640b0892101ee 0x145c01a84d910ce 0x1944e186cb02ca) (w 0x2ec49d4045808a 0x26ac0b0821d1242 0x170443389051366 0x145c26c85cf0b6e)))) (q (q (q (w 0x16ac4a989c311ca 0x1944e186cb008a 0x2f540ca404582ca 0xfb40058037118a) (w 0x34c06f84af10fe 0x1a9434886930c8a 0x16417580f080b3 0x24540fe82990162)) (q (w 0xed44ca88f9019a 0x18f426d885b133a 0x16601a80450d4a 0x48460e86b10571) (w 0x1945ef892e80cb 0x1d9c54b89db1142 0x26e41fa87d70faa 0x24544cb85670c12))) (q (q (w 0x16403a8caf09be 0x1a9434984db10b6 0x26544678045133a 0x11144104059806a) (w 0x34c06f887f0556 0x136c42d82eb0153 0x23e406689150766 0x2c601a8995008a)) (q (w 0x1d9c26d806510b5 0x18244dc83f50fae 0x32bc48a89970ace 0x267402280b100ea) (w 0x2c601a899500b2 0x163c1b180a901e1 0x23e406685dd122a 0x136c42d8687076a))))) (q (q (q (q (w 0x20ca054c92f0cf6 0x276c450823316ba 0xfd43ea877b152e 0x2ee65789971372) (w 0x24bc26d885b0152 0x11402c899d0162 0x16601a8995119e 0xfd412786ad0971)) (q (w 0x1d9454b87630fa6 0x2c65ad89468153 0xc1a02cc03500b2 0xba40fe80df1622) (w 0x3de1ab89150cba 0x40e06f8441060d 0x265447c80cd01ed 0x18240548064819b))) (q (q (w 0x265c48a856707ea 0x4840668caf00ea 0xd44ce8995008a 0xa642c7804c80cb) (w 0x1a1c4ce88f90bba 0x2ec48a892f0cf6 0x12ac534891501be 0x216c032892f030a)) (q (w 0x2654467804509b6 0x1644ce851f10fe 0x13601a80b1006a 0x265a02cc4db10b5) (w 0xcbc10f82290012 0x1c1438586ed15ca 0x23e434180030962 0x2648a82e90cea)))) (q (q (q (w 0x3bc37583ef1549 0x1914257818f0a7a 0x72c155821b14e6 0x34c06f81a710fe) (w 0x484004830702ae 0x23e403b856f119e 0x2282032c9150532 0x20cc3ed82330236)) (q (w 0x2b945e0847f0c3e 0xfd446787050e16 0x37c0c2815880eb 0x191c1d3833e8153) (w 0x21fc155821b157e 0x19ec15b80750152 0x1dc4678065125e 0x267402c829911f2))) (q (q (w 0x2454022804d0ade 0x241834065806a 0xa6447c80770242 0x1d40544009922a) (w 0x37c004892f056e 0xa64032851f10fe 0x11448a805900ee 0x23e44ce804d0ade)) (q (w 0xd5c0b44009806a 0x3541bf40598ce2 0x16449786d3017e 0x136c42d82b707ea) (w 0x11447c80090606 0xd44a3804d0ade 0x73417183c48013 0x38c4508833040e)))))) (q (q (q (q (q (w 0x21fc1a682490e0a 0x82c48a86090fb6 0x10bc1fa81210556 0x24bc42d863d0c7e) (w 0x2be426d8687056e 0x1144a380090bb2 0x2674026856f119e 0x2672004cb5b006a)) (q (w 0x13600480350b82 0x1344ce85b7056d 0x260048045006a 0x23f201ac6cb1291) (w 0x1360d789030b6e 0x2602284d70011 0x24022cc0712f1 0x1b0c4bf40598006))) (q (q (w 0xc03ac98100cb 0x18e454c40a98012 0x2fe06988c48177 0x8f443d82eb03b2) (w 0x23d42e48cab0492 0x336001800912f6 0x34c06f88c510f5 0x244bd85c905d6)) (q (w 0x40c11e40d58006 0x33444e81d101aa 0xc47a897b05d2 0x2442066ccab0012) (w 0x137442b80cd0256 0x3360048003118e 0x3564a186cb12fd 0x2400180a9019a)))) (q (q (q (w 0x37c07840cd80b2 0x24442ee858f07ca 0x12c41da86870256 0x17246558551118e) (w 0x215c33d897b11ea 0x164066892b09ba 0x35400180090152 0x250a066c0090006)) (q (w 0x137442b40f18d96 0x1f5454b89db01ef 0x231c099889d1372 0x25fc657897d12f6) (w 0x25fc07880090006 0x2402c80a9019a 0x16f405740cd8006 0x32ac05780f68207))) (q (q (w 0x164054897f0b9e 0x2be004800311ea 0x2a40578c4f12f9 0x2be0048003019a) (w 0x293c08d81491139 0x1dc4be882f08fe 0x137442b8c4f081a 0x25fc2e780af1256)) (q (w 0x23d402c80cd118e 0x35405480090006 0x192054c0030012 0x3ba057c0090006) (w 0x4cc4be889d07ea 0x35400188c7195e 0x13744958857069a 0x260430d8af91222))))) (q (q (q (q (w 0x33402c80a9015e 0x321a004c0090006 0x97c45a4059848a 0xfbc25a83c88153) (w 0x3362e58886815f 0x247a06ac3f515ad 0xb5c67540ef83a6 0x41e1b48c1681ef)) (q (w 0xf7449386390575 0x26ea0adc1fd0b92 0x134412841659a0e 0x6165c7868482d3) (w 0x25a0b2c16902c9 0x5944c541698286 0x63e24484c882cb 0x333a0caca770945))) (q (q (w 0x19bc64241cb8442 0x9e0138b60839b 0x195c0768c750e3d 0x82e365898e83a7) (w 0x464652420d928a 0x876361898e8433 0x198c0c242218006 0x8fe00489768467)) (q (w 0x90e5628379122d 0x7c60f881f30c99 0x23ac41381df04d9 0x198c0c2807700e6) (w 0x224c45a88730352 0x24440018912849b 0x94616b8b26849f 0x9564658003118d)))) (q (q (q (w 0x1ee212cc4df077d 0x18f434080c50f8e 0xb9455f833f067a 0xbd410986b3077e) (w 0x10345348acb0072 0x134403a40398dbe 0x264212fc00912ee 0x132c26b821d0996)) (q (w 0x264212fc00904be 0x135c0048269843a 0x4f468d426f8996 0x1a0417a85f919ce) (w 0x8ce0cd82328543 0x26ac4d9836b1385 0x5643828a530466 0x16c41ee8a0a8467))) (q (q (w 0xaae4d589b30ace 0x2b1448b86c51231 0x8cc155819b06ce 0x66c15282788337) (w 0x1aa42f986010bb6 0x1a045c883ef0ac2 0x2af413681a709a2 0x1584352419b875e)) (q (w 0x27340cd86450467 0x255c1a08d1b0776 0x66e13684d10d02 0x66c13cc6470465) (w 0xcd412c419b84da 0x8cc136425985f6 0x270c1ee81628467 0x90c0a689ab107e)))))))) (q (q (q (q (q (w 0x1f444e78ae50ffe 0x544383870b0e1a 0xc413885ab00c2 0x1aa42f98601054a) (w 0xefc35983370ac2 0x1344119869309be 0x2af413681a7081a 0x9644e68111075e)) (q (w 0x2e8a018c19b09a2 0x42c018414d87ba 0x97c24d83af0542 0x172c03981848063) (w 0xc40c688e482a3 0x1344597403189a2 0x273c0a640318062 0x1aa40b185f30eee))) (q (q (w 0x1584039865b07ba 0x16ac4c789871312 0x19ec3438af9195e 0x232c206883104da) (w 0x1b0c4c8419b8006 0x21640cd898f0006 0xc6018825f0006 0x2afc1e08279067d)) (q (w 0x15841dc419b874e 0x8ce0cd83bf0782 0x1aa40568601130d 0x98423f808e8487) (w 0x1234227898f0596 0x128c4c683c7091e 0x13dc28c85610942 0x103441881650306)))) (q (q (q (w 0x244a047c0031196 0x1aa4121860114d6 0x244a121c8f71956 0x158404782af0cbe) (w 0x1c2c3e886f70486 0x66c34a81590e0e 0xea444f86b30746 0x1dc34385ab0466)) (q (w 0xc4655885911ee 0x97c00188cb0cf6 0x39c5348912811f 0x9a20cdc00301a6) (w 0xc42c819b011e 0xea41ea408f84be 0x20c40d681b3113e 0x232c42c808f081a))) (q (q (w 0x4a2047c25f0006 0x69c0d681b30526 0x5ea0cdc3a90d2a 0x22ec1538193018e) (w 0x146c66a81d90332 0x180409389c2818f 0x49e3598cab0d52 0x26ac56582ed1241)) (q (w 0x5ee2f98601054a 0x24840fa865f1581 0xf744d580390b16 0xf5c0bd86a30c86) (w 0x1f4409384f712ea 0x78c0ac8707146e 0x60c0cd84d1018e 0xc4655825f0006))))) (w 0x1acc1d183a9011e 0x63c071074e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(3,1805979735667294212),(4,2072663),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(14,15099961385),(16,6235476935654773530676),(19,136347495620693),(20,89464347826477860678443013),(21,68915892976490217114673300),(23,515044718053547161499015979150),(24,9335065917328345866392),(26,125357211394148),(28,5132016674271063942218150225051734),(30,71335183677961896250147013),(32,725166958697775132),(34,15034122324),(35,11275280489),(37,1130507972356915350),(38,15436415081),(39,15089819494550180372486),(40,1130533264211607716),(41,1139531663682142370),(42,725166955476254736),(43,84628017399257632547790873),(44,1040435979809603719),(46,35062649212482430412439572),(47,5132024103121443089840328007811204),(50,14228070484),(58,16644735060),(63,11274756136),(65,74961702720227825817681950),(66,954848893111279751),(68,15033958464),(71,9335065928873889161368),(72,9076870068535266418886),(73,3434472669205577010997255577311417814017540102),(74,103064911087296949554421801),(75,68009715161141307633746065),(77,9335065932723052249140),(79,3434472669205577010997255577311419462680887300),(80,1134975280180764713),(81,9076798001593970114583),(84,1335348),(85,1572989),(86,8458391268877382425671391185805332),(87,3456950382173594464351652716896287480399454258),(88,15033958496),(91,6247705145133938837241673724141572),(92,3210116305583805472799),(93,1540287703248429078),(95,9335079442969091350549),(96,102762974726246477106176019),(97,1013416030574493855),(99,2821350553815852463701799783986286211155304465),(101,981886983952621719),(102,85770027999260),(103,100067639189659),(106,99135754595085518851350553),(108,1477242804748230673),(110,1040457421158686757),(113,10330428898801078157329),(116,93091014604860055328366597),(119,4650049777536520881518100796249847358317469721),(120,116561118371924),(123,732894659248524227467590967313),(129,3800421123141765767193),(131,68915449876284993033281561),(133,954862087519273109),(135,136354743648361),(145,136347495768105),(146,136904767750198),(148,1139531664957128864),(149,76472970819338938034225314),(150,212945636025492529259076435972),(151,15235195044),(152,76471679394124793696764063),(153,1013416030373167263),(154,9334921795541790883999),(157,9150553421901131186296),(160,6896281739058667973788143892611076),(164,123708011634847),(166,107598678076773038438522965),(168,2454463750954141456246571020746769),(173,30528992889944591942623252),(174,16644833400),(175,16644833376),(176,1139536614571548841),(177,12101573076290526912520),(178,876630),(179,1139534413736198301),(180,557138005079033241083753783441),(181,9334921795541790883988),(184,102266259734690),(185,6235476935654773530689),(186,5132024103121443089840328007811207),(187,9224227823600260079763),(191,125355600846953),(192,3800484193329906098198),(193,16980386011),(194,2454463750953809414853244248817672),(198,1335417),(199,9076798001593164415059),(202,6896781871368011090964169355599892),(204,9335083949318437355677),(209,1044961022799618212),(213,15436062822),(215,15435898921),(220,84931392511760914035556374),(224,19275570662039498677396522685427818516),(225,84628386293598462681448465),(227,76472970819332340091953300),(228,16980402396),(229,2150098843603716459575852614696964),(230,1396146124611641369),(231,1121500773102297223),(233,309510702520548154450635014173),(234,16980344941),(237,1139540463466348708),(241,9150287705672744869909),(242,8781695141208258961583),(243,89464347826477860678582279),(244,548888),(245,981897982156013608),(248,137455463973027),(258,10773348923201055662084),(259,869299742987010207),(261,14362001473),(262,14362869846),(264,1842008532686258180),(267,8523265057398753345686),(268,20106967047813606726581363526772924436),(269,1139536614571491490),(270,14362288214),(272,139102583201877),(280,1693419987324559413),(282,32039670540121858879045636),(283,2150150844642001512495151921020932),(286,1139534415614607388),(287,139102583947348),(291,609136625549358428175966994566),(292,3209981195944106106905),(294,20554519045994083913411583262723710831925959794708),(295,1139528367697461300),(296,279791375352774715359535202321),(297,1135032458745126981),(298,139102583947427),(299,16912769137),(301,17282012679044234912215606724978196488),(302,12886147096),(303,16980385876),(304,32039855016569794759639046),(305,11437445230550093045801),(308,16644751446),(311,16980386005),(313,14905446626656480772125),(314,1531292599561445461),(317,1572985),(319,105015844151461),(320,307041168638452088749129244700),(322,105015575683230),(324,981897982155816976),(325,125356876406952),(326,106113745019025),(327,869295345141809302),(328,49187358565167906968323662714765377540),(330,10604191774),(332,92362802372633),(333,107599010140684363212816420),(335,9076843046387409543207),(337,113944653082425120482689044),(344,1139532208941039644),(347,1121519459363487840),(352,1107986125795221654),(360,732891939054790170753278222344),(366,76472675527316920062967953),(368,869296994543485073),(374,1032474637598514405937420509204),(377,886464203846024866999950450725),(380,8264952076524132671509),(384,837769598330101906),(386,10330428896601853558791),(387,84628017358724686145593364),(388,102762089250996398223433765),(389,11363464596172608667668),(390,8486204919017993052181),(393,1531279404348096532),(394,41211057931422660685249863994376003623),(398,136903492763744),(402,9335083949869669654692),(404,11437260579666835849238),(408,819741999438700567),(409,9335079445719279796381),(412,125355601207437),(413,12080586804),(414,104465886920854),(418,1107989974220185750),(424,8560320698774942154901),(425,136904298070100),(426,224307217989731),(428,257515709196760802960007675912),(431,9076622340864584360083),(432,7084198277837396090905),(434,12101532534548031938567),(441,107598678058758090038738980),(442,869295344269394065),(443,1270082716897075218),(444,7221379653189542463486212480466964),(447,16712007863),(448,12282404885),(449,810733705034899477),(452,8302034753246746378385),(457,135252212474006),(458,15033630744),(460,711647907975208969),(470,860288145685758111),(472,107598678058756990325923876),(475,16980345051),(476,1139531663883485346),(478,93091568025199964062130196),(486,626464157919748689456134357137),(488,887298196832829572),(489,896305396087570564),(499,8560320698775009263749),(500,125358554316997),(501,116561924366468),(514,93696104703966975753576489),(515,126457663250566),(518,1013416031312691345),(522,14362320982),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,986377388634980484),(536,119860593524899),(537,99517749108905),(539,1116971880478351369),(543,8264843990133075779605),(547,9335115473968623616156),(554,108203214755541699263078479),(560,869296993536811153),(563,626464157919780220700839903382),(578,15034097808),(590,5829873772402676318229),(592,1531274456545656852),(598,84626873538978432130621448),(604,1540282755446259734),(607,232759024105024499357919133704),(608,1491011),(615,136894969708568),(623,869296994543542434),(627,93089354384378223936118804),(628,12986944727088527310875),(629,12544308439912179998740),(631,3449173),(632,126941712488478997090025498),(633,1008928926910234782),(634,9335052421375286984858),(659,119687567288493311217205314),(660,14610298741271156064322),(669,1040433780048076967),(671,1139534415481462938),(678,1008928925903593630),(694,186922681524277),(702,16040706222),(704,1049447026616762533),(707,9113736533434378395812),(715,136352327729265),(726,15385147564608570695757),(742,12953321521),(757,130307430383788),(758,16040648878),(759,12148162693),(770,1121500773102297238),(773,13208400243661388660815),(781,1121522215525195945),(818,12617964804669589348377),(857,869299743725289634),(858,76473782494092578488844447),(874,1751936540138848260),(875,16926990787607296603267080),(877,1787965337157812228),(879,12282405027),(880,1823994134176776196),(881,12953321535),(882,107598678076773038304157764),(883,108203214755541699262603271),(886,3383607),(887,9150409318807683252344),(891,3481873),(900,1062976521021980836),(902,3514649),(908,3547421),(916,3252517),(920,9335065917328211648672),(927,3547433),(930,1783483730447679532),(932,1819512527466643500),(934,14942340130748496445506),(935,9224493560170953719986),(938,2531609),(939,3449141),(942,943342954769967026144683524116),(943,2548009),(947,3547447),(951,15089819494548301324294),(957,3514697),(959,12101519022650443505689),(961,14610298737421724516418),(963,106113543307280),(964,126035018231867610875183154),(967,19275672131039408277628379748389519372),(969,12953567265),(971,1108016912255041711),(973,16644571256),(978,1026940575633997924),(983,954843394345042004),(985,1134987379439861884),(987,80273342496880),(988,963850593599782998),(989,981897982155882520),(991,684608721716158485),(998,2941225),(1000,3416405),(1001,3481959),(1006,8744770122915042140320),(1009,6308121575646999736722299201699860),(1010,3481969),(1011,767577534301336847428994129942),(1021,11363577188362450542617),(1026,1117012568181407864),(1027,8560329705973257527462),(1029,1121520013548372008),(1030,1040432131183132807),(1031,3383679),(1059,124825059254940277282226201),(1066,299617156655933670535884644372),(1073,15436030057),(1094,83572547723273),(1115,16912449601),(1117,8744783632610385698964),(1121,16912425057),(1135,16980336797),(1145,93394057986749173678776356),(1152,1531279404817883156),(1172,16912449657),(1184,11363739315200122454036),(1191,11363577185613537116185),(1202,12544240884268098887705),(1206,29319587378422851043532822),(1208,1540287703718486098),(1210,227806659411186194648897060872),(1222,981902380337037398),(1229,1008926177124515936),(1246,15301812329),(1252,10367597124669789364246),(1255,3416421),(1256,29319661174406345270697992),(1258,33551491928950896100589612),(1260,3383639),(1263,2547993),(1264,2393477854722759352341153754300436),(1265,3136194219649335025689),(1266,28317776298905680239081928889019472716925268705284),(1268,2810137),(1270,1540282755446104086),(1272,12544308438262644121620),(1273,126037194884609667079249988),(1280,9150310206077084893214),(1281,2531613),(1282,136899466338400),(1283,12654988898856275050516),(1286,1112516666678870180),(1287,15906668685),(1288,107598678058756989453492260),(1292,19275672069133640936976286897315938316),(1296,136897587052568),(1299,262470492037476332793191841836),(1300,138555109081185),(1301,12147990675),(1302,10201341976),(1304,3088693),(1305,15033409632),(1307,3416373),(1308,1116972980930379896),(1309,84931318742799567664070676),(1310,2793781),(1312,2924885),(1315,3514709),(1316,210474592166826171374978236436),(1317,16913268832),(1321,3383655),(1325,16643981377),(1326,14647012062339038109700),(1328,12886278184),(1331,968374537145335958),(1332,12282405012),(1333,1139536064815734952),(1335,28317776302989068642133190450579977017154502541316),(1337,106114617499808),(1338,35062427851553545898213396),(1339,93091568128783305247465492),(1343,2064505),(1344,959382182505381981),(1345,16712007911),(1346,136904701436071),(1347,841834289289515617164657467412),(1349,8458066897759923964227587458506773),(1350,2793801),(1351,9335097462319832735908),(1352,93696104730989123407880230),(1353,8191210140077483212833),(1355,3514711),(1356,1540287703248683030),(1358,100617461932165),(1360,9335160511064878760114),(1361,12544222866021097578525),(1365,1135044006637437030),(1368,262470492037476332793527459884),(1370,3547417),(1372,106114684543133),(1373,1531279404817883218),(1374,810733700538114069),(1375,12953444519),(1377,12101519014403300991001),(1378,1026919676791791668),(1379,1026920776303419446),(1381,12282405028),(1382,136354475253880),(1384,3547445),(1385,125906363785389),(1388,15301681193),(1390,2924873),(1391,12282404997),(1392,756695457309204614),(1393,93090424309049696622772249),(1394,3481929),(1395,2695449),(1396,12138480064792407605268),(1397,92368640614409),(1399,3481897),(1400,2793753),(1401,2433305),(1402,10367601642015057035286),(1404,136904567087273),(1406,106115154313375),(1408,130869356172006858332340249),(1409,2352987320683521464206593913700372),(1411,93696104730989123407650835),(1413,12080390196),(1414,14362091606),(1418,10201538584),(1419,126456051982423),(1423,3481957),(1424,16912449633),(1426,9076667379610442522774),(1427,279791375611042646489355722772),(1428,8523404684932469547160),(1429,89464347867010257324916761),(1430,89464679867871187450511385),(1432,138550679838774),(1433,1031423832416747653),(1434,12080619572),(1435,9076766464300138512543),(1436,139102986346644),(1437,968380035039142047),(1438,10330428900450345598993),(1441,108203214782563847118676038),(1443,16913268860),(1444,19275672131033363205785930835484155924),(1445,9335169517714511872120),(1446,139100369068205),(1447,12544348967910376710169),(1449,7822122132367738052740),(1450,15033303105),(1451,136905708314793),(1453,1835073),(1455,16644022392),(1458,123708011692189),(1460,8523251546600475107475),(1462,12101532534548837556292),(1463,138555109081201),(1464,1535784652907249672),(1465,12580931673594418855944),(1469,10330428905398617710614),(1470,12282404901),(1471,1121523316177813670),(1472,1121520015158984768),(1473,869283249304879120),(1474,3136194219649267900441),(1475,307042983687519092713074475052),(1476,13872496542763149058104),(1478,107606942200102011332231188),(1482,2454463750953809414853244248834056),(1483,12148162581),(1485,12214804534),(1492,711654505246302225),(1493,108203214782563847118823462),(1499,16980345011),(1501,1139531664151838868),(1502,881448370657337264750505599044),(1503,954848886466486293),(1504,12101532530699875459097),(1507,108312969494662),(1509,12101532540045589946385),(1511,8412417914134711181333),(1512,968378385771700374),(1516,13134604256868827963460),(1519,106115154444447),(1520,886400735277397600362400391175),(1521,49186425769944242720278811128732352520),(1525,732891939128536614101445804040),(1526,15827558634415791980552),(1527,2031713),(1528,1026921332502528168),(1530,732891937394506637977682247687),(1532,153521491862174761383691993096),(1534,1572961),(1536,1139516820744831124),(1537,106114684526737),(1539,14227873876),(1540,124825944586065824656539670),(1541,16912351329),(1542,2064481),(1543,15301640289),(1545,7895918079571503816727),(1547,68915449876284992429301785),(1549,12544348966810663755801),(1552,12544240884268098854917),(1553,16644374568),(1555,1540278906819698713),(1556,1693419988130267192),(1559,20106926453282933114327372554335232020),(1560,16912810024),(1561,12101532542245754421256),(1562,11275083816),(1563,13872496543862660702264),(1566,123156577525800),(1569,136905171460325),(1570,1121526065091354820),(1575,16711999717),(1580,35062317171089103640510484),(1581,732891939054749636707565772808),(1582,3800484189481279455252),(1584,12101573076290526978065),(1585,70126147164364328817426564),(1588,1013431976714305617),(1590,12544222866020157857817),(1596,1008926177124515953),(1598,15348236069760230293560),(1599,2089241710667984241938749456564232),(1605,84627943571747290721992712),(1606,71335183677961894102401192),(1611,124825059254943575884357657),(1613,84626873647068122326442006),(1616,93391585839274183843061782),(1618,2454463750953809414853244248834068),(1621,15100870713),(1623,16711999657),(1626,262472608284849956897687650308),(1635,2150098843603716468584700197396484),(1642,139104060448925),(1643,15385399766187703500885),(1644,84628017358716988490416135),(1649,623976489227750945065361915934),(1651,7822243745500931227794),(1654,84626873593021627793309703),(1656,13134604256868827963477),(1657,68009198611779245032243301),(1659,12952412193),(1663,10330428905398147923988),(1664,869283249305419806),(1672,123314344715807602564980802),(1675,1835129),(1676,74357498236005667501957255),(1677,9076667379610442629270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98451382cd17e9 0x1234187838507b2 0x139c2518639091e 0x1c2c51b87d115de) (w 0x6cc0ac89750e0e 0x146c5a58889089e 0x197c038896f09ee 0x2afc19f407181ce)) (q (w 0xefc32383b9024f 0x31c04786810d4a 0x2fc45a683be82f7 0x5ec03889210072) (w 0x32ac12f800302ca 0x134441f80c70062 0xea40b44071811e 0x23942068070818f))) (q (q (w 0xc4482808f09a2 0x2412038c08f09a2 0x219c03881238246 0x1c604784d10062) (w 0x6a441a80c71145 0x3840c281a70366 0x31e32888810cc6 0x5a63e887f91851)) (q (w 0x5ee3288abd0942 0x2b120cdc0310255 0x2af4328817b185e 0x31e03b80c682f7) (w 0x5a44b2423382f6 0x32ac119887111f6 0x21720b4c17f0ca2 0x21341c1884b185e)))) (q (q (q (w 0x5fc3288cab02d2 0x5a436f819a82d3 0x1c4047803104be 0x5ea0b4c51b09ee) (w 0x1eec3d2801919ce 0x146428d816903d6 0x32ac24d818309ee 0xc4038817f04be)) (q (w 0x198c0568c7c82d3 0x5ee425885d109a 0x1dfc2a281d118d1 0x1ffc056877b049a) (w 0x29ac1c1817b0ff2 0x97c328817f02d2 0xc4655808f00e2 0x5fc3288cab1852))) (q (q (w 0x66e018825f00e2 0x228c24185450ac5 0x69c0d981a9106a 0x1e943318077030a) (w 0x5ec0c1819b1102 0x5fc0b48a6b0706 0x23c038825f0ca2 0x1b92119c0311956)) (q (w 0x273c35484a50be6 0x1a143fc82438fa2 0x194447d866307ba 0x31c119425982fe) (w 0xe0c0bd82590336 0x97c328808f1956 0x5a4535807102fe 0x1b0c07740c78062))))) (q (q (q (q (w 0x96433186850ff2 0x29ac328817f02f6 0xc4655807102d2 0x31c0ec80bf04be) (w 0x50c06540bf82d2 0x1acc08684670322 0x60c2188019001e 0xc401c808f0936)) (q (w 0x17fc0ec825f0006 0x1a943498cd50c02 0x6440198086818f 0x13240a180cb0326) (w 0x150c2b1848108ba 0x18043228693018e 0x33540ec86a50bfe 0xce04786810306))) (q (q (w 0x2ea440e8c9b103d 0x1a144008ab5194a 0x4440a18663162a 0x1a0435286450992) (w 0x158c023848108ba 0xe0c03886511956 0xc405f80390066 0x23c2a1825f0006)) (q (w 0x32e5758184818f 0x198c077c047162a 0x32ac06381a703be 0xcc1c180710ca2) (w 0xc01880bf0072 0x17fc35440c784be 0x6cc077410d8f76 0x1aa42ff801b0512)))) (q (q (q (w 0x198c1c18651021a 0x180421883cc81df 0x3bc0ef86a90bfe 0x1c46558183018e) (w 0xc405f80390066 0x119a063c25f0006 0x9340e883a90286 0x213445a88eb0ba2)) (q (w 0x32ac0198383018e 0xe40388651011e 0x97c0018031017e 0x6cc04b88268067) (w 0x6140e883a90286 0x198c2e88077049a 0x2134475809b10e6 0x1c4328808f1956))) (q (q (w 0xe4019851b0706 0x97c0018031017e 0x1ff45c484a2812f 0x194439c8aef0fa2) (w 0x6b4170881c8137 0x4b40f882fb0352 0x87c024804b068e 0xc8c0c2815504ce)) (q (w 0xb2c3428801156a 0x122424783c300ee 0x1f440fd856d0946 0x198c34287f90546) (w 0x812024c09b0ca2 0x1e0c42a8729071a 0xf7c1ec8639091a 0xa8c3e884a10946)))))) (q (q (q (q (q (w 0x113c33186850ff2 0x19440f5887111e2 0x200455a8cfe8097 0x44433180c78d0a) (w 0x1dc0c240ef8ca2 0x25c0258663021b 0x60c0b2856f0a32 0xe0c27b86511956)) (q (w 0x2fc01c80330a36 0x97c03880030062 0x180438488a482d3 0x223c09686b30dce) (w 0x9820bdc3a90646 0x6a408b801b089e 0x18d4246816902f6 0x128425180c107ae))) (q (q (w 0x294c0fa81fb0ada 0x1fe43fb82a30fa2 0x1243318685018e 0x5940c1804b01de) (w 0x194404786811956 0x146427b856f00e2 0xe4019851b0706 0x97c0018031017e)) (q (w 0xb3c432401b812e 0x1a4139822304ce 0x123411a830f0e9a 0x128425183d90c72) (w 0xa8c56887d103f6 0x113c34288010ff2 0x212c3dd88430cc6 0x11c04d865103d2)))) (q (q (q (w 0x198c06540499956 0x12400d81a703be 0x146c1c18097008e 0xe401984f70a32) (w 0xc0b28183017e 0x1c432880311956 0xc134401b84be 0x137426980750063)) (q (w 0x6c26c801b0067 0xc626e80308037 0xe622e8015080d 0x2482024cb9b1275) (w 0x24514404b8676 0x564021814080d3 0x5da038cc2102a6 0x9411a40758d26))) (q (q (w 0x56425084a30086 0x4f4068408f82a6 0x24aa04bc49705fa 0x260a04dc92d0006) (w 0x3140a340bf8012 0x31e1c081588183 0xc4a065c2e90381 0x169a068c15b0c6a)) (q (w 0x952077c1ef03e6 0x104a08bc4d709a2 0x95a0a0c45507e6 0x45e36488cf022e) (w 0x68a0a3c4070991 0x3420b2c1f303da 0x28f44a740d181ce 0x28e20b4c1fd01a2))))) (q (q (q (q (w 0x5c0068117031a 0x120c05a40138026 0x13dc0ea8574822f 0x5de18984a10c6a) (w 0x15f20bdc6c31471 0x6362d385a3058a 0x322a0c8c6bd0f65 0x9fc1e3419380ee)) (q (w 0x134463c419b8782 0x4c212842d0852 0x240c8417b82f6 0x1094214817b131a) (w 0xc4a0c8c013085a 0x68e245830715e2 0x271a0c9c3630325 0xe440e941c18012))) (q (q (w 0x273c508849e83a7 0x12fa0eac65b0fa2 0x55a0f4c52b07e2 0x55e033822f0372) (w 0x5c20f5c2830af9 0x32820f7cd1b05f6 0x37c1b389410232 0x7ce03b8bea83e3)) (q (w 0x81606f83910615 0x1e240ff8493046d 0x25d20ffc9cf0af2 0xa7c25c42238706) (w 0x8be09089d9108e 0x88e27b851b0445 0x248c24d84d1049d 0x2442119cb0b122a)))) (q (q (q (w 0x2c2c48a823309ae 0x8de0d982508467 0x105a126cb350465 0x53c2ac424f87f2) (w 0x53e3bb87b10836 0x2cda128c2ef0395 0x2bc44f842558cf6 0x19c36d4257860e)) (q (w 0x19f4048425980de 0xfe41f982608123 0x9a6211854c84cf 0x2a8a136c1bb1679) (w 0x2b44076827394ee 0x3b63d887d10f6a 0xde01b844907d5 0x1f441ee85f506f1))) (q (q (w 0x191c19f4279939e 0xa4e57581548513 0x9040f282c9068d 0x32453441e58cfe) (w 0xdf45b48a68853f 0x15ac33f829f0c9a 0x2b4c0b8429f85ea 0x90614f80170482)) (q (w 0x19fc12082f506bd 0xa8e109831e8543 0xa84151879702e1 0x5c14f82410b4a) (w 0x5e17a856b0cfe 0x90610a83511665 0x16c20081e50af9 0x91440385a500b7))))))) (q (q (q (q (q (q (w 0x7962b582f50cfe 0x7943d780030f71 0x4c470429f802e 0xa8635d8a388027) (w 0xbd42b58241053d 0x1ecc1bf82a0853f 0x90414f801703ca 0xf420f2c2f50ad6)) (q (w 0x85414fc58907ce 0x16942d1824507a6 0x79400980170ad6 0x6443db42a18cfe) (w 0xa7e14f82150557 0xa7c122805b100d 0x4c00b82f50ad6 0xa7a02dc2a103ca))) (q (q (w 0x796009856b002e 0x91633f84031a31 0xf4401d8bc7063d 0x8540bd87b68077) (w 0x19fc077803b0b12 0x16c122801705ea 0x9041e9403b8ad6 0x9140f2801705ea)) (q (w 0x5e02d803b0ad6 0x340f6816518c5 0x16c12281e5002e 0x1254550400d8ad6) (w 0x263c02b8902802f 0x15e56986b28077 0x16202dc1371019 0x16600982f500ae)))) (q (q (q (w 0x85a077c27b0f35 0x85410982ab018a 0x3bc5348acb00b2 0x3600680130ba6) (w 0x16617a81f517c5 0x3be07a81010555 0x3d642b800310b1 0x4de47a800311ed)) (q (w 0x48a0b2c2130649 0xc4c84047808e 0x74409a41239302 0x5ee06f84ac826b) (w 0x40a0f2c6030d51 0x196c678410386ae 0x90633d8b24842f 0x101203ac3a500e9))) (q (q (w 0x171461942458696 0x5a61ab8168853f 0x3420a6c65b0299 0x196c1d840d186c6) (w 0x3562de80d48543 0x32a156c357060d 0x16f40f940cb869a 0x7561ee81d483e7)) (q (w 0x6120d1c3570345 0x4740ab42af8ca2 0x2be25980ae82af 0x29fa111c14b0445) (w 0x1f8c19742b98006 0x172c45442bb85d2 0x3e00782aa8587 0xb164c3800312f5))))) (q (q (q (q (w 0xba41a68659061d 0x4409e8146858f 0x146c0cb40118d02 0xdc41b7832c828f) (w 0x1b407281548593 0x26cc36189b080db 0x13440048988859b 0x1b8c19642cd859a)) (q (w 0x27245a442cf85d2 0x8d412c824e85b3 0x123424781410f06 0x2b9c0aa424f8c5a) (w 0x2a6212cc07318c2 0x1992172c48b140e 0x2be4ec822f015e 0x24f2117c48b0625))) (q (q (w 0x1374434812106fe 0x4cc4aa42eb9326 0x241c47489bf02e6 0x5cc26b898282e7) (w 0x5ce4c982eb0b56 0x22b408d84dd10d1 0x253a0b9c99302e6 0x2d5c506893d03ea)) (q (w 0xf5c12985d915f2 0x1f4432f80e7094a 0x1e843cc802115a2 0x122c4df8a990b6e) (w 0x137443489071556 0x27144c981731306 0x39c189417389ae 0x5ce268817285d7)))) (q (q (q (w 0x3022177c5c918b5 0x18dc52442fb85ce 0x1d7c19442fd82b6 0x13444c94307965a) (w 0x5cc26e88690206 0x174c2b580ae862f 0x64c4d687e30e0a 0xba40b480e70cbe)) (q (w 0x122c09086750cee 0xae0ec802a815f 0x68c06980e11116 0x2bc1198c4f135a) (w 0x134426b89931306 0x22dc4aa8317136a 0x21a40b9801d0496 0xe0411940af89ba))) (q (q (w 0x87c0508b2a82d3 0x44408d834319c6 0x1cfc572815501aa 0x8bc3ca8791156a) (w 0x26b412985c902d2 0x5cc03b867b003a 0x13444c984dd10d2 0x8cc17a84d71306)) (q (w 0xeb2050c0af127a 0x46c1a288ad15a6 0x5a643488e90222 0x27643828b9702a9) (w 0x344da81691532 0x7411982f50142 0x1dc057893d0cf6 0x122c26e886902e6)))))) (q (q (q (q (q (w 0x135c4c184d11326 0x2a644f48192801b 0x114c13040a18916 0x12944b88bc109d6) (w 0x1c2c3e889d915ca 0x16f424587070e0a 0x2ba406a416987ea 0x14e413040d58916)) (q (w 0x27644f8897109ca 0x122c3bb87750fa2 0x6fc27f89f08467 0x12dc3cc86cb0fa2) (w 0x11c423f82610a6a 0x15441198bc1138a 0xfd433885bd0916 0x1dc4df816902b2))) (q (q (w 0xf7c36d8725003a 0x5cc26e886901aa 0x45408f811b12e6 0x264c0b989b50142) (w 0x137443480e709a2 0x28626b89830cbe 0x2842c785d30249 0xbf2050c00d015e)) (q (w 0x2844d6825303fa 0x260c245800d01ce 0x7426884d71326 0x3626e886902e6) (w 0x56c3ca86371601 0x28607381fd01a2 0x2be3e889cf1719 0x34600686c91341)))) (q (q (q (w 0x35600682b9138d 0x19c409082290575 0x3545a341158cbe 0x4960068b4681ab) (w 0x56e46184db138d 0x56e0ad84d91341 0x9820b4c4d5138d 0x1284251848d091e)) (q (w 0x6fe17a8a6682e7 0x3544c98a7f02d1 0x2e1a0adc15b1306 0x18d422885750d96) (w 0xc4c168877f1586 0x1f444e78aef15ca 0x1c1c385850b09fe 0x25140da815912ea))) (q (q (w 0x232c4ad89930256 0xf7432d85c90ade 0x32ac050891300ee 0x92c24d814b09c2) (w 0x227c35e878682d3 0x6cc0da81a9128a 0xf740b4850d12ea 0x52c2708cab00ee)) (q (w 0x58a0b4c24b0936 0x20c44c782790eee 0x15bc465828b08c2 0x263a0b1c3dd0cb6) (w 0x58c4a242338da2 0x244c03b85c90466 0x92c2708cab0142 0x264a0b1c49b0296))))) (q (q (q (q (w 0x244c2b781630666 0x52c2708cab0142 0x21f20b1c24b0936 0x26120b1c16302d2) (w 0x15bc1258c1719e6 0x21f4073891301a6 0x24b20b4c94501c2 0x34c0b4835714d2)) (q (w 0x21f20b4c0e71226 0x58c06980e1038e 0x261412586c11326 0xda40508913020e) (w 0xa6405042338ade 0x8cc0b442538496 0xdc154416382c6 0x5a6037841a806f))) (q (q (w 0x5cc119c11d0609 0x12e126804a8553 0x93603981ad1729 0xaee44380e110c9) (w 0x271a0b1c16312ed 0x942168c929024a 0x1afc06a425185e2 0x1afc4ce42f18006)) (q (w 0xc6c07982aa85fb 0x46c12088a881e7 0x3544c142418222 0x39c62c43059326) (w 0xb241598280862f 0x29fa140c32f065a 0x4f415542b38036 0x141c43d413d828a)))) (q (q (q (w 0x2410e42c98a06 0xf742e08094864b 0x265447c822f0bea 0x2a342504095930a) (w 0xcd600689a0864f 0x24f219bc0031309 0x13dc121433b8d9e 0x196c0ac89750e0e)) (q (w 0x29ac27b89f28487 0x94c3bf804b0eee 0x13444978ac708f6 0x24c447685c30136) (w 0x32bc598849b189e 0x1af406a409b9272 0xd0649c833f8006 0x213c1a084d51259))) (q (q (w 0x2419d409b8136 0x24e449784cd125a 0x24ac26b809b1256 0x23cc34e409b8136) (w 0x2b439c82ee8677 0x94c4a1823d05aa 0x39c07840ad80ee 0x2b64025801b015a)) (q (w 0x4da056c01b006a 0x2b665580ad09a2 0x2b411ec4d101e9 0x26c26e8caf189e) (w 0x21f2056c6bd001a 0xccc16ac87b0006 0x32bc62780ad09a2 0xd82056c6bd001a)))))))) (q (q (q (q (q (q (q (w 0x1cf438680c7036a 0x31405a888d00b2 0x157c042810915c2 0x2fc419c829d0ac2) (w 0x2b2c56f8a6b0636 0xbd40be801b1956 0x3d409b837f0b56 0x16633b84dd09a2)) (q (w 0x261c07a825312ed 0x94c01a40c7826e 0x9740258a6101e2 0x32bc62780ad00b2) (w 0x3404d801b09ba 0x219201ac4d70d7a 0x12c129805989ba 0x135c4bf89031352))) (q (q (w 0x3840da8974815b 0x4fc40640f18a1a 0xbd456f8a2b0556 0x2b0c3b78d10826f) (w 0x2b9413a84a506ca 0x1c1c38587d10b5a 0x221c09b88a90076 0xc245800d01e2)) (q (w 0x25ac65584d1131e 0xf7432d8ad9136e 0x2b448180771352 0x2dca006c4d712fe) (w 0xe044c7822f0482 0x1dc006895109a2 0xbd448189a91956 0x16426b897f015a)))) (q (q (q (w 0x26c6578c4f006a 0x3cc07e8a68801b 0xd643282f500b6 0x9a435f84471389) (w 0x2a1407c80c90992 0x20341a180ef0556 0x2b7c5f882a5027a 0x254412a8a691596)) (q (w 0x267433b898f020e 0xd601a82f51206 0xd44ce80091815 0x271400682fc806b) (w 0x1354432403b8012 0x25fa056c25300b3 0x240c4d480ad099a 0x26c00680350096))) (q (q (w 0xec4c78c4f195e 0x3ca01dc6c9006b 0x268202dc2f500b6 0x261435e80ad8012) (w 0x168413484c88193 0x251c59d837f088e 0x2b2c152849716b6 0x20340b8819101de)) (q (w 0x4f418d83430582 0x4c33b828b15be 0x3c606484cd05ea 0x1e4458f8b7d0535) (w 0x3bc43f850d12ca 0xc6c02d880d10b6 0xbd447c85c3027a 0xcd456f899507ba))))) (q (q (q (q (w 0x324266897901e2 0x10842388b6c80b7 0x127c13a804f0a12 0x261404a848b06ca) (w 0x1f243bd8a4709aa 0x26644af83dd0536 0x23e432e81fd0b86 0x13e02d804b132a)) (q (w 0xe44102850d0675 0x75c1ba40958cba 0x20cc04a887f0193 0xbb43ae873901ee) (w 0x13c42d82f90532 0x4c36885f5128e 0x16c02581fd0b86 0x216a027c8f9132a))) (q (q (w 0xc4c2825309aa 0x23e44ca804f1342 0x28ca027c05b0096 0x261202dc03b001a) (w 0x16c4d08009099a 0xd404d804f12f2 0x32bc006803b189e 0xd63658946801b)) (q (w 0xee00486c10669 0x13e32b865512f5 0x15f4123842302e9 0xc8202dc56b0bda) (w 0x13744c24095820a 0x170466b409b90b2 0x3c619b897881df 0x3ce26d84dd09aa)))) (q (q (q (w 0x215a07cc49b0479 0x3cc42d80f909ae 0xca2079ca21066a 0xc8c260832d04a2) (w 0x3f635f80f281f3 0x2fe26d80bf099d 0x126c18280031619 0x3f426a80f3017e)) (q (w 0x219436480f2817f 0x185c02d40bf817e 0x174c00683230cee 0x3ce0f58c8c80b7) (w 0x22a207ec1211825 0x41e4ce898f13a2 0x3a09bc03b1309 0x1af419a400f802a))) (q (q (w 0x261a09fc99d002b 0x64007416382c6 0x3842868256801f 0x134401d89768033) (w 0x251a01dc94312f2 0x13445ad41759702 0x6460ba898502fb 0x5d40c884d10415)) (q (w 0xc05583348323 0x4da01dc03b0322 0xec26b8947099a 0x4de0048a4a8077) (w 0xc8419a80d304f1 0x3dc27b81f514d6 0x1df43bb873f01de 0x11841ab883301b2)))))) (q (q (q (q (q (w 0x342eb88f90516 0x196c2b78013017e 0x1704266897907ba 0x12c4ce8137130a) (w 0x36633b86870076 0xf041e381311141 0xcd412181a70352 0x23e41ab80771466)) (q (w 0x36421f887f195e 0x52c00683dd0b82 0xec4ce8013017e 0x261426689790096) (w 0x3662c782b7026e 0xe5c13f87e30fcd 0xf041e3828b01a6 0x6444081d90056))) (q (q (w 0x261c47d86750242 0x134405f800d12f6 0x313c0278caf1956 0xac35e82ba8033) (w 0x52c00681a301a6 0x4ac19a8019017e 0x135c6278013195e 0x3de025803b01b2)) (q (w 0x34c23082591049 0x240c438802b0516 0x16ac65583dd01ee 0xcd400c86770d0e) (w 0x313c0098caf0256 0x12c01d80d909ae 0x6600680bf0242 0xab418c82fb0e09)))) (q (q (q (w 0xa2c069839704fe 0x76401583c1078e 0x135c00c88f510f6 0x12c6578cab189e) (w 0x48433a80d90076 0x5200cc00d017e 0x25fc62780130256 0x135c01d804b195e)) (q (w 0xa34448401581b2 0x6a455a82ad0526 0x143460d8b030f2a 0x6400a848b01c2) (w 0x32ac05f800d0242 0x32bc0958335009e 0x12c01d8c4f0026 0x23da00ac0d909ae))) (q (q (w 0x32bc627801502c6 0x2fc06c84d109ae 0xd5c6278c16802b 0x12c00a80bf001a) (w 0x6461a80148033 0xd5c03f4019995e 0x1ed429685588057 0x48423e826d156a)) (q (w 0x2fc00c800d0056 0x7fa01dccaf002a 0x18cc31a84770816 0x1ed44f684bb0ab2) (w 0x2ad429783f713b2 0x41c0f487070e0a 0x1dc5bd86551152 0x26dc48189a90f0e))))) (q (q (q (q (w 0x1b3c027c4b10aa2 0x19d419184c10076 0x16ac006802b0242 0x2a0c00482d10ba6) (w 0x32bc00a80bf0032 0x1fe36788868077 0xb443c9803b0a0e 0x36600a80190012)) (q (w 0x64004807f05a1 0x1b3c168407f802a 0x3de00a80190012 0x325c2938b070db5) (w 0x89c1f083db0dda 0x11f45fc83590e0a 0x26a4027807716f6 0x141c07b89b71206))) (q (q (w 0x3641cb807f036e 0x48433a83230982 0x174c2d5800d0056 0x64541800905a2) (w 0x13e6578015017e 0xf1c3b281a717d9 0x1fe1cb827f065a 0xa7401d85811501)) (q (w 0x1fc1e083bf034e 0xb9c325846115d6 0x41404a831b0516 0xac54185d3009e) (w 0x19d409084e1195e 0x3400980190962 0x154402580bf0296 0x11f441e4019802a)))) (q (q (q (w 0x645fe80148057 0x660058300802b 0x31a01dc0091619 0xec4c284d7195e) (w 0x5405f814b0012 0x15ac01e8c448077 0x313c01d403d8ba6 0x180429d8b7e8077)) (q (w 0x13d401e805f098a 0x15ac01d84cd084e 0x2c067864b0ba6 0xc8c00a83030602) (w 0x17fc350400b801a 0x2e323800b001e 0x3ca01ec1b113c5 0x5c00785ff195e))) (q (q (w 0x5418186770016 0xec2e9856b1886 0x13e3e881728017 0x1fe28a8521001d) (w 0x1a7c02f80190e9d 0xa0c2618c8d0bfe 0xc8c33b857d031a 0x133400a8303001a)) (q (w 0x32bc2e9856b0076 0x310a005cc430016 0x2e00582870afa 0x2ca42d18caf00b5) (w 0x19dc05f814b09a2 0xc0c26685d30ad6 0x2e01d800b002a 0xec26684d10089))))))) (q (q (q (q (q (q (w 0x26a405089028033 0xd3465786c9008b 0x2c05f800d002a 0x1c340aa405b8032) (w 0x32bc47c405f8eca 0x6402d89950142 0x2fc0068015069a 0x2e005803b09a2)) (q (w 0x64a00cc34d13c1 0xee08c81cd13be 0x16e35f800b1641 0x1cc5c1805510d5) (w 0x69c0a981590232 0x2c344c24055876a 0x54c3aa82c6812b 0x1af406840c7869a))) (q (q (w 0x1141a9400b8016 0x2a0c2eb85d3133a 0x3405f8015069a 0x261a005c05b0016) (w 0x30c2006c8a30a8a 0x135c47a40158006 0x240c61e880b002a 0x1162f7804a802b)) (q (w 0x93202dc6690431 0x2b8a05fc6690232 0x2b4431b8635150e 0x39c3fc87d11002) (w 0x23e073808e81a3 0x12a00ac0151845 0x181402540d981f6 0x3de56f804a81e7)))) (q (q (q (w 0x12a07dc2090095 0xd1402541058632 0x4c618d804a820f 0x12a07fc0ff0095) (w 0xc840254137863e 0x406080804a831b 0x12a0c8c2f50095 0x83c02541a385ee)) (q (w 0x7a6109804a836b 0x12a0f5c2150095 0x2a7402541fd9596 0x33e18180ce83ff) (w 0x12a102cb4d0095 0x4bc02542098dde 0x5ae0b5804a825f 0x12a105c9f30095))) (q (q (w 0x29a4025420f97a2 0x8565dd804a8427 0x12a0e7c1cf0095 0xc0c08542199802) (w 0x8be18182f88217 0x12a11ec3030705 0x2ce402542418e62 0x4ae095804a848f)) (q (w 0x12a126c5870095 0x71c02542578c36 0x976515804a838f 0x12a0b0c1610095) (w 0xc0c11142698866 0x15e02b804a8447 0x12a09ac1350095 0x594025426d8546))))) (q (q (q (q (w 0x6fe0df804a82cb 0x25f2025c0ef0095 0x2642077c9810016 0x4746764027804e) (w 0x9e60fb830a84eb 0x331a13fc07302f5 0xa0e174832f048a 0x264a02fc05f065d)) (q (w 0x173459642878d7a 0xe5c131876315de 0x2624114834d0782 0x77c418428b8016) (w 0x1b24596898505ae 0xe5c131876315de 0xa0a131c229069a 0x7dc1a68a910736))) (q (q (w 0x98c4c441f783f6 0xb2c59641fb8016 0x2bbc14581fb077e 0x256c4c581f70ec6) (w 0x2624114834d0ce6 0x2520fdc98f0016 0x7ec4a7897709ae 0x534520896483f7)) (q (w 0x1a8c35285f309ee 0x4cc5c2889e84c7 0x52c465897709c2 0x2bbc0fb81f28507) (w 0x7ec3a987590dda 0x19cc4ad898b0452 0x7ee1a6800b1312 0x59c43e84d70505)))) (q (q (q (w 0x7ec47b42839196 0x10544c981fb8506 0x95c141cb0d130a 0x2be4496809b09ae) (w 0x227a04dc551130e 0x2622145c89d0006 0x1b8214cc0ef0006 0x3ba14dc1cb03ce)) (q (w 0xc06a42a3864a 0xade00d8b9a81ab 0x54a160c3f302e5 0x1f440ca42d19476) (w 0x26420cac65f146e 0x2c7c1b942ed89ba 0xbb6176809485df 0x8d4175421d843a))) (q (q (w 0xbd6004899085d7 0x24b217bc00905d9 0x264207ec33101fa 0x484063406980d2) (w 0x4f609e820e818f 0x852049c2250125 0xc240ea420f83d6 0x6a408642258fa2)) (q (w 0x5cc227800e821b 0xbe627b85190a22 0x542e8810d1629 0x43633186511956) (w 0x13243dd83ff0071 0x18f432286910886 0x13dc35286a90ac6 0xcac08886390946)))))) (q (q (q (q (q (w 0xe600d884f0652 0x1ad20f3c5d103cd 0x20d4300829d00a2 0xf5c14680c3078e) (w 0x69c14a801307ba 0x542e88077030a 0x6cc33186511956 0x5403b85d1030a)) (q (w 0x43433186511956 0x28c44a04051962a 0x1d9c14040c38462 0x16c42a88010352) (w 0x4641ad82310186 0x134c192410d85d2 0xffc2644231962a 0x8f40bb42818cfa))) (q (q (w 0x1344433417787ba 0x8c413780f5053b 0xbec26982f685f7 0x2414142318462) (w 0xa0e13781230462 0xe2217dc1f7129d 0x6b4444883f0a36 0xc064f181a70352)) (q (w 0xa5c21d84ff1561 0x253c0b9832b18c2 0x1f443768ae50ff6 0x1c1c382870b146e) (w 0x13040d9827f02ae 0x19cc1a682e90646 0x55e2db80e70cbe 0x8a40ab828d107d)))) (q (q (q (w 0x22ac09980151386 0x26ec0b388890602 0x150c268898111ca 0x8c4137844f0506) (w 0x2c268898882af 0x191435a42838006 0xb3a14bc5430992 0x4440c987050dda)) (q (w 0x8c41a68015052e 0xc044558a010266 0x150c33e83ff0cde 0x48c47289ab1366) (w 0x15440ab80ef0506 0x55e118826f076a 0x28400a88e50105 0xd340ab826f1302))) (q (q (w 0x26042a183010462 0x20e118826f0246 0x28600184d103f5 0x20c05084d1047d) (w 0x194041c23104de 0x9fc41c415784de 0x39c2a882f90562 0x1f4414682330252)) (q (w 0x30dc40087f9156a 0x194c334834d0b96 0x8c40ab80e70106 0x16ac04888628507) (w 0x20f403981b3030a 0x221c240845f08ba 0x253a048c5430ac6 0x240c43183d701ba))))) (q (q (q (q (w 0x6141118a370ba2 0x1cc0bd81b30e0e 0x19a41a68887107a 0x55c07380830ca6) (w 0xa0c048828d0462 0x194c334834d02ce 0x55c110823101ce 0x20c00982950106)) (q (w 0x207c0a888a88123 0x2440d381df03a2 0x20c3298669069a 0x246118815701ce) (w 0x8945ec8bbd05d5 0x1f441ee80d10406 0x26a206ec7f9139e 0x8cc06e81518d86))) (q (q (w 0x21540618801156a 0x19a41a682e9186e 0x8c404880e70ca6 0x26f40418157089e) (w 0x662048c0830122 0x6a42d380cd0472 0x278c33e83ff0ad6 0x240c4de801310c6)) (q (w 0x8c42d585d10b96 0x24404181570442 0x120415885628187 0x16c41c81a70352) (w 0x244061810d017e 0x55c11080e70a86 0xd341da86950aa2 0x20c32986690462)))) (q (q (q (w 0x14fc06780168107 0x3340f882c2802f 0x2a3c66a81f50266 0x19f400b800f0bfe) (w 0x4c4de88630ad6 0x542d580830646 0x172c26988650ba2 0x24411082a28123)) (q (w 0x244c740918b76 0x2462e580910996 0x4cc4448b851155 0x5c40285ff19aa) (w 0x16dc4d9867d0ad6 0x260443389c3008e 0x24426584d30646 0x26aa00bc0130106))) (q (q (w 0x13444e180170b82 0x2844bf40178122 0x135c16280f50b82 0x5c048810f09ba) (w 0xa2c12482d48143 0x135c099816701ea 0x2c26e804d0136 0x2842b78013002e)) (q (w 0x5e048801705ea 0x1365df823d10ad 0x2602048c2171349 0x69c500809b93c6) (w 0x2861da855109a2 0x2fe50781170bd5 0x30e3528691001d 0x18414280bf0bfe))))))))) (q (q (q (q (q (q (q (q (w 0xb8c66a81550786 0x1d9441f88890e1a 0x7340d681a9002a 0x39c08c809b0076) (w 0xc8c5a589811156 0x9bc050834d0106 0x2d2c1db409b89a2 0x2fe041800f09a2)) (q (w 0x158c05f84430d51 0x26c2a284d11696 0xa7413780830142 0x22ec06983128137) (w 0x5dc2ba863503b2 0x17cc2ff885d07ba 0x273c3e885190d52 0x9bc34288570ff2))) (q (q (w 0x194c1a780170cd2 0x2fe0c1800e8143 0x542050c0830142 0x1aa42f985750bfe) (w 0x129431a84a109ee 0x1fe44e787d101ce 0x194c334834f0d0a 0x128427b80c3002e)) (q (w 0x39c3fc87d10106 0x19a41a786850142 0x30e04d80170ca6 0x158a041c083017d) (w 0x73400688a303a2 0x146435485ff0886 0x2843b384b10106 0x19a41a786851002)))) (q (q (q (w 0x20e04d80170ca6 0x2fe28c87dd0d51 0x1fe44e783dd0ae9 0xd3c334868501a2) (w 0x15cc06140cd8ca6 0x2b444a78083019a 0x19a41a786851002 0x26c05080170ca6)) (q (w 0x5e137809b00ca 0xc11081fb1321 0x8fc137801701ea 0x4a200bc26f002e) (w 0xcc00b40658026 0x8fa00bc01709b2 0xc4054816b01fe 0xc600b84d303ba))) (q (q (w 0x26ac43383dd0485 0x20e36182ba8067 0x38a04dc3dd10b9 0x78c0d4839f05b2) (w 0x219c44488ab107e 0x61408c849c8143 0x19a43288b15172a 0x11cc11a40c3911a)) (q (w 0xc4c031806b086a 0x291c14f84130942 0xf742bd87c90ef6 0x1944430881b10ba) (w 0xabc02d839880c7 0x19a4328806306b6 0x4641ee825a80b7 0x222445584371356))))) (q (q (q (q (w 0x16ac1f7805b10ce 0x2afc06282770992 0x14c03e810903ea 0x9a4022810509be) (w 0x191432386930be6 0x58406980850c7a 0x157412386a50d52 0x7640ef81d10ac2)) (q (w 0x126c0548241034e 0xc412f801709a2 0x7640f1803280b7 0x71c0f14063834e) (w 0x4ec264406b81a6 0x1914080880508ba 0x237c05f85630c7a 0x151428d86a5038e))) (q (q (w 0x6b40d988ab1112 0x32ac031806b0066 0x54268886700ee 0x5545798b2c8067) (w 0x132416681110452 0x158c22f845d0b52 0x3c4e1854305ae 0x17fc31e864514e6)) (q (w 0x1a9446f821b0392 0x2394655851b19aa 0x1344018886700ee 0xc52031c05b002a) (w 0x158c593845f08ba 0x14c2a182d714e6 0x18042ff800f1386 0x1aa40e4863d0d22)))) (q (q (q (w 0x16c65580150d4a 0x18c44481b311ca 0x14e268803110ce 0x4440f5813b0141) (w 0x191434f84c90b16 0x11aa035c4f70c86 0x29c312808d0c0e 0x270c2f9847f05ae)) (q (w 0x18f4035407d8d46 0x22240d9807700fa 0x270a035c83f10ce 0x1ac1f7841908fe) (w 0x157c5a584a107ae 0x1f9402984f70ab6 0x1c2c3e886f715ca 0x22240d981590e0e))) (q (q (w 0x219c03b8cab00c6 0x134441f8033002a 0x5c018825f00b6 0xa9c107808680a7) (w 0x51c28d8cd5089a 0xcc02980d303c6 0x97c02d84d1107e 0x982029c0170062)) (q (w 0x13fc3768b07044e 0x19bc1cf86d7089e 0x270c05082590e0a 0x56434885ff001e) (w 0x78c35286a90232 0x7442b08a011112 0xcc02981a703b2 0x32ac12f83b50aa2)))))) (q (q (q (q (q (w 0xc443380771376 0x134441f805b002a 0x2640b84033802e 0x592017c423005e) (w 0xb8401781e9006e 0xbe35186430d26 0x6a45a489c902a9 0xe5c10388ab0232)) (q (w 0xbc30083c111ca 0x13dc28d888903c6 0x126c2a184810ac6 0x1dc4728cab04be) (w 0x77c00a803110ce 0x134402d80470066 0x17fc007402f802e 0x2d2c35286a90d22))) (q (q (w 0x239409584d1005e 0xbe02d801709a2 0x128c019cbcf10b9 0xa0418640379576) (w 0x444114822702e6 0x18e4244832d0656 0xe5c023c44f006e 0x156c28d84f7002a)) (q (w 0x2443e888010ece 0x19a434287f9139e 0x5fc0188cab0ca2 0x14e12f802f00b6) (w 0x18e25082a90135 0xc8c260829b0e91 0xcc0fc81d480d7 0xa41ce839b00d6)))) (q (q (q (w 0xdc023848f00c6 0x24402983c30596 0x2ad439f87d1139e 0x1a1440087f90ece) (w 0x32ac00a803102fe 0xbc328866900b6 0x158428d84f704be 0xba014c44f0ab6)) (q (w 0xc412f851b0106 0x5cc11381e68067 0x113c27b86510066 0x1fe43e888010e7e) (w 0x174412f8cab186e 0xbc334805b002a 0x5cc11380388067 0x13dc32880310552))) (q (q (w 0x2ad43b3855b0ac2 0x30dc3fc87d11002 0x542e8825f1956 0xde017866900b6) (w 0xb4c1e183970576 0x158402d80150596 0xc412f851b089e 0x35c06d88428073)) (q (w 0x2232002c00502e6 0x9940458061016a 0x4dc13681f503d6 0x1e22023c32b05ce) (w 0xffc33e8355031e 0x94418682110d1e 0x11c11482270396 0x15bc19184c101a6))))) (q (q (q (q (w 0xe5c01b80f90222 0xcc16580390786 0x157c2ad85610a32 0x200439f87670052) (w 0x30dc3fc87d1000a 0x16c00a85d11956 0x13dc28d844f0cd2 0x97c00b802f0ca2)) (q (w 0x3ac42140058062 0x14000817301ca 0x146c27b86510062 0x30dc3fc87d1089e) (w 0x542e8825f1956 0x6017866900b6 0x221407080510941 0x1fe43e8800110c2))) (q (q (w 0x32ac00a85d1186e 0x13dc017866900b6 0x3c018825f0a36 0x542000c5190a22) (w 0x194425286350aea 0x30dc3fc89cf0fa2 0x32002c6690ba2 0x1540aa85630232)) (q (w 0xf7442e805100ee 0x2ad42f98003000a 0x3c2ff84431002 0x1aa435286910062) (w 0x17446558c370002 0xbc334805b002a 0x744061400584be 0x71c041400d83be)))) (q (q (q (w 0x3c2ff800501a6 0x1a9434886a90062 0x16c12f80170002 0x108c2f54005805e) (w 0x7640064029854a 0x5412f8031034e 0x36017805b1956 0x168c0f981970619)) (q (w 0x117c22e8b15010e 0x15fc00685630902 0x7d4152802903d6 0x1aa401880d3042a) (w 0x4352863d0392 0x30dc400873f002e 0x542e8825f1956 0x108c017866900b6))) (q (q (w 0xa4a014c0050a86 0x120422e8b150146 0x18f4018800d0ac6 0x2ad400086a50c8a) (w 0x97c6558c371002 0x19a402d80150ba2 0xa40028543005e 0xe7c03b8c7e8003)) (q (w 0x262412b80151956 0x6a419180fd0016 0xc407a816705aa 0x88409181350516) (w 0x126c00188cb002e 0x96a002c00104be 0x77c0fa883100e6 0x543238241020a))))))) (q (q (q (q (q (q (w 0x58c1ee85b104c6 0x3f416a8005058a 0x262409a81670516 0x88446581230016) (w 0x126c001800101ea 0xc8c00b803104be 0x1bc285824e8003 0x291c0ac89650626)) (q (w 0x1f2455a8a530ef6 0x159c2d887cb0f82 0x1e42002c0e107ba 0x24041ee85b105de) (w 0x16c40a6400d8cb6 0x44c08e86d4802f 0x18ac31c8b028053 0x108c2158522805f))) (q (q (w 0x400d892c8067 0xe61068095006f 0x3cc15581390181 0x1aec5af4047839e) (w 0x14e35d815a80a3 0x57a02ac0570279 0x5202dc21d09aa 0x134c02d4061836a)) (q (w 0x11ec015405b843a 0x87426a8bee8057 0x18e004805b80b6 0x1af417e406b82b6) (w 0x2602035c06b00fb 0x16c25886bb004e 0x5ac0ad84d909ba 0x1ac0ee818d03da)))) (q (q (q (w 0x20e35e815a80d7 0x16c25882b9004d 0x21e35f815a804f 0xacc495803100a5) (w 0x1ac07f805b0572 0xc426e89c28063 0x12c409180828117 0x22c01880ff00b6)) (q (w 0x21a018c4dd00d6 0x3fc018897900c6 0x16c19f806380d6 0x195c1648a748107) (w 0x364069899d01aa 0xc4031806b01fe 0xc602d808307ea 0x3bc02d800900a5))) (q (q (w 0xc403580ff004e 0xa640d5815a804f 0x2c34184b101fe 0x16c018806b004e) (w 0xc61788a04804f 0xc4029c4d505d9 0x35402940318d06 0xbda018c0310d06)) (q (w 0x14e092868309aa 0x14a018c03112fd 0xc626d80310d7a 0x14e2a585491335) (w 0x1d202dc0090071 0x2d3c06a406385fe 0x14e2a2805280d7 0x7ca03ac66f0489))))) (q (q (q (q (w 0x125c008408386ae 0x21e1c981ee8023 0x3b2045c35704e9 0x197c18b40998cbe) (w 0x2861ab83068137 0x2a2a051c34b0229 0x19c40c080170d2e 0xbcc00a80210ace)) (q (w 0x2443ce87d315ca 0x273c1b982e50ade 0x16c42458a990f32 0x861ee80d50cae) (w 0x52048c2df0029 0xb6c00a40a781f6 0x2d617180148153 0x5205fc5d90029))) (q (q (w 0x1ec00a40c184d6 0x1e603c801480f7 0x52061c23b0029 0x92c2ee401584e2) (w 0x3362d88262818b 0x13a2047c65f011d 0x1c389816f0822 0x202003c0bd0086)) (q (w 0x14a413e855908ea 0x2a8c21e8235000e 0x1bcc3ad8a4718da 0x4b436a86db0ff6) (w 0x65438381590086 0x1e05e80e70132 0x4b40c58a030ff5 0x1c1c0ac8043000e)))) (q (q (q (w 0x1e05e80e7032a 0x7c50c86390f1d 0x7e32f8023004a 0x1c5c277875704e5) (w 0x56400f80070312 0x39c32f81950e0e 0x1c429886b8800f 0x1d454880b7056a)) (q (w 0x1bb440784ef0eae 0xe7407387150e2e 0x14a430986b8803f 0x2064636843d011e) (w 0x8e3b087670fa2 0x22941468073106d 0x2fbc005894b11ae 0xe2c0118a91045a))) (q (q (w 0xe343a2839d0cde 0x8e0738159070a 0x203c54882b50d71 0x23c3ca878b0ece) (w 0x5bc20f841d09da 0x39c00f8023030e 0x1d141ce87110cde 0x156200fc385071a)) (q (w 0x1bd42948081014a 0x10e435585588047 0x1c643d881870046 0xddc25187950fa2) (w 0x197c0ac801f0c66 0x7e388838d01ce 0x18cc15a85290d71 0x2a8c54889e507c6)))))) (q (q (q (q (q (w 0x1bb4407831118da 0x1c1c3828a370fa2 0x1d14393839d003e 0x19bc1748a5d0052) (w 0x39c32f8113023a 0x308200fc38d070a 0xba41a680e9147a 0x6dc00f80068047)) (q (w 0x2652003c119069a 0xef200fc0bf002e 0x2bd466c4025870e 0xa6338811f07fa) (w 0x250c000801b1255 0x9ec00082b68087 0x273c00b40719a2e 0x1c453f40178eee))) (q (q (w 0x1d605381fc80e3 0x20606180790029 0x23e0618145037d 0xaaa04cc12f06a1) (w 0x1a1a03cc07900f6 0x5f452d407b817e 0x2bbc0fb8082814b 0x19ac3a987590dda)) (q (w 0xf445440838452 0x104094403d9272 0x131c23540b78026 0xafc242854b034a) (w 0xf0c16e800f057a 0x71435483ab0bfe 0x2f600988df0436 0x30e27b86c9016d)))) (q (q (q (w 0xe9c3528abf0511 0x4c01e80cf8436 0x35e1d3812681a3 0x141406186c901a1) (w 0x22433c84f7180e 0x1a1a061c0a5099a 0x31633c800b018a 0x2f2a068cbb704a9)) (q (w 0x36641e85f3002e 0x26a41ee80c90d52 0x1b2400989b1110e 0x1a1c2d5800b09ee) (w 0x4a206dc5050cf2 0x4c443803d038a 0x301c28280db0d92 0x133404484f70186))) (q (q (w 0x33a061ca2d014a 0x2a4a067c6790026 0x64c0ac809d0222 0x3c0298171040e) (w 0x1a4c2ff86010e1a 0x1a9435487650d22 0xec4a788a103ee 0x24bc11480770106)) (q (w 0x8bc4af8999019e 0x2c4cb866b12f2 0x314009885b06c6 0x318456e801e801f) (w 0x32435488330be6 0xf742d5800b132e 0xee00980bf132a 0xfa4040803f0555))))) (q (q (q (q (w 0x25c0f282a500f2 0x35c0bc82e102e2 0x191c3498a0f03c2 0xedc35286a90252) (w 0x34433c8687017e 0x216c01d80130216 0x19e43438979133a 0x69c4f18d008077)) (q (w 0x7a01fc0130252 0x4a42f981a7000a 0x265c4af89990d52 0x4c05f89950016) (w 0x24bc1a6803f10fe 0x25e400786870076 0x133404480c310b6 0x1633c80a509ee))) (q (q (w 0x16002813f181a 0x3e1d481c50781 0x318200fc38f04f1 0x140ae4017802e) (w 0x400d893a800b 0xfe1ef81688037 0x254c029c01b16dd 0x270c00280a50103)) (q (w 0xf1c04886b28113 0x134404440978026 0x134c0ae4005800a 0x1600284d5000a) (w 0x1bb4537802d129d 0xb6247838d146e 0x226247848d04cd 0x1c141cd839d0059)))) (q (q (q (w 0x641688b030e0e 0x37c0db896d02a6 0x197c339834d05d2 0xb6009828c8033) (w 0xfe1ef8327007d 0x572027c04f0ec1 0x5c2040c9c30102 0x4c103409d8026)) (q (w 0x30e0098374814b 0x15a064c0130191 0x4c02a40578026 0x15652d80808027) (w 0x62040c0a50781 0x26dc4438023000e 0x1b2443289b112fe 0x1e19184c1181e))) (q (q (w 0x2ad413f802d1065 0x21fc4ca89650f2a 0x66003885b12f2 0x2c00c834d0729) (w 0x2f7c060833c8033 0x24ba011c1430752 0x6401189390d92 0x1ec26684d10962)) (q (w 0x1a00cc6790d0e 0x2e1445040078016 0x1c42d897910fe 0x12340b684f0800f) (w 0x156423b8b870d1a 0x2c7c3d881410aea 0x13bc1008a5315ca 0x14cc3c587910fa2)))))))) (q (q (q (q (q (q (w 0x19ac2b3800d07ba 0x221c45481b112ca 0x1b2443289b112d6 0x134603865f181e) (w 0x2d403c80148047 0xa8410f883303ea 0x2c7c0088bab18c2 0xcc2798a5315ca)) (q (w 0x159c01d878b0f22 0x25941ee86090cd6 0x267443f8995125e 0x8c42d8979132e) (w 0x1a5426884cd0016 0x19e434385ab00f6 0x12c403d8019000e 0x1e26684d10cf2))) (q (q (w 0x1c008cbfd02e9 0x24404040078962 0x219200acab9038a 0x6619186c9007a) (w 0x1f440a780730485 0x14cc0d8802b107a 0x22a41ee80c91202 0x1b2443289390f7e)) (q (w 0x546038c0f0032 0x19e403d86870b56 0x660038bfd099a 0x318449780c91065) (w 0x1e443b38ae5039a 0x22841ee84a10f2a 0x16dc03d8015132a 0x25e44cb899d01ce)))) (q (q (q (w 0x2c00c885b128e 0x1c26884cd0cf2 0x6605a8c02800f 0x13440028b5b000d) (w 0x292c606800780aa 0x1e003805509a2 0x3e007802d1051 0x8e0fb811d009d)) (q (w 0x156424783f91969 0x2b943da84a31782 0x1c1c3858ab50fa2 0x1dc4ba815907b2) (w 0x8c02f402b807e 0x20c114894f089e 0x2dc007807f05d2 0x6dc0dd88a9110e))) (q (q (w 0x26dc4b5865f0362 0x26c4335807706c6 0x2f82007c6cd0016 0x294c25181730c6a) (w 0x1c1c382846f0fa2 0x25d40ac802b0816 0x302a011c66b00ee 0x8c0de8951001e)) (q (w 0x25ac4db87bf06c6 0x197c36488651362 0x2c0d784cd180e 0x8e5b884a0801f) (w 0x1f445298b430945 0x56420587070e0a 0x2245e0402b92ea 0x1c2c3e88ae50946))))) (q (q (q (q (w 0xee03b80230e0e 0x1d9c335822905f5 0x66c0ed403d95a2 0xf0404383a30c02) (w 0xb045e0404d851e 0x22c01e877d0f2a 0x4440d3804d125e 0xf5c01d819302b2)) (q (w 0x265c4cc895f0046 0x1dc1b180e70016 0x8e12989950cbe 0x8ac2cf87cd1659) (w 0x11c425081730816 0xf4061892e8077 0x20cc0d3803b0f2a 0x8c311847f0056))) (q (q (w 0x6bc33c86cb128e 0xd8c073899912be 0x25e432f885b00ee 0x19ac4ce8609099a) (w 0x2c268800f132e 0x1c268800f1496 0x2d92002c055000a 0x152003c1d9012e)) (q (w 0x1a4002c00509aa 0x3c029899e801f 0x2642007c9531386 0x1b2c00740238382) (w 0x24c2ce400f9386 0x1e5431b87cf15a2 0x143403581d3032a 0x122c073865f0722)))) (q (q (q (w 0xe8404f402b81aa 0x944ea86b90d36 0x2b4440b806d003e 0x13f43d08a97156a) (w 0x14f404d8c270a12 0xa432c811b0d16 0xc3a00fc0e70916 0x1c1451b89d90176)) (q (w 0x272012c1550e0e 0x6c4a940298122 0x1402d403b938e 0x1366068a4a807b) (w 0x24590403d807a 0x1402d8334809f 0x263c01c828680a7 0x15440294055800a))) (q (q (w 0x17e007803d00a7 0xb1c3ad870d0559 0xac26b892a80d3 0x1dc1fa8025023e) (w 0x6bc03489351266 0x2c5c26080df003a 0x1964007800b00aa 0x2d441e40258722)) (q (w 0xe5c0d381b3078a 0x24e44a880cb018e 0x19641c880250d7a 0xf402a80df00be) (w 0xcd426b8042804b 0x1af4015c55101aa 0x22a2034c00f00aa 0x143402e811b0292)))))) (q (q (w 0x26c44a884d712fe 0x94015865900d2 0x3c00580df00aa 0x14c0074025807a) (w 0x14e17688588057 0xae01e86bd0055 0xac018c03110c9 0x17a012c00f004a)) (q (w 0xb52012c0250d82 0x1af4445405584de 0x94443800500aa 0xe44c94025807a) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139103321989175),(1,16979255381),(2,14429388853),(3,1013416031312650280),(4,2072663),(5,2040039),(6,3800484193329771479060),(7,16643981365),(8,136902083264576),(9,8449577165794013380660),(10,106113543675944),(11,2292179711696996194215256488353809),(12,106113409359912),(13,1139547060267655288),(14,15099961385),(15,1393957205799710877067307487429767655330144281),(16,463926292795531286),(17,136353804157048),(18,10469965877),(19,12953264180),(20,869296994543583272),(21,8053989429),(22,12953313425),(23,227806658968441818881730986004),(24,16711024664),(25,1008927826794635420),(26,123158188138592),(27,1139534415145738326),(28,14362312790),(29,1117016410968490048),(30,15033368629),(31,31435465893739871569346565),(32,725166958697775132),(33,1139534415010627648),(34,11946467380),(35,616558824106055749874933071924),(36,16644489270),(37,15385093519763170828340),(38,2064608),(39,8322293847),(40,2031741),(41,117655797940248),(43,1031430430359216180),(44,136903626981400),(45,2072790),(47,8322482229),(48,125905154768936),(49,1139516821147476115),(50,139102986444960),(56,121),(58,100616924201000),(60,80274080735272),(61,136905708314664),(62,1835133),(66,954848893111279751),(71,968374534258720808),(74,15034138710),(76,8560320691075139412020),(80,279793189258058012312113192982),(81,255041945365559174463708405780),(82,106115691282591),(83,95118829191208),(84,106114751782952),(85,1572989),(86,123153624596567),(87,15385052987366054330388),(88,15033958496),(90,106114751537192),(92,3210116305583805472799),(94,626466879146707611769562718365),(95,136904835899432),(98,136904500240425),(102,76473781926588442736828441),(106,8322211925),(108,39381300319441063247035690579487391769),(120,1139533865390080096),(121,1121500773102043188),(123,12282011700),(129,463918594066292761),(130,11946721332),(131,1107989974219931700),(146,16913473660),(152,11946590260),(174,16644833400),(175,16644833376),(198,11007066164),(200,12282388532),(209,12550823988),(220,84931392511760914035556374),(225,84628386293598462681448465),(245,125905155432500),(254,12282265652),(255,100615851122740),(258,139100100599860),(260,9150409302313867870260),(261,126034354072506568653963316),(265,12282134580),(268,1139516819335446580),(282,32039670540121858879045636),(283,279791375352774713710267760657),(294,9113736533434378256436),(301,17282012679044234912215606724978196488),(302,10537295924),(328,49187358565167906968323662714765377540),(336,13134550210374361849892),(341,9798992004),(348,8120885333),(349,702645112270397461),(386,138552828133500),(398,136903492763744),(410,138555176222816),(515,126457663250566),(543,8264843990133075779605),(608,1491011),(715,136352327729265),(773,13208400243661388660815),(875,16926990787607296603267080),(880,1823994134176776196),(963,106113543307280),(1202,12544240884268098887705),(1315,3514709),(1372,106114684543133),(1382,136354475253880),(1399,3481897),(1406,106115154313375),(1449,7822122132367738052740),(1450,15033303105),(1509,12101532540045589946385),(1527,2031713),(1534,1572961),(1582,3800484189481279455252),(1584,12101573076290526978065),(1659,12952412193),(1677,9076667379610442629270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695509 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x15600784d70079 0x24e4454834d0171 0x22a2003c007002a 0x28c00f893915fa) (w 0x26dc4b58007003a 0x39c00589b10ce2 0x25fc360895103b2 0xac002898f00aa)) (q (w 0x3c012805f007a 0x16007802b0062 0xe001804301e1 0x1e4c980371289) (w 0x12007c0a90051 0x13344e3400580e2 0x132c058401d80e2 0x7ac009401f97fa))) (q (q (w 0x572009c00503fa 0x1c400e801f0036 0x1c4011401b899a 0x16a00ec1250036) (w 0x11a00dc01d0036 0x14109805701ee 0x7e35f801a803b 0xa42011c0510035)) (q (w 0x1af400d40258e56 0x8c00dc01f063a 0x54c01781b8803f 0xa603889c28047) (w 0x14a015c01f12fd 0x1a0c01580d500b2 0x632017c6bf17de 0x2f444340378132)))) (q (q (q (w 0x25fc2a884f70a0a 0x10410c403d803e 0x144a880d301c2 0x1b8457780248083) (w 0xfc3858113023a 0xf402081c30046 0x1b5c454878708fa 0x1a1c2d586730ade)) (q (w 0x1ec114807706ae 0x19e44e286cd12a2 0x7c4bf80d50072 0x8e002800b1362) (w 0x6ec0d887871151 0x1afc36689510046 0x13045f7802f1272 0x1400f80368047))) (q (q (w 0x960028061017e 0xe2011c6c90045 0x814052402f81aa 0x140e283c11572) (w 0xf60028104806f 0x64201fc0050319 0x140d14041800a 0x11e00280f28087)) (q (w 0x822029c00503fd 0x141054055800a 0x176002810680b3 0x11202fc0050425) (w 0x141264045800a 0x1ae002825c80d3 0x12a02bc00500ad 0x14030404b800a))))) (q (q (q (q (w 0x9e002802680c3 0x29a036c0050261 0x1403a4073800a 0x16002808e80eb) (w 0x1fe03884d11385 0x354011899d131e 0x9c05540818056 0x2672040c08110ca)) (q (w 0x1a203fc07f0046 0x40c03d8061017e 0xae44e1800b1362 0x1fc4c7801f12fe) (w 0xd2030c9390102 0x8c030885b004e 0x1a63658060806b 0x96011802502bd))) (q (q (w 0xe7c36b8cf70141 0x1de03b83570232 0x21fc21f82371065 0x1dc4508037005a) (w 0x267c00589970452 0xd5c034894700e2 0x25e403089a1004a 0xd40a58023003e)) (q (w 0x165a012c0610d7a 0x1c435e89c70002 0x601284d100c2 0xc12012c335138d) (w 0x400f86bd00b6 0x1344024400180c2 0x8e0118001125e 0x24ac01786bd00c1)))) (q (q (q (w 0x6000801f0046 0x2d52011c6cb0051 0x8e365802309a2 0x8c01586c1005d) (w 0x152015c6cb0047 0x15c340805d028a 0x403889531322 0x2b34017402d8056)) (q (w 0x12c400f80711302 0x144182402f805a 0x12c401785510006 0xe015801f005a) (w 0x352008c02b0022 0xac4a180110156 0x4c4c74011803e 0xe200fc0010022))) (q (q (w 0x1af400080110026 0x9c00e4013803e 0x12c400880030002 0x14c15540018026) (w 0x11468d8b5300d6 0x1a04002805f00ea 0x422001c0270082 0x10c031806d008a)) (q (w 0x1c40ae4005804e 0x4e5fe80b08023 0x19435481d701b1 0x26a41ee802710ca) (w 0x1e4059401d8002 0x20f423680b503ae 0x6745e58559011a 0x16438e87770f62)))))) (q (q (q (q (w 0x4641cf801d09ee 0x1ac45481b10a66 0x26c40138865006e 0x44d483dd0016) (w 0x191c0fa803c803b 0xaec28280cd001a 0x25fc49c801d110e 0x21944ce89a91362)) (q (w 0x3600080270016 0x1a942648033080d 0xfc323864b010a 0x67c0d08073007a) (w 0x3c1df83c7014a 0x9c0058015000a 0x20ca002c4cd0cf2 0x1aa40eb85f3002e))) (q (q (w 0xf74013885b00ca 0x20ca007c001132a 0x12c3bb8c610032 0x9c42d800f09ee) (w 0x3e000899507ba 0x182c11a850b12c9 0x1f3c033806f148e 0x2bc62e825b0f92)) (q (w 0x191c01e81f50542 0x3c43f843f019a 0x159c33583dd0232 0x216c4bc892f1142) (w 0x1b244ca8999132e 0xc2d5800d000a 0x19e402684cd0d0e 0x4c01380110016)))) (q (q (q (w 0x312001c0950002 0x25400180110002 0x1635f804f0007 0x1f400280ad0005) (w 0x600089a88007 0x270c4c784d10005 0x24012400580e2 0xa2004c0030aa2)) (q (w 0xea4023400d8036 0x48408d89391152 0x254401880210222 0x26c4006897f0046) (w 0x400280290016 0xc038803a8003 0xac00384d10056 0x2400086bd0006))) (w 0x86bd00e2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  intro h36 h63 h64 h92 h94 h108 h120 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1810,Z2797⟩,⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R u121 Z3041 121)⟩,⟨⟨Z502,Z4029,Z502,Z502⟩,Z1282,Z2340,Z3424⟩,⟨⟨Z681,Z4121,Z681,Z681⟩,(R Z1496 u94 94),Z2583,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,(R u37 (R Z1888 u5 5) 37),Z2875⟩,⟨⟨(R Z349 u69 69),Z3972,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R Z2139 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z522,Z4047,Z522,Z522⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2375,Z3465⟩,⟨⟨Z760,Z4139,Z760,Z760⟩,(R u63 Z1573 63),Z2630,Z3724⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z980,(R u37 Z1914 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z421 1),Z3991,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1166 85),Z2196,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z556,Z4066,Z556,Z556⟩,(R Z1390 u92 92),Z2412,Z3517⟩,⟨⟨Z804,Z4159,Z804,Z804⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u36 Z2659 36),Z3775⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,Z1011,(R u101 Z1988 101),Z2999⟩,⟨⟨Z472,(R Z4010 u120 120),Z472,Z472⟩,Z1222,(R u108 (R Z2271 u100 100) 108),Z3325⟩,⟨⟨(R u108 Z604 108),Z4086,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1407,(R u108 Z2474 108),Z3574⟩,⟨Z825,(R u36 Z1728 36),(R (R Z2699 u100 100) u120 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R Z1815 u100 100),(R u63 Z2811 63)⟩,⟨⟨(R Z297 u69 69),Z3958,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1068 85),Z2064,Z3105⟩,⟨⟨Z507,Z4034,Z507,Z507⟩,Z1305,Z2346,Z3434⟩,⟨⟨Z694,Z4126,Z694,Z694⟩,Z1511,(R Z2591 u122 122),Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u101 Z1894 101),(R u57 Z2917 57)⟩,⟨⟨Z398,(R Z3977 u120 120),Z398,Z398⟩,(R Z1128 u94 94),(R Z2143 u44 44),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,Z1362,(R u63 Z2385 63),Z3491⟩,⟨⟨Z778,(R Z4144 u120 120),Z778,Z778⟩,Z1585,Z2646,Z3745⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z3997,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),Z2222,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z561,Z4071,Z561,Z561⟩,Z1395,Z2421,Z3524⟩,⟨Z809,(R u37 (R u1 Z1666 1) 37),(R u36 Z2663 36),Z3782⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3938,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1015,(R u101 Z1998 101),(R u57 Z3003 57)⟩,⟨⟨Z476,Z4014,Z476,Z476⟩,(R u57 Z1239 57),(R u37 Z2285 37),Z3333⟩,⟨⟨Z619,Z4094,Z619,Z619⟩,Z1411,Z2511,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1759 u100 100),(R u37 (R u21 Z2720 21) 37),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u36 Z1831 36),(R u63 Z2824 63)⟩,⟨⟨Z308,Z3963,Z308,Z308⟩,(R u21 Z1077 21),(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨Z512,Z4039,Z512,Z512⟩,Z1312,Z2358,Z3445⟩,⟨⟨(R Z720 u94 94),Z4130,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1519,Z2598,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z403,Z3982,Z403,Z403⟩,(R u21 Z1133 21),Z2170,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,Z1366,(R u63 Z2390 63),Z3503⟩,⟨⟨Z784,(R Z4150 u120 120),Z784,Z784⟩,(R Z1603 u127 127),(R u36 Z2650 36),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3925,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,(R u37 Z1959 37),(R u57 Z2949 57)⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,Z1193,(R u108 Z2255 108),(R u64 Z3279 64)⟩,⟨⟨(R Z587 u44 44),(R Z4075 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1399,Z2435,Z3560⟩,⟨Z813,(R u101 (R u65 Z1692 65) 101),(R u36 Z2667 36),Z3787⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R Z1036 u92 92),(R u36 Z2017 36),(R u57 Z3013 57)⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,(R u57 Z1251 57),Z2299,Z3341⟩,⟨⟨Z645,Z4098,Z645,Z645⟩,(R u21 Z1452 21),Z2551,Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R (R u36 Z1843 36) u44 44),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z336,Z3967,Z336,Z336⟩,(R u21 Z1085 21),Z2112,(R u64 Z3172 64)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2369,Z3458⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,(R u63 Z1560 63),Z2615,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z3986,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R Z2192 u44 44),(R u63 Z3237 63)⟩,⟨⟨Z550,(R Z4061 u120 120),Z550,Z550⟩,Z1385,(R u63 Z2399 63),Z3509⟩,⟨⟨Z792,(R Z4155 u120 120),Z792,Z792⟩,(R u64 Z1626 64),Z2654,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3930,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1000,(R u37 Z1970 37),(R u57 Z2953 57)⟩,⟨⟨Z465,Z4006,Z465,Z465⟩,Z1206,(R u108 Z2262 108),Z3319⟩,⟨⟨(R Z591 u44 44),Z4082,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1403,(R Z2457 u44 44),Z3568⟩,⟨Z819,(R u36 Z1723 36),Z2688,Z3810⟩⟩,⟨⟨⟨Z173,Z3948,Z173,Z173⟩,(R Z1041 u92 92),(R u36 Z2023 36),(R u121 Z3028 121)⟩,⟨⟨Z495,Z4025,Z495,Z495⟩,(R u121 Z1271 121),Z2330,Z3408⟩,⟨⟨(R Z668 u69 69),Z4115,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1484 85),Z2565,Z3656⟩,⟨Z896,(R u36 Z1775 36),Z2770,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1811,Z2799⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,(R u85 Z1060 85),Z2052,Z3052⟩,⟨⟨Z503,(R Z4030 u120 120),Z503,Z503⟩,Z1288,Z2341,Z3427⟩,⟨⟨Z687,Z4122,Z687,Z687⟩,Z1501,Z2586,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,Z942,(R u101 Z1889 101),(R u64 Z2879 64)⟩,⟨⟨Z359,Z3973,Z359,Z359⟩,(R u85 Z1108 85),(R Z2140 u44 44),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1341,Z2377,Z3467⟩,⟨⟨Z773,Z4141,Z773,Z773⟩,Z1580,Z2641,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3918,(R u1 Z90 1),(R u1 Z90 1)⟩,Z981,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨⟨Z429,Z3992,Z429,Z429⟩,(R u85 Z1167 85),(R u108 Z2198 108),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,(R Z1391 u92 92),Z2413,Z3519⟩,⟨⟨Z805,(R Z4162 u120 120),Z805,Z805⟩,(R (R Z1656 u94 94) u128 128),Z2660,Z3776⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3935,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1012,(R u101 Z1995 101),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z473,Z4011,Z473,Z473⟩,Z1225,(R u108 (R Z2273 u100 100) 108),Z3327⟩,⟨⟨(R u108 Z606 108),Z4087,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1408,(R Z2485 u128 128),Z3577⟩,⟨Z830,Z1729,(R u37 (R u21 Z2710 21) 37),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u36 Z1819 36),Z2812⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1069 85),(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z508,Z4035,Z508,Z508⟩,Z1309,Z2347,Z3436⟩,⟨⟨Z697,Z4127,Z697,Z697⟩,Z1512,(R Z2592 u122 122),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,(R u101 Z1895 101),(R u57 Z2918 57)⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,Z1129,(R u108 Z2156 108),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z533,Z4054,Z533,Z533⟩,Z1363,Z2387,Z3495⟩,⟨⟨Z779,Z4145,Z779,Z779⟩,Z1587,Z2647,Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z443 65),Z3998,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u108 Z2250 108),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1396,Z2426,Z3525⟩,⟨Z810,(R u37 (R u1 Z1672 1) 37),(R u36 Z2664 36),Z3783⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3940,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1022,Z2009,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3335⟩,⟨⟨Z621,(R Z4095 u120 120),Z621,Z621⟩,Z1412,(R u121 Z2516 121),Z3601⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z927,(R (R u36 Z1839 36) u44 44),(R u63 Z2826 63)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,(R u21 Z1078 21),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,Z1313,Z2361,Z3446⟩,⟨⟨(R Z721 u94 94),Z4131,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1523,Z2604,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z959,Z1905,(R u57 Z2924 57)⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,(R u21 Z1140 21),Z2187,(R u63 Z3225 63)⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,Z1367,(R u63 Z2392 63),Z3505⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,(R Z1605 u127 127),Z2651,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,Z994,(R u37 Z1960 37),(R u57 Z2950 57)⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1195,(R u108 Z2256 108),(R u64 Z3281 64)⟩,⟨⟨(R Z588 u44 44),Z4076,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1400,(R u64 Z2438 64),Z3563⟩,⟨Z815,(R u101 (R u65 Z1698 65) 101),Z2675,Z3789⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3944,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1037 u92 92),(R u36 Z2018 36),(R u57 Z3014 57)⟩,⟨⟨Z488,Z4021,Z488,Z488⟩,Z1256,(R u101 Z2304 101),Z3372⟩,⟨⟨Z647,Z4099,Z647,Z647⟩,(R u21 Z1456 21),Z2560,Z3620⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3895,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z933,(R (R u36 Z1844 36) u44 44),(R u64 Z2861 64)⟩,⟨⟨Z344,Z3968,Z344,Z344⟩,Z1102,Z2117,(R u64 Z3174 64)⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2371,Z3460⟩,⟨⟨Z747,Z4136,Z747,Z747⟩,(R u63 Z1566 63),Z2616,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z970,(R u37 Z1910 37),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z414 1),Z3987,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1157 85),(R Z2193 u44 44),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z551,Z4062,Z551,Z551⟩,Z1386,Z2400,Z3512⟩,⟨⟨Z795,Z4156,Z795,Z795⟩,Z1640,(R u36 Z2655 36),Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1003,(R u37 Z1972 37),(R u57 Z2954 57)⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,Z1213,(R u108 Z2265 108),Z3321⟩,⟨⟨(R u108 Z595 108),Z4083,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1404,(R u108 Z2462 108),Z3569⟩,⟨Z820,(R u36 Z1724 36),(R (R Z2694 u100 100) u120 120),Z3816⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,(R u21 Z1044 21),(R u36 Z2028 36),(R u121 Z3029 121)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,(R u121 Z1274 121),Z2333,Z3410⟩,⟨⟨(R Z670 u69 69),Z4116,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),Z2567,Z3658⟩,⟨Z897,Z1782,Z2777,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,(R Z1813 u100 100),(R Z2802 u120 120)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,(R u85 Z1062 85),(R (R Z2062 u100 100) u120 120),(R Z3076 u44 44)⟩,⟨⟨Z504,Z4031,Z504,Z504⟩,Z1296,Z2342,Z3432⟩,⟨⟨Z692,Z4124,Z692,Z692⟩,Z1506,(R Z2588 u122 122),Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R u101 Z1890 101),Z2882⟩,⟨⟨Z366,Z3974,Z366,Z366⟩,(R u85 Z1109 85),(R Z2141 u44 44),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,Z1355,Z2382,Z3471⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,Z1582,Z2642,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3919,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),(R u108 Z2201 108),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,(R Z1392 u92 92),Z2415,Z3521⟩,⟨⟨Z806,(R Z4163 u120 120),Z806,Z806⟩,(R (R Z1657 u92 92) u128 128),(R u36 Z2661 36),Z3778⟩⟩,⟨⟨⟨Z149,(R Z3936 u120 120),Z149,Z149⟩,Z1013,(R u101 Z1996 101),(R u57 Z3001 57)⟩,⟨⟨Z474,Z4012,Z474,Z474⟩,(R Z1231 u120 120),(R u37 Z2278 37),Z3328⟩,⟨⟨(R u108 Z609 108),Z4088,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1409,Z2488,Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),Z1732,(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,(R u36 Z1822 36),Z2813⟩,⟨⟨Z300,Z3961,Z300,Z300⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z509,Z4036,Z509,Z509⟩,Z1310,Z2348,Z3437⟩,⟨⟨Z710,Z4128,Z710,Z710⟩,Z1517,(R Z2593 u122 122),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3905,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u101 Z1898 101),(R u57 Z2921 57)⟩,⟨⟨Z401,Z3979,Z401,Z401⟩,(R u21 Z1130 21),(R u108 Z2158 108),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z538,Z4055,Z538,Z538⟩,Z1364,(R u63 Z2388 63),Z3500⟩,⟨⟨Z782,Z4146,Z782,Z782⟩,Z1591,Z2648,Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z990,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z447 65),Z3999,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1188,(R u108 Z2252 108),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z573,Z4073,Z573,Z573⟩,Z1397,(R Z2432 u127 127),Z3531⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2665,Z3784⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,Z1028,Z2011,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3337⟩,⟨⟨Z622,(R Z4096 u120 120),Z622,Z622⟩,Z1414,Z2537,Z3602⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,(R u36 Z1841 36),Z2829⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R u21 Z1080 21),(R u121 Z2102 121),Z3158⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,Z1314,Z2365,Z3451⟩,⟨⟨(R Z722 u94 94),Z4133,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1524,Z2607,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z962,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,(R u21 Z1142 21),Z2188,(R u63 Z3227 63)⟩,⟨⟨Z544,Z4059,Z544,Z544⟩,Z1379,(R u63 Z2394 63),Z3506⟩,⟨⟨Z789,Z4152,Z789,Z789⟩,Z1606,Z2652,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3927,(R u65 Z125 65),(R u65 Z125 65)⟩,Z995,(R u37 Z1961 37),(R u57 Z2951 57)⟩,⟨⟨Z462,Z4003,Z462,Z462⟩,Z1200,(R u108 Z2259 108),Z3317⟩,⟨⟨(R Z589 u44 44),Z4077,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1401,(R u64 Z2443 64),Z3564⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),Z2677,Z3791⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3945,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1039 u92 92),Z2020,(R u57 Z3015 57)⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,(R u121 Z1265 121),Z2325,Z3375⟩,⟨⟨Z648,Z4100,Z648,Z648⟩,(R u21 Z1464 21),Z2562,Z3652⟩,⟨Z883,(R u36 Z1773 36),Z2764,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z934,(R u37 Z1875 37),Z2862⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,(R u85 Z1103 85),Z2135,Z3183⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,(R (R Z1338 u92 92) u122 122),Z2372,Z3462⟩,⟨⟨Z749,(R Z4137 u120 120),Z749,Z749⟩,(R u63 Z1571 63),Z2618,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3914 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,(R u37 Z1912 37),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z417 1),Z3988,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1158 85),(R Z2194 u44 44),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,(R Z1388 u92 92),(R u63 Z2401 63),Z3514⟩,⟨⟨Z796,Z4157,Z796,Z796⟩,(R (R Z1653 u92 92) u94 94),(R u36 Z2657 36),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1006,(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,Z1216,(R u108 Z2268 108),Z3322⟩,⟨⟨(R u108 Z598 108),Z4084,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1405,(R u108 Z2468 108),Z3570⟩,⟨Z822,(R u36 Z1726 36),(R (R Z2696 u100 100) u120 120),Z3817⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3951,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1046 21),(R u36 Z2029 36),(R u121 Z3039 121)⟩,⟨⟨Z499,Z4027,Z499,Z499⟩,(R u121 Z1277 121),Z2335,Z3412⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,(R u85 Z1488 85),Z2571,Z3660⟩,⟨Z898,Z1785,Z2778,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R Z1814 u100 100),Z2806⟩,⟨⟨(R Z296 u69 69),(R Z3957 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R (R Z2063 u100 100) u120 120),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z505,Z4032,Z505,Z505⟩,Z1302,Z2345,Z3433⟩,⟨⟨Z693,Z4125,Z693,Z693⟩,Z1507,(R Z2589 u122 122),Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z944,(R u101 Z1891 101),(R u57 Z2914 57)⟩,⟨⟨Z378,Z3975,Z378,Z378⟩,(R u85 Z1112 85),Z2142,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z531,Z4051,Z531,Z531⟩,Z1358,Z2383,Z3488⟩,⟨⟨Z777,Z4143,Z777,Z777⟩,Z1584,Z2644,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3920,(R u1 Z92 1),(R u1 Z92 1)⟩,Z983,(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z3996,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),(R u108 Z2205 108),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z560,Z4070,Z560,Z560⟩,Z1393,Z2417,Z3522⟩,⟨⟨Z807,Z4165,Z807,Z807⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2662,Z3780⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3937,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1014,(R u101 Z1997 101),(R u57 Z3002 57)⟩,⟨⟨Z475,Z4013,Z475,Z475⟩,Z1235,(R u37 Z2284 37),Z3331⟩,⟨⟨(R Z612 u92 92),Z4089,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1410,(R u57 Z2490 57),Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u36 Z1828 36),(R u63 Z2823 63)⟩,⟨⟨Z305,Z3962,Z305,Z305⟩,Z1076,(R u57 Z2074 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z511,Z4037,Z511,Z511⟩,Z1311,Z2353,Z3439⟩,⟨⟨(R Z718 u94 94),(R Z4129 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,Z1518,Z2594,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨⟨Z402,Z3981,Z402,Z402⟩,(R u21 Z1132 21),(R Z2168 u122 122),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z539,Z4056,Z539,Z539⟩,Z1365,Z2389,Z3501⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,Z1596,Z2649,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3924,(R u65 Z116 65),(R u65 Z116 65)⟩,Z991,Z1958,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,(R u108 Z2253 108),(R u64 Z3278 64)⟩,⟨⟨Z582,Z4074,Z582,Z582⟩,Z1398,(R Z2434 u127 127),Z3545⟩,⟨Z812,(R u37 (R u1 Z1678 1) 37),(R u36 Z2666 36),Z3786⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3942,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1031,(R u36 Z2016 36),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z479,Z4019,Z479,Z479⟩,(R u57 Z1248 57),(R u37 Z2296 37),Z3339⟩,⟨⟨(R Z644 u5 5),Z4097,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),Z2541,Z3604⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z930,(R (R u36 Z1842 36) u44 44),Z2851⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,(R u21 Z1081 21),(R u121 Z2106 121),Z3166⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,Z1322,Z2367,Z3454⟩,⟨⟨(R Z723 u94 94),Z4134,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1553,Z2610,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨Z406,Z3985,Z406,Z406⟩,(R u21 Z1145 21),(R Z2191 u44 44),(R u63 Z3231 63)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,Z1384,Z2395,Z3508⟩,⟨⟨Z790,(R Z4154 u120 120),Z790,Z790⟩,Z1609,(R u36 Z2653 36),Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,Z997,(R u37 Z1969 37),(R u57 Z2952 57)⟩,⟨⟨Z463,Z4004,Z463,Z463⟩,Z1201,(R u108 Z2261 108),Z3318⟩,⟨⟨(R Z590 u44 44),Z4081,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1402,(R u64 Z2451 64),Z3566⟩,⟨Z817,Z1712,Z2682,Z3792⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3946,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1040 u92 92),(R u36 Z2022 36),(R u121 Z3027 121)⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,(R u121 Z1268 121),Z2329,Z3395⟩,⟨⟨Z656,Z4114,Z656,Z656⟩,(R u21 Z1467 21),Z2563,Z3653⟩,⟨Z894,(R u36 Z1774 36),Z2765,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,Z936,(R u37 Z1879 37),(R u64 Z2867 64)⟩,⟨⟨(R Z348 u69 69),Z3971,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1105 85),(R Z2138 u44 44),Z3192⟩,⟨⟨Z521,(R Z4046 u120 120),Z521,Z521⟩,(R (R Z1339 u94 94) u122 122),Z2374,Z3463⟩,⟨⟨Z756,Z4138,Z756,Z756⟩,(R u63 Z1572 63),Z2619,Z3722⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,Z979,(R u37 Z1913 37),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z420 1),Z3990,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1159 85),(R Z2195 u44 44),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z555,Z4065,Z555,Z555⟩,(R Z1389 u92 92),Z2409,Z3515⟩,⟨⟨Z801,Z4158,Z801,Z801⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2658,Z3774⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,Z1007,(R u101 Z1987 101),(R u57 Z2956 57)⟩,⟨⟨Z471,(R Z4009 u120 120),Z471,Z471⟩,Z1219,(R u108 (R Z2270 u100 100) 108),Z3323⟩,⟨⟨(R u108 Z600 108),Z4085,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1406,(R u108 Z2472 108),Z3572⟩,⟨Z823,(R u36 Z1727 36),(R (R Z2698 u100 100) u120 120),Z3823⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3952,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1050 21),(R u36 Z2030 36),(R u121 Z3040 121)⟩,⟨⟨Z501,Z4028,Z501,Z501⟩,(R u121 Z1280 121),Z2336,Z3422⟩,⟨⟨Z678,(R Z4120 u120 120),Z678,Z678⟩,(R u85 Z1490 85),Z2580,Z3661⟩,⟨Z899,Z1808,Z2796,Z3863⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
