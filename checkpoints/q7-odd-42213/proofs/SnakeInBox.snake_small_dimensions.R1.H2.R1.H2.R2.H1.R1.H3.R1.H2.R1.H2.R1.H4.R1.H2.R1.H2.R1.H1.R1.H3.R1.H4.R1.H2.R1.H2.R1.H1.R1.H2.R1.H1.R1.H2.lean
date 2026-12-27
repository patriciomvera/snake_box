import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2612937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (lf 30239321546759) (lf 47833655336967) (lf 1117020815994978472)) (node (node (lf 9887797121270329483268) (lf 109961363914776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 14027448463) (lf 8121147495)) (node (node (lf 30238247673875) (lf 917539) (lf 30238247673875) (lf 30238247673875)) (lf 11437512780695877238806) (lf 16711868617) (lf 3293443)) (node (node (lf 7010483411371519295630) (lf 14228676692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472861) (lf 1876069) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (lf 57727112241189) (lf 40136939708425) (lf 139104127393965)) (node (node (lf 113810124955783) (lf 100066027552796) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 123709085573265) (lf 2040055)) (node (node (lf 100615985488007) (lf 126455112319016) (lf 100615985488007) (lf 100615985488007)) (lf 16711606425) (lf 6376087635) (lf 3522833)) (node (node (lf 53330676293657) (lf 125357748158536) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 1062975421309026468) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 1695949) (lf 958563)) (node (node (lf 10403111059) (lf 100066161770526) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 14430134419) (lf 16980590828)) (node (node (lf 10404369013426501156891) (lf 12080513076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228358203) (lf 105181121531399715726917660) (lf 3211553)) (node (node (lf 123708011454609) (lf 125358687682646) (lf 123708011454609) (lf 123708011454609)) (lf 12953460897) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 7315496973) (lf 2056371)) (node (node (lf 46731190509573) (lf 12215148598) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 12618104422856248672326) (lf 925793)) (node (node (lf 85835946946058649289785356) (lf 12885450816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860085) (lf 123710025162959) (lf 3162411)) (node (node (lf 55528894341157) (lf 15301738596) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 66527500738601) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 1007723)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 16040845519) (lf 974935)) (node (node (lf 30238247673863) (lf 16912449571) (lf 30238247673863) (lf 30238247673863)) (lf 12819292327) (lf 15101239449) (lf 3482023)) (node (node (lf 8191210140627843072142) (lf 15033983072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7084401006900703232156) (lf 59930162274341) (lf 3473719))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 12101532526851584983048) (lf 7584211047)) (node (node (lf 82209907429028706310520840) (lf 116558702215196) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941055115281) (lf 123709085524113) (lf 8389615707)) (node (node (lf 7896026202252887867526) (lf 138549740404776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12148088985) (lf 16846119067) (lf 3277079)) (node (node (lf 88521357631641) (lf 136352864600136) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309471) (lf 56631493189671) (lf 3342661))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 1794255) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 117658348077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 51132995510293) (lf 1007711)) (node (node (lf 120407194837147) (lf 12214362166) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 6510338139) (lf 3227941)) (node (node (lf 417827) (lf 14362214486) (lf 417827) (lf 417827)) (lf 680003) (lf 57731273498697) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 136349106503696) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 13758931085) (lf 1126035161941164210)) (node (node (lf 99516339626131) (lf 13422362659) (lf 99516339626131) (lf 99516339626131)) (lf 11363716796102272647188) (lf 12618104422856248573974) (lf 8389599329)) (node (node (lf 85837127663781805736230924) (lf 117660629778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 122609976598687) (lf 3309867)) (node (node (lf 99517413531813) (lf 15435956326) (lf 99517413531813) (lf 99517413531813)) (lf 125907840344261) (lf 62129453998121) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 127007083520135) (lf 1941613)) (node (node (lf 918828892453732493) (lf 10201464856) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 53331750412361) (lf 7986667575)) (node (node (lf 47830836371463) (lf 105564391079976) (lf 47830836371463) (lf 47830836371463)) (lf 12282405033) (lf 15101141145) (lf 3383707)) (node (node (lf 18144022437905) (lf 1597552) (lf 18144022437905) (lf 18144022437905)) (lf 4362592311) (lf 107598678076773038304034852) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 13490512069) (lf 131407344681134)) (node (node (lf 7674638256168252850316) (lf 126454307012636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 5839167571) (lf 8255135803)) (node (node (lf 10330320810210796666888) (lf 13087703092) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711688361) (lf 51133398294557) (lf 3490073)) (node (node (lf 106113677910169) (lf 125358553464916) (lf 106113677910169) (lf 106113677910169)) (lf 35738356260897) (lf 108203214782563847118569510) (lf 3342663))) (node (node (node (lf 11208302727) (lf 98965710602256) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 5436448837) (lf 811091)) (node (node (lf 46730922074131) (lf 10604118046) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 12544308434414017740820) (lf 14093861976347205419070)) (node (node (lf 837756402579759250) (lf 117659958689846) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 6510338127) (lf 3211559)) (node (node (lf 1466531) (lf 126458870415456) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 62129454243881) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 10200834072) (lf 40134926016521) (lf 40134926016521)) (lf 15906250925) (lf 6376005711) (lf 8389566565)) (node (node (lf 117108525670533) (lf 14362001443) (lf 117108525670533) (lf 117108525670533)) (lf 12148056213) (lf 14430036119) (lf 8389402689)) (node (node (lf 846764701413228684) (lf 12885778496) (lf 846764701413228684) (lf 846764701413228684)) (lf 95509714830349899919622172) (lf 6510321697) (lf 3178801)) (node (node (lf 125906229502117) (lf 1925232) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311429) (lf 128108608659625) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 7896134315035445444742) (lf 68726792429645)) (node (node (lf 96216999387271) (lf 10469269532) (lf 96216999387271) (lf 96216999387271)) (lf 12819226767) (lf 53331750363153) (lf 16577781943)) (node (node (lf 87421443301523) (lf 116559507521576) (lf 87421443301523) (lf 87421443301523)) (lf 12953510041) (lf 1117010369560772760) (lf 3195149)) (node (node (lf 35736342732825) (lf 16913031292) (lf 35736342732825) (lf 35736342732825)) (lf 4228309039) (lf 130307497435301) (lf 3326269))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 11879653541) (lf 647245) (lf 62129722499121)) (node (node (lf 3422724115) (lf 138548935098396) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 6107586579) (lf 2072701)) (node (node (lf 1261025489527668744) (lf 123157382692916) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1116998272919437480) (lf 68725987057693) (lf 3326235)) (node (node (lf 106113677893785) (lf 14227996756) (lf 106113677893785) (lf 106113677893785)) (lf 12953575613) (lf 9076870068535266394278) (lf 3490121))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 7315497029) (lf 2056439)) (node (node (lf 46731190542357) (lf 11275624488) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 117112082825364) (lf 1024065)) (node (node (lf 33537319477275) (lf 12214689846) (lf 33537319477275) (lf 33537319477275)) (lf 9224227824150620029082) (lf 52232641437727) (lf 3408169)) (node (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 66528037642341) (lf 3359063))) (node (node (node (lf 92918464454791) (lf 100065759117336) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 7449862223) (lf 7852564533)) (node (node (lf 7822230218758660702340) (lf 15302156388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 34638307581975) (lf 16711868629) (lf 3195139)) (node (node (lf 52229017165847) (lf 138551351017536) (lf 52229017165847) (lf 52229017165847)) (lf 139100906021021) (lf 1859683) (lf 3375413)) (node (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 136904835899561) (lf 3309923))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 56629748359175) (lf 893035)) (node (node (lf 9887797121271134814221) (lf 116558433779736) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 14966972615) (lf 8121147479)) (node (node (lf 47830433718291) (lf 1335408) (lf 47830433718291) (lf 47830433718291)) (lf 11437512784544503480342) (lf 16711868569) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 14362001475) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905971885) (lf 57731139264549) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 57729259986953) (lf 1067481769849749676)) (node (node (lf 113811198828687) (lf 105563585773596) (lf 113811198828687) (lf 113811198828687)) (lf 26941189333009) (lf 123709085556937) (lf 2040041)) (node (node (lf 118208171532423) (lf 11275165736) (lf 118208171532423) (lf 118208171532423)) (lf 12953493673) (lf 8255135771) (lf 3391763)) (node (node (lf 87046201075363972919820312) (lf 126457259802696) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 106115691372719) (lf 1892455) (lf 3227973))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 385069) (lf 1679555) (lf 958547)) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 8043744303020015894674) (lf 139105000063164)) (node (node (lf 10404369013426501148690) (lf 136351522422836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094124083) (lf 105181121517887267174711324) (lf 3244321)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (lf 869299194305052832) (lf 1908841) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 9664552976) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 14027432133) (lf 1859795)) (node (node (lf 46732801187861) (lf 12885426211) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 925761)) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 123710025162911) (lf 3195179)) (node (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 57731139051561) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 1941739)) (node (node (lf 95118293049477) (lf 126454038577176) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 14966972559) (lf 974903)) (node (node (lf 47830433718279) (lf 16912769148) (lf 47830433718279) (lf 47830433718279)) (lf 12282290327) (lf 16711852233) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 15302418532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1564735) (lf 107598678076773038304280644) (lf 3506487))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849072140) (lf 117658213859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695672361) (lf 1008921229322191048) (lf 8389615675)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 16711590057) (lf 1126021967331868826) (lf 3375385)) (node (node (lf 88521357631633) (lf 138551887888456) (lf 88521357631633) (lf 88521357631633)) (lf 105015642808479) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 2617434119) (lf 9663963152) (lf 2617434119) (lf 2617434119)) (lf 876591) (lf 1794243) (lf 1007715)) (node (node (lf 1220629) (lf 123155906297886) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 12544308438262509879364) (lf 778303)) (node (node (lf 120407194820755) (lf 13087719478) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3260709)) (node (node (lf 811043) (lf 136353804124246) (lf 811043) (lf 811043)) (lf 811075) (lf 57731273498665) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (lf 7315234829) (lf 15906480269) (lf 8121131109)) (node (node (lf 117108525670547) (lf 13423108168) (lf 117108525670547) (lf 117108525670547)) (lf 11363716799950764670996) (lf 14430134471) (lf 8389599297)) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810925) (lf 1004422578034032798) (lf 3326251)) (node (node (lf 125905692598437) (lf 136354877866086) (lf 125905692598437) (lf 125905692598437)) (lf 125908377215173) (lf 66527500509225) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 918828892453707908) (lf 136349643374616) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 62127843434569) (lf 16712130791)) (node (node (lf 47832447049751) (lf 11274838056) (lf 47832447049751) (lf 47832447049751)) (lf 12282405017) (lf 16711950489) (lf 3178761)) (node (node (lf 35736342749209) (lf 16643981379) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148511) (lf 130307766132963) (lf 3244349))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 11342766245) (lf 14027399367) (lf 7584211053)) (node (node (lf 7674638256168252850312) (lf 10469859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494649641645491191824) (lf 6107603027) (lf 16980599003)) (node (node (lf 1261025489527685140) (lf 109963242962996) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711688345) (lf 53332555767885) (lf 3522841)) (node (node (lf 123705863954585) (lf 126458065109076) (lf 123705863954585) (lf 123705863954585)) (lf 35738221944865) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 6241787981) (lf 811059)) (node (node (lf 46731190509587) (lf 136350046027806) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 102762974726246480931749908) (lf 1024121)) (node (node (lf 981886983818403986) (lf 123157516910646) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325107) (lf 6376087639) (lf 3227943)) (node (node (lf 1859747) (lf 15033262176) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 66527500755017) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 10939990040) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 6375989319) (lf 8389566549)) (node (node (lf 117110136348821) (lf 14362632278) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 16577650839) (lf 7584096321)) (node (node (lf 846763051944411276) (lf 15772155968) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557187741) (lf 12986944728738600452128) (lf 3326257)) (node (node (lf 125906229436549) (lf 16643981419) (lf 125906229436549) (lf 125906229436549)) (lf 125908377182341) (lf 136904835915977) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 110016824881924623630434348)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 62127843385361) (lf 16577650871)) (node (node (lf 100615985488019) (lf 117659019165736) (lf 100615985488019) (lf 100615985488019)) (lf 16711688375) (lf 1794139) (lf 3244301)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 4228309023) (lf 1062977070778040516) (lf 3211583))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 11342749833) (lf 745551) (lf 7583965233)) (node (node (lf 82814444134824463330082835) (lf 10603487262) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766673) (lf 14698586323) (lf 8389501021)) (node (node (lf 1253527) (lf 125356405981236) (lf 1253527) (lf 1253527)) (lf 1116992775226982552) (lf 68725718556749) (lf 3490077)) (node (node (lf 106113677893777) (lf 136353669906516) (lf 106113677893777) (lf 106113677893777)) (lf 12953575601) (lf 8781695141208057757862) (lf 3539273))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 5167947789) (lf 2023651)) (node (node (lf 29138736029701) (lf 12080021539) (lf 29138736029701) (lf 29138736029701)) (lf 6863008549520194945170) (lf 1761367) (lf 991345)) (node (node (lf 51131384569883) (lf 12214730806) (lf 51131384569883) (lf 51131384569883)) (lf 1548349) (lf 6376054815) (lf 3457321)) (node (node (lf 29139809902597) (lf 138553498501216) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 62129454227529) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 105563317338136) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 14027448519) (lf 7852433461)) (node (node (lf 7822230220957885309060) (lf 15436374118) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579116744491030) (lf 15101255881) (lf 3227907)) (node (node (lf 52231030448159) (lf 13422362691) (lf 52231030448159) (lf 52231030448159)) (lf 106115557138589) (lf 6913040483) (lf 3391797)) (node (node (lf 1368103) (lf 16643981424) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 1117020816129425608) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (lf 56627600613383) (lf 56630687948871) (lf 909419)) (node (node (lf 9887797121271134789636) (lf 117657945423896) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 16040714439) (lf 8121147447)) (node (node (lf 30238650343447) (lf 16643981347) (lf 30238650343447) (lf 30238650343447)) (lf 12282388647) (lf 15101239497) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 14362894422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 55531981545509) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 57727112241161) (lf 44535120437257) (lf 1135037413930401964)) (node (node (lf 927837190414786694) (lf 13087506460) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 114912724066449) (lf 2056315)) (node (node (lf 118209782210711) (lf 11275206696) (lf 118209782210711) (lf 118209782210711)) (lf 12953493657) (lf 14967070931) (lf 3490067)) (node (node (lf 87046201075363972919820304) (lf 13422649416) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691372703) (lf 57731273482279) (lf 3260741))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 1794253) (lf 958515)) (node (node (lf 12013756563) (lf 109961766567966) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 1744981) (lf 16980590780)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 8254890043) (lf 1826911) (lf 3178789)) (node (node (lf 303139) (lf 14362173526) (lf 303139) (lf 303139)) (lf 565315) (lf 62129454243941) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 15771762704) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 15906513101) (lf 1859763)) (node (node (lf 46732801122309) (lf 12886237248) (lf 46732801122309) (lf 46732801122309)) (lf 11363716799950764785700) (lf 12618104422856248672278) (lf 794689)) (node (node (lf 85837127663781805736280076) (lf 109964048269376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221977629) (lf 123710025097375) (lf 3244331)) (node (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926090784102505085681668) (lf 66528037642313) (lf 3244381)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 127007486189767) (lf 1958123)) (node (node (lf 112710479093893) (lf 10201423896) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 16040714383) (lf 7986798679)) (node (node (lf 47832447000599) (lf 98967321215016) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 14295834777) (lf 3522821)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 107598678076773038304280612) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 12101532530700077006856) (lf 131407143362735)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 941365585509941392) (lf 1007707)) (node (node (lf 13745439023113) (lf 105565196386356) (lf 13745439023113) (lf 13745439023113)) (lf 16711590041) (lf 53332555817045) (lf 3408153)) (node (node (lf 106113677910173) (lf 117661971955796) (lf 106113677910173) (lf 106113677910173)) (lf 860289795624386718) (lf 108203214782563847118798886) (lf 3227975))) (node (node (node (lf 4764917767) (lf 10939924496) (lf 4764917767) (lf 4764917767)) (lf 876603) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 15944596496403) (lf 125354929586206) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 12544200348022960848916) (lf 8255168575)) (node (node (lf 120409073901723) (lf 109963377180726) (lf 120409073901723) (lf 120409073901723)) (lf 12819341499) (lf 6510338135) (lf 3309861)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 66528037642343) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 85772107743256) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 1695823) (lf 8121131093)) (node (node (lf 117110136283283) (lf 14227767331) (lf 117110136283283) (lf 117110136283283)) (lf 12148170917) (lf 14967038151) (lf 8389533793)) (node (node (lf 720662262378037388) (lf 125357211287616) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810909) (lf 1843297) (lf 3457325)) (node (node (lf 99517145063557) (lf 138553901154406) (lf 99517145063557) (lf 99517145063557)) (lf 125907571875973) (lf 136904835916005) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 127007486173319) (lf 62129722662989)) (node (node (lf 9961593105864873598982) (lf 138548666662936) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 62127843418185) (lf 16712130743)) (node (node (lf 47832446984199) (lf 13087604776) (lf 47832446984199) (lf 47832446984199)) (lf 16711606453) (lf 16711753881) (lf 3326217)) (node (node (lf 53328528793625) (lf 16644595832) (lf 53328528793625) (lf 53328528793625)) (lf 4228341815) (lf 130307497681093) (lf 3277117))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 11879653543) (lf 14027399365) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 10469900316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 5704933395) (lf 16980598971)) (node (node (lf 1261021641035644936) (lf 116560312827956) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711491737) (lf 68725987057749) (lf 3244315)) (node (node (lf 106113677910161) (lf 14227955796) (lf 106113677910161) (lf 106113677910161)) (lf 4362575905) (lf 127008828350631) (lf 3408201))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 7315529805) (lf 679987)) (node (node (lf 46732801122323) (lf 138549069316126) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 12544308438262509764628) (lf 1024113)) (node (node (lf 981886983952621714) (lf 125356540198966) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 52232909938719) (lf 3309863)) (node (node (lf 1351717) (lf 15772418144) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 66527500754985) (lf 3490133))) (node (node (node (lf 79791760533807327459983364) (lf 92369177608216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611185293) (lf 7449731143) (lf 8389566517)) (node (node (lf 117110136283269) (lf 15033172003) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 846764701413179532) (lf 12885819456) (lf 846764701413179532) (lf 846764701413179532)) (lf 139101174472891) (lf 15101321377) (lf 3277107)) (node (node (lf 6641602578041397330052) (lf 16644923512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7822338331541218279556) (lf 136904835915945) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1646665) (lf 139104127590605)) (node (node (lf 113810124972175) (lf 92369446043676) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 101553901350691461298487312) (lf 2039929)) (node (node (lf 118208171532435) (lf 123156577386536) (lf 118208171532435) (lf 118208171532435)) (lf 12282306713) (lf 6376104027) (lf 3211535)) (node (node (lf 35736342700049) (lf 117661166649416) (lf 35736342700049) (lf 35736342700049)) (lf 96111964126363120197550110) (lf 1062977070778040484) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 15637749925) (lf 876635) (lf 111225344864161882050265136)) (node (node (lf 10134659219) (lf 92369580261406) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 14295916691) (lf 114852565098911132447113276)) (node (node (lf 1253525) (lf 126455917625396) (lf 1253525) (lf 1253525)) (lf 1116998272919339160) (lf 51132995575837) (lf 3522845)) (node (node (lf 123708011454621) (lf 138552693194836) (lf 123708011454621) (lf 123708011454621)) (lf 12953559217) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 7315628109) (lf 2056419)) (node (node (lf 46730922074117) (lf 12080930868) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 65427317907527) (lf 991329)) (node (node (lf 33537319477269) (lf 136351656640566) (lf 33537319477269) (lf 33537319477269)) (lf 35738222026805) (lf 123710025195735) (lf 3506473)) (node (node (lf 55528894308389) (lf 15301697636) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 7379454317793767399558) (lf 10201096216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906218125) (lf 14966989007) (lf 2023543)) (node (node (lf 1237015) (lf 1925155) (lf 1237015) (lf 1237015)) (lf 11437512784544503578662) (lf 16711950551) (lf 3252619)) (node (node (lf 122606352326811) (lf 13423370312) (lf 122606352326811) (lf 122606352326811)) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3424565)) (node (node (lf 30239724216359) (lf 16912449648) (lf 30239724216359) (lf 30239724216359)) (lf 56630151028807) (lf 1117020816129425576) (lf 3375461))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 56630687883271) (lf 876643)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 13893165199) (lf 974951)) (node (node (lf 47830836387863) (lf 16644333688) (lf 47830836387863) (lf 47830836387863)) (lf 12282388631) (lf 16711950549) (lf 3416479)) (node (node (lf 8191210140627843104910) (lf 15033172035) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100905906333) (lf 57731139018789) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (lf 57727112224777) (lf 12101532530700077023300) (lf 1957999)) (node (node (lf 44533509529617) (lf 109961632350236) (lf 44533509529617) (lf 44533509529617)) (lf 35737416605737) (lf 123709085556881) (lf 1024123)) (node (node (lf 6715326495144419672198) (lf 136350717116456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711688373) (lf 14698569883) (lf 3178773)) (node (node (lf 87046201075363972919787536) (lf 13422690376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691307167) (lf 57731273252903) (lf 3293509))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 876589) (lf 1695939) (lf 974931)) (node (node (lf 14161240211) (lf 116558836432926) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 51132995625029) (lf 16980476092)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 53332690034775) (lf 3195173)) (node (node (lf 319523) (lf 15772336214) (lf 319523) (lf 319523)) (lf 581699) (lf 66527500755045) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 9664593936) (lf 40134925950983) (lf 40134925950983)) (lf 4094009357) (lf 15906480325) (lf 1728691)) (node (node (lf 83417800140907063963435012) (lf 1597603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363716799950764785684) (lf 12618104419007622332438) (lf 8389599345)) (node (node (lf 85837127663780156267462668) (lf 116561118134336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723839311925) (lf 122610245099679) (lf 3260715)) (node (node (lf 88255274414894044026257412) (lf 15435915366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 127008023060679) (lf 2056427)) (node (node (lf 918828891648401540) (lf 15771828248) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 1712209) (lf 7986798647)) (node (node (lf 47832446984211) (lf 100066832859176) (lf 47832446984211) (lf 47832446984211)) (lf 12953510069) (lf 16711950537) (lf 3547567)) (node (node (lf 18144022470681) (lf 917571) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211743) (lf 107598678058756990325784612) (lf 3359035))) (node (node (node (lf 78582687194285503361908741) (lf 3506553) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929608) (lf 114912455614661) (lf 131407344877774)) (node (node (lf 7674638247921714299016) (lf 125354795368476) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 1728595) (lf 1007675)) (node (node (lf 18143619768329) (lf 12080144436) (lf 18143619768329) (lf 18143619768329)) (lf 12953395353) (lf 68725718605909) (lf 3473689)) (node (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 108203214755541699262988326) (lf 3293511))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1679437) (lf 1007667)) (node (node (lf 29138736029715) (lf 10604077086) (lf 29138736029715) (lf 29138736029715)) (lf 92484965266054652776169490) (lf 12544308438262509879316) (lf 7449862207)) (node (node (lf 120409073868947) (lf 116560447045686) (lf 120409073868947) (lf 120409073868947)) (lf 12685107379) (lf 53332690001951) (lf 3326245)) (node (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 62129454243913) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 5436465223) (lf 8121131061)) (node (node (lf 99516339626117) (lf 14228414548) (lf 99516339626117) (lf 99516339626117)) (lf 12685058213) (lf 14967038103) (lf 8389533761)) (node (node (lf 846764701413228692) (lf 126456722931776) (lf 846764701413228692) (lf 846764701413228692)) (lf 95509714830349899919687708) (lf 53332690051105) (lf 3522861)) (node (node (lf 125905424130181) (lf 917611) (lf 125905424130181) (lf 125905424130181)) (lf 125908377247941) (lf 128108608659657) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 127008023044231) (lf 62129722662957)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 62128917192777) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 109962437656616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953510057) (lf 1008923978503880856) (lf 3178765)) (node (node (lf 18143888220177) (lf 16912449603) (lf 18143888220177) (lf 18143888220177)) (lf 34638307647519) (lf 130307766132901) (lf 3309885))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 15637749927) (lf 8560226109437932765320) (lf 7584194609)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 106114751783057) (lf 5839151123) (lf 1135045110511911098)) (node (node (lf 1261025489527685128) (lf 117659824472116) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 864791196094234776) (lf 53332555767837) (lf 3277083)) (node (node (lf 123708011454623) (lf 15772319828) (lf 123708011454623) (lf 123708011454623)) (lf 4362477601) (lf 9076870068535266394310) (lf 3457353))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 6241755205) (lf 111830139851395718072385586)) (node (node (lf 29139004497941) (lf 11274616867) (lf 29139004497941) (lf 29139004497941)) (lf 12282388627) (lf 14295916741) (lf 1024097)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 6376054863) (lf 3375401)) (node (node (lf 29140078370853) (lf 15033303136) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 57731273269289) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 98966247473176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 5302181903) (lf 7852564565)) (node (node (lf 7822230220957885309074) (lf 15033720928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 30239992635415) (lf 15101255893) (lf 3187075)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 123709957996704) (lf 3309875)) (node (node (lf 8412526040113757855906) (lf 16912449643) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412634141899923931268) (lf 136904835899593) (lf 3228003)))) (node (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (lf 22542605918217) (lf 44535120453701) (lf 139104127590573)) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 123709085573321) (lf 1693419988264583272)) (node (node (lf 118209782145171) (lf 125355600674856) (lf 118209782145171) (lf 118209782145171)) (lf 16711606441) (lf 8255152219) (lf 3244303)) (node (node (lf 53328528744465) (lf 123158724870216) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405495) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 15637815465) (lf 12175328519692063703106) (lf 974965)) (node (node (lf 10403094675) (lf 98966650126366) (lf 10403094675) (lf 10403094675)) (lf 864788446912544936) (lf 14698602707) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 12080472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998272785121432) (lf 68725718556701) (lf 3178785)) (node (node (lf 123708011454617) (lf 123159664394326) (lf 123708011454617) (lf 123708011454617)) (lf 12953559201) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 6241755149) (lf 2056403)) (node (node (lf 46732801155093) (lf 12214255651) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 52232641372183) (lf 991297)) (node (node (lf 51131384602653) (lf 138550679928886) (lf 51131384602653) (lf 51131384602653)) (lf 33539064504349) (lf 123710025195679) (lf 3522857)) (node (node (lf 55528088969221) (lf 15772450916) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 66527500738633) (lf 3490135))) (node (node (node (lf 7379454317793767399556) (lf 13087473688) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1433647) (lf 16040730831) (lf 991351)) (node (node (lf 17044108140563) (lf 1925283) (lf 17044108140563) (lf 17044108140563)) (lf 11437512784544503578646) (lf 15101255833) (lf 3260675)) (node (node (lf 122606218076311) (lf 14227767363) (lf 122606218076311) (lf 122606218076311)) (lf 139101174472877) (lf 15504023779) (lf 3473717)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 1117020816129196200) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1392500c3ff09c1 0x20dc3ff4a038962 0x13a432384e2940b 0x1cac38887d909c7) (w 0x11a404744e9826e 0x282606f82e6940f 0x1f62505c2c50cf6 0x283e3d98a0d907e)) (q (w 0xffc2eb842909c6 0x16bc32983009423 0x1c2438588090f16 0x80c27187dd0fbe) (w 0x1c2634883ff0bae 0x1cac509c83f0f09 0xb1409982ff142b 0x1a40034a1781be))) (q (q (w 0x7f417e4a1980c6 0x1d940f2824f0732 0x1bec37b86fd0e8a 0x286e34580070dea) (w 0x1caa50ec10d0265 0x157c2264a1f941a 0x19542724a218aca 0xb1417f4a238c92)) (q (w 0x133a513c113144b 0x20fc41e4a298962 0x8ee11d82f2907b 0x54a515c0d705cd) (w 0x1b4216bc2d705aa 0xcd44884a2d8c96 0xc944884a2f92ee 0xe9c12e4a318652)))) (q (q (q (w 0x144c4cf43a18742 0x14444d445158a2a 0x221a28ac51513b2 0x145444988810a1e) (w 0x1f6441f87cc8a2b 0x234c0db89769467 0x28b42d54a3593b2 0x28de1998a2e945b)) (q (w 0x28bc51b832f124d 0x6fc0d888ca945f 0x138451984d08363 0x195a51bc4b10cda) (w 0x1df240ec711103a 0x20643ee477d9056 0x284c3bc4a399012 0x28f6328858e9477))) (q (q (w 0x25b251fc8370f9d 0x290648889770bf2 0xc76488831d128d 0xc7418c832f121d) (w 0x1fbe3f887ee863b 0xd2629183490285 0x148e383877b05d1 0x21d443d83311125)) (q (w 0x20ac3e84a2f945e 0x21d4191887a8fa3 0x14444b5482b9462 0x1a0c51b4a4392ca) (w 0xae615c825c946f 0xbf2522c1a90305 0xb141744a478f0a 0xbac32282e29493))))) (q (q (q (q (w 0xbae385873a85c7 0x28c4496832f1219 0x1da43f687c48e77 0x27fa518c24f087e) (w 0x1b844484a4b8dae 0x293e1be86c4949b 0x1336266864309a9 0x1daa26ac35b0d89)) (q (w 0x20a23b5c24f0e0a 0x163a528c77b106e 0xe143624a538ca6 0x295e35a825c94ab) (w 0x6a52cc8370ef5 0x1e024cac907132a 0xba452dc7d50fe2 0x20643e94a5d89a2))) (q (q (w 0x163c2688a5f9002 0x298e3728a2e94c3 0x29723eac7f10fa9 0x18443634a658cf6) (w 0x29a641f880694cf 0x275a535c6b30a55 0x1b6c4ba4a6d8db6 0x29c637189fa94df)) (q (w 0x93a539c65509a1 0x1b8c4d347698ed2 0x29de371892494eb 0x1c1c3c34a799222) (w 0x2924162877b05fe 0x5a253dc6850cde 0x10344ce4a7d8a72 0x96416d4a7f8826)))) (q (q (q (w 0x73c19883270436 0x1df63be88389503 0x167a541c39105f9 0x153427043eb87d6) (w 0x21160388844950b 0x1d94543c8250df5 0x9dc3124a89800e 0x972545c59b0b3e)) (q (w 0x1f021c1c3770706 0x2a1e21f8007150e 0x1f02546c2c505c9 0x1a245424a8f904a) (w 0x1f3c41b87b49523 0x2a5630e859a9527 0xbf254bc61d0b39 0x6340c44a99858a))) (q (q (w 0x2a763458a989537 0xde61bc838704b9 0x1c0a1c3ca130f65 0xb4c06447038e0a) (w 0xb4e328858a8193 0x1c1c3e787ff0996 0x1ffe16a86688e0b 0x1e2c54fc7f10fbd)) (q (w 0xbb418283369543 0x2a960ee822a9547 0xe4454e4aa78bba 0x2aa63598668953b) (w 0x19ec29b80e3099d 0x1134310825c9557 0x1b1c36286b30d6a 0xf6c4b24aad86f2)))))) (q (q (q (q (q (w 0x1a442704aaf92da 0x2a842714ab18962 0x289e3488a269567 0x2ad614682350435) (w 0x138c550caa10601 0x153455bc10d058a 0x256c4a08ab98d12 0x2af63f887b89577)) (q (w 0x125c117842b0eba 0x1cca55fc2af0bd2 0xf6c26547338e1e 0x2b0e06c889e9583) (w 0x1a3e8c7d11071 0x291a41cc6fd0df6 0x19542674a478e22 0x2b163bd87cf05d2))) (q (q (w 0x2b1e149828d0785 0x25b44f08073157d 0x178c2144abf923e 0xf6c49d4ac980e6) (w 0xf6c4a64acb9266 0x1c3c3af4acd92aa 0x1e36387878c8ebf 0x10aa567c20f04b9)) (q (w 0x2922568c4970bd2 0x1c3c3c14ad381be 0xf8c1ee89a08e1f 0x2a26544824e8f07) (w 0x278256ac765049d 0x2b442148ad78bc6 0x1f0421f4ad980e6 0x205e40c88168f83)))) (q (q (q (w 0x2b6e3bd88370e59 0x1b1c177827303e9 0x2a8a56ec59b007e 0x28143da4aa38466) (w 0x7da570c59115bf 0x86a571c2ef04e6 0xc9c18d81f704a2 0x1b1a0fbc233039e)) (q (w 0x8cc0e78add15c6 0x178c570842895bb 0x2abc488867700e6 0x8cc0ea81f712da) (w 0x7d40058a8083ef 0x19a418282ed1546 0x7dc30e844d0d66 0x2b74305861104ee))) (q (q (w 0x73c1fc83cf0dca 0x269a0fbc23300ba 0x13ac0fb82ed8dc2 0x103c2da85b30d26) (w 0x2a9a0fbca4d0826 0x1d7c1164a81855e 0x2a8e56c85e30f76 0x1dec3e78a7305d1)) (q (w 0xf6c55147cf8cf6 0xba2551c073157e 0x2a0a553c67b01be 0xe6c50b4a838d16) (w 0x25d256cc68b020a 0x2b861988add8dca 0x1cbc3dbc8190f6d 0x2b0e06f8ac295c7))))) (q (q (q (q (w 0x1342572c0c505b5 0x65456c4ae79526 0x2b863708ae095d3 0x213a575c2c305e5) (w 0x1672576c07300de 0xf542684aef8c3e 0x4141814af18b3e 0x103c4d34af38d16)) (q (w 0x2afc0ee8aa295eb 0x113454b89251282 0xc14334860f0d66 0xfe41e7831b062a) (w 0x16d42d9869303f6 0x286a551c4eb0826 0x7740eb8abf83b6 0xb9c1af81010212))) (q (q (w 0x1dec45a8301154e 0x1c4438381ad0f0a 0x2344395872d0312 0x27bc4c78ad90272) (w 0x37c33d868b1202 0x624468477b858a 0x25043bd818d032a 0x24940398add064e)) (q (w 0x7ec27684f112b6 0x73c10d8293052a 0x1b8457a8aa300ba 0x7de52681f715c2) (w 0x1a149ca3f0e59 0x25e23bdc6f70dea 0x2ba446a4aa38636 0x2bd637089fc95bb)))) (q (q (q (w 0x2afa579c39b15e5 0x7dc57a4abf83ba 0xc9c4bc41f78dae 0x1c4439581370342) (w 0x1a4408684e70fb2 0xfe418a895f15ef 0x7dc4e684b1149a 0x2bee218859e95f3)) (q (w 0x1d9412781d913ca 0xb3450c86fb0dfa 0x1c2c3c583010596 0x43413f84e70fbe) (w 0xfe44af821b0d22 0x27dc02e81fb039e 0x75425889971212 0xc5449480731356))) (q (q (w 0x2be419585b50b66 0x2be60fb89cd149a 0x27f454585dd13c9 0xa9c21784a50456) (w 0x1d940d5824f0166 0x1bec06c86fd1172 0x4cc46a89ab10d6 0x1b450c8295051a)) (q (w 0x6841c6838f00e6 0xcac4bc89290436 0xc0416582cd064e 0x1cac3ab878b0606) (w 0x1f643ef87110e16 0x257c348810d09ce 0x1740fd81cf07f2 0x27e44fb85b50b66))))))) (q (q (q (q (q (q (w 0x18425889971212 0x2be418a895f15ee 0x27342588a4d07f2 0x28343bc428d83ee) (w 0x43456984e7071b 0x10be33d84b10d22 0x1cbc252c8190eb5 0x1bf61fc8a848df7)) (q (w 0x1e841f38a8113f9 0x40c00386f50dee 0x14cc012807300c6 0x2b143e781390266) (w 0x1c44383872b0eae 0x1a2437e87d90fb6 0xc6c49489790342 0xfe4217895f0422))) (q (q (w 0x12c44cb890903f6 0x257a37ac0df0cf6 0x77449482111572 0x145c218859f13ca) (w 0x16cc0fd856d07f2 0x27342628a4d0b6a 0x754146894503ee 0x287450f84e68423)) (q (w 0x16ce2588691021a 0xa344a282110de9 0x84652681f7139a 0x139a146c4b11521) (w 0x1b944bc45b59542 0x1bde07e84e28deb 0x4ca37ec70f154d 0x2a9a383c4cf0526)))) (q (q (q (w 0x4da3adc1c50392 0x1b5c10847658212 0x7742cf896c8423 0x52422647cf83aa) (w 0x28660e78ab48fbf 0xbee181864905f5 0xc0e4b4831b12a1 0x2ab44968aab1145)) (q (w 0x25cc4a38215062a 0x41c4604a81839e 0x2b1c0c681ad0266 0x37c55588a10702) (w 0xc9c18d821b1256 0x1cac3e68a810662 0x12c414687d90e22 0x1740e783cf0606))) (q (q (w 0x6b4563428d87f2 0x1b844a04a818702 0x7ec2a68ab7150b 0x1b844e44aad8d16) (w 0x2ab61938aad156b 0x2ab455bc6e112e9 0x145c20686e5051a 0xfe426281f70422)) (q (w 0x2ada0fbca4d0ada 0x2b6c17442118dca 0x2ab61fc8aba851b 0x2aee207850b1359) (w 0x2afa556caad1391 0x40408483950556 0xc0417e822f045a 0x1c4438587850eba))))) (q (q (q (q (w 0x1a2c56887b30f72 0x1c2e16280730bd2 0x1d7627c86e11559 0x2aec4cd870b1371) (w 0x24644a789351572 0x1d74476897f136a 0x84419883270636 0x7dc52681fb07f2)) (q (w 0x1c2e1f9859e83ef 0xc023aec6d712bd 0x246a388c7110f0a 0x20fc3ab47b98a9a) (w 0x2ada3c2c785155b 0x7de0fb86e50666 0x19a22dac6910b69 0x2921abc35706aa))) (q (q (w 0x6342bb4ab9852a 0x2afe51d82e69577 0x6240c284870fbd 0x16723efc3cf1442) (w 0x2b162cf8a2188ce 0x1ff2568c75f0455 0x194c2c64af7907e 0x1bec09c4af985d2)) (q (w 0x2bf603985e9045e 0x2bfe209840d0a2d 0x2c062f48073045d 0x2c0e27386510b55) (w 0x133a582c6d512b5 0x1b544ff4b078a7e 0x2c2e36a89fa9613 0x1a4c2f6857f0b79)))) (q (q (q (w 0x2260448174961b 0x28d2587ca930859 0x2ab43ec4b118ab6 0x280c51984ce9627) (w 0x1cc03688589467 0x2c5e33b84d0962b 0x139a557c96d155e 0x18c258cc5b11472)) (q (w 0x19442d74b1b890a 0x2c7e5078428963b 0x16aa590c57f0b71 0x1b544484b238c52) (w 0x2c9e36a890a964b 0x134c3e8c7d10d79 0x297e52f858a89a7 0x1342404c8191011))) (q (q (w 0x2ca620e84b11596 0x2722403caad100d 0x20644004aad8daa 0x2cae04d829e9003) (w 0x2cb60fd83f90b79 0x225258ecb1d09cd 0x28344134b2f8da6 0x2cce36d88909663)) (q (w 0x2cd64e483ff134d 0x1f6259bc6290b59 0xf6c273858f15ee 0x16f23ecc57b07fe) (w 0x2c2c4ff405380a6 0x2ce62e085fe95ef 0x1a59dc49b0859 0x80c4f547038e06)))))) (q (q (q (q (q (w 0x179c2f089e0967b 0x2d063698978967f 0x256a5a1c57b0b59 0x2b9c2144b458dc6) (w 0x2d1e2bd85ae95cf 0x2c62137c26f057d 0xafe344862907fe 0x25025a4c6e31121)) (q (w 0x1b4c4a24b4b8db6 0xdfc1ba825c969b 0x19ec0718b06969f 0x2d462bf85b6960f) (w 0x1e8a519c4b11465 0x2a3e1f3843f151e 0x2d4e2f585e7134d 0x1b045aac65d0b41))) (q (q (w 0x26ac1ed89e496af 0xdc13a81f896b3 0x281e01c8a0696b7 0x2d6a55cc0551571) (w 0x74416d4b5b839a 0x1ade30786b685b7 0x106a317c60d0c5d 0xf3c20c441b879e)) (q (w 0x130e1e884c28833 0xfda1fac3cd07e9 0x73c10d43f7879a 0x18c630686308437) (w 0x1892311c60b0c45 0x7340fc46258c16 0x7d60e681f483f3 0x2c6a1aac35515c9)))) (q (q (q (w 0x180c30d460d8c1a 0x82e0e3820a8c37 0xb3a104c1c70411 0xf141f342cf8392) (w 0x102e1e3840a87cf 0xf92204c3c70811 0x181431543e5878a 0x15f6303857c8c57)) (q (w 0x79a0f2c1c503c9 0x19bc52441e7838a 0x2b4e33d8ad29493 0x1f7a500c68d1401) (w 0x1a3458c47df835e 0x28b63438a2c95cb 0x1f6215fc5cf057d 0x71450d47d98d1a))) (q (q (w 0x1c0638080069437 0x1a37cc6f9000d 0x1c3401740078dfe 0x1bfe39180ba805f) (w 0x93a05dc7250175 0x1d8c127470d8ec2 0x93e3b3824e8e47 0x9b2392c76d04d9)) (q (w 0x1dd4167426d8ede 0xb3e3bb82ce8ec3 0x10fa1a5c78f0695 0x1efc21f47638f7a) (w 0x1db63e1843e8ecf 0x10fa3b7c7c5087d 0x1fdc2be443f8f8e 0x1dde3fd857c8eeb))))) (q (q (q (q (w 0x15f23c7c7f50af9 0x207c32b457d8ff2 0x1efe41186568f7b 0xd2a32bc8210cad) (w 0x20dc37f434b907e 0x1ef641b87bc8dff 0x1cc2392c8190e49 0x1fc405d47318fe2)) (q (w 0x1cf63cf873c8177 0xba390c79f0e41 0x1e7c136402f8f3e 0x1c36419870c84db) (w 0x1c623b1c8330ec5 0x20d43a34719906a 0x1be641a86f88e8f 0x1d9a391c8350e45))) (q (q (w 0x20d43c74767906a 0x1d2641287488f1f 0x1e8a3a9c8250ea5 0x20943d6479f904a) (w 0x1dd641287748f47 0x1e923a5c8130e95 0x204c00347a59026 0x93e409824e800f)) (q (w 0x1e9a3b6c8130ed9 0x1fb43d747a78fda 0x1ebe3f687e88f5b 0x1dba380c7ed0e01) (w 0x1e743a7476f8fda 0x1ce63ce87388e9f 0x1e6238ac79d0e29 0x1e743b947998f3a)))) (q (q (q (w 0x111e223801a8ee7 0x6a1e8c3d10035 0xf3c00d43cd879a 0xf4e1e9801a879f) (w 0x6a221c4430035 0x245400d444b8896 0x1f0e4c5801a8f3b 0x6a3e2c97d0035)) (q (w 0x258c00d47c79302 0x1fb64cc801a8fd3 0x6a3f8c9910035 0x252c00d47f5930a) (w 0x1fe64c6801a8fef 0x6a3fdc87f0035 0x24c400d48139312 0x207e42b801a9033))) (q (q (w 0x113200dc8a50035 0x239c22640198032 0x3e007844c9043 0x208200ac0150899) (w 0x7441aa444d91fe 0xf4e0e983d286ab 0x15f23bbc1cb0eed 0x72c3c7457d8396)) (q (w 0x1dd60e587748f1f 0x1f0a3cec8d90f39 0x23ac3e247c391f2 0x1f1e47787c68f8b) (w 0x1fb23f4c8e50fd1 0x240c3f847ed9216 0x1fd647987f48fe3 0x1fe23fbc8e10fed)))))))) (q (q (q (q (q (q (q (w 0x21cc3fd47f991f6 0x204e47b88128ff7 0x207a40cc8dd1031 0x226c00d481f909a) (w 0x1f662e487d88037 0x1642410c1dd15f1 0x294c172482383ba 0x17844d0482583ba)) (q (w 0xb1c54448338bd6 0xb8c17381db0592 0x29645028824906b 0x644ca48258cf2) (w 0x20de4fa800f002a 0xbfa41fc6990b79 0x9ec362484d8f1a 0xe6c51348578c46))) (q (q (w 0x226e52882e690ff 0x180c13184591461 0x20e2452c58d0b1e 0x139427184b70802) (w 0x15642aa876e91c3 0x25542ec895a91cf 0x17642f289a091f3 0x24563418a0291ff)) (q (w 0x136242bc8570d81 0x9f405a493187aa 0x258e3d083e49297 0x2a1a4becb5b02e9) (w 0x10b24c0c4b50966 0xa4c2664985892e 0x14dc06c89898272 0x28fc53982e69317)))) (q (q (q (w 0x9c452b498d94b2 0x2a224c8c6c70d8a 0x9720ffc1ff040a 0x20e215dc2bb056e) (w 0x80c2d649998202 0x2d0a529c57b0c52 0x7141154a578406 0xaec4344af9838e)) (q (w 0x1ca24fac90713ea 0xbfa08bc117000e 0x2c660808729859a 0x278a58dc30f12b9) (w 0xbfa5aec5e70bba 0x284c26786550c8e 0x4cc396872b147e 0x1ad43624b5f820a))) (q (q (w 0x21540d588a296c3 0x294e3458a5296c7 0x3c00a80190fd1 0x1cc1ed842c96cb) (w 0x2da6100830096cf 0x2662591c57b1645 0x6b442449998212 0x41417f4b6b8376)) (q (w 0x2dbe1c583c296db 0x48e08e81231329 0x2dc61e483c50995 0x2dce17982d10679) (w 0x180c3b1880f0c35 0xacc386877096eb 0x1f263b187c88ee3 0x186a5bbc39505f9))))) (q (q (q (q (w 0xb2c5bb4b7984c6 0x2bae0ea8aea96ef 0xbea5bdc6070b19 0x1c125bec2830502) (w 0x16ba5bfc61907c2 0xa045a14b81809a 0xdf41794285850a 0x1a406e81389707)) (q (w 0x13341f08980970b 0x22e25b8cb71099e 0x2e025c3c37d06f6 0x1ccc4184b818096) (w 0x2e2e34f81371713 0x8b25c6c57b0b15 0x11742c84b8f80e6 0x3342a14b9188ae))) (q (q (w 0x1db441c87e701a2 0x198436240cd8f82 0xdf45c9c2f30a87 0x2e5e22e858a972b) (w 0x1b02340c681168d 0x1cc2154b478c22 0x2dee3018b7a9733 0x4e25cdc03f0799)) (q (w 0x8541864b9d80e6 0x1d960318764973f 0x1f0a5d0c0290459 0x2e8e0078019002a) (w 0x8ba5d2c21f0601 0x1bec1184ba7894a 0x6b40aa4ba98272 0x2e6e0e68b9a9757)))) (q (q (q (w 0x16424b9c97316c9 0x11543824b6583aa 0x181c2c5470588a2 0x4141804bad8c06) (w 0x3c00a87f4975f 0x16ba4e3c9c70032 0x12cc2654bb1840a 0x2cf62e08b3c9767)) (q (w 0x10b25dac68f14ad 0x4dc24c872f0f6e 0x2ede101822c8933 0x16ba5dcc6b3106d) (w 0x15ec2e58a5708ea 0x2bca52bc2030d1e 0x2bce0828137142a 0x2eee37086dd13f5))) (q (q (w 0x20325dec315128d 0x285417d4bbf8f1a 0x15243e04bc1826e 0x291c3ab45498aa2) (w 0x1d5c5098a828aa3 0x2b5e2f48ad6948f 0x16f25e1c5490ae5 0x26e25e2c4f50cc6)) (q (w 0x1b5c4fe4bc78dc2 0x8425e5c6e11793 0x1fc25e6cbbb064e 0x2f3e4f88019002a) (w 0x11320b5c14902d5 0xf4c1e781d11552 0x16dc14b821a97a3 0x1bcc4ad4bd38b7a)))))) (q (q (q (q (q (w 0x2efc17d4bd5928e 0x1e163c2822c97af 0x162a5ecc47f0c61 0x186633883d90c32) (w 0xe3e082838f05fd 0x552338c46707ed 0xc40494bdb8182 0x26c018c0b10166)) (q (w 0x60c14c80a497bb 0x1b6c49240a5830a 0x2f7e36989288307 0x134e325865109a5) (w 0x2472028c05100a5 0x176449240538f72 0x44c48a464b923e 0x1dec3d083e68f73))) (q (q (w 0x2f86370891c8f43 0x16e25f1c5e51249 0x2b020fbc5b703ee 0x15fc2cd4ac18cee) (w 0x1a345014be58bda 0x2fa610c8b0c97cf 0x1a4c2f6857f03ed 0x40c085870297d7)) (q (w 0x23863e0843f11c2 0x2fb62718a390b55 0x16ba5f7c6610d81 0x1a245194a399472) (w 0x2fce0378b3a97e3 0x2c0e5068a691605 0x13423d9c7b30855 0x12c415f4a5f94be)))) (q (q (q (w 0x147429084ce857f 0x71c0e482fc8a43 0x2fde08684e697eb 0x19a25fcca13104d) (w 0x1a9c3de4bfb8afe 0x262e0cd898a97fb 0x15da5ffc0d70265 0xf1c5fb4c01891e)) (q (w 0xb9a601c6910792 0x13545054c0594b6 0x1b7c4b04c078e1e 0x302e05181889813) (w 0xb9a606c6a71039 0x9dc0fa4c0f81c6 0x304e1c086c69823 0x136260ac3810d89))) (q (q (w 0x305e36385998b32 0x263a605c5651815 0x21343f04c198db6 0x2b465688804909b) (w 0x295260dc6e3131d 0x1c3c4024c1d8cc2 0x20743bc82e6983f 0x2db61628b6c9843)) (q (w 0x2db2611c78d144d 0x119c3114b6d8736 0x85c2448630984b 0x167a613c5bd0b6e) (w 0x283c5fb4c2987ea 0x21f42f480730852 0xf1c195832d1226 0x283e34883c50792))))) (q (q (q (q (w 0x1342615c4d505c9 0xf141e4867b01be 0x283e507898e985b 0x4da617c6a50f79) (w 0x306c4b04c3180de 0xb1433a82e69837 0x1ad429481529867 0x30de2f5869e986b)) (q (w 0x1b1261cc2c30cd1 0xdfc3624c3b86a2 0x30ee61d8150987b 0xb9a61fc2c50f79) (w 0xdec0b74c41858a 0x178434f4c43837a 0x311e342869e988b 0x1892622c6851889))) (q (q (w 0x19b434f4c4984fa 0x31362bf859e9897 0x1342627c55d14d5 0x17145914c51980a) (w 0x306e1988c1a9647 0x28fc6168a0f125d 0x25ec3488bf70fb6 0x143c4c1897f10fa)) (q (w 0x264c27e85070a26 0x25241e483c71832 0x24bc3708986925f 0x25261b382e4925f) (w 0x263a4bdc2930269 0x87c17d492f925e 0x283e18c8c0892ff 0x198c2cf8c110b35)))) (q (q (q (w 0xc8450789928cc7 0x3046414869e941f 0xf1c34f8b3109cd 0x162a60cc6830792) (w 0xb7c3de4b47968e 0x283e507892e85bf 0x24ba629c27503e9 0x1bbc4ff4c55861e)) (q (w 0x28ba62bc9fb12ee 0x287262cc947021a 0x288c1804c5b81be 0x3c00c87c698bb) (w 0x18c24dbc9b7002a 0xad415c4c5f8522 0x1ffe34c87fe8573 0x31861ca83991461))) (q (q (w 0x228a631c03f03e9 0x18fc17f4c65870a 0x394381463f8c8a 0x643fd4c6781aa) (w 0x223e447800f002a 0x52627c4bf189d 0x27a2634c49f0946 0x1a7a635c5d30bca)) (q (w 0x288c17f4c6d8cde 0x284c086869118df 0xd3412e4c71941a 0x1b14360827b18e7) (w 0x27c40078bce98eb 0x2ffe0c78bfe979f 0x139a63bc78d0fad 0x1e345068301009e))))))) (q (q (q (q (q (q (w 0x31e608a8831104e 0x252263dc46f0811 0x238a4a4c1c50392 0x19d44a44c7d953a) (w 0x4cc5c4869e9293 0x1f6625887d898ff 0x16b2640c6e511e9 0x71c5c74c83900e)) (q (w 0x1b4c4824b8f838a 0xc5436f8904990b 0x322633f869e990f 0x4e2375c6eb11c5) (w 0x1b6c4804b899712 0x2c8610a8b209917 0x238a646c06d0271 0x2be2643cc87061e))) (q (q (w 0x16b2647c5e7055e 0xc02648c7891012 0x7240e3869f17f2 0x7240e38a4697f3) (w 0x324c64789009927 0xc9448288d711c6 0x321c46f832d0652 0x322c19389048653)) (q (w 0x324e2f48900991f 0x241419588d711d2 0x322c482850f1916 0x71c523822c992b) (w 0x235c64a81c50392 0x237c64788e30656 0x291e6458905190e 0x291c039850f11d1)))) (q (q (q (w 0xca4438832b11ae 0xc02194cc8b120a 0x7c45774a47821a 0xca45e688f4990f) (w 0x309e6138bd28653 0x1ef2647c46707e9 0x72c0e486730962 0x325e37288e2992b)) (q (w 0x325264cc0fd09e9 0x65c09c4c958d4e 0x327637488f49937 0x1436476850d11d1) (w 0x16e464fc4850831 0x328e15083c29943 0x1d7c5fa8af90716 0x17ac34f88310f1a))) (q (q (w 0xccc197890511ae 0x6e419488db0cea 0xc6446f41b991c6 0xd6c1b688990372) (w 0x14344a482e511c6 0x236c33a8a59038a 0x236a0dcc1c90652 0x3272286c3291292)) (q (w 0x23a447689498a0a 0x17ac4a488e895f3 0x1d7c5c78af89293 0x24144a4869f1062) (w 0xca446d86750636 0x238c18b88d711da 0x29640dc88710a1a 0x2fd60868bf895f3))))) (q (q (q (q (w 0x23a45c7833111ad 0x19d45fa89050a16 0x4341808789094a 0x7240e3832911b6) (w 0x2fe61988c8497eb 0x22ec42580890741 0x141c47a8195033e 0x2414150818d0786)) (q (w 0x1cc2f58229026e 0x70c0e38bf911ae 0x2412044c1c511fa 0x235a0e1c9490a16) (w 0x22447481c317f2 0x2264252873117ea 0x35c1ad87890f16 0xba417283010196))) (q (q (w 0x238c57c88df021a 0x71c0dc88710a1a 0x236c33a81c50392 0x22652c88ed0652) (w 0x24020dcc31b1909 0x6e60dc88e30dde 0x71c0dc8a4711bd 0x6e604487870392)) (q (w 0x237c1948c7d11b5 0x2260e380890f0e 0x21c404483331909 0x1bac48240898372) (w 0x21c404483210632 0x71c52340898372 0xccc63e41b98392 0x321419488db038e)))) (q (q (q (w 0x70c64a87868387 0xc8446f41c38112 0x70e36989050386 0x7145698a3b0371) (w 0x1d6a286c32911b6 0x303419488db0ef2 0x12c433a81cb0392 0x70c438832911b6)) (q (w 0xd6c53340898112 0x11ac13e86228387 0x212e64589048dd7 0x1a943de87871539) (w 0x236c0e581c9038e 0x284c54e41cb8652 0x7140e48c2a9133 0x72619488db0cf6))) (q (q (w 0x72c0e488990ef1 0x19ec0e3833311c6 0x212c258832911b6 0x143443880891212) (w 0x237c18d8c968113 0x8a20e4c84b0112 0x23a40398139076e 0x1cc418d88e30a1e)) (q (w 0x1d6c3bf8781094a 0x23d4190887101be 0x237c18f88d70392 0x7140e3884b0112) (w 0x23b2044c32911b6 0x2e3a0e2c0890a0e 0x129428588e91926 0x21c446b81b90f12)))))) (q (q (q (q (q (w 0xc6c199833111be 0x3202044c08911da 0x22604488e3038a 0x6220dcc65f09b1) (w 0x212a04cc0990756 0x1a6459040898112 0x2263448088838b 0x23a406f81a11739)) (q (w 0x140c28088f510e2 0x236c04488f109fa 0xcc447141c98652 0xca43ad88da8397) (w 0x22427c88f08453 0x14340e488ec8a1b 0x237a0e4c7810e62 0x236c0e3831f153a))) (q (q (w 0x235c3bc8a130652 0x2e3a0e3c1cb0392 0x140443888e90bd2 0x240404488f10a06) (w 0x71c46b877f094a 0x143411488ec838f 0x140c43841c7838e 0x22604488f1038e)) (q (w 0x240404486db1209 0x71e01f83f48113 0xd540a486b70cd1 0x283c43e41c986ae) (w 0x8a61e5857c8397 0x1dda194c3cb0ee9 0xf2c3c7450d8796 0x15f62358c488797)))) (q (q (q (w 0x72a3adcc030395 0x171c3404775985a 0x7de34981f68b8f 0x3112340c6831895) (w 0x1a4c5fd47778cd6 0x212e2e88a528f1f 0x2fda411c6791045 0x19ec4c648718d22)) (q (w 0x22662f18b6690fb 0x1c1245dc67316fd 0x190426947058cee 0x235e3468b0289a7) (w 0x208246dc69118f1 0x1a4462e48218cf2 0x1f4004807e91bf 0x3dc00580fa80fb))) (q (q (w 0x16ec32d85be80ff 0x3ee2e58bb481ef 0x1f622ddc6871645 0x14ec45d45bf8cee) (w 0x1c1622987048cb7 0x10fa3ecc46902e1 0x163a45dc52d0a66 0x238e2bd81dd0cf2)) (q (w 0x1b1c5c9865f0b31 0x166607983850d8a 0x197c13b8c2509b1 0xe1452a8b930d8e) (w 0x211444040f381e6 0xb7c2684845962a 0x20940e1882285bf 0x177c34f8829140a))))) (q (q (q (q (w 0x23a63758174904b 0x21f441448ed8d8e 0x226c63648f198da 0x2e04544489b8cde) (w 0xb941418341016e 0x2a64180822b05d2 0xb143c6875f0e1e 0x23d604482030d1e)) (q (w 0x23d4115826105c9 0x80c162875f0e1e 0xa2c2a8822a91eb 0x80c34785cb050a) (w 0x2dc380428581f6 0x163c180802b1702 0x29645028a1305d2 0xb1433c87590eae))) (q (q (w 0x1a3c2bd82f5125e 0x22410185cb03ba 0x23d401082e88517 0xbd449782c50e1e) (w 0x1aa425a87be8aa3 0x18d45bc870107ca 0x2294012842108b2 0x1544402858f0b1a)) (q (w 0xa2c116822b0092 0x1da438687a7101e 0x295c17a892f0cf2 0x1a3c10185cb0b5e) (w 0x77416282850af6 0xa1604480fb0c0a 0xa2e35884b90f7d 0x1aac1f289810f7d)))) (q (q (q (w 0x11643e08b750f3e 0x12cc4b143e58112 0x1ac414587bf0ef6 0x18d4131828507ca) (w 0x163c2c6842108b2 0x24bc33c8551100a 0x3ec3028a5705ea 0x16bc11680490456)) (q (w 0x15ec34782030b96 0x143440e42638112 0xf960f182e88517 0xb8a25cc0890f41) (w 0x6bc0aa455194b6 0x5cc0ba800b0c6b 0x2952354cb5b03f2 0x119c36346ab8d66))) (q (q (w 0x1e7e0868bbc8d63 0x1e865098a0d11bd 0x19e41748c1f0b1d 0x4cc50f8a02901f) (w 0xd041a182fc914b 0x23d6086813491bf 0x23f636d86d313f9 0x23b2480c9df1745)) (q (w 0x101454349058702 0x2245f384e10206 0x1a341ff84e6880b 0xf6430a858a9213) (w 0x54a1ecc6510c86 0x6a60c4818b0352 0x185608782cd0601 0x2243bd872701cd))))))))) (q (q (q (q (q (q (q (q (w 0x1c9e12f81e681cf 0x4343bb87a1104d 0x258e59886809293 0x1b5c4e6498d922a) (w 0x27842ef89a693bf 0x1a144a848ff91fe 0x1a444e54a0f8d06 0x207a507ca0f12ba)) (q (w 0x219400a800f0032 0x43c08a80e6903f 0x28144104865821a 0x31b441888290e1e) (w 0x9e46394a1f81be 0x29140b6816f0532 0x185c5184279830a 0x2242c7858d08b2))) (q (q (w 0x29163d884088c2f 0x2242a985571461 0x28261638a08948f 0x294e42b861f0d81) (w 0x7fa41ac0891069 0x2243bd41ff8112 0x1e04480068ef7 0x260237cc0890df1)) (q (w 0x22438149818112 0x20e604488388e07 0x1da2380c0890e01 0x2243b547698112) (w 0x295e0448ad48ed7 0x1c8a386c0890e19 0x22412747238112 0x2a1e0448b70849f)))) (q (q (q (w 0x28c208bc089022d 0x2243b84a318112 0x33604480cc8ee3 0x23824ccc0891331) (w 0x22463048e18112 0x2260448c669513 0x2b5638087550411 0xec01b815502e5)) (q (w 0x1dec3894af98016 0x1a4408688a48e27 0x1b8c37289d69607 0x3c00a8812962b) (w 0x10fa409c9d50032 0x194c2d649d58e06 0x5cc0be81749643 0x2c8e0ee82e882fb))) (q (q (w 0x229c4cd818f15b1 0x2cc64a68933118a 0x2d6e0c88197112d 0x5d25b3c0d71151) (w 0x2b3a5b8c27d04f6 0x149c0a94acf839e 0x9c41e14b75818e 0x224286427184f6)) (q (w 0x22925bcc3ff0802 0x16f20c9c193020e 0x2dfe34b8213082e 0x151e2a585470f81) (w 0x2e0633d8365181d 0xbfa5c7c3d713a9 0x2e8e1628691021a 0x16e20e3c1c70b39))))) (q (q (q (q (w 0x1742db4bb583f6 0x1e8c2044bbd8b72 0x80c54c47a38f82 0x2fde370881297eb) (w 0x4d25fcc0df0269 0x80c4a44c038e66 0xe5413482849293 0x1a1c1628bf505ca)) (q (w 0x1d5c5348a1314b2 0x7743ac8a050b1a 0x1632142c5cb0af6 0x1b3c5a14ad195a2) (w 0x284c53487a105f6 0x434036822f0eae 0x303610186870b96 0x1e8260fc73117fd))) (q (q (w 0x6dc0c44c25821a 0x30b636582fa9857 0x1bda522c7031489 0x1a642e0830d07f2) (w 0x311601e83f48def 0x3126180865510e1 0x31762ce8c630b35 0x3186298853d0f81)) (q (w 0x318e27e850f0831 0x319e3a882650e45 0xbea639c2e10999 0x7fa2e3c5c709be) (w 0x152263cc2c70592 0x1c0c3d845499072 0x238e1ed88e298fb 0x2c7203ac71300e9)))) (q (q (q (w 0x295a389c407022a 0x171c4a44b1d8e92 0x29a4418878d0406 0x201c5a145c7904e) (w 0x7541714949954a 0x32061ff85ba9687 0xafe101810d057d 0x8c2642c0df10f9)) (q (w 0x28ec1724c8b83aa 0xc045df85b09477 0x28ea649c10d07fe 0x27e251dc1dd0cf2) (w 0x182c30786d50d82 0x266452b460b93e2 0x27c601d81f48c1f 0x2eca4fcc1010265))) (q (q (w 0x45a64ac3db0a5e 0xa9c11841178592 0x1f2424e42a783b2 0x40c06881348f93) (w 0x77c1f1858e992f 0x154c2ab87c08b1f 0x155c21f4c9d9072 0x23c606f88f0994b)) (q (w 0x2822653c0730859 0x42c3814ca98682 0x11c6244cab8206 0x1462624c10d0092) (w 0x502656c5770952 0x1c8c3a84141868e 0x822658c209195f 0x1a641864cb38ea2)))))) (q (q (q (q (q (w 0xb8c0eb8834996b 0x28f61ed8a3c996f 0x32e6031810b0269 0x12465dc04f045d) (w 0x139c3d88cbd8812 0x32fe031812d0e06 0x1eac11782010df1 0x280c2398cbd197e)) (q (w 0x43443880dd01a2 0x139a65fc75b0962 0x33066558703080e 0x10fc1f3851d1765) (w 0x2e5c2654bb38f52 0x1d8440e4cc387c2 0x10da126c609049a 0x1f9c2a044378952))) (q (q (w 0x10ec2a047618eda 0x331e6558ca4998b 0x1c0c27380631975 0x181c1264cbb9956) (w 0x2eb428e80cc849b 0xf6c56084010e0a 0x281451f84b11132 0x3744178abd1052)) (q (w 0x325420440cd88e6 0x332638187b1087e 0x2752665c3e10995 0x80c07d86150c0a) (w 0x87c5bd8766999b 0x291420486150f56 0xf6c1f18c49199a 0x134447a852108ae)))) (q (q (q (w 0x1ccc3c6866d099e 0x20a45028a3f1062 0x21c4239875b14d2 0x28340868a030962) (w 0x1d6e3418681104e 0x3343828bad1991 0x28fc522889907b6 0x20bc55e8829140a)) (q (w 0x33606880dd08e6 0x1c164af830f12f1 0x25d45bdc30f12b5 0x3192664c6df0db6) (w 0x1ab440e4c6586fa 0x8c4140820a999b 0x12a42bb420b845a 0x25344298953199f))) (q (q (w 0x1b4c2a04853861e 0x334e036823099a3 0x1c0c66ac0630269 0x1b4c4fb4cd79956) (w 0x336e027822c99b3 0x3376085806309ce 0xbca5b9cc6516e5 0xc3c63288a1183a)) (q (w 0x1b4c187895e983b 0x24bc187896099bf 0x171c36780fa99c3 0x28340868a0314d2) (w 0x171e3418681104e 0x7641418cc3148d 0xbec32982cb045e 0x80446d806319ba))))) (q (q (q (q (w 0x1e3433685c7019a 0x281451f88310ebe 0x12c4438875b1052 0x209c506810d1406) (w 0xbea141c6830d02 0x804150818d16de 0xdec0668cbf0eca 0x25c445980fb07b6)) (q (w 0x3641418605175a 0x434438875b1406 0x28345348ce11992 0x1e34399875f140a) (w 0x1a044188829104e 0x1b7c25886830cda 0x2444187890e819b 0x2ea07dc0cd0dbe))) (q (q (w 0xb340cb81910282 0x1c5438180771632 0xf8c624843f0e72 0x23d4290845707b6) (w 0x19b426784d1143a 0x280c258887108e6 0x23b203bc683021a 0x136c0298141837a)) (q (w 0x32c06c889d17be 0x1ccc4148a3f00ee 0x248c41788310f1a 0x28340868a031226) (w 0x16043418681104e 0x1dc06c889d06f6 0x1ccc51f8a0d01f6 0x20a4413882f0f1a)))) (q (q (q (w 0x248c48886811062 0x14e36f80cd1226 0x20740f38245059d 0x1d443a6851f0416) (w 0x143403983fb11c2 0x32ac25c86f90e02 0xf1c0858103021a 0x93422b8a0d09c2)) (q (w 0x42c081810d000e 0x33650684e1078e 0x256a07dc6df14dd 0x43418782458db6) (w 0x19642de4283931a 0x3341ff84b8859f 0x13841e3810b0206 0x3ea066c457141a))) (q (q (w 0x11c421f42838506 0x1c25c824d1732 0x40c08683c51956 0x155c3b1437b89be) (w 0x1f8c1db89710b8f 0x2d042b786b90a82 0x333c42a4715876e 0x6640cb896b12ca)) (q (w 0xf741e285450e2a 0x943af802d0462 0xdec5c2856f031a 0x13442908cb908ae) (w 0x14c413882f157a 0x20c4399868305ba 0x28fc258866d099e 0x1c5614186811052))))))) (q (q (q (q (q (q (w 0x15044ac85c70fc5 0x15bc66f86b9061e 0x171c0cb88528b8f 0x2e140c6856f0e2a) (w 0x1a0c086837b07ba 0x2af4413805305ba 0xa0c2908545105e 0xf1441887331972)) (q (w 0x19b426784d108ae 0x1a044148a3f0962 0x274c66788628b8f 0x6342b78a8f134a) (w 0x11cc039806900da 0x171c273813518fe 0x134429083c508ae 0x12c4341866d099e))) (q (q (w 0x28fc418873300a6 0x1a044138a0d1052 0x2eca2b7c2830a8a 0x1c0c4148a3f0aae) (w 0x12c44138007049a 0x374068866d0d06 0x10a416e810d0216 0x1a044178abd0992)) (q (w 0x23a2e3c4df025a 0x51c3f4825d0132 0x5bc01b8275028a 0x6bc1c2817516e6) (w 0x230c4b588a312f2 0x26630588e5128e 0x14ec29982758dbe 0x4ac34e85c7089e)))) (q (q (q (w 0x36406582830a8a 0x4342b7810701fa 0x154c1bd453380a6 0x9d22e3c2dd0216) (w 0x1514095869d0da6 0x43408380fd0196 0x132c2e3844f0a9a 0x12c4341866d0a66)) (q (w 0x20a451f882700a6 0xa0c340882f157a 0x9d62b780dd01b2 0x14ce0d681bd1195) (w 0x6b411883a11945 0x22840e681d503e2 0xc3c60e89551182 0x182c1d78b870e0a))) (q (q (w 0x1a04418875f0da6 0x364065805304ea 0x15bc0968107021a 0x9d6157822e825b) (w 0x4b60968c551811 0x32ec381872719b9 0x7cc3f445c78e9e 0x25e408d812116e6)) (q (w 0x79c66e40998132 0x91c126874b000e 0xbd419e411b941a 0x113c36980988243) (w 0x151434e8553087e 0x4ac4a388c312e2 0x139c23980d90196 0x4b460c85c70506))))) (q (q (q (q (w 0x28342b780dd01a2 0xb74418875f104e 0x19b425886810d06 0x1a74090805312da) (w 0xa0a04cc6df0256 0xa0c2ad80990a9a 0x273c0a089e48133 0x31a43fb4121915e)) (q (w 0x182c0b781450aee 0x307435581f3035a 0x22844a9894d12be 0x48418781e79182) (w 0x46c21f853b170e 0xb7450685c70a8a 0x46e28e83af0962 0x3372123c7eb19a1))) (q (q (w 0x20c43af88db15d6 0x2c82126c827141a 0x80c17d83010d9e 0x2e1c126c24d148a) (w 0x1e3408d82470a76 0x139c239851d14d2 0x28343368c190b8e 0x1a04418875f104e)) (q (w 0x46e34184b105ba 0x46c6538453048d 0x20bc55e84c90a3a 0x30642e380d90196) (w 0x283406e80d10cda 0x1a04418875f104e 0x46e34184b105ba 0xc3c1d7854503cd)))) (q (q (q (w 0x2e1c090824d170e 0x11cc534878d0da6 0x209c5068c1909ce 0x12c434086831062) (w 0x1b6c4f741218cda 0xf5c2a9843f03cf 0x28fc08d84cb0242 0x11cc06c80cb1052)) (q (w 0x19b460c85c709ce 0x209c50680dd01a2 0xb7434088310ebe 0x8ba08dc6830962) (w 0x46a090c22d0e4e 0x4b404c854d0ab6 0x14e02982830ade 0x26601284210971))) (q (q (w 0x11cc0128421151d 0x148408dc4e7026a 0x133c26884571406 0x14c0c1412d8962) (w 0xdc4127879480a7 0x37c36f892c848f 0x4ac029833e849b 0x6440c424f8d3a)) (q (w 0x9a436d861a8507 0x2d2c50f81dd05c6 0x32ac40888310e1e 0x283434184e1078e) (w 0x134422b898d104e 0x28fc258866d099e 0x2a2134c6811052 0x1da4151822f0512)))))) (q (q (q (q (q (w 0x10f428f881d058e 0x2162a08085034a 0x92c302839d0da1 0x57c4708a090c12) (w 0x82c0eb80850a62 0xffc20f83fb0452 0x33404c84b90272 0x1c3c3af873304d2)) (q (w 0x43441e88310e42 0x1fac38083af020e 0x1e6c3a887411956 0x40c3bd87170df2) (w 0x283434184e1078e 0x115c4c6810b104e 0x12c433684cf09a2 0x1b4c3408829147e))) (q (q (w 0x21406f8b4a810b 0x25c2af8282810b 0x12a401885770916 0x65c5ab88510c3a) (w 0xe041bf889f03ea 0x24ec4a283a50786 0x24ac45f89391266 0x1502018c60b031a)) (q (w 0x1e5c38687af087a 0x57c13083710f22 0xc455382e3058e 0xa0436982a1075e) (w 0xf8c016822d0462 0x13441ea845707ba 0x3740348b85099e 0x41c1278085003a)))) (q (q (q (w 0x12c4336898d021a 0x20c4387875f0e66 0x14c3408829147e 0xb2466b8ca4810b) (w 0x287c0ee8aa70c06 0x24fc1bd811a819b 0x46e1e28cb9141a 0x182430382c91039)) (q (w 0x139c09a812d0132 0x92e49f8cc6834b 0x12e4127c41d0a31 0x32e409584db0206) (w 0x131408d81a5078a 0xf142908cb9141a 0x12c426784d108ae 0x63466788508237))) (q (q (w 0x92c09a8c7f00da 0x14842a289391596 0x133c2688457078a 0x2af408d85810962) (w 0x1ccc4148a3f105e 0x1a0c34088271062 0x1c3c066869d0cda 0x134422b83c50a42)) (q (w 0x2af408d84b1099e 0x1ccc4148a3f105e 0x1a0c34088271062 0x214029869d0cda) (w 0x46e1c08140819b 0x2d320a0c5531949 0x160436f892d0236 0x37c49c8ac30196))))) (q (q (q (q (w 0x334029824c834b 0x12a4007808e8497 0x18743598519093e 0x1b142bb817504fa) (w 0x182c0de8c130702 0x24ec1258b4d049b 0x37c5618939034a 0x136c26280cd0196)) (q (w 0x151434e812b00a6 0xedc49640cd810a 0x6943698030834b 0x2e140bc88f5003a) (w 0xf8c1ee83d5010a 0x8c41508733026a 0x12c406e84d1005a 0x1d7c3368829147e))) (q (q (w 0x1a402986811062 0x25c45234031819a 0x1d442d5820a80a7 0xa04518872308f2) (w 0x279a0d2c22d0462 0x233c2d583a5196a 0x14c0d2860512b2 0x194c16383b304c2)) (q (w 0xc455382e30586 0x8b411881fb0502 0x115c01680fd09be 0x148447a813502f2) (w 0x1a45c284cf09a2 0x334001800101ba 0x12c4341866d010a 0x20c4387875f0e66)))) (q (q (q (w 0x209c5348829147e 0x60c001c6dd0d02 0x2644563830c8063 0x182c36283c30cb2) (w 0x216189894680a7 0xc459983251695 0xb411640cd81f6 0x2641ff82030972)) (q (w 0xf741fd89d48133 0x696192897082f3 0x92e446893f0dbe 0x21ea134c3451039) (w 0x8642de4085810a 0x2e4c3088b648507 0x14f44ea42898d8e 0x2e8219ec0e10a62))) (q (q (w 0xa4118437b8042 0x181c40e439d8042 0xc9459743b38c12 0x108616e80cc876f) (w 0x1ab436886db0c55 0x1b7c5a0443b8876 0xc3c1928878887b 0xa8e1518a5688f3)) (q (w 0x122e0eb836305c5 0x10ea2b7c6df12e1 0x286c0bc8249072a 0x75c40a84b90132) (w 0x43c524870303ba 0x1c3c3af878d058a 0x1384026883d1062 0x26343418827141a)))))))) (q (q (q (q (q (q (q (w 0x19b426784d108ae 0x1a044148a3f0962 0x5e45bc8ccc8133 0x35425883db07ae) (w 0x1a7417a83388877 0x11d431543398842 0x1abc17e86d10406 0x171e12483950596)) (q (w 0x6dc2a1c54300a5 0x76c04c4605874a 0xcea30dca490133 0xc4599462b85ea) (w 0x1c3618c895a8e0b 0xecc04c47158db6 0x19b438a82c51492 0x209c0e584b10d06))) (q (q (w 0x26634088310e1e 0x2ae11880ab00e9 0x99e0e5826104ce 0xdc41ca86af0da1) (w 0x291423a847704ce 0x72c41c879318f6 0x11d41ed882488eb 0x19b40ee826305ca)) (q (w 0xb9223bc2c50d72 0x295c04a81d704ce 0x29145fa8399072a 0x10ec1f3843908a2) (w 0x20e438f80890f52 0xecc0e580d501ca 0x171a21dc4b1058a 0x75c50d45c78db6)))) (q (q (q (w 0x1a94362471f858a 0x8ac101850d103a 0xb941ad837104c2 0xecc23b85c70e3e) (w 0x1c543dc82c50346 0x1ec440a87430f26 0x39406a80891072 0x19b4382809901c6)) (q (w 0x1d7c3c680310396 0x29a441887210e1e 0x2834270804d107a 0x12c43418681104e) (w 0x3ec1d786b9131a 0x77438f4099819a 0x2642108b4c819b 0x225418c895e8843))) (q (q (w 0x186a21ec43d0da6 0x11de34088310e1e 0xc404c83390879 0x17e04b805e8673) (w 0x5d40a280870fda 0x11d4038886b02de 0x8ac03081fb0406 0x68c1b882610462)) (q (w 0x22e419c81bf075e 0x1b4c4ed889511aa 0x171c06682e506b6 0x1ec440a87430f26) (w 0x38c07280891072 0xb1408784770196 0x108466c843d0f72 0x13841fc804d0132))))) (q (q (q (q (w 0x1c3c3908a0d107a 0x209c07e878d0ebe 0x19b4340898d1062 0xc40e584b10d06) (w 0xdc4130822a80e3 0x1c2043c39105f2 0xfec1f340718dba 0x1f8c3f387630f4a)) (q (w 0x8a204bc4570a82 0x2661fd83ff0ede 0xa9615582a514ad 0x8b2151c2a90545) (w 0x295c151828100ea 0x3312140c1cb1072 0x115c25c42f98872 0xf0a19cc4cf09a2))) (q (q (w 0x76c52443fb8702 0x72c055442181ca 0x10e60d381648157 0x5e221ecb4316ad) (w 0x2220bcc3d70802 0x5e421f84e70222 0x155406a84b107ae 0x12466d41118ab2)) (q (w 0x12c022822c88eb 0x25d223ac47509ce 0xc436f88910e1a 0xde01b8c5288ef) (w 0x171e0eb836905c5 0x1dea23bc6db08ed 0x25c3f184e7021e 0x2ea30dc4570a82)))) (q (q (q (w 0xd7c0ad80cd021e 0xecc210878d105e 0xb9c46d8683104e 0x12c433684cf058a) (w 0x1c3c5248829147e 0x186a05dc6811062 0x134429080bb0a9a 0x28344148a3f099e)) (q (w 0xecc418870f0842 0x236c3368683104e 0x2ee2588681058a 0x56e18082031489) (w 0x44c2ac811109ce 0x44606a82c50962 0x286c1ca86af0695 0xb8616281d705c2))) (q (q (w 0x80c5fa86cf0b61 0x90c04a82668697 0x143440e834506e2 0xb8417282438696) (w 0x4fc21f83d708a2 0x68c21d85530aae 0xecc5348a0d0222 0x22407184b1058a)) (q (w 0x1cdc3bd87910e7e 0x35437c871d000e 0x1b3414541118396 0x99e18082ff0406) (w 0x99c26f84270485 0x68c09f82e105ca 0x150417c84530ab6 0x1b7c08884cb0a3a)))))) (q (q (q (q (q (w 0x28fc390875f0f1a 0x20bc55e8a691052 0x19b434188270766 0x1cfc04487eb01c6) (w 0x1c39b877b0f22 0x2ec06a86f90e3a 0x20c4387842100e2 0x12c434082c511b6)) (q (w 0x2ee01881cb08ee 0x2ea088c4df02b5 0x150205dc0710a9a 0x50209fcb910a3a) (w 0xecc09f84cb07c2 0x38c0ee84b1058a 0x4fe0e580890fd6 0x152c2a388bb1995))) (q (q (w 0x3540448839027e 0x236c05d81dd1492 0x11dc16284210766 0x72c25886830cda) (w 0x1c3c41380710062 0x20a45028a3f1062 0x10a2044c6d30d02 0x16c205dc40100ce)) (q (w 0x153403840d58406 0xf9c3d3874c827f 0x114025842b0242 0x4239847109ce) (w 0x48402584e68283 0x2a3c3a6840100ce 0x12e00081410ede 0x21dc49583191259)))) (q (q (q (w 0x50632e859a80cf 0x2120adc0d30679 0x1b7c033c06708f2 0x2072018c0890062) (w 0xbfc04c80858d9a 0x1c0c08782cd09ce 0x24cc1ee8557087e 0x21dc49f804b0a22)) (q (w 0x1e340e586831272 0x209c50688310ebe 0x115c290882f157a 0x12c433684cf09a2) (w 0x68e3408829147e 0x214121c10f0e51 0x293c4ba4085859a 0x102417b84e68517))) (q (q (w 0xb41ee8025045a 0x8a4042881d0e06 0xb862ab8a0d0962 0x1c0c01680250459) (w 0xaac14543458c2a 0x291c01680250462 0x21435286af0e06 0x7f4101822905c2)) (q (w 0x1d9c21f87ab068a 0x72c258804b0ede 0x22321f3c557141a 0x1b7c1f381a5834a) (w 0x1d7c3c686830346 0x20bc55e88271062 0x133c26884570a42 0x20a451f84b10cda))))) (q (q (q (q (w 0x69c0b041a38d02 0x9c11882610552 0x1c0c523802d004a 0x21435783490dbe) (w 0x7f4101822905c2 0x1d043d58737068a 0x1dbc3b3876d087e 0x27dc02585570ec2)) (q (w 0x148422b855b0346 0x1a0c33684cf09a2 0x1d7c3c681cb0962 0x20a451f88310e7a) (w 0x20bc55e8827141a 0x5e452240278d02 0x84216404b8056 0x68e024812082c3))) (q (q (w 0x68c27342a98402 0x1d1c37c81150402 0xb8630f81f48347 0x9721f3c3d70811) (w 0x182c1d0425d8c16 0xde630583788743 0x1f7a210c60b1515 0x182c5a7443b8c16)) (q (w 0xe0e305838288e3 0x2642007c60b001d 0x182c15d44778c16 0x5630580148577) (w 0x31d200cc60b0031 0x182c15c44798c16 0x151e3058c688573 0x2b3a13cc60b04f1)))) (q (q (q (w 0x97c3b8454b8c16 0xb2c3a48b7d0546 0x236c23a82a9197a 0x68c3d5804b02f2) (w 0x20c43af878d0962 0x12e0158827141a 0x8a43d683e70edd 0x6940258005010a)) (q (w 0x209c0e584b11282 0x155c2a988310f1a 0x1d24152404b89be 0x236c1548cbd0596) (w 0x1b6c02543e78f56 0x19b43418681004e 0x58622981608097 0x14443b088651266))) (q (q (w 0x24e443b893f067a 0x45405b86b90396 0x22441928974867b 0x1a0c273833d0db6) (w 0x20bc55e8827141a 0xc04480270dbe 0x132c03885570aa6 0xc43408829147e)) (q (w 0x19b4258821d0d72 0x1abc165881c867b 0x1eac3d687690796 0xe742048b7d0556) (w 0xf9c52240018002 0x1d7c3c680010346 0x64138a0d1062 0x56c3b0816101cd))))))) (q (q (q (q (q (q (w 0x27a20b0c1cb0176 0xbcc36385970b7a 0xa2c32c865d0cc2 0x8b463289e103f6) (w 0x32c010802901c2 0x97c52b402987f2 0x32f4165874916fa 0x1eac46d84750552)) (q (w 0x401481a3148a 0x1e340e5868302c2 0x209c50688310ebe 0x155c2a9882f157a) (w 0x1a044148a3f0996 0xcf426f866d0962 0xc401386df034a 0xc03880890d72))) (q (q (w 0x87c3924001843a 0xdbc204842d0446 0x114c3cc876b0f5a 0xe54114845f08ba) (w 0x2143b0826703fa 0x34c05c86150486 0x1a0c0d28001000a 0x1e3441688270396)) (q (w 0x1b7c4178abd1062 0x154c0018089004e 0x20a451f84cb0aae 0x12c435c80310d02) (w 0x1c419e84df0cda 0x1b2c1214001843a 0x24fc288893302c2 0x132c000893910ee)))) (q (q (q (w 0x1e34341866d0962 0x2af44148a3f1062 0xc40138681105e 0x154c35c80030112) (w 0x610e80710aae 0x1d41118b770545 0x10e2014c1cb1072 0xd2414082a304c2)) (q (w 0x48417b881d0d5e 0x1cdc41c87270052 0x72c3bd8745000e 0x2ac0ae826c80eb) (w 0x7f410f80950ed2 0x207435786cd05fa 0x1c04390875f0f1a 0x2e0c4ba40ab8396))) (q (q (w 0xb0c17b822b03aa 0x59405481a68173 0x286c0fe8265012a 0x1abc1a48231045e) (w 0x1d405c881d0156 0xf5c22c845b0db6 0x19b40d2843f08a2 0x1c8439e875f0f1a)) (q (w 0x1cdc38184c90196 0x72c01580b7000e 0x1c743a0850d1696 0x45443281a30e06) (w 0xac02584e7016e 0x72c34184b10002 0x209c50688310ebe 0xc42ad80270d02))))) (q (q (q (q (w 0x1ae436f80030112 0x87403885570aa6 0xbf436780d48003 0xdf417982c30222) (w 0x1b6c11581d512ea 0x69421f83d70052 0x155c2a980cb0dbe 0x1dec3a28121068a)) (q (w 0x209c5068a690e26 0x1a0c3c686150396 0x9c01580010406 0x1d7c00180710112) (w 0x1ae401886811062 0x8740448b4b043a 0x56c0d2893e8053 0xa4265837b01ce))) (q (q (w 0x410186150e26 0x12c401386df0aae 0x22403886830cda 0x1d7c3c680030396) (w 0x28344148a3f1062 0xc4340882714d2 0x1c42a6821d0d72 0xb2c1344001843a)) (q (w 0xa610e813e804f 0x251444a832512f1 0x87400180890da6 0x6dc43740018002) (w 0x2015c1b1110e 0xc944b540018dbe 0x1e8a018c8871272 0x224033404b8aa6)))) (q (q (q (w 0x12a033c21d0006 0x1854273820308e6 0x1a0c2588005021e 0xe6452340058396) (w 0x11d416582fb03b2 0x12e08a88db0402 0x154c2ab87c11072 0x132c1f183e1000a)) (q (w 0x1d7c51f8a0d1582 0x20c441488270f1a 0x19b425880670eee 0xc0e580710d06) (w 0x56a002c001043a 0xc1db404b8096 0x2240184075843a 0xc610e80290006))) (q (q (w 0x119428c849f111d 0xc942bb86c70d66 0x1d41be8031149e 0x151434e84db098a) (w 0xa4038855b0056 0x2e42018c21d0006 0x56c30a8761043e 0x2ec2168b2902c2)) (q (w 0x144424789331596 0xc449c88770aee 0x224341866d0056 0x16042a280030396) (w 0x1e34002851d0da6 0x20a45028a3f1062 0x19c3bb882f157a 0x155c2ad80290002)))))) (q (q (q (w 0x290a018c21d00e2 0xc43d800107b6 0x1d60148031043a 0x72c341804b0ec1) (w 0x1428e86d30006 0x2834418875f0f1a 0x1c42ab8029104e 0x12c403a84d1043a)) (q (w 0x19c3bb8829147e 0xa22014c66d0002 0x32c014853d18ca 0x24b44bc807509a2) (w 0x20a451f8a050062 0x12c400280670eee 0x410e80890cda 0x643fb40018da6))) (q (q (w 0x1b7c0004005801e 0x87400180890496 0x25d40d688b48003 0x6d40d688468007) (w 0xfe4273402996c6 0x12e16288da8063 0x14cc45681b7112d 0x1c608d8ac280cf)) (q (w 0x163203ac0cb1272 0x37c43c40898af6 0x12427340959256 0xc4c18887048153) (w 0x2de2f88c4c8157 0x1da205cc5a90411 0x5dc35d06c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,725166958697775132),(2,8043708269823003770934),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,1022574140041488761575499587639),(20,725166955476254736),(21,869283245211238424),(23,130868728892618215167950853),(24,12618469227620205215766),(27,98967322140813),(37,13909236889828251312135),(40,9076843046387410083975),(41,5131927532009950005767965443883158),(47,59847953106111429574983815),(51,869283245211238428),(56,5132014198390985357928654031757333),(58,5132014188719098807328698655776789),(59,2630018293968935261291329570106953346507667367636290969620),(62,900812294652559497),(63,954862087519273109),(66,68627683121562325692598760503062749203),(67,3523920656295416308767243135123811084408160279),(68,107598678076773038438522916),(74,6715425574331791884309),(75,1382790498649770401601173323471359296974061572),(76,2150183035919168982243682177048642),(82,549707643026093256057979797638),(84,103367511400510438926000135),(85,6752323549037683466325),(91,1040457421158686884),(92,88859700516782703827542022),(93,14905446628856040955950),(100,7748447747163028619411),(102,421967748591690496340153399992239440052228),(121,1139536064345972893),(123,1071984270166769830),(125,1572985),(139,1744450650321683476025132579864580),(141,9335079445720085012628),(145,9150553421901131186296),(150,31243389005767659499948718497799667717289587949588),(160,1130533264413204676),(181,66195625320336024197562508),(188,2150158273491421285300415744196626),(190,8228094621026117386380),(193,11275280424),(201,292182262238226999191795867668),(212,4503234731298638596562915014361230),(220,138003005079700),(225,16979435581),(226,8781695141208258961583),(227,584377824689863854081204355269),(228,5111776354931606614421562975297691),(229,548888),(242,10773348923201055662084),(243,991339),(250,810742502202318980),(251,9187550532977523703905),(252,1026915284316102788),(255,2150190453584585897409895756611588),(260,10847144907794660253702),(261,6004321182859828938078344638955526),(264,1572961),(269,819750800968704134),(285,6936791021115222950025),(289,11437512798288868728851),(290,12214804534),(291,307041168638452088749129302044),(294,344406966037087996774185218892144567320724),(295,1117010369560379465),(302,102266259734690),(305,59488956659663841706005026728650768388),(307,4605659275829367098530534787743053578370359318),(311,864788446912512165),(312,1067459227310989472),(314,89464680084053315413131272),(316,4503096072946298853675777888796820),(321,74357498236005667501957255),(322,89767022214937607485693993),(324,7221164273386064983183097988948036),(326,10367592616121956859924),(329,2793753),(338,14610330271413866733609),(339,89464348029149190027550728),(348,869296994543542434),(349,869296994543485073),(351,279805581928467333758104969241),(359,9261310487124506099878),(361,107598678076773038304157764),(363,981885336094474395),(365,837769598330101906),(367,567647482688692376538747111976438147227685),(368,76473302878739515617616004),(369,1387141674136010772),(373,3514653),(374,13422567496),(380,12839492374438441771036),(381,1396149973036613654),(385,1121513960731312182),(398,84116934934568),(404,218259904036963),(412,462803294846866626547828058846120799944708),(420,1270082716897075218),(421,59489240650537402473393674465545986089),(426,100067639189659),(427,1108009767241474203),(444,1139514621251829917),(445,10920940888539839766533),(449,1139514621721690274),(451,2695479),(454,2810165),(455,93696104744499372198453273),(464,869299742987010207),(473,15237542093418975084594),(485,216060880781411),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,107598567378292547061915721),(498,93091568209844249846513669),(501,8560320698775009566884),(506,954875284611965060),(507,1026932878649892996),(509,9334921800490532733085),(514,255925562459845447475708817036282975138932281755877380),(516,12027736546106405347334),(517,12027736550504854511622),(524,963883583378350214),(525,1035941177416278150),(528,9298203974172413624516),(535,26297272838392929216397337),(539,70125999477814051338330248),(541,68009604521225754697244822),(542,762647537465779509494903382036),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,986377388634980484),(550,119860593524899),(568,1139516821281816738),(570,6937316980619277223369842771656711),(571,1139514071697440930),(572,1139548157497426082),(581,11363487112520941248532),(588,2109610781212800197153784948989960),(594,3481897),(604,247610980104290664207699984388),(609,981902380739747986),(614,1531274456545656852),(617,309517654471344368206515503124),(618,16980590653),(625,1540282755446259734),(628,28412966809682178847457288),(646,224307217989731),(650,65977140707352),(656,12544308439912179998740),(657,15385107004170954899476),(673,626455997559808350312398586006),(675,1013429776953188487),(676,262472608284849956897687650308),(677,1040433780048076967),(680,1535760461839237140),(695,12885893227),(702,16913375373),(711,881448370657337264749968433157),(716,1139536614101786781),(729,26297272838392927807021076),(730,26297162157928486757777430),(733,1612350795918647366),(735,31133566489239492302766102),(739,11363433064927097757716),(770,626465669077045731788053536918),(774,16040648878),(775,2150098843603716468584700197396484),(778,11437512798288398827539),(779,32519705027659348935003224510071125509804759826468),(780,107599010100150317097787465),(785,130307430383788),(786,138554371571884),(789,1116991674909917239),(791,16040902862),(792,16040706222),(794,68010120971497080356036754),(799,1396180210076278806),(805,1026913082138239016),(811,129359564235807841105625138),(813,15385147564608570695757),(817,70126147096801536703266948),(824,1067478469435760772),(832,1693419987324821589),(852,37887561961829607508515083702670434452),(853,139102919237789),(856,139101979844796),(859,138555311210682),(885,15906668685),(890,138551351017569),(891,56829324605287432133439569433671221335),(892,1769950938648330244),(893,2433305),(894,15975263202941212065817),(895,126033542186047456325828627),(896,1823994134176776196),(897,1842008532686258180),(898,6198790622437203173461),(899,287229897544375165541547163668),(900,31133308234815862091358230),(901,8560320698775009263749),(903,3547445),(904,15237542059880044871702),(908,3219725),(920,3514649),(921,3547417),(925,84116934918184),(937,3252519),(942,138550679707702),(943,3547433),(944,2515281263158786803703400460992540),(946,10330424401798990340103),(948,1819512527466643500),(949,1842030525603495980),(953,3350833),(954,186922681524277),(955,1693419987123232809),(957,1751936540138848260),(958,3121461),(961,1026930671908069381),(962,11474343210751126437896),(966,3547447),(967,9224493560170953719986),(974,756685010740740136),(975,75262716635934336198320151),(976,15237433991081509568534),(977,2150187984958800258232302042628102),(982,3318087),(985,15200585535083281694728),(987,3481929),(990,126035018231867610875183154),(991,130568490055422470280331314),(992,14610298737421724516418),(993,1026900988382969956),(994,900800198816596040),(995,954843394345042004),(996,2271892347914856037619194541916176),(999,574472489769213077312093102117),(1000,103065538357668497993728060),(1002,3514709),(1004,7564052382712339865754),(1012,864771401797632064),(1014,1134987379439861884),(1015,3514721),(1016,80273342496880),(1018,963850593599782998),(1019,819735405523927094),(1020,1035908187637710950),(1021,684627416702812184),(1023,9224412492627606724791),(1024,3481957),(1027,2941225),(1028,3481959),(1031,257522057164172478927826354196),(1033,1008926177124515936),(1035,3481969),(1036,810728206269186100),(1038,124826092412252981700476978),(1039,981897982155816976),(1040,881506399244266231986032812052),(1041,107598382910851808959569961),(1045,99510097608728),(1049,1026930674324283433),(1050,419247152002633912475140212974033521770502),(1051,1117012568181407864),(1052,1787965337157812228),(1055,8560329705973257527462),(1058,900803498021822473),(1061,13208377720165559099433),(1062,12654997893409333985302),(1067,139104999997644),(1080,12617964804669589348377),(1086,15384967400829514850324),(1087,1396163716932083743),(1095,981897982155882520),(1100,99135643833552435346219033),(1101,36574359943351278141587476),(1106,292182262238226981049451331604),(1131,124825649627337670324174870),(1135,11437512783995016241190),(1137,881444743842984925567394422825),(1139,122407650373614628820762655),(1140,8744783615018199654548),(1142,9335079425376905306260),(1144,299617156656046268773577433113),(1146,10330568524683177787400),(1148,1026920778719633462),(1150,2064505),(1151,125357748330601),(1152,1026940575633997924),(1154,9335079428125684375700),(1156,12618036865013211799574),(1162,12618117933655130808342),(1175,1491011),(1176,117112082432069),(1188,2393596711475411687838498813190182),(1189,71636529450430094686429320),(1201,1544801199621595221),(1209,981897982156210240),(1213,1535741218305245192),(1214,68915708450501035595899028),(1215,93694038664119423001083913),(1216,262468981064678267941168398340),(1218,99136086640987943144554504),(1220,27808430103891370167140360),(1221,3579051193653321211912),(1222,4464580491881843695638),(1226,1116972980930379896),(1228,14647012062339038109700),(1243,981901280825409620),(1251,981902380337037398),(1263,138552827191382),(1272,810742502202318997),(1274,9150454357554480742416),(1276,10330424396850718212115),(1280,12618036868861838114889),(1281,12618104422856248696854),(1282,3416421),(1283,108313439240333),(1285,11363577188362450542617),(1286,3383639),(1287,136353804632183),(1288,255044061059611549399232200712),(1289,3383607),(1290,2547993),(1291,292179541232660548004851425302),(1292,100067437764742),(1293,3456759802112509794809503356636015011421011972),(1294,10330568524683647590420),(1296,8560320698774472663204),(1297,1540282755446104086),(1298,11437512784544503603222),(1299,11437373172956055117855),(1300,12544308438262644121620),(1301,93091568025196665124397081),(1302,945894392933638166542572634174),(1303,65974992961560),(1305,292188911588520833979833827348),(1306,9150310206077084893214),(1307,36573474423088291454156820),(1308,103669742931986839857840166),(1309,11474329710398611537961),(1310,881448370657337257603008897060),(1311,3416405),(1312,8597047495454515265576),(1314,252563344724350999821138575364),(1316,11363739315200122454036),(1317,138555109081185),(1318,10201341976),(1319,139104999710901),(1320,3088693),(1321,139104999801005),(1322,139104999612573),(1323,1783483730447679532),(1324,3416373),(1325,2793781),(1326,287227781813447336650000859156),(1327,2353026940507877405000005461770260),(1328,2353017036080758018233946767392788),(1329,65977207554072),(1330,25692699239112873404039188),(1331,16980082797),(1332,3383655),(1333,1139532766213980314),(1334,15033376864),(1335,12885893184),(1336,16643981377),(1337,12544308434413078077460),(1338,13422362689),(1339,11274821672),(1340,12886278184),(1341,36572293687334791498874900),(1342,703187724824897537175839735820),(1343,1040445326731427912),(1344,9334921792243591536797),(1345,1396151622304153638),(1346,12080390196),(1347,56494542842846765292210624021519187972),(1348,262470492037476332793527459884),(1350,11363716799950899028004),(1352,1540284404713799750),(1353,2793801),(1354,9335097462319832735940),(1355,9335097462319832735908),(1356,11437512784544503603238),(1357,8191210140077483212833),(1358,1396151622304178214),(1359,3514711),(1360,12654997889560707645462),(1361,1135044007576961088),(1362,89464348029142593159110694),(1363,11363577184513824161817),(1364,9335160511064878760114),(1365,12544222866021097578525),(1366,14362320982),(1367,841868142865338988141386137620),(1368,12617996332616766767159),(1369,1400671166997774358),(1370,14362091606),(1371,12885696576),(1372,113260906021007),(1373,123709957996577),(1374,3514697),(1375,11474397264393022095380),(1377,810733700538114069),(1378,1044961022799618212),(1379,869298093920936096),(1380,99135643779503741924089881),(1382,8412616117598292582454),(1384,2353026940507877404979661744947236),(1385,11363577185613537116185),(1386,252559716987521837668862312452),(1387,125351372595241),(1388,3136194219649335025689),(1389,2531609),(1390,623969536944935862578318843929),(1391,2924873),(1392,16711491681),(1393,2695449),(1394,272378244514514778272773226518),(1395,2353017031244464389915278764572680),(1396,3579051186508106293273),(1398,756683907134595081),(1399,9335097462319832473764),(1400,6896593738639138200502571868241940),(1401,2029313002488157380616),(1402,16912449633),(1403,16913465464),(1404,65893393982529255817584773),(1405,8560320698774204244132),(1406,279796513545776008663348224020),(1407,8523404684932469547160),(1408,89464679944432381115809817),(1409,28412966877248818111520788),(1410,12214837302),(1411,12544348966810663952413),(1412,138555109081201),(1413,16644022392),(1414,1121523316177813670),(1415,12581147876616525348872),(1416,74959341208183481526050880),(1417,2810153),(1418,1835073),(1419,12544240880419607183380),(1420,11437512784544503373843),(1421,1116998822607650870),(1422,1319612968828518444),(1423,12654934849062871531528),(1425,93091568209844249846685716),(1426,10201571352),(1427,16912769137),(1428,6896583820305423996690734640431124),(1429,71938096822548198350643345),(1430,9076843046387409543207),(1432,524947029663407545651055624217),(1433,10201538584),(1434,963880278937100359),(1435,108203214796074646000910374),(1436,5030646720144626139966433471561894),(1437,99136086640974748669059080),(1438,41211057931422660685249863994376003623),(1439,125352446599209),(1442,12214345782),(1443,881489781753175892616410841156),(1444,10201079832),(1445,12080586804),(1448,9076870068535266418886),(1449,109959283810345),(1450,1130533264211607716),(1451,1139540463466348708),(1452,9298185943824139460677),(1453,711654505246302225),(1454,1117018059497611305),(1455,2352987320682783589940046306942996),(1456,16980082875),(1459,7822122094977765023765),(1460,93696104699460626541625351),(1461,869283249304879120),(1462,11437512780696078508057),(1464,1067448230181314708),(1466,116010960257179),(1469,106115019702326),(1470,1396146124343336982),(1471,8560329705974398263431),(1472,11363577191111095369757),(1474,10330559509787811454981),(1476,1697874653382606856),(1477,299617157098853675141968347144),(1478,107598678076773038438522948),(1479,17614096571487847391846150224063021060),(1481,1139514071965794452),(1482,1139516820744863892),(1483,881448370657337264750505599044),(1484,99135754491495030974652441),(1485,108312969494662),(1486,10330505466592283009044),(1487,74357461157846294518423702),(1489,11437373172956055117849),(1490,767558489697981452630001631241),(1491,15680200863405396246536),(1492,257506036793989633953746812936),(1493,65893578449967793822720146),(1494,13134604256868827963460),(1495,93696104699460626340372505),(1496,886400735277397600362400391175),(1498,9076870068535266394151),(1499,89464348038150891455676424),(1500,9335183041156771053688),(1501,2031713),(1502,9076870068535266394247),(1503,2941239),(1504,18740379517029239962648584),(1505,8032705744873831698109764559454240),(1506,609136625549340423124380074134),(1507,14227873876),(1508,16912351329),(1509,2064481),(1510,1482849),(1511,119860593524848),(1512,5132058759699407531524040141357188),(1513,609136625549358428175966994566),(1514,105565330874422),(1515,1616826354777767958),(1516,16040730798),(1517,981886983952621719),(1518,4219246330294769081509776649846929),(1520,123156577525800),(1521,756671264898752552),(1522,1121526065091354820),(1523,12618036868861838139414),(1524,9187519006128649724039),(1525,1121527164602982497),(1526,2393596711475411674350242536931350),(1527,16980476083),(1528,35062317171089103640510484),(1529,99136086640974748669124625),(1530,93696104915640006664953897),(1531,1008926177124515953),(1532,10330559516384411435016),(1533,9224480049372071608498),(1534,126035128912332053132492850),(1535,10330415389101976133654),(1536,123709957603409),(1537,1950072384023330824),(1538,12581201908815595192340),(1539,130875555151731544973287449),(1541,68009715161149554038136982),(1542,255046176679714799211879014417),(1543,93091568137790504300855325),(1544,1873563973359403112),(1545,139104060186781),(1546,139104999710877),(1547,76473007658793236243456148),(1549,16711491651),(1551,15827545123067422515222),(1552,2474746160557239841457292339200020),(1553,15975272215088604815391),(1554,15237433991081509568537),(1555,609136625549358441920936198312),(1556,574473397570472581674774593668),(1557,68010268576990810476822670),(1558,1396168114978471958),(1559,126039777491838627939500082),(1560,10330505461644010897425),(1561,11363757332347545362452),(1562,1139548704904274066),(1563,13872496543863465910313),(1564,1126035161941164083),(1565,9335178488075764588690),(1566,139104999710893),(1567,1032478869355459468289500438581),(1568,11363716799950899027988),(1569,8301904127413720400020),(1570,954875284611965077),(1571,1693419988130267191),(1573,1693419988264484949),(1574,1044962122512498852),(1575,1139534415481462938),(1576,287227781813447340498492997652),(1579,138555109671032),(1580,58035154496824818998247447),(1581,84628017489329076144701465),(1582,71335183677961894102401192),(1583,16040706225),(1584,119687567270473414545522717),(1585,1121520016099434630),(1586,1139514621720789020),(1587,10884056418588134064165),(1589,126451958227017),(1590,1693419988264484917),(1591,846844682976075229385384714262),(1592,15237433991081979469849),(1593,102762089250996398223433765),(1595,2793783),(1596,2150190453584401461496005454520324),(1598,1472713363241877508),(1599,299617157098853675141968347156),(1600,13208377720165559361609),(1601,89767096033440752204529702),(1602,15384967400829514850329),(1603,9335097462319832539309),(1604,206716307144808),(1605,10921215642752396894216),(1606,10330361346455935025169),(1607,1067469673342738564),(1608,93998336402091954316001318),(1609,19608344260406572030354224055228612633),(1610,102763306875734995457712201),(1611,10330568541175852195848),(1612,9076798001593970114583),(1613,10330307299411780313096),(1614,262472003526792244403747471364),(1615,1076477972109123718),(1616,4990047236500344315685013342699654),(1618,123314344738327250707513410),(1619,99135754491495030840434713),(1620,93091568137792153970974745),(1621,15089828501747556081668),(1622,614086269754220194847312248977),(1623,1328620168083259436),(1624,262474118076930293647676858374),(1625,14462706746241732370438),(1627,51177630859696522518938014278855327750),(1628,10330568516986596392967),(1632,67963718160773255194799747774682382340),(1641,89464347790445215033270289),(1642,10330361342607443001351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612937,get4 s2612937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e44380df1271 0x250206ac40109cd 0x21da070c89101be 0x39e561886d01c6) (w 0x21c206ac11501a9 0x4b2088c4b112c6 0x1a0c3368077021a 0x4860838bfe80ef)) (q (w 0x230a09fc14704b9 0x23020adc1af037a 0x2e440e415d836e 0xeac1d4825c8173) (w 0x2ac191894682c3 0x24ac18b892c8157 0x4344c640ab8156 0x6400a801a82cb))) (q (q (w 0x9cc363401b801e 0x6960a282788347 0x120d3c02d0671 0xe7c12e4005802a) (w 0x76614382088363 0x88e000873b0e09 0x1da0aec15d12a5 0x1e343998a3f141a)) (q (w 0x20c44148827105e 0x1d203bc0010d02 0x131406580e7049a 0x2ca03ac8771272) (w 0x7a411c808f0942 0x1b341cc80b88167 0x2ca05cc2ff0602 0x2e416182f30476)))) (q (q (q (w 0x1d4422780150142 0x10c38186f9087e 0xc8c17a892f0fd2 0x2861c581888087) (w 0x97416180a305fe 0x22c09482f3001e 0x10c00481ed011a 0x5bc0a38149028a)) (q (w 0x228c632815b02ea 0x32c06c80d101ba 0x25ac47289791186 0xc8c086811100ee) (w 0x19b425884db1056 0x156c2a280010d06 0x24bc41385570aa6 0x1a04418878d05ea))) (q (q (w 0x251403a80768087 0x24bc021892d10ee 0x151436980ab05ea 0x1b74111869d09b6) (w 0x1d619182228087 0x21ec03bc1650155 0x1d6021822300ea 0x10c03a807710ed)) (q (w 0x4640d240438446 0x1de1d181b080eb 0x10e000873b0085 0xf7426880210851) (w 0x1d60d980748117 0x1c0a046c3dd171d 0x22a055c0d101ba 0x20bc55e8829147e))))) (q (q (q (q (w 0x10e36f80428117 0xc72059c0df1121 0x234205cc7050dbe 0xc5c07d41118db6) (w 0x2e600080b9048a 0x39c08cc24d0235 0x25aa094c4c50196 0xcbc4b24145865e)) (q (w 0x223a0a2c1450a22 0x15942af817d08d6 0x22540948c130702 0x221c437887b01ce) (w 0x10fa094c0cb028a 0x22c213870308a6 0x22e4178abd011a 0x115c01685850971))) (q (q (w 0x24920a2c4d105d2 0x136c04581450252 0x12c16e80010d3a 0x28fc38782f5125e) (w 0x1b6c36986df10fe 0x1ef42ab85530dba 0x90c41484b10d92 0x1b2c17f84df1746)) (q (w 0x20c43c68683058a 0x10c33680b9188e 0x516288891c8117 0x23409489170e0a) (w 0x2e8c04584cb099e 0x154c2ab86cb0486 0x4341869d09b6 0x24bc258804b05ba)))) (q (q (q (w 0x21fc4148a3f05ea 0x19b462388310f1a 0x1b4c36f80b90086 0xcbc07d40438dba) (w 0x1b6c0008891124a 0x10e05c804302ca 0x248c36f832312e1 0x10c49f80010086)) (q (w 0x311c1d988268097 0xdb43e8408b858a 0x15ba05ccb070a7e 0x12c0458959062e) (w 0x1a0c00080431246 0x16f2000c4b10cda 0x16e2021c5f51942 0x364449404b8c1a))) (q (q (w 0x364437408b916e 0x115c3b04129912e 0x56e0f58aee8293 0x21c2018ca0d0061) (w 0x129c41b41658fb6 0xa4c50e417d8942 0x21a20d2c4b109a2 0x28e443841b1857a)) (q (w 0x7a62b288368367 0x15da0f5c3e10ec1 0x2a7c09641ed88ca 0x1e1c3c58a3f0e62) (w 0x8a61e58cb28447 0xfd211cc61f04b9 0x16ec448423b952e 0x1f345068a6910e2)))))) (q (q (q (q (q (w 0x12c41ed83ff09a2 0x19dc52f424b8cee 0x98636b8952849b 0x1f82134c78705fd) (w 0xf4647426d9806 0x10a13cc59f0b3a 0x19dc5a3428180a2 0x1cac509863e8517)) (q (w 0x3542008b1e8547 0x155c04642a98d22 0xb2e1fa84208587 0x2b9217bc7b70855) (w 0x1b8c4bb4311880e 0xc8c18ec9fb0627 0x1aec2c5433d8002 0xcf6195833c868b))) (q (q (w 0xd764ed86d513ad 0x250a1b1c6e31281 0xd8c49680010662 0x28fc16f433d867a) (w 0x12c448485bf0fb6 0xb7e2bd83db0cf6 0x139c2ab80490f45 0x1cb43ed81351406)) (q (w 0x19409a436f8962 0x280c6608ca4873b 0x13821d4c4b106de 0x32ac21f43b787f2) (w 0x1cc43ea812c8797 0x4b63bc8781141a 0x4ca1f3c10d1416 0x11c2da443995b6)))) (q (q (q (w 0xc02154c4010552 0x235c3d9440183f6 0x2e8a227c62907fe 0x161426844518f1a) (w 0x116e58689d088b3 0xc3222ec67b18a1 0x874517445f8756 0x13260c888688973)) (q (w 0x2572228c6cb08a1 0x457b451d862e 0x1f5c0bd8c228a67 0x12c42678a330e0e) (w 0x5ee08380df0cf6 0x4b22b7c6cb1745 0x12c4505845d07b6 0xb1434880df0cf6))) (q (q (w 0x2b6c50545bb821a 0x1b6436a89748b7f 0x37c33d83e68c17 0x186e37189fc87cf) (w 0x1aee305868192f2 0x1aea021c6930085 0x2c92299c5330662 0x14c426746bb8666)) (q (w 0x1c1629681788d9f 0x2e0426881eb099d 0x7ae33d8a59147e 0x133c273802d012d) (w 0x2a7c5c082e909a2 0x1e1c3c58a59147e 0xb1433d84b105fe 0x25e4268a02805b))))) (q (q (q (q (w 0x4d20f2cb1d03c9 0x42c39687db0152 0x125403583ca8153 0x1f4c3db84270852) (w 0x40c258808d09a2 0xe440f582688797 0xb1425885570aa6 0x9a60008a7083d7)) (q (w 0x16d2213c0010972 0x1702203c207080e 0x1b844fd470d8832 0x154c1c8802c8e27) (w 0x12340c4402d8d22 0x1c761ad81748e2b 0x64a38fc2b508ed 0x5220c9c6890ab6))) (q (q (w 0xb8a2aac5550ab2 0x296451f887d034e 0xfa40a086c0834f 0x19ec0d341418c3a) (w 0x1f843878a0a834f 0x2c0c50180970762 0x434162869101be 0x156618b89768763)) (q (w 0x3052390c00104d2 0xda450547238d66 0x11cc52c8a890e4b 0x285c383872d08ae) (w 0x65c62d81a50b66 0x20dc28d8723116e 0x146443484a3093e 0x136c2628cad0aee)))) (q (q (q (w 0x4ac4c9867b0962 0x6dc2a2810d01be 0x13240d2451b93b2 0x55c0de8555195a) (w 0x4ac4c984db098a 0x1da20d2c54513b2 0xe4c1cb8a590e4a 0x14f450b872d11ce)) (q (w 0x69445b818f17fe 0x19ec28d88d302f6 0x43406f89930d72 0x696132824682f7) (w 0x2b4c143815f0682 0x1e3438783011416 0x280c51980970fc2 0xb14086817b1606))) (q (q (w 0x136c390895d141e 0x37c29986b90cf6 0x9a44bb833d084e 0x66c383415f8002) (w 0x6c41e142478a6e 0x25c0c6819f0716 0x22dc1c0854d1606 0x283c162810d048e)) (q (w 0x25dc0af831712ba 0x136c21380df04d2 0xcf433d80010962 0x7ac016415f8a66) (w 0x22420d8c10d005b 0xcf406f81eb866a 0x12543b0426982be 0x9a637182688727))))))) (q (q (q (q (q (q (w 0x256a1cbc1eb02bd 0x1c0c2864427863e 0x30841ee83db092b 0xec2264c67b08ba) (w 0xcf41cb84270362 0x306c13486890d72 0x6c6372853302be 0x10ec35983890d89)) (q (w 0xa6c02d801504b2 0x16e402184150c1a 0x187c30e8233161a 0x13441ea8be50b3e) (w 0x17d434984b109b6 0x1b8c0d842698afe 0x1a94502828a8363 0x12c448482df0fb6))) (q (q (w 0xa2e2bd83db0d1a 0x12e216fc4d505cd 0x15c451943978d3a 0x19ec25cc54d1606) (w 0x1f8228dc69101be 0x1a4425884e5180e 0x251c34884b88a67 0x1a7418f833118b2)) (q (w 0x12e606f867b043a 0x284c50680850751 0x1de452c83e107c6 0x19ec2588a0b08ba) (w 0x154c162869101be 0x19740ea8af08aab 0x1f6c3628ad3147e 0x24244b68a41025a)))) (q (q (q (w 0x4ac33d84b10496 0x16ec1ad869101be 0x87462c850f12ca 0x258425c896b0d3a) (w 0xcc418f8947072e 0x319c104424b867a 0xc0456983950732 0x1f5c3c6870f1746)) (q (w 0x16041ed8aaf0552 0xb1434880df0962 0x1c1e4b089650b76 0x2a5c021800907e9) (w 0x2de0ea81fb016e 0x15fc390cad30602 0x1c1c4b6812d0446 0x143c125896f0bea))) (q (q (w 0x37c33d84db098a 0x25841cb84b912d6 0x1a4434e821d18b2 0xcc418f8947058a) (w 0x29a4131424b867a 0x203c3bc83e3067b 0x7742bd828505d2 0x3321cbc2c50cf6)) (q (w 0x2a8427240cd83b6 0x101e08a84068973 0x138216fc67b05bd 0x284c5068a690696) (w 0xf6c52e434b8d12 0x2a422fac67b03ba 0x1de43568a0d02f2 0x12c4173845d0992))))) (q (q (q (q (w 0x1342264c6890cf6 0x1f5454884cf0e0a 0x12c43bc8781141a 0x1e3401380cc8d5b) (w 0x1382013c7d70f9a 0x1abc0bc8657153e 0x133c26883710a5a 0x14343c880271556)) (q (w 0x9940ed87030ef6 0x45426486ad05d2 0x1534344867b021e 0xdc625882c50bea) (w 0x1c3c17381a505d1 0x14dc1ca83990fc2 0xdc451980971406 0x153416286890cf6))) (q (q (w 0x76c24a802686e3 0x1f5c38782e705d2 0x293428a4027858a 0x143634e83330993) (w 0x16e2296c29108ed 0x223c563862d0d46 0x1acc35a846b04ba 0x1b145b881750cba)) (q (w 0x293406981bd1826 0xb7406580e70702 0xccc445869310e6 0x7ec1fc85b48d5b) (w 0x223a382c5b90b6e 0x187c30e825d0c5a 0x1b1436386b30d6a 0x17b42bf870510e6)))) (q (q (q (w 0x222c34985f51112 0x2c32383c4b1058a 0xb9c14b87790062 0x1c14383835b08e2) (w 0x1a4c43986890cf6 0x17d4444857f0bda 0xc644584b1058a 0x120c383c47b0aed)) (q (w 0x245e98c630e4b 0x166c2cf861f03ea 0x9c01584d107aa 0xc40878113022a) (w 0x222444385ed0afe 0x143435685f506e2 0x1ae4258888b0d26 0x19ec16e81cb0496))) (q (q (w 0x28bc16282f50d12 0xb92015c3330d3a 0x2fd41ca80cd010e 0xb143c6875f0e1e) (w 0x21e34e84c88063 0x20342d886291121 0x3943bd87910062 0x19ec0e586b901c6)) (q (w 0x16d408784070d12 0x12c41ff8203058a 0xb96351859e8063 0x7541ea86c50cba) (w 0xb9c17484d106b6 0x1ff447188890062 0xffc1a587790f9a 0x28bc199802b010e)))))) (q (q (q (q (q (w 0xb1433d869d0962 0x2adc289896a8057 0x21e2015c02b10f6 0xc601583330636) (w 0xc443d8321128d 0x1d7c19e402b8056 0x7742c688050ffa 0x1382018c2c50af6)) (q (w 0xc9c43b40878fc2 0x24b219ec02b0666 0xac19e887b065a 0xcf664f8bd28057) (w 0x18c420c82971619 0x2c0c2b88bf086e3 0x37c33d854d021a 0x41c0ca88a48993))) (q (q (w 0x2504264895a8a1b 0x11da2b8c02b0993 0x1ab61e182b7856e 0xc9c18d86e10ae1) (w 0x132637084c88ae3 0x134410f8585123d 0x1c3c51f813515a6 0x1f6c54f86570e66)) (q (w 0x280c25c86a50fc2 0x12c408682c50a66 0x13222c2c0df0cf6 0xf0a264c3270636) (w 0x67c64647278576 0x17d43298a60833f 0x2b344a681dd0e53 0x12c42c2873992aa)))) (q (q (q (w 0x134239dc0df0cf6 0x29643ea836f07c2 0x2b4a39ecad30f02 0x1e1c1118a5903ba) (w 0x19ec0868ba30e7f 0x17d439e474181be 0x19ec34484b103ba 0x17d6162810d01be)) (q (w 0x75c395876b04cd 0x4b40398ad3026a 0xe642fa89a10446 0x4341628741072a) (w 0x37c33d86890962 0x19ec25887390aa6 0x32ba39cc92f01be 0xe541cc820903c2))) (q (q (w 0x1c3c5d1830115a6 0x134415487d70f1a 0x19ec34484b107b6 0xaa6162810d01be) (w 0x161439d850f12a5 0xd6c29683c28e7b 0xf9c382838b031a 0x43416287411606)) (q (w 0x1a2425888f712a6 0x4d2296c92f01be 0x1f845698733043e 0xb14501812d0972) (w 0x37c33d84b1021a 0x1d161368a028e87 0x1d1e1fc81fb1619 0x283425284e1045a))))) (q (q (q (q (w 0xa923a4c7790efe 0x1d2e10582310ea6 0xa943a6c6270c79 0x1b1c41c85b70c22) (w 0x13841ee83f9083e 0x28fc506881b09a2 0x1d2c3ac87570ebe 0x2a9c17182c706b6)) (q (w 0x168c33d84b10e92 0x42c2c087430afe 0x37c03987450206 0x2f4c50683b68e93) (w 0xfd426880090f9a 0x7542cf8a9707aa 0x1d0c4a6895b0e92 0x16042bf852d0a1e))) (q (q (w 0x1a2425884c50e7a 0xede49780df0cf6 0x143c4a985f5139d 0x14b62a9892f0e72) (w 0x7ec0ea8afb1619 0x88c096830115a6 0x143c4a9810d058a 0x160449780df0cf6)) (q (w 0x99c395473d8afe 0x75c10f876b026a 0xe541cc830115a6 0xb143a08223025a) (w 0x19ec34484b1021a 0xa5c5ec426781be 0xfe42bb8b0d0b6e 0x4d43958a0d09ce)))) (q (q (q (w 0x15fc06f86890962 0x42c26f83ca8e83 0x256c0ae80730e82 0x1cf428b8267129a) (w 0x155c2a9852d0b02 0x13141db85450ab6 0x19ec344812b09b6 0x57649785a301be)) (q (w 0x17cc2f687390e75 0x5762d1868902ba 0x11c1cc82290cad 0x25c2c086a5153e) (w 0x14cc50187450972 0x19ec34484b10b0a 0x8a6162810d01be 0xe541cc826503c9))) (q (q (w 0x1d045d18ad300d6 0x247c111812d0bda 0x143c48b85bb0552 0x15142ad88bd036e) (w 0x2474487810d0452 0x37c33d868902ba 0x1ca20aec92f0b46 0x79633d81dd07b6)) (q (w 0x1d0a0aec31b02b9 0x27441cb826784ce 0x24bc06f868912a6 0x2a9c16382a48553) (w 0xede3af870f0462 0xf2e06f83970be9 0x14b60ae850f0551 0x7944a683971345)))))))) (q (q (q (q (q (q (q (w 0x99e34482668caf 0x7fa136c26d1211 0x75c2d88a2d1952 0xedc40488410c52) (w 0x1f7454f895b0e1e 0x20e434484e10fc2 0x19ec1ff8ae707ba 0x1cc13681030216)) (q (w 0x37c4978267129a 0x154c04647298962 0x40c57387290aae 0xffc039826d0216) (w 0x99c4ab8729929a 0x19ec258852d0cae 0x14b6497815d01be 0x213c35a838b0e4d))) (q (q (w 0x1bc362818d1746 0x9b42d9835b0446 0x245c1ff85bb0516 0x2474487810d0a1e) (w 0x24bc296892111b2 0x37c33d86890962 0x156c3a2415d82ba 0x232296c689020e)) (q (w 0xc6c0ae45b3878a 0x16ee193893882bb 0x1c232bc15d0a1e 0xf0a038c0cb064e) (w 0x2b1c2dc82910536 0x304c35a861f04ba 0x2b0c1c086c5037a 0x17b42bf832711ba)))) (q (q (q (w 0x25ec594407180e2 0x24ac499810d00e6 0x1c9e19386770b02 0x16402a80a105f5) (w 0xfe45868bd303f6 0x6dc5098a0d09ce 0x4d445f85450e56 0x17b42bf852d0e8a)) (q (w 0x24cc49d810d00e6 0xc9c34484b11256 0x250202ac0710e4e 0x24f44958933057e) (w 0x16ec02a8059864e 0x2432038c15d0cae 0x57403880a1864e 0xac12585710636))) (q (q (w 0x16142a983ca80e3 0xb8a0aec68904ce 0x1634402870f09aa 0x7742bd86c10c22) (w 0x24bc0ae895712aa 0x22920aec0df0cf6 0x1a24083855b031e 0x19ec25887288797)) (q (w 0x143c497826701be 0x5742c0826712ae 0x24bc34986590552 0xac2b880710d2a) (w 0x13542aa415d8496 0x434299857b0516 0xa2c26a83e68517 0x92c0ae890f1242))))) (q (q (q (q (w 0x1a4c32c86890056 0x5760388695125e 0xa2e2ad839b012d 0x1a4c2dd850f00b1) (w 0x15c4038802b0d2a 0x92c0ae80a102ba 0x1c3c400882080b3 0x1432038c7d70fa6)) (q (w 0x171c41a40a18a9e 0x42c3eb870f02bb 0xc9c18d892a8553 0xb1439f830089ab) (w 0x2082286c10d0cf6 0x1b1c3878a050c22 0x12c427287e10fb6 0x16455b454f8d12))) (q (q (w 0x4b40318cb68aab 0x15c606f867b0e8a 0xd6c3f0870f05c5 0x774344854f1406) (w 0xb8c0e188208b0b 0x195e28789648b77 0x37c48884b103ca 0x15544b5824b0056)) (q (w 0x1cc32b472780b2 0x2a9a394c6890e8a 0xf540bc87cf0592 0x17b42bf84d109ce) (w 0x1cac4b78a3f141a 0x154c09a826d0e5a 0x2584258812d0e52 0x25b434480df0cf6)))) (q (q (q (w 0x159438a473980e6 0x2fa458683710612 0x25bc2f6857f0b6e 0x13840c683f907fe) (w 0x1f343998a0d0272 0x143c4b284db0fae 0x15fc3e787488e2b 0x13441ea89750bda)) (q (w 0x3f429688c30e2a 0x143c4b280730e72 0x25844888267128e 0x25ac344872712da) (w 0x37c02c824b0aaa 0x1cee258867b0056 0x194c0ff834105cd 0x75c2d585b1145a))) (q (q (w 0x1c3c1db88091082 0x13843f087dd153e 0x1cec4b7862907fe 0x1c5426883dd1072) (w 0x1a2433d84b112ea 0x3f44b08267128e 0x230c39c81030216 0x143c4b280730a5a)) (q (w 0x15544b5872712da 0xac06f824b1222 0x23457341ff80b2 0x7fc2ab855309be) (w 0x1cc39c810b0206 0x12c4393850f12ca 0x37c33d89611222 0x15544b5824b0056)))))) (q (q (q (q (q (w 0x6bc57c41ff80b2 0x1b1c13b88ed03f2 0x8b45898870835f 0x16e42db81fb07f2) (w 0x1cc15f896f0c5a 0x165c30e896512e6 0xc544a381af0a1e 0x1ad40ea827704ba)) (q (w 0x29545c986c70cba 0x92c48884b112d6 0x3194065897511ca 0xac06c88a30d56) (w 0x1b8402c81ff125a 0x25ea0d7c05912ea 0x143c4b28aaf00e6 0x2144a341f98962))) (q (q (w 0xc541eb81790132 0x28fc50684d109ce 0x1cc09a872d0e56 0x1604287822312ca) (w 0x25ac394855303f2 0x1a244b084b1156e 0x251c2008b0c810b 0x2834273831507f2)) (q (w 0x9b4395896f1426 0x143c4b28073026a 0x19dc4b686e112d6 0x12c40d780850c8a) (w 0x25d412589110056 0x1a2402c81ff125a 0x7fc496802b0f3e 0x37c286408580b2)))) (q (q (q (w 0x25d415f86568133 0x25bc4a3855512d6 0x244404286930d2a 0xae125802b00b2) (w 0x1664ee83db0499 0x2234086831b12b1 0x2e9456940858666 0x1cac3bc8787026a)) (q (w 0x256416283b30f7a 0x1824198831b1246 0x12c406f867b0c0e 0x24fc3448333111a) (w 0x2164b88085064e 0x19ec61f402b8056 0x7e62e88890835f 0xba20ffc3331499))) (q (q (w 0x99c114424b819a 0x7fe26481fe8453 0x9364b285e912e9 0x13420ffc1ff156d) (w 0x1c3c51f8ad30b0e 0x43450187e10fb6 0xafe06f867b0962 0x22421d9c5d112e9)) (q (w 0x1a7428a8a2f0bd2 0xafc2a985f48993 0x143c4a6450d8d12 0x178c286855592a6) (w 0x108c4384587925e 0x1f343998a0d026a 0xf6c26885ab8fae 0x243c287810d122e))))) (q (q (q (q (w 0x12c406f8587123a 0x143c02a45878cee 0x15649c890d127a 0x143c4a685e912b5) (w 0x161c497826712a6 0x2c34148860c8beb 0xe2c0fd81b70786 0xd6c5d18301117a)) (q (w 0x15fc11187050ab6 0xb14086822907ce 0x2474490890f123e 0x19ec06f85870bea) (w 0xc9c25884c900aa 0xc6c49783330662 0x1a2401585c303fe 0x14542eb8a2e80ab))) (q (q (w 0x247428789168453 0x24ca264c5cb0b92 0x99c2c3c9390a1e 0x17d649785d70aaa) (w 0x1f6c35285a5035d 0x4b448482df0602 0xb1408689170446 0x243c287867b01be)) (q (w 0x13242fa891d121a 0x12c434480550452 0x24bc19883270d3a 0x15601581ff0636) (w 0x264096822115a5 0x37c33d8691021a 0x37c2d58aae8133 0xc7c496894718b2)))) (q (q (q (w 0x16042f189110656 0x8864b2869d0962 0x1314111812d0e41 0x37c33d857f09b6) (w 0x251c62c8691058a 0x2444195831f125a 0x25b44b0869d049a 0x143c289887b0442)) (q (w 0xac0ff85c312d6 0x173c4ba422180aa 0x143c4b2822112de 0xac0ff805512d6) (w 0x1a4c199888a80ab 0xccc0fc8a2e83ff 0x15401581ff0d3a 0x24f4286892083f3))) (q (q (w 0xac4ab83270662 0x15434a892f0d26 0xcc449241ff83f2 0xac0ff85cb0b8a) (w 0x24f4133892083ff 0x1a4c4ab83270662 0x256a110c695125e 0x2644a042298d2a)) (q (w 0x1a5449785d10452 0x592114c3270442 0x1b342d385a5035e 0x14cc1118ba30602) (w 0x43433d80df058a 0xcc4114890f121a 0x19f432c84b1064e 0x7fc1108695125e))))))) (q (q (q (q (q (q (w 0x59602a802b03f2 0x28ba0fcc27303e9 0x1a4c4b7869d0766 0x7fe02a81650056) (w 0x24b4287851b12d5 0x172c4b289110656 0x1a4c4b7802b0b92 0x5944a381ff021a)) (q (w 0xb7a110c0550d2a 0x19ec06f82c5025a 0xecc488832b125a 0x19f432c802b0442) (w 0x434349896f125e 0x1a540b2894703fe 0x1c4a015c08500aa 0x428a80558002))) (q (q (w 0x38c48288b6810b 0x6fc04281e50196 0x249c258805513b2 0x224c192894302be) (w 0x152042c5810002 0xac04240558056 0x596089828a810b 0x4ec09e80750351)) (q (w 0x20dc1e1828f0aca 0x1acc35a83a104ba 0x304c362861d0c3e 0x1d60df89070702) (w 0x1a9452b8329035d 0xe6438786c50b8e 0x25c3f087db072a 0x38c16284b109ca)))) (q (q (q (w 0x62414783c28353 0x1ad409d83a104ba 0x151436386c50c3e 0x2ee209dc1bf0352) (w 0x1b1c362846d0c3a 0x133c2688531011a 0x4ec08a810f004e 0x38c33d89070962)) (q (w 0x5944698075116e 0x257426d8a0f058a 0xc944a189e30632 0xbfc3658a02804f) (w 0x2342ab8ab08277 0x14c409d810f02f2 0x28343ea80d5099e 0xb9c3bc87811426))) (q (q (w 0x38c013835b08ba 0x234c28a8075116e 0x278c02a89d902ca 0x249c0e584b1010a) (w 0x19ec26d8a0f02be 0x25741928943058a 0xac00088930632 0x1561628164804f)) (q (w 0xac38940858d22 0x166c170859e811b 0xc6402a895c81ab 0x23428a40558d12) (w 0x4ee2f489fa811b 0x9c046802b145e 0xfb40f9859e8353 0x7fe23883c2837f))))) (q (q (q (q (w 0x6a2110c71f0785 0x2cfc32542299666 0x9ce28889d6849b 0x51613985e70289) (w 0x512139cb53122d 0x6a413982290dba 0x179c45a4145804e 0xcbc0a2428b913a)) (q (w 0x179c4f441458452 0x21ca16fc9210453 0xcbc44842e1865e 0xece19189408653) (w 0x1794194c3291249 0x6a401381450bd6 0x5162f389ee804f 0x22340a2832f1245))) (q (q (w 0x9c01589f30002 0x6a60a28922804f 0xca2197c5d113f5 0x23400085d50b9a) (w 0xe54125408d804e 0x1e3445b8bf501c6 0x16c44ec880d00ea 0x27cc34686290dc2)) (q (w 0x101c02a88d30cf6 0xb1410185b5021e 0x1ff447189e30ef2 0xffc18c895d0696) (w 0x28bc4fd85d70962 0x224c04680270396 0xc944a140558056 0x156015889300aa)))) (q (q (q (w 0x23402a85d30001 0x2844694027804e 0x1560de81ad13b2 0xbe41db8a45010d) (w 0x27d441c87eb00da 0x51c08581031956 0x15dc2a2856b0a9e 0x11ac25183e302e2)) (q (w 0x133c2688441088a 0x184413880710c46 0x55c37089d91826 0x27cc35c84b109b6) (w 0x37c33d89a91326 0x7742c089fb0d12 0x1b40cb8ba880e3 0x2814533882080eb))) (q (q (w 0x5fc2bb408794b2 0xd6455281fb061a 0x27d425486b505aa 0x1b844ec807510d2) (w 0x1c445b83cb11a6 0x26a415083bb0782 0x27ac10e833b0d32 0x21c3ac81dd13f6)) (q (w 0x1c609582dd01be 0x37c083855b0a9d 0x2363708a3480eb 0x1d446983a50786) (w 0x87416e833b00e2 0xac4fd80270256 0x1d614881c480e3 0xcec48380a188ee)))))) (q (q (q (q (q (w 0x17bc095821d05ba 0x22dc1e5808c821f 0x23634480df00aa 0xc240a3c04b0b79) (w 0x2340bfc3c30746 0x278c2f7857f021e 0x1a644d489fb00e2 0x4ac10e82dd0676)) (q (w 0x1c601589eb004e 0x21a43eb8733033d 0x234c51a81b51556 0x12c402a88b70796) (w 0x5fa02ac68901be 0x27ec5ae857f021e 0x26a403885c300aa 0x87416e833b0d32))) (q (q (w 0xac4f580270256 0x27cc2a6817a80e3 0xe2c110408d8d12 0x43e5818097031a) (w 0x257408682c5011a 0x1a2406f8907062e 0x1c449380270056 0x1b844ec40718056)) (q (w 0x5fe06588ec82f7 0x5ea0cfc12b0116 0x5ee095808b037a 0x1e8a0cfc9fb033e) (w 0x8bc1f081b58402 0x283425284d110e2 0x1cb4395872f147e 0x1d1409a85570aa6)))) (q (q (q (w 0x1ab4150886900da 0x264c4f984b10786 0x19dc0868689120e 0x2c0c2a68b108397) (w 0x25fc2c642f9831a 0x1f843fe86530f1a 0x280c3a28c71012e 0x26542a385770a8a)) (q (w 0x184447680ef01d2 0x257408686ab1826 0x25e33b8581061e 0x21a436384a91295) (w 0x2c0c3a2819700c2 0x21a2194c10d0d12 0xede095806d195a 0xbec438853d0369))) (q (q (w 0x28fc5098a0d099e 0xedc09a872d0e56 0xca42a285570aa6 0x22dc1e588d30742) (w 0xeec37089d9012e 0x27ec17c81cb0716 0x13142c08677033e 0x264c4f984b109b6)) (q (w 0x43434489a9120e 0x1c44a1830f12ba 0x23a04bc0270056 0x1ad430e81750576) (w 0x241c1e18a551826 0x5ec095808b0196 0x67e0088bd282f7 0x1ad42b58155081a))))) (q (q (q (q (w 0x295408c8c430cb2 0x5ec1d086e113b2 0x1314065808b0d56 0xc3c10e812b09b6) (w 0x15fc643890713f6 0x103407b417b8bde 0x11dc41b8ac70522 0x241c3558c130c3a)) (q (w 0xadc43440f78bde 0x22dc4838b03032e 0x1acc24f8836836b 0x293c0a085770397) (w 0x276407b81b50a8a 0xc3c4ae83c30dc2 0x15fc0df817b13f6 0x1f3419c40f78bde))) (q (q (w 0x1914166806900c6 0x156c0b2852d18e2 0x3dc1c583a111a6 0x6fc643817b05f2) (w 0x12c44f185ef0afe 0x26a44838993004e 0xac187895d0d12 0x25c5ae89fa81ef)) (q (w 0x250c4f580f70b02 0x249a04bc02b00e2 0x1c44a180970646 0x111416b40718056) (w 0x170414e88570302 0x198433284e107f2 0x3f421f830d0aae 0x14f41f1836f1956)))) (q (q (q (w 0x1f5426784d10a62 0x1de43c08a59141a 0x12c44f181dd05c6 0x1a2433d899313e6) (w 0x1a6445b83cb11a6 0x300a04bc9eb042a 0x139c2a287e1076e 0x12c426d84c50ae2)) (q (w 0xb5a07bc99313e6 0xc340c481810abe 0x1b844ec80f701fa 0x16f44fd829d07f2) (w 0x16042f7857f038a 0x234c344827f1286 0x1a6445b8ac30796 0x26a419d8097042a))) (q (q (w 0x250c238835b13d6 0xf2c46983a1043a 0xdf41c088b71586 0x154483837f0256) (w 0xac038837d1286 0xafc1f34097804e 0x264c18b895d011a 0x249c07bc9f302be)) (q (w 0xdf44a18689012e 0xac013807106b6 0x1dc4fa83c280e3 0x1b1c362861f0d6a) (w 0x153c3a289e300da 0x25e4a180df120e 0x41c46983a50a85 0x1a34483809701fa))))))))) (q (q (q (q (q (q (q (q (w 0x8744a1833b00aa 0x25e01580270256 0x1b41fc843710d1 0xf5409a84e700c2) (w 0x21c530872d0fb6 0x17f44f1857b03ba 0x87434685a30962 0x21e4a180df0cf6)) (q (w 0x1b142bb861d0395 0x21e19780870d8e 0xe9404380fd0a85 0x15342ad89d911a6) (w 0x15419d80970a8a 0x4ac197821d120e 0x21e013802b1286 0x20242d6862913f5))) (q (q (w 0x2f9c25c87dd0ca6 0x434346802b0962 0x22a04bc203004e 0x59626280cb0232) (w 0x21a44fd82b11819 0x4ac26d84c5195a 0x5ee2a689d90a8a 0x19143208c910601)) (q (w 0x6041118c2c8303 0x5940bd89fb0c52 0x15342ad89d9146a 0x43410180970a8a) (w 0x27cc013812b09b6 0xac197868d1326 0x21e043802b1636 0x1f6c2d28c2f0d89)))) (q (q (q (w 0x4341628be70972 0x147433d868d0962 0x9c01589f302be 0x25c046851c812f) (w 0x250a046c02b004e 0x249c04680978646 0xac4d4802b010e 0xaa4555408780e2)) (q (w 0x23633d84b1048e 0x10120afc5850ae1 0x1e0450687d50d9e 0xb8c1f183e10ef2) (w 0x12c42bd81dd14c2 0x2f720b2c67b0d1a 0x2d5c434861d0952 0x2e141ea81f5032e))) (q (q (w 0x1f5419c84d1003a 0x69c396815d0f02 0x40c1de816513c6 0x26a4258815f0216) (w 0x87433d837f0d1a 0x11c413f808d13b2 0x264c1ad8943120e 0x2b0c1e588d313e6)) (q (w 0x57e1be8381116e 0x185c16486af1841 0x296450688010752 0xf8c1f087790efe) (w 0x15ec0ee8a6105c6 0x59633d868d0962 0x4b40ae82050621 0x19ec34684b102ca))))) (q (q (q (q (w 0x1cc464d412d8c52 0x26c3c083b710d2 0x3f4085818902ba 0x155c2a989fb025a) (w 0x234c1d0815f0a8a 0x136c26280550796 0x2764197867b06fe 0x241c238827f011a)) (q (w 0xe0456188b71286 0x27cc4c9835b06fa 0xac0388087004e 0x9c1ad80f680ab) (w 0x249c015837d1286 0x21c038868d00aa 0xb2419c40558056 0x1c3c51f8aa70eea))) (q (q (w 0x1f6c0348063044e 0x12c448a87450fc2 0x42f0866d0d06 0x1814468407181be) (w 0xf1451b40878bce 0x21c4eb408d878e 0x3de2f38902810f 0x41c4ad86dd010d)) (q (w 0x179c03880fd021a 0x2502043c00101ee 0x6f44be412d8bce 0x178410e88af172a) (w 0x2f3c2068c2682bf 0x46452a81410cb2 0x8a42bf88b50d56 0x17542f3821d0b86)))) (q (q (q (w 0x275c0af8b53061e 0x179c26d84c50dba 0x4ac06580d90002 0x5060008087025a) (w 0x28fc19c861516f5 0x1a403182250f1a 0x24543a287e10fb6 0x178433686830962)) (q (w 0x4043812d0bce 0xc3c096415f811a 0x179c086895b010e 0x21e0a0800102be) (w 0x8744eb81190515 0x2644ad41198bce 0x2841e14099925e 0x278446881b7074a))) (q (q (w 0x156c2a689d70132 0x17842e18229028a 0x407b85d50bce 0x10d42cf4099810e) (w 0x6dc08c82f10aee 0x8a44f0857f0b86 0x17842f389d70baa 0x46614784768143)) (q (w 0x6240608c35149d 0x2840ab8119030e 0x321c0db83a10786 0x8a44f088d10afe) (w 0x170c09584db098a 0x26409685450baa 0x21c2a689d70ab6 0x42f085e701ee)))))) (q (q (q (q (q (w 0x22d2043c00116a6 0x31344f040998702 0xce41ea801d03ea 0x5743c087d509a2) (w 0xb7c0d4810b0206 0x170c33684b100e2 0x9fc2f385e1043a 0x250400085d5011a)) (q (w 0x16f200ec0010bce 0x1a6410a85770866 0x15fc1f381b712b6 0x27844c788d113ae) (w 0x170c34182df0352 0x2b0c1e5847106b6 0x404c838106fa 0x742a2854d1282))) (q (q (w 0x11c45a98ac30132 0xd6c1bf838106fa 0x179c2ea80f7010e 0x76000821d0bc2) (w 0x256c08682c5021d 0x1a0c06f8925062e 0x2492038c941003a 0x240c00e80710646)) (q (w 0x160c3de40718db6 0x1b245d18a7b0f0e 0xb1408686830d96 0x21e33680010962) (w 0x15ba046c1b70aed 0x3844a080870446 0xc5c4ad8323021a 0x4ac4f78925131e)))) (q (q (q (w 0x1c400e866d0d06 0x2660d7893e80e3 0x240a038c6db00e1 0x1c402a40a18db6) (w 0x932038c02b004e 0xafc47c40f78b02 0xc5c2ec86831282 0x23e2087c0010b02)) (q (w 0xc5c0878941010e 0x42c085d901ee 0x27bc1f340879586 0x91207bc6db1282) (w 0x24bc07b410f862e 0xb8a07bc68305ea 0x3dc087411995b6 0xe041ad80870306))) (q (q (w 0xac038801d06fa 0x79200ec055004e 0x9fc0ae40558bc6 0x136c262824e80e3) (w 0x9c015801d0256 0x9e18b895a803b 0x2a52043c0fd0315 0x29bc4bb40f787d2)) (q (w 0x22200ec02b003a 0x240fa402b8b96 0x325c64e84e08113 0x28fc3998a0d0152) (w 0x1a2425887d70f9a 0x138408582c28153 0x5e434484b109ce 0x296450682e70592))))) (q (q (q (q (w 0x14c409c872d0e56 0x20d2096c67b0332 0x2c5400e41418916 0x57e2e58396828b) (w 0x29d20b2c6e30039 0x1b8c4f0417b8a1e 0x5140bd801c8303 0x69e0b2892482f7)) (q (w 0x6a6036819d1751 0x6d63ac87db08e9 0x1b020e5c6b50471 0x197462e41e58c3a) (w 0x2419e42258d82 0x1b140e586c6844f 0x16c21d41cb86f2 0x18743168b0d06e2))) (q (q (w 0x8940b081c5042a 0x99c12888d112b6 0x22440e585ed0326 0x240c4f7898f13c2) (w 0x117a0b0c01d09b6 0x8ec06a4193842a 0x352114c00d039a 0x8ee004823987ea)) (q (w 0x15420e816502c1 0x51428981450962 0x21f40968a2882c3 0x66409c872d147e) (w 0x22d4448836500e6 0x1b8c33d89ef131e 0x59600e8513025b 0x68e30f81a315dd)))) (q (q (q (w 0x5860a2816102c9 0x12c402a81810039 0x154c5068a0080ab 0x28a40a085410ef2) (w 0x20e405480bb0fca 0x40c1eb83dd0e02 0x9fc1368ae70216 0x72c2eb83ff00e6)) (q (w 0x27bc4c789e91122 0x7435c84b11206 0x1b8c0ab80550cf6 0x156289856d003a) (w 0x2e02054c12d0039 0xffc162834b0ef2 0x27a445a895b0bae 0x2a419086e30962))) (q (q (w 0x740a2816100aa 0x7437180e080ab 0x51428980550153 0x35202ac01d14ee) (w 0x31c439540bb87aa 0x5ec02a836281c3 0x29c400e4055803a 0x4b634c81928217)) (q (w 0x31e06385270985 0x50616a87ff06b2 0x28c04f829d0e19 0x55e2ed83d8813f) (w 0x90a0b0c66f188d 0x19bc62041658d22 0x64e1e489808303 0x2f12121c67907c9))))))) (q (q (q (q (q (q (w 0x19bc61b42478d2e 0x99e1e38a44849f 0x3252145c6770b1d 0xf1c3d142a98cee) (w 0x5e61e38178856f 0x52205cc6750171 0xa5404f4149878a 0xafe3468bec813f)) (q (w 0x2522161c67714c1 0x172c01842c98b96 0xb5634884b88063 0x98a16fc677150d) (w 0x1a34649426383ba 0x3ce2cc80f285f3 0xc2142c6790509 0x1cc47a40318cf2))) (q (q (w 0xca61ed8b168623 0x9b6039810d04d9 0x2d22197c6e313d1 0x2d1219cc01d065a) (w 0x279a1a5c01d062a 0xfe40bc89dd161a 0x18fc43881fb09a2 0x283419482fb02ca)) (q (w 0x1cac2a98a3f1426 0xc4413687450e5a 0x1cc1a58391021a 0xce4344801d0962) (w 0x17a42eb89e882cb 0x5ec0b281a682f3 0x1b8c213416580aa 0x69e0b2817b803a)))) (q (q (q (w 0x1e3430486070f7d 0x19ec1d88ba3005a 0xe4434484b1058a 0x43437282f5125e) (w 0x1ae43728587005b 0xcd45a4426d803a 0x5940d3826d003a 0x1620d3c1650656)) (q (w 0x1660d886030c0e 0x9b619a831f10f1 0xce60ce806f0271 0x12c42e185f900b1) (w 0x5ec016836280b3 0x9b4016c01d0d72 0xcd4531888682f7 0x9b60b2802d043a))) (q (q (w 0x7ae01685db03d5 0x1c3c54e80b705d1 0x21bc13487d70f1a 0xb1433d80850afe) (w 0xcd443b88891116 0x741d784db098a 0x2142e78890810b 0xcd444681b103d6)) (q (w 0x1074016817b04da 0x740b281a700b2 0x98a016c1650656 0x216202cca69094a) (w 0x198418640858942 0x157c0f440b78cb2 0xb6016810a82cb 0x16ba0bdcb9d124d))))) (q (q (q (q (w 0x1c4439541a7977e 0x6cc32985b483d3 0x212a0d9c10d0d22 0x1aa20f5c20317ae) (w 0x1b1c5c986b504ee 0x98e52a83850d56 0x7406c86e31169 0xcb400e82699692)) (q (w 0x51401680cb04c6 0x6345e0426d80aa 0x120c23d81fb0aee 0xd6631685b70b72) (w 0x5400c8bd117a5 0xe4453a807306b2 0xd6608682f5003a 0x15da17dc78505f5))) (q (q (w 0x80c19743638942 0x29d4039817905f6 0x7408683590722 0x196432f865d0d56) (w 0x72c5a48a7714aa 0x7cc287861d0b2e 0x2e4c36381cd03aa 0xd2c134801d070a)) (q (w 0x740a2802d0196 0x154196826d00aa 0x51637187e880ab 0x2592134cb4910f5) (w 0x154085426d94ea 0xbee250883680ab 0x15419a80a90059 0x222c06c88b0805b)))) (q (q (q (w 0x154195802c8153 0x20cc48b402d8216 0xb436f801c80ab 0x1542ef891e803b) (w 0x2f8c139402d9066 0x2d8412e405596a6 0x1974362410b8706 0x269c2e689a284e7)) (q (w 0x296450285ba8657 0x143c4d7432d83ba 0x141c4eb432f9376 0x253a19ac9fb1372) (w 0x142c197434b8636 0x259c283896a865f 0x141c4a94359803a 0x741ac831b129e))) (q (q (w 0x5ec28289a886b3 0x2d74196417b93b2 0x18e4411436f93c6 0x1dfc1ef8801085a) (w 0xb1c3a882e90df2 0x8c43a5820b0206 0x1d643da8cb9026a 0xdbc33c81dd0e5a)) (q (w 0x1cc4c989f313c6 0x1c423841038bd2 0x1d2c16382e880e3 0xb1e10a825c8417) (w 0x82e387875f0415 0x2762b2809d0311 0x1cba1b8c47b0b81 0xce4037849b05ee)))))) (q (q (q (q (q (w 0x15fc0f7870a85ef 0xe6425b8ad48673 0x283463887a109ca 0x43417a892f0d22) (w 0x188417d80b486f3 0x1b141d086b304fa 0xbee48386ad0d8e 0x11f414f813f030d)) (q (w 0x19e4591413f88fe 0x190c25b824a872f 0x24bc2a6839509ca 0x1a44180820105ea) (w 0x2405d424b858a 0x121420c85e90852 0x2c3419a85b907f2 0x1a4c4e7857f0bda))) (q (q (w 0x120c2e040bb883a 0x1974359856b0912 0x123c55d43358cb2 0x5400c83cc8753) (w 0xec61f983ef089a 0x2dc450380770d59 0x1b140dc838102ea 0xede1c081bd1826)) (q (w 0x1e841bc804f09c5 0x26821bcca0d021a 0xf0656b89a70bba 0x2dc41d086ad140d) (w 0x23dc465806702ea 0x329a033c8ad0702 0x1cac09b43c58bd2 0x170411b85b6878f)))) (q (q (q (w 0x2a6211bc6590cba 0x2da20fec39903fa 0x4b412e4115822a 0x1b1430f86610d6a) (w 0x28ec513412d8d8e 0x224419989748733 0xb243198ad08793 0xb262bd81dd0cf2)) (q (w 0xcea170c2e111b1 0xf2e17a833b85ba 0x1394511864305cd 0x1cb43958a59141a) (w 0xf6608380d717fe 0x307c3c543df9126 0x289a1f0c1131746 0xf961cd81131566))) (q (q (w 0x31ba1f3c32d0e59 0x20c4413878d141a 0x26a21f4c6830d3e 0xeb21f6c86900de) (w 0xf821f9c25104aa 0xdec1cb43e18736 0xac402875f0e1e 0x19e42e581dd0062)) (q (w 0xe5a015c203058a 0xc606b819b0872 0x284c506824b18e1 0x92e396872b14b2) (w 0xd9406b81190271 0xac31b82c88233 0x19440d342c98406 0xc420d3c5b50602))))) (q (q (q (q (w 0x10042de437b87ce 0xf5424c886687cf 0x23a426c818d0376 0xf04039837b0196) (w 0x305432f850b134e 0xc445a83811826 0xc608682c513c2 0x434384850b134d)) (q (w 0x153412583108377 0x1acc5e7424b821a 0x305430e862d0783 0x68c45a8c5d0396) (w 0x15fc4d3824b01ae 0x27a428585ed17d6 0x15341e480310376 0x24944ba890313de))) (q (q (w 0xc418d895a8063 0x2c545dd86e112ea 0xcc44ba40318ada 0x2c5454280310dc2) (w 0x69a018cbbb0ada 0xc20d3c1b30caa 0x32e40ae4031979a 0x57641887330e1e)) (q (w 0x13620d9c55b07b1 0xfa20ddc5a113e2 0x44e089855b0736 0xa22125c311134d) (w 0x293c32f837d1262 0xe6c070817a8513 0x6ca070c55b031e 0x65c618417b8d06)))) (q (q (q (w 0x60606b81808367 0x22da1ecc55b07c9 0xffc15f43e587c2 0x69e08681a6857f) (w 0xfa60188a6d13b1 0x100610183ff034d 0x32c06b811b1169 0x92a08dc9e1065a)) (q (w 0xc3c065895b0a0a 0x281408d89410512 0x1a7c41888290e66 0x24944f088910cd6) (w 0x142436d824d0d06 0x31b2126c3e90497 0x9fc06b866f02ba 0x11c445a894100aa))) (q (q (w 0x3054527850506b6 0x249434186b30d8a 0x57648189ef131e 0xdf432e865f0375) (w 0x6ee36386c106fe 0x5745e783b10c3a 0x93428486db1122 0x3ea0aec3e901f6)) (q (w 0x54a125c3e90496 0x28c0c481870182 0x23440db85650742 0x11c445a894102f6) (w 0xdfc1c0837d06ea 0x5ee481844906b6 0x4d40c680fd00a5 0xedc45a40538272)))))))) (q (q (q (q (q (w 0x1dc02980cb01ae 0x20c4399862b12b6 0x240c341894118da 0x15433086c70c3e) (w 0x1b1428289a700e6 0x69a029c891124a 0x69e26d8203166a 0x1b1432f8c171729)) (q (w 0x85c20a85c0849b 0x69c5bd427f8c5a 0x3b4223827f13d2 0x154029824d01ea) (w 0x196435a850504ba 0x1b1c36282730c3e 0x2494481889102f6 0x3ec36d85090d06))) (q (q (w 0x14e1f4815d0496 0x57645a81811281 0x5720c0cc6b0655 0x69e110835b0702) (w 0x1b6c08988d1036e 0x1e343878ba30716 0xb743378c6d1062 0x14c2848b330d06)) (q (w 0x1b6c1d9424b87d2 0x14c08780530496 0xa2628288fe8497 0x92e1f480a10496) (w 0x6dc5d1838b034d 0x20c4468878d0e1e 0x19bc636810f0226 0x2ccc34186db1282)))) (q (q (q (w 0x14c19180a10a12 0x108c4d3410f87d2 0x23d4365850509c6 0x284c50687311746) (w 0x57406b87790f02 0x25041ad8381116a 0x434191810f0db6 0xfa402985091666)) (q (w 0x1b1430e83c08227 0x44c013415d8d8e 0x14c12586db02ba 0x18b410785b8804f) (w 0x187c282825d0302 0x9cc32c86b50512 0x1b6c0bd86c70d8a 0x284599810f0b86))) (q (q (w 0x14c1f480270a12 0xafc4d4402781f6 0x1a4420089a880a7 0x16dc2828600821f) (w 0x278c49381eb13d6 0x27ec2848893021a 0x120c244865d0cb2 0x20dc2b288d30736)) (q (w 0x9c1f488570d66 0x18a411b89ea8227 0x2e8c3c688430da2 0xe6c08983231286) (w 0x1594244848311a6 0x142444986890a8a 0x1a944fd86e312ee 0xfa442b86b3106e))))) (q (q (q (q (w 0x11fc2db4113804e 0x265451a84150aee 0x32c07a80ed01c2 0x1b1c3118277172a) (w 0x18ac079837d116e 0x249c300810f13d6 0x141432e865912ee 0x224c42b86b3106e)) (q (w 0x14c228880c81c3 0x4342bd86291902 0x11ec11b415d9352 0x28d20bdc57708fe) (w 0x5ec0d3c1bd07ca 0xc8c4a1815d13d6 0x20dc089850501c2 0x278c01888570d66))) (q (q (w 0x1b8c4bb85091126 0x38601383e913f6 0x2b1c1e18c5f0b71 0x1ad4310825d0742) (w 0x27ac36382730cb2 0x18ac087837d149e 0x142444989070c02 0x44e49381b70882)) (q (w 0xde4398806b0269 0x35c17387790f02 0x4341ad8381116e 0x18841d0417b858a) (w 0x5740bd86c70442 0x87419189430cf2 0x6dc28289a90226 0x278c48385450ad6)))) (q (q (q (w 0x1b8c4bb85091126 0x9c26d83e913f6 0x7ae07084450882 0x22dc638818f078d) (w 0x234c079855b0736 0x26a4089862b00e6 0x249c2848893021a 0x35c55f8ba281e7)) (q (w 0xe040bd88b70d96 0x15da089c2c506b6 0x44c3638465034e 0x278c018867902ba) (w 0x87428488931352 0x3840f5850501e6 0x9c4fd86e312ee 0x1414079809707d2))) (q (q (w 0x27ec371897701c2 0x2e6204bc02707d2 0x1d7c55e82310c76 0x32041ff880d1016) (w 0xedc45b40e180e6 0x38408180cb01ae 0x25744f1890703ba 0x142444989a9012e)) (w 0xfa44fd86e312ee 0x70c027124e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,725166958697775132),(2,981897982156128310),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(14,16979255381),(19,1139547059461759063),(20,725166955476254736),(21,3984960646211910934569),(22,1026930677478531177),(23,130868728892618215167950853),(24,139102515896407),(27,98967322140813),(33,616563963369094323334083297414),(37,74357498236005667568992422),(40,9076843046387410083975),(41,41210124648391981120020168572626722838),(42,109962438058089),(44,8621046651157975999391358970568708),(47,59847953106111429574983815),(51,5132036481009608672369330492784668),(56,230496074347453553538259678404827256250228228980113414),(58,8560329707621518287023),(59,869299743725289634),(62,900812294652559497),(63,954862087519273109),(66,8301976199304294498320),(67,8191210140077751648279),(68,810742502202318983),(69,9150287705672744869909),(70,1013431975909269663),(74,6715425574331791884309),(75,76473708702623675246633015),(76,8458210500013480715471594657038391),(78,68009715161141307633746065),(79,609136323133382041685091147919),(80,1335417),(82,549707643026093256057979797638),(84,8486204919017993052181),(85,15089819494548301324294),(89,684608721716158485),(91,1130507972356915350),(92,37783433354946641343717405),(93,16472666025487030271735660093073206624962457079613795990839304),(99,117661972979867),(100,7748447747163028619411),(102,51509734935509093791522631834990166022),(105,8264952076524132671509),(106,626467786025566774630070681732),(112,5132063716899989097696559199084597),(115,810733705034899477),(123,9335097462319832735945),(125,1572985),(133,1139510223205400738),(135,5030532793992940392373678862835737),(136,10604191774),(138,93696104843578564000686087),(139,1744450650321683476025132579864580),(140,19647000085756718019190792),(141,69291141294487130860162602705080360985),(144,10330568523584068886553),(145,9150553421901131186296),(148,5829873772402676318229),(150,626467483793940727038903312534),(157,1116958685332578345),(159,284510456374389121731173684360022534103182),(160,5071174397523272421231499501068471),(162,864771401797632113),(163,9076843046387410387110),(164,307041169819187842248950194204),(171,13134590742770001485897),(173,9335097462319832473769),(175,31133566480215799031472148),(176,1693419987324559413),(178,9150598493085333971064),(181,66195625320336024197562508),(188,126450884223017),(190,9150598490336890331256),(191,9335079425376905306133),(192,126457259958377),(193,11275280424),(201,32039670540121858879045636),(207,609136625549358428175966994579),(209,1139538264443338925),(210,307041168638452088749129244700),(212,257511174986999933356833144849),(215,1032478869355378396349382189109),(216,6235476935654773530689),(217,10330505459994743455761),(218,1030001779834429645858621652999),(220,138003005079700),(221,76473265985269512019648680),(223,8560320698774204096645),(225,16979435581),(226,8781695141208258961583),(227,584377824689863854081204355269),(228,5111776354931606614421562975297691),(229,1139536611484385437),(236,10847144917140509089798),(242,139105000005837),(243,991339),(244,10367601624420723245078),(246,1067476821644779680),(250,810742502202318980),(251,9187550532977523703905),(252,851279296895164548),(254,11437512780696078639145),(255,76471679389618445088997536),(260,10847144907794660253702),(261,39553181657314319228860920348047566830391867277318),(264,1572961),(269,819750800968704134),(272,76471679389625041823219872),(273,423330872915607263595841219272227271393300),(274,76473265998789105920868520),(275,40878608940755437874414784485063458949),(276,5132024103121443089838128984555683),(284,42041541452770861791971978035911262340),(285,42041541452770861791971978035911262343),(289,11363649242107861958661),(290,12214804534),(291,70126220933327874010955926),(294,76473007658783890394751124),(295,13872496543860580065321),(302,102266259734690),(304,123157517148214),(305,76472970819332340091953300),(307,30830486416546749686530052),(308,12886147096),(310,13423345736),(311,864788446912512165),(312,1067459227310989472),(313,16980402364),(314,89464680084053315413131272),(316,70126147164364328548991125),(319,9076838540037728886919),(320,41377211416042006888446679762555158665),(321,74357498236005667501957255),(322,10957829906074121445417),(325,107598235323386772274356229),(326,10367592616121956859924),(329,2793753),(337,1265575820882534422),(338,14610330271413866733609),(339,89464348029149190027550728),(340,12544348975607361216585),(347,262474119257666047147497807878),(348,869296994543542434),(349,869296994543485073),(353,257522057164249056065618214932),(355,8523233532201361793186),(356,292188005263140551772613287977),(357,623991905946996022877976330372),(359,9261310487124506099878),(361,107598678076773038304157764),(362,28412966863738020437475350),(363,981885336094474395),(365,837769598330101906),(367,6896281739058667973788143892611076),(368,106113811152920),(369,1387141674136010772),(370,1121522216464842916),(373,3514653),(374,13422567496),(379,279805883643345844957060694033),(380,2231322579062905023069916093530137),(381,344406965955879119919792619378938980925560),(385,1121513960731312182),(392,84628017435285879810891796),(393,136352327729265),(398,16644571256),(404,12544240880419607224340),(406,126039851215756278637076500),(407,1121506816187695188),(410,76473819396604421326815390),(412,8560329707623531487365),(413,1116992774421545013),(414,40878608940755437874414784485063458950),(418,881451091183166767883663155268),(420,1270082716897075218),(421,1121512868400496694),(426,100067639189659),(427,1108009767241474203),(428,9335173950386645499958),(430,16913268832),(433,1013431975841890449),(439,8458391277344438041103804378980372),(440,74357719596934552754970790),(445,42038944987386929020002784390582312980),(449,1139514621721690274),(451,2695479),(454,2810165),(455,93696104744499372198453273),(457,168798831488399070400004514319924462108700),(459,11363649242107862130708),(460,2048738790276218430029222100934687),(462,10330505457795518857223),(464,869299742987010207),(468,123709956956193),(472,1031444175731146949),(475,626465669814938012734572437652),(482,99136086532888357612363801),(484,136896714375192),(485,1116985076765614133),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,391851654179627039),(495,41209151092733423322472088401212596253),(496,3209981195944106106905),(499,51512574883901990419266105915526758422),(500,1139547060200710231),(501,8560320698775009566884),(502,9150485859658302169097),(505,105015575683230),(506,954875284611965060),(507,1026932878649892996),(509,9334921800490532733085),(512,292185285143080857722350280729),(516,12027736546106405347334),(517,12027736550504854511622),(524,963883583378350214),(525,1035941177416278150),(528,9298203974172413624516),(535,26297272838392929216397337),(542,762647537465779509494903382036),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,986377388634980484),(550,119860593524899),(551,279805884750227058822857539592),(556,841834289289515617164657467412),(557,75264081888711604423147616),(568,1139516821281816738),(572,1139548157497426082),(586,30831298194880434066735108),(594,3481897),(609,981902380739747986),(614,1531274456545656852),(617,309517654471344368206515503124),(618,136902150111284),(625,1540282755446259734),(628,28412966809682178847457288),(656,12544308439912179998740),(657,15385107004170954899476),(673,626455997559808350312398586006),(676,262472608284849956897687650308),(677,1040433780048076967),(680,1535760461839237140),(682,1121496369216421942),(684,1116993324244205632),(702,16913375373),(729,262470492295739760873408970758),(730,26297162157928486757777430),(735,10367453008382134755353),(739,11363433064927097757716),(773,1572989),(774,16040648878),(775,2150098843603716468584700197396484),(780,107599010100150317097787465),(781,16912449601),(785,130307430383788),(786,138554371571884),(789,1116991674909917239),(791,16040902862),(792,16040706222),(794,68010120971497080356036754),(813,15385147564608570695757),(817,70126147096801536703266948),(824,1067478469435760772),(832,16913006716),(853,139102919237789),(854,76471679389625041353441425),(856,139101979844796),(859,138555311210682),(861,136902150692888),(885,15906668685),(890,138551351017569),(891,56829324605287432133439569433671221335),(892,1769950938648330244),(893,2433305),(894,15975263202941212065817),(895,126033542186047456325828627),(897,1842008532686258180),(899,1013431975842209952),(900,31133308234815862091358230),(901,8560320698775009263749),(903,3547445),(908,3219725),(910,720662261975318589),(913,139102919336093),(914,123708951290016),(920,3514649),(921,3547417),(931,1121523316176773159),(934,111229993457179255739383856),(942,138550679707702),(943,3547433),(944,2515281263158786803703400460992540),(946,10330424401798990340103),(953,3350833),(955,1693419987123232809),(957,1751936540138848260),(958,3121461),(961,1026930671908069381),(966,3547447),(967,9224493560170953719986),(974,756685010740740136),(982,3318087),(987,3481929),(991,130568490055422470280331314),(992,14610298737421724516418),(993,1026900988382969956),(994,900800198816596040),(995,954843394345042004),(996,2271892347914856037619194541916176),(1002,3514709),(1004,7564052382712339865754),(1014,1134987379439861884),(1015,3514721),(1016,80273342496880),(1018,963850593599782998),(1019,819735405523927094),(1020,1035908187637710950),(1021,684627416702812184),(1023,9224412492627606724791),(1027,2941225),(1028,3481959),(1031,257522057164172478927826354196),(1033,1008926177124515936),(1035,3481969),(1036,810728206269186100),(1039,981897982155816976),(1051,1117012568181407864),(1052,1787965337157812228),(1055,8560329705973257527462),(1058,900803498021822473),(1067,139104999997644),(1080,12617964804669589348377),(1086,15384967400829514850324),(1095,981897982155882520),(1100,99135643833552435346219033),(1101,36574359943351278141587476),(1131,124825649627337670324174870),(1135,11437512783995016241190),(1140,8744783615018199654548),(1142,9335079425376905306260),(1144,299617156656046268773577433113),(1150,2064505),(1151,125357748330601),(1152,1026940575633997924),(1154,9335079428125684375700),(1175,1491011),(1218,99136086640987943144554504),(1220,27808430103891370167140360),(1221,3579051193653321211912),(1226,1116972980930379896),(1228,14647012062339038109700),(1243,981901280825409620),(1251,981902380337037398),(1263,138552827191382),(1276,10330424396850718212115),(1281,12618104422856248696854),(1282,3416421),(1285,11363577188362450542617),(1286,3383639),(1287,136353804632183),(1288,255044061059611549399232200712),(1289,3383607),(1290,2547993),(1292,100067437764742),(1293,3456759802112509794809503356636015011421011972),(1296,8560320698774472663204),(1298,11437512784544503603222),(1300,12544308438262644121620),(1301,93091568025196665124397081),(1306,9150310206077084893214),(1310,881448370657337257603008897060),(1311,3416405),(1316,11363739315200122454036),(1317,138555109081185),(1318,10201341976),(1319,139104999710901),(1320,3088693),(1321,139104999801005),(1322,139104999612573),(1324,3416373),(1325,2793781),(1326,287227781813447336650000859156),(1330,25692699239112873404039188),(1331,16980082797),(1332,3383655),(1333,1139532766213980314),(1334,15033376864),(1336,16643981377),(1337,12544308434413078077460),(1340,12886278184),(1342,703187724824897537175839735820),(1343,1040445326731427912),(1344,9334921792243591536797),(1345,1396151622304153638),(1346,12080390196),(1348,262470492037476332793527459884),(1350,11363716799950899028004),(1353,2793801),(1356,11437512784544503603238),(1357,8191210140077483212833),(1358,1396151622304178214),(1359,3514711),(1361,1135044007576961088),(1363,11363577184513824161817),(1364,9335160511064878760114),(1366,14362320982),(1370,14362091606),(1371,12885696576),(1372,113260906021007),(1374,3514697),(1377,810733700538114069),(1378,1044961022799618212),(1379,869298093920936096),(1380,99135643779503741924089881),(1385,11363577185613537116185),(1386,252559716987521837668862312452),(1388,3136194219649335025689),(1389,2531609),(1390,623969536944935862578318843929),(1391,2924873),(1392,16711491681),(1393,2695449),(1396,3579051186508106293273),(1398,756683907134595081),(1399,9335097462319832473764),(1401,2029313002488157380616),(1402,16912449633),(1406,279796513545776008663348224020),(1407,8523404684932469547160),(1408,89464679944432381115809817),(1410,12214837302),(1411,12544348966810663952413),(1412,138555109081201),(1413,16644022392),(1414,1121523316177813670),(1415,12581147876616525348872),(1418,1835073),(1420,11437512784544503373843),(1427,16912769137),(1429,71938096822548198350643345),(1430,9076843046387409543207),(1432,524947029663407545651055624217),(1433,10201538584),(1435,108203214796074646000910374),(1436,5030646720144626139966433471561894),(1437,99136086640974748669059080),(1438,41211057931422660685249863994376003623),(1445,12080586804),(1448,9076870068535266418886),(1449,109959283810345),(1450,1130533264211607716),(1451,1139540463466348708),(1452,9298185943824139460677),(1453,711654505246302225),(1455,2352987320682783589940046306942996),(1459,7822122094977765023765),(1461,869283249304879120),(1462,11437512780696078508057),(1466,116010960257179),(1470,1396146124343336982),(1471,8560329705974398263431),(1472,11363577191111095369757),(1476,1697874653382606856),(1477,299617157098853675141968347144),(1478,107598678076773038438522948),(1481,1139514071965794452),(1482,1139516820744863892),(1483,881448370657337264750505599044),(1484,99135754491495030974652441),(1485,108312969494662),(1487,74357461157846294518423702),(1489,11437373172956055117849),(1491,15680200863405396246536),(1492,257506036793989633953746812936),(1493,65893578449967793822720146),(1494,13134604256868827963460),(1495,93696104699460626340372505),(1496,886400735277397600362400391175),(1498,9076870068535266394151),(1499,89464348038150891455676424),(1501,2031713),(1502,9076870068535266394247),(1505,8032705744873831698109764559454240),(1507,14227873876),(1508,16912351329),(1509,2064481),(1510,1482849),(1513,609136625549358428175966994566),(1514,105565330874422),(1516,16040730798),(1517,981886983952621719),(1520,123156577525800),(1522,1121526065091354820),(1525,1121527164602982497),(1527,16980476083),(1528,35062317171089103640510484),(1529,99136086640974748669124625),(1531,1008926177124515953),(1532,10330559516384411435016),(1533,9224480049372071608498),(1534,126035128912332053132492850),(1535,10330415389101976133654),(1536,123709957603409),(1538,12581201908815595192340),(1541,68009715161149554038136982),(1543,93091568137790504300855325),(1544,1873563973359403112),(1545,139104060186781),(1546,139104999710877),(1554,15237433991081509568537),(1556,574473397570472581674774593668),(1557,68010268576990810476822670),(1561,11363757332347545362452),(1562,1139548704904274066),(1564,1126035161941164083),(1565,9335178488075764588690),(1566,139104999710893),(1570,954875284611965077),(1573,1693419988264484949),(1575,1139534415481462938),(1579,138555109671032),(1582,71335183677961894102401192),(1583,16040706225),(1584,119687567270473414545522717),(1585,1121520016099434630),(1590,1693419988264484917),(1593,102762089250996398223433765),(1595,2793783),(1596,2150190453584401461496005454520324),(1598,1472713363241877508),(1599,299617157098853675141968347156),(1601,89767096033440752204529702),(1602,15384967400829514850329),(1603,9335097462319832539309),(1604,206716307144808),(1605,10921215642752396894216),(1606,10330361346455935025169),(1612,9076798001593970114583),(1613,10330307299411780313096),(1622,614086269754220194847312248977),(1624,262474118076930293647676858374),(1628,10330568516986596392967),(1641,89464347790445215033270289),(1642,10330361342607443001351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384079c30f1285 0x25744fd86e312ee 0x25dc18b8027012e 0x25c4ae89fb0dc6) (w 0xdbc0794097804e 0xfa4282809681c3 0xfa4284862a812f 0x1d5c645859e81e7)) (q (w 0x235c1ea85790c76 0x41c5088053089e 0x1cc2a2816511a6 0x26a41ff8629124e) (w 0x11c404d84ac80a7 0x3f40c485430902 0x15dc1d2848f089e 0x27ec4838a3511a6))) (q (q (w 0x13a2081c9a912ee 0x156c083844f0752 0xffc2ff80530206 0x1cc04b80310b46) (w 0x27ec37185091126 0x9c49389a907d2 0x1ad4163833480a7 0x40e36386c50c3e)) (q (w 0xd6c1c083df116d 0x15140b288d30206 0x40e344890709b6 0x20dc10a862d0ded) (w 0x1ad4359825d00ee 0x1b1c362861f0cc2 0xf7c395835b141a 0x15fc44989070242)))) (q (q (q (w 0x9fc41b41078ab6 0x3ac07886b3132a 0x241c60a83b70396 0xdc2075c6990afe) (w 0xc2c25682c10522 0x4b435683c30c3e 0xe9434c857f0d8e 0x30d4183866881e3)) (q (w 0x61c0c48b750182 0x3c42388375013e 0x28d44698577074a 0x40c07588b7020e) (w 0x14c4f5857f0d32 0x136c4a180f312ba 0x25c34489070062 0x27ec37189770a12))) (q (q (w 0x257204fc02707d2 0x9fc4f5810f00a6 0x265430f883704ba 0x196435a86b301ea) (w 0x93407686c704e6 0x241c04f837d149e 0x25dc2848893012e 0x249c1f489fb0dc6)) (q (w 0xfbc0dd4053804e 0x1b8c4bb80530c3a 0x14e04b802713f6 0x11c41dc862f1655) (w 0x21a415e82fb0942 0x123c227806100de 0x28d446981650aee 0xffc17c83d903f6))))) (q (q (q (q (w 0x27ec48385a30c52 0x27e08682c512ee 0x30540e58ac7059d 0x22dc1fc81bd0702) (w 0x15fc48383e107b2 0x265403c80ac81d7 0x12ec295814b0136 0x1e641b84ad0d66)) (q (w 0x1e4051847f053d 0xef4107809300f3 0x15dc11084710702 0x28d446981650742) (w 0x17c419c815b01d6 0x241c04f89eb0afe 0x250c28488931352 0x166a04fc9770646))) (q (q (w 0x1b045ab865d047a 0x257404f861d07de 0xfa401880530ab2 0x25c01389fb0dc6) (w 0x15da029c3e90a0a 0x1e6049816500f2 0x1e430e83ef0b35 0x11c41c083bd041e)) (q (w 0x28d446983a10442 0x250c0d1895d01d6 0xc8c2bf8339062e 0x224c49389eb13c6) (w 0x14242f485cf0bb6 0x25dc4fd89071352 0x1b8c02985050b86 0xc41f4802713f6)))) (q (q (q (w 0x23b45d58172804f 0xfdc1c0800b0072 0x32c06b84d9115a 0x215c35986b50cbe) (w 0x14c1bd835880a7 0x273c48e83271272 0x9c1998887075e 0x9c1988031133e)) (q (w 0x305435881b880a7 0x32c06b88ad0702 0x24e4199888706f6 0x273c013891d064e) (w 0x14c01383310062 0x254a029c031133e 0x9c02980798636 0x2c544b540538062))) (q (q (w 0x14e01880530127 0x221a04bc28d0621 0x2ec4e8409f8666 0x1edc18081fb0406) (w 0x136c395872f1426 0x1a4448e869d003a 0x116a056c939058a 0x156c1ec870907f2)) (q (w 0x2b1c32f84d900ce 0xe046098c150396 0x32c06b818d115a 0x4340568311026e) (w 0x2474039858111ee 0x14c04f80791272 0xc9c0188027133e 0xcc4018896b004e)))))) (q (q (q (q (q (w 0x2c54018802712d6 0x19e198896a80a7 0x142c02940ad962a 0x17a44eb4053804e) (w 0xc458a8067123a 0x267a029c053004e 0x9c01880530a16 0x14e371896c8063)) (q (w 0x5e44d385d11345 0x245c2e789208177 0xc2075c0bb124a 0x220a013c0270a0e) (w 0x2f1c4d740318666 0x3c600e802701db 0x26e2079c6df12cd 0x40e4dd80f58db6))) (q (q (w 0xe62083c027003a 0x1a44200410f858a 0xdec0de817e8227 0xf8408788a906b6) (w 0x26c448c85e30736 0x22a2087c01d004e 0xdec06580d7120a 0x7401389b10bc6)) (q (w 0x246408788c7036e 0x24d2087c027003a 0xccc441810f064e 0x26e2087c027003a) (w 0x43c090c9670dc6 0x9c00e81071336 0x9c083834b01e2 0x9c00e8121003a)))) (q (q (q (w 0x4b63718966821f 0x9c0a5c9b90662 0x43e083810f003a 0xc20aec5d70225) (w 0x41c4dc85e90226 0x9c00e89191336 0x35422083f48063 0x2f4c14b80090c62)) (q (w 0x17b43498b0d0b6e 0x15c0c441138afe 0x26dc631855f00b6 0x5942b2870682cb) (w 0x3c40d18c5d0c3a 0x43c083857f0bda 0xe820b2c01d004e 0x231c0db81650346))) (q (q (w 0x24d408983f907b2 0x26cc2f6857f064e 0x41c47782f50062 0x9c00e810f01e2) (w 0x41c013801d0696 0xc600e80270242 0x43e013801d01e9 0xc4087814b1375)) (q (w 0xb22013c027003a 0x1a7419740318bba 0x3c42b68027020e 0x9c43114027803a) (w 0xfe426f83e681e3 0x43e3d68754820f 0x166a089c0a3053d 0x12ac090c46508c6))))) (q (q (q (q (w 0x229c2f288b48297 0x46e08d894082cb 0x31fa0bcc3d516ad 0xac4669417b81ae) (w 0xbe0ef802e834f 0x9020ddc46b0161 0x195416141df8522 0x7742f183db101e)) (q (w 0x25c437189ee83d7 0x79e0f389f30636 0x272110cb890d3d 0x79c4ac409d824a) (w 0x8de36b89ae83cf 0x86a040c4610101 0x8f62dc85b700ba 0x14fc173877d0d79))) (q (q (w 0x92e1b6867501c6 0x2c1a126c68b16d9 0x38e33980e3180a 0x9c60ed83dd14b9) (w 0x25a413fc6e31391 0x1acc22288568513 0x96e12d8150851b 0x2544148c10518fd)) (q (w 0x272215fc69d141e 0xb0e00e82c18db6 0x26b2164c3bf0d89 0x9c4b442cf804e) (w 0xe0407942f98dbe 0xbe2079c6b30d8a 0x1acc07984f7182a 0x1cc18b891a81e7)))) (q (q (q (w 0x179433e82bf0442 0x19c42ca89c90cd2 0x2c06280bf09b2 0x22ac4648151031e) (w 0x1b141a886c1133a 0x1ac1628116857f 0x31fc110889b008a 0x17944e441178cde)) (q (w 0x1cc07e813485f7 0xc5c04d891b0312 0x65c399895110ba 0x226c08b8831058a) (w 0xe9c33f82fb18da 0xe2415f8177036e 0xd6c1a8827b04ba 0x1b14360899d0a56))) (q (q (w 0x141425d80d70cde 0x260c4558885126e 0x3cc35988f3135a 0x293c17c40f3804e) (w 0x3d2079c6b301e6 0xb3a079c0f309ee 0x3ce079850909fe 0x83414a8c2b067d)) (q (w 0x19a208bc3ab061a 0x24320bbc1d103a6 0x19fc1108073062e 0x24cc45f889f031e) (w 0x83600b825a83a3 0x97212dc6b31875 0x30f414ac077173e 0x53c06284f50836))))))) (q (q (q (q (q (q (w 0x83412d80110182 0x313c22481b7037a 0x13ec25f86b30d36 0xdfc36340c18aba) (w 0x31414a841a841b 0x3162248011029e 0x3140a883510a85 0x11142788a5300ee)) (q (w 0x313c27d86b30d36 0x13d408f8c3a818b 0x1a6c62786b3018a 0x7fa062c55d097e) (w 0x624256809b0576 0x11240a683a5024a 0x3054062414f888a 0x13ec62786b3029e))) (q (q (w 0x1acc0bb855d0aee 0x30606084bf0d36 0x31649a801d126d 0x53e42d806f1335) (w 0x1c20a8c6b30591 0x18c38786c506b6 0x23cc34f82211062 0x24dc33780d71306)) (q (w 0x179c4e44063949e 0x23242af8cac80e3 0x18c0cb818f10ba 0x272c0388885098a) (w 0x63c03141778d66 0x5dc079855f1192 0x22144e5867f00e2 0xbd40f383190636)))) (q (q (q (w 0x30418b891b0d66 0x9c0a880c11156 0xb044e540638e46 0x30618d84f700e3) (w 0x30407a831b1375 0xf6c5c640c1804e 0x1794037822081e7 0x7418d807082a3)) (q (w 0xc6c46941778182 0x55212dc3a50322 0x23a413e8171017e 0x11c460981bd0396) (w 0x187c07089fa82ab 0xe8c23880770d8e 0x55404581390e5a 0x304031825b0636))) (q (q (w 0xe8c03b839f074a 0x189c59c40e180da 0x2e6431e859f07f2 0x7ec59d849b07aa) (w 0xac427d822f1352 0x1b1c139861113f6 0xb9c553835b03aa 0x278c52c867b00da)) (q (w 0x1edc25280df065a 0x126c3a64155902e 0x13ec20989a90b82 0x184430e857f106e) (w 0x7ec63c8b5713d6 0x8bc0ea81d703b6 0xf544fd82b1034e 0x205c0aa865509a2))))) (q (q (q (q (w 0x19ec0368993094a 0x37c19689e3147e 0x22dc1c0854282ab 0x4d40c6819701fa) (w 0x18c0aa872f0272 0x250c06f80e100da 0x5dc34d831b061e 0x30417a81e7062e)) (q (w 0x120455c80b682ab 0xe042bb81890d8a 0x3f446988b70ac6 0x4d40c68191032e) (w 0x37c0aa872d0272 0x1b4060830f1286 0x5dc18d886901c2 0x9c407f8c7c816f))) (q (q (w 0x4d4237804d0816 0x10a432986510af6 0x7ac39687b5085a 0x19ec00e832d07b6) (w 0x892070c07301be 0xdd41bf82950bfe 0x278c30e86c717de 0x234c41b89a901c2)) (q (w 0x158c2b084fb09de 0x1a6c18b80c10aee 0x18c0be81c11326 0x241c05b830f1286) (w 0x27205bc1770636 0x2dc493409d874a 0x26a205bc31b062e 0x249c4fd85e909f6)))) (q (q (q (w 0xc6c18b8893016e 0x27446640b782ee 0x6340cb818f10c2 0x22bc33f80d90442) (w 0x2764d080730cda 0x21dc33f832d1821 0x3002070c8751112 0x24cc44c8563036e)) (q (w 0x20bc1968abd03a2 0xc3c07380e11052 0x2dc060866d005a 0x19b4644831702ee) (w 0xc5c06080b7005a 0x129c2b1857681ff 0x65c0c78861119a 0x19fc0398221031a))) (q (q (w 0x3fc4d088af1202 0xc3c07380e100c6 0x2dc060866d005a 0xb4a0aac31702ee) (w 0x281436384d10c22 0x20a41ad81a7947e 0x19fc1ed869f11e2 0x19b44868917123e)) (q (w 0x2740aa425b805a 0x39c070825b01fe 0xb4060866d02ee 0x27618b830f016e) (w 0x1a7c41486db0235 0xb4070825b0cfe 0xc5c05b830f0cda 0xe040de817f0182)))))) (q (q (q (q (q (w 0x4945ed402d813a 0x1dc07c854302de 0x18c2268019001e 0x3041878177098a) (w 0x304c30f861d037a 0x2761c086c50d6a 0x5c40b78035011d 0x11ec27a812517b6)) (q (w 0x2742b085770942 0x187430f865f0d6a 0xe0460981bd0d8a 0xd60bb869b00c6) (w 0x2d6c4238bff1091 0x1a7c418873318fe 0x3f4092867f1666 0x1b1432f809d89ea))) (q (q (w 0x73c16340e18d36 0x27207fc57f0b82 0xf540ea80410cc6 0x20a4387887d05c6) (w 0x17fc33f869f1062 0xdd41bf809101fe 0x11ec03e80e106b6 0x15dc02a84a108fe)) (q (w 0x2dc336831b0d36 0xd407384c500fe 0x30418b802d061e 0x1060bb85610882) (w 0x1f65768845122d 0x24602a8b330442 0x1040c681c10cfe 0xd407380b70cda)))) (q (q (q (w 0x30418b802d061e 0x21f40ea81788083 0x1b1c387835b05c6 0x93c30e88311052) (w 0x27643a8881111e 0x20c41ea870f0879 0x8942e1869f11e2 0x19b4363835b06fe)) (q (w 0x207c0cb809081c3 0x274070861d0036 0x6e33f80e70cda 0x226a048c67f016d) (w 0x1ab41ad86bf1872 0x1dc02a83d107a6 0x113400a8019001e 0x274070861d0c3e))) (q (q (w 0x10400d81c10122 0x2dc0bb869b00c6 0xb4187803501ce 0x11c200dc0c1062e) (w 0x6142a182d7022e 0x158c0db83a5024a 0x243449985eb03a2 0x39c00d887711ba)) (q (w 0xc6c34d8063006a 0xc3c05b866d02ee 0x6e0608317005a 0x6a016c6db134d) (w 0x26da00dc17709f6 0x6a01ac9c7003a 0x9144ae401b8632 0x18e5a589428083))))) (q (q (q (q (w 0x16da03bc0271495 0x246349857f0bda 0x2764a8801d129d 0x259a05bc5ed0b3d) (w 0x194419440c18db2 0x74c2de40e183d6 0x1a5c20780ff839e 0x4c0a2411791e6)) (q (w 0x46e4818017001a 0x1a3c10384030b61 0x5561998906824b 0x46c27f88f70dba) (w 0x3400980170fea 0x1ba447b416f90e6 0x21cc013890b0a12 0x5bc08d887302aa))) (q (q (w 0x42ea82e082e3 0x5c447781550236 0x608d887302de 0x46e0e981cd1589) (w 0x734129859d0c4a 0xe04358415583a6 0x38606f80e082df 0x23ec2f98693028d)) (q (w 0x95c0e981cf0002 0x51e2fb81548003 0x23bc00e85010fe9 0x1643bf415587d6) (w 0x55202cc2c50ef2 0x734009800d002e 0x51e0a385f703a6 0x23ba0aac38d10e1)))) (q (q (q (w 0x2f4c28383f9085e 0x1fdc0e98693022e 0x45e00b8013001a 0xc63fc868f0061) (w 0xc6c3fb8001022e 0x1e74193881903ba 0x3437088f70662 0xc2000c0170026)) (q (w 0x20643fb80010be6 0x343ce83270636 0x619880170026 0x7740708a5b15a5) (w 0xc428387c68063 0x20643fd879d0fee 0xc9c19983310636 0x5c3e180010f8a))) (q (q (w 0x1b8447b8013001a 0x1b8428388f68003 0xcc43518228822f 0x40a381d3064e) (w 0x5c0a28b27022e 0x2652000c013001a 0x5c00680010142 0x67464640018026)) (q (w 0x28625380b48027 0x162a05ac7250831 0xca41ad865114ce 0x51636d8994822f) (w 0x16f42db82970c61 0x5c636a87ec828f 0x2fda0bbc07317f1 0x110c225844709fa)))))))) (q (q (q (q (q (q (q (w 0x5c20a2c1450002 0x111c0a289c7004e 0x5c6000844b0886 0x1be20bcc02713fd) (w 0x55450540cf819e 0xdb407141558962 0x281451e84ca81c7 0x4620bfc677147e)) (q (w 0xb1404b41198332 0x81c0f48136812f 0x1cc5db419d80ca 0x74e2bd880e83a3) (w 0x74a112c473056d 0x124c1c941d383ba 0x2de2bf80b68453 0x2e632786550171))) (q (q (w 0x28346128b2d09c5 0x13f4062424f821a 0x2a1449c8945098a 0x3142838934818b) (w 0x1b54062ca851272 0x19cc5f842539282 0x17145c642578a9a 0x42410081e884b7)) (q (w 0x7a632386550eca 0x2442dc805d0169 0x1a4c28785ed0afe 0x2d629486b680bb) (w 0xa4e18882931451 0x16ca14ac69716a1 0x2dfa15bc40307fa 0x18c215fc57f0be2)))) (q (q (q (w 0x17c40ad42c78536 0x11a41fa415b8afe 0x36c06740398072 0x1f603e8134819f) (w 0x36e44280d71155 0xb2634c84110505 0x50418482c70b71 0xc2c06442d38d32)) (q (w 0x71414d830c8193 0xb4a14dc699042a 0x20fc1868485069a 0x197c168857f0d32) (w 0xb4e06184c1097a 0x167c2ce84670c49 0x5041bb82ef05af 0x12f432f82550afe))) (q (q (w 0xb4c2dc41418982 0x15fc34c81410612 0x15fc025883e8283 0xb5a025c2590d32) (w 0x1ad402580c905e2 0x9540a0866906ae 0x12e168857f0d32 0xc3c18a88fd18ad)) (q (w 0x15fc10a825d190e 0xc32064c04b002e 0x121416880bd058e 0x15fc06485b9107e) (w 0x9ec17940bd8d32 0x620a0c1f10b3a 0x108207bc0f70d66 0x3dc35b84450862))))) (q (q (q (q (w 0x47c06184190cd2 0x2f40a0825d0536 0x32441f85b9090a 0x1a6400880170096) (w 0x18c200bc2d10afe 0x12e02d84150536 0x1a6410c883f0b72 0x1fd205ec57f05a2)) (q (w 0x5c05e87c7003a 0x60008902817b 0x20fa061c6d31329 0x8540e2862d0832) (w 0x6fc13c82f30706 0x15fc05e800903e6 0xddc12e40bd85a2 0xfc40a082f30c4a))) (q (q (w 0x6fc2cf859d04f2 0x73c10c83cf03e6 0x1a642dc85b7038a 0x32600b82d10afe) (w 0xf413c82c90799 0x15fc0f881410b3e 0x20fa07bc01705a2 0x3242bf82190c1a)) (q (w 0x1fb418a80c2823f 0x30e05e8017023e 0x167c2ce83f10c49 0x2f42bf80c303e6) (w 0x6fc20c40bd81ee 0xa6c41f805b079e 0x15fc05e82150c5a 0x4064801705a2)))) (q (q (q (w 0x167c38583cc817b 0x8641e781f30187 0x5c2bf85b90b6e 0x32634c80bd0002) (w 0x7cc08fc1710fe1 0x12c41f40c38186 0xb442bf80c30432 0x32405e8001002e)) (q (w 0x15fc00b80c28097 0x105c14140bd8002 0xddc31240c38d32 0x2e6c1f882f30b3a) (w 0x3262bf83cd007a 0x167c0f981450fe1 0x85407b825d0192 0xb4434c85bd01fe))) (q (q (w 0x12c06180bd002e 0x1afc31240c98afe 0xbcc00784bf0cd2 0x167c2ce827907e2) (w 0x1a6407b83cf03e6 0x30c05e801705a2 0x324209840f0afe 0x46c61440178096)) (q (w 0x103c00b800d039a 0x12c06180bd0192 0xc3c07d400d8afe 0x5e00685ed13f6) (w 0xc4a025c4bf1551 0x342f6830f01f6 0x1124318400d802e 0x9d44e440178d6e)))))) (q (q (q (q (q (w 0x96431840bd9236 0x220c00e88848187 0x246400e891a8193 0x3fe1d8859a81ef) (w 0x154493813b1351 0x26ec00e89ca80ab 0x11ac2348be48237 0x102408781d88277)) (q (w 0x50606b8c9a821f 0xc020a2c6210419 0x13420b8c2ff03b2 0x17c419c41bf8aa2) (w 0x2061358080839b 0x3ca08ac6910229 0x13c08740f38cee 0x73e2eb81d0821f))) (q (q (w 0x74a0bfc3db02fd 0xab40d441d18b96 0x5ee337817a8353 0x6fa03ec12b00f9) (w 0x120409f41bf8cf6 0x74e0728270827f 0x41a0cec1090339 0x7447e410789ba)) (q (w 0x8362398a8883b3 0x1824303809912b1 0x2e605c80e28133 0x26c2135c00f023d) (w 0x2aa138c9c1003a 0x9d609c81370212 0x19438180ab13f1 0x5d2032c27500d6)))) (q (q (q (w 0xdb451540ab870a 0xd0417f42758cea 0x84407427b8686 0x2a341168059004a) (w 0x15ec1628203050a 0x834272402183ba 0x284c50688711746 0x139202cc10d0d22)) (q (w 0x4343488871044a 0x1a406e8134841b 0xa0e3778946844b 0xa164f586db13d1) (w 0xa1427e80271385 0xa6e0138928850b 0x2d7a156c3330d01 0x2b8c09a42a38546))) (q (q (w 0x25e2164c06f17e6 0x41c43842d18662 0xca2169ca0d049e 0xcc434042d781be) (w 0x13f44e642e19252 0xb84156889502ba 0x31619380c485df 0xbbe177850f1355)) (q (w 0x1cac2f6857f05a5 0x19ec0bb89e50446 0x27dc162803101be 0x4343488693132e) (w 0x27344de80c50962 0x143c4d584fd0a0e 0x186c4bc82ef13da 0xc6156889505c2))))) (q (q (q (q (w 0x7ac3eb86530df9 0x31606f81dd01c2 0xc44af861b1545 0x38620c81468063) (w 0xc40f5c6e113b5 0xc40ec89fe855b 0x2416541eb83d6 0x15fc0a38bd30882)) (q (w 0x4d410f8ad285a7 0xb543f087330e1e 0x12c408680df1406 0x2f4a10fc2c50d22) (w 0x7ac4fe42e18832 0x12cc25a85b283d7 0x64a177c4cd099e 0x19440f4846f0516))) (q (q (w 0x1edc19488991592 0x1cbc29e8a3f140a 0x66409c89890e5a 0x7a603983db0bc6) (w 0x3f442e83f900bd 0x2b2402888c903f6 0xe3c54182ff0026 0x1e3439987b70fea)) (q (w 0x1f5c3e980ef01d2 0x19440ea83291726 0x162c2c889c30ca6 0xf6c33b85e301e6) (w 0xe14363861104e6 0x24dc4e281e91156 0x1461c8868b018a 0x11bc22984b30ec1)))) (q (q (q (w 0x226456484cd0652 0x1444018abd0faa 0x1a844b4895103d2 0x273419386a3062a) (w 0x15b41ed89c51306 0x146428b80c5126e 0x14620e84c50256 0x11bc02fc53b0f91)) (q (w 0x226456484cd0552 0x1ccc55e87d50026 0x3a61ed88051006 0x133419486510689) (w 0x3a41ed86770bc6 0x260c4e2856d0dde 0x17e297805e81e7 0x186422a83b509a5))) (q (q (w 0x20c01741e987b6 0x12743e587190df2 0x2544080805f03d2 0x664026846f062a) (w 0x4c15388991592 0x1d7c3db8139026a 0x178c3eb87d30e66 0x24dc28c807307b6)) (q (w 0x14437780e9018a 0x107409585170ada 0x3cc4c189c5098a 0x131420e812b0a2e) (w 0xc9c4b4401380a2 0x31449b85190026 0x4e262841d0256 0x2df405386e70565))))))) (q (q (q (q (q (q (w 0x804117822d04be 0x20e44cc877300ca 0x2b2423787c1087e 0x196c55e82a91132) (w 0x1e34399875f147e 0x1ddc4188829105e 0xc9c4e5830f12a2 0x2f344df8263139a)) (q (w 0x160410e89c51306 0x32c03983db0bc6 0x37c49b80d101ba 0xbe4b480d91156) (w 0x22aa026c4b30451 0x4c06580d904c6 0x26fc10e86d9139a 0x16040628937179a))) (q (q (w 0x19a2009c013005e 0x10b2017c0c706aa 0x4241ce405180d6 0x18e129806280bf) (w 0x19603781911715 0x20e45a80d91121 0x18a053c1b91829 0x4c4d640c786fa)) (q (w 0x23f419389fe8027 0x366013899c81a3 0x37600e86d703d5 0x3a64e681eb1379) (w 0xc9c03140f38dae 0x7a628789a68373 0x26e2114c10d04ad 0x140428589c901ba)))) (q (q (q (w 0x3764d381e913ae 0x7a606f85350451 0x502114c0df02bd 0x246a117c27515b6) (w 0x26e2129c91909f2 0x13ec28289c903b2 0x9ec14381a484af 0x2eea0d2c30105fe)) (q (w 0xc94031425f81ba 0x37412b89fa84f7 0x97c4eb4257934e 0xc3c031425784ae) (w 0x18c5618b6684bf 0xa9e01382c08517 0x982154c01118c5 0x4402142618a0e))) (q (q (w 0x9e401d823301f2 0x251c37889530a1e 0x4f42f6857f0662 0x10c420c42b384c2) (w 0x8f42cd8bd3090a 0x3e412882770022 0x15fc349803b03ea 0x67c07c42c18bda)) (q (w 0x2dc13c803d0862 0x15fc34982b30582 0xf6130813d0bda 0x9e420e86d70aa9) (w 0x15fc26d803d05e2 0x1f6201ec2610bda 0xf541fa8989031a 0x7e403982770b36))))) (q (q (q (q (w 0x251c198890f03ea 0x1fc07c86f1017e 0x254c178803b0a6a 0x140427e894d04f2) (w 0x9844a7803d12a2 0x15fc065813d10f2 0x18c411e403d8bda 0x254205fc25100ff)) (q (w 0x12a07cc4f9004e 0x1412c813d85b6 0x245e98aff0c1a 0x2742bf82390016) (w 0x18c41288c5c800b 0x14220861d033f 0x1a4c19883270afe 0x17b42bf81f70ada))) (q (q (w 0x2f5407c809d0a06 0x142c280809c800b 0x141c27e809c83ef 0x160fb800512a6) (w 0x317204ec6d9128d 0x18941fa859d03e6 0x85c20c84410842 0x8f42dc85b704a2)) (q (w 0xc9c14141f78afe 0x85e002895f12b6 0x28fc32481b50415 0x7542688a650fae) (w 0x12c42cd859d07aa 0xbc1b980b4836b 0x22840de816d02ea 0x6d4308857d0172)))) (q (q (q (w 0x85c0318095066e 0x19cc4ac857f0b46 0x1cc4a789510962 0x256c2f4851310f2) (w 0x141c27e8555121e 0xf434985ed12a6 0x27201ec00512be 0x144af803d0662)) (q (w 0x25654984cc807b 0x9441fa84410c61 0xfe2cd8c5d007e 0x1601e80050eb9) (w 0x1b94002831b156d 0x2763128c5c807b 0x7d4220800901c1 0x2f9405b842104ee))) (q (q (w 0x2d62f6857f0d26 0x217a05cc4fd06b9 0x37c2f480af05ee 0x221c4d7899f0296) (w 0x13f448e89d712d6 0x97403a81c5053a 0x3c35984bf0ffe 0xc84000857f0c3a)) (q (w 0x13e401b80630636 0x9dc0fa80330a02 0x17b405b800d17ca 0x3e05c841307f2) (w 0x217c06f85e90351 0x25ac44389af133e 0x2bc27e891d13ae 0x9bc0a38bd9091a)))))) (q (q (q (q (q (w 0x3c2de85b7042a 0x7d427c80330a02 0x2dc0ea803704ee 0x18c2bf869317ca) (w 0x17b4190831b001a 0x21f41da8138801f 0x37c3dd87b50e66 0x132019c91d00e6)) (q (w 0x21f426884cd06ce 0x2c040cc8759147e 0xfe42de81fb15fa 0x17a401983c50852) (w 0xabc33d80df00e6 0x25ac44389af133e 0x13e44c3891d13ae 0x15fc34984fd0a02))) (q (q (w 0x79c00783d50bda 0xc6c00680630642 0x19a2007c005007a 0x95426186b7060a) (w 0x11241fa809d0016 0x143c63180b50882 0x8642db800d0a0e 0x15fc34985ed0b72)) (q (w 0xc44ed403386ba 0x130c182878e809b 0xb2c12a800b002e 0x8542208449013a) (w 0x15fc34985bd028e 0x143c283800d0bda 0x3174233809c802f 0x2d400b860d04a2)))) (q (q (q (w 0x342f6857f0a1e 0xf4007803306ba 0x1d1c2144017800a 0x32143ac87b5017a) (w 0x272448d85e900e6 0x1acc35a86348067 0x1b14005817302ea 0x1ac44558c4507ea)) (q (w 0xe4019835b06ca 0xce4ce89ad07aa 0x22ac52c871d05c5 0x2ea408c8759031a) (w 0x75401b803b0462 0x17a401980b701aa 0x26b44ce80df00e6 0x26fc15785070a1e))) (q (q (w 0x25a44e4891b110a 0x3c00b8321004e 0x3403185ed0afe 0xc7c002803d0636) (w 0xcc45ea4005800a 0x251a006c31f12a6 0x25442ed81b10662 0x141c27e8555129e)) (q (w 0x25544ac800d0ada 0x3618f895b000a 0x3e58280f912bd 0x19dc09c81a70e59) (w 0x254c27e8950802f 0x21e40628063179a 0x344aa890f129a 0x140c007894f000a))))) (q (q (q (q (w 0xce4a8850112a2 0xde00e86ed03d5 0x155201dc3330505 0x243c01d8879018a) (w 0x7437781ea8077 0xdc01d84d5128e 0x253c019801d03d6 0x256c0028955001e)) (q (w 0x3144ce400f801a 0x3dc4e080c9135a 0x14c062826c8067 0x9a40318a79025a) (w 0xc840068005062a 0xc4287800f0036 0x2722002c5070daa 0x25d2006c02709fa))) (q (q (w 0x34018831b0db2 0x842002c00f000a 0x1400789d70636 0x25aa018c6e1001b) (w 0xc418d80378dc6 0x160078005001a 0x3601386d90099 0x2212007c31500c5)) (q (w 0xc64e0899d018a 0x99a01dc0d91355 0x21c42398107059a 0x28341278cb9044a) (w 0x13443eb87cd0e66 0xbd449785a30446 0x7ac33984b10d22 0x16201ec10d003a)))) (q (q (q (w 0x1cac0eb853b0a5e 0x24bc0bb80970526 0x7ac33984b105ea 0x14e06f810d003a) (w 0x8ea02cc00b0279 0x18343188bd30882 0x12410640758afe 0x25e19988848093)) (q (w 0x27635a82d90f1d 0x152c12e81df0b71 0xccc2838882815f 0x13f4064409f813e) (w 0xccc443809f098a 0x9a404fc6bb009a 0x144c04f8092816b 0xccc108809f816a))) (q (q (w 0x2e637680dc816b 0x2d444886e1013d 0x1a4c3168074813f 0x1d62f6800505ea) (w 0x2c205aca21016d 0x2c662f8631053a 0x13205ec00d137d 0x5413540d58c16)) (q (w 0x275c36a804c802b 0x4e00989c081b3 0xb2a00ac0190029 0x662bf81f7044e) (w 0x2d62f6857f0169 0x26bc27e800d1359 0x13f44b4400d92ce 0x13f458a40e192d6))))))))) (q (q (q (q (q (q (q (q (w 0x46607089bf01f3 0x38408c84fd04fd 0x46400e80d48233 0x13e405e400d801a) (w 0xc9c006850712d6 0x360dc821100c6 0x2f607485011355 0x46628584f91339)) (q (w 0x4644cd85011359 0x2f428589aa8233 0xec28789be817b 0x8e201dc0270d72) (w 0xbb44cf405980b2 0x21a096c4fd0a02 0x2a6418088c90716 0x21e34582c5049a))) (q (q (w 0x4b401d86e101b9 0x4b60138ab48077 0xcc4070802704fd 0x4b44df85070066) (w 0x4ac013803b083a 0xb6a019c00d013e 0x1e3c0a3834f0552 0xd435985250d8a)) (q (w 0xbd42ba805d0912 0x145c2f6857f000a 0xb74019803b083a 0x1a4c04f812b001a) (w 0x284c12688c8825b 0x15c3bc82c70316 0x318c505805b177a 0xbc362814706b6)))) (q (q (q (w 0x1417a80350d66 0x145c4d685ed0afe 0x9c019803b083a 0x27c095800d05ba) (w 0x21a01ac12d0d26 0x15e2438485176a 0x16dc0fd848d010d 0x1de45098057161a)) (q (w 0xbc362835b1416 0x15fc00282f50d26 0xb7401389ad0bda 0x2322017c09f001a) (w 0x63419b8ad9036e 0x18b42dc805d041e 0xd401786b504ba 0x23cc00282f5025a))) (q (q (w 0x17b42bf81a3135a 0xcc01d841d0a2e 0x4ac00682dd004e 0xa22017c693013e) (w 0xbc30e8c5d0662 0x9c2f6857f0346 0xbe019800d05ba 0x17b42bf81c717c9)) (q (w 0x8cc044821a806b 0xbd4242862d161a 0x15e00682dd000a 0x15fc00481cd05c1) (w 0x12ec3598bfa80b7 0x3fc30e89c680bb 0x18c412c82db00ba 0x7d411980430022))))) (q (q (q (q (w 0x1a4c0d1805700b6 0xb74013800505ea 0x10742f6857f001a 0x141c4df8beb0076) (w 0x10e013802f0066 0x84c3db83c51235 0x27404383cd0f12 0x2c3412e81fb06ae)) (q (w 0x1224242848d0c5a 0x2fac47980050d26 0x26fc01d89c9092e 0x27c00680270a0e) (w 0x15fc2f68aef0e16 0x10c05b84d707aa 0x1b1202bc02f0066 0x444b482db06ea))) (q (q (w 0xbd434982e10de6 0x3416e8027000a 0x462f6857f083a 0x30c2a58281015d) (w 0x271c359805d0022 0x10c05a8aef00ae 0x141c4df8beb1392 0xcc2bf85ed005e)) (q (w 0x1074013869311e6 0x152c58640118076 0xd411c84ed0c3e 0xec20e844514d6) (w 0x17b42bf801109f2 0xb6c00583550cce 0x1417a800d05ba 0x2c0f280148017)))) (q (q (q (w 0x2b840cf400b8cc2 0x2c02580150c3a 0x2fac00682dd0d26 0x2b400885ed0afe) (w 0x52005c01109fa 0x2fc62e402f80b2 0x1a4c005802f0c3a 0x3416e800505ea)) (q (w 0x4427c803b083a 0x1fa005c5ed0afe 0x15fc00282f50d26 0x24a017c2590bda) (w 0x96427e863117d6 0x44005802f0662 0x2a7463b84d08017 0x26bc4b580df0cf6))) (q (q (w 0x7bc05b83d50422 0x1425784c1023e 0xafc1988b0d03f6 0x13f457f85b700ea) (w 0x15fc349809f0256 0x13e401d841d0bda 0x44005800d05ba 0xa2c0d5814e805f)) (q (w 0x1cc4099813701be 0xc040c3878b031a 0x13d41a980fd024e 0xbc1ab809d0f1e) (w 0x1a2c12e82bf0d6a 0xa5c03a8489091a 0x2c342db861f03f6 0x2c2208aff006a)))))) (q (q (q (q (q (w 0x1a4c2bf85ed0002 0xb1416e812b05ea 0x107404f8005001a 0x4427c84fd0076) (w 0x13e427e80ec8017 0x31448e402f8022 0x278406289248067 0x3410883310dc2)) (q (w 0xbc005803b013e 0x24741988036806b 0xd44e789d7018a 0xec04f800d005e) (w 0x2e005801109fa 0x267a008ca1502ed 0x932017c9cf0066 0x3ca008c1050022))) (q (q (w 0x11c65840338016 0x289409a8397050e 0x1f843c687330e1e 0x139c2da836b06c2) (w 0x43406f84b102aa 0x274c4e789af0d22 0x26fa01ac2c5137e 0x41c12740378172)) (q (w 0x55450587791426 0x115c106403b858a 0x14844e98a65099e 0x87c0f484b1022a) (w 0x284c06f8675058a 0x1e043ea8779141a 0x168c01b804395a6 0x1404287809f000a)))) (q (q (q (w 0x77420e800b017a 0x184c06e4057801a 0x15c05c89ae80b3 0x2c05e850b0a1e) (w 0x2ff43c34057883a 0x16f4087857905fe 0x139c27283f908e6 0x17cc16286930b46)) (q (w 0x107400580bd0cea 0x43434881fb001a 0x32c202dc005013e 0xba461981e106c2) (w 0x5c41438751019e 0x1f843c6870f1746 0xbd449785a300b6 0x2c05e8675058a))) (q (q (w 0x1a4402b800d083a 0x176002809f021a 0x27c2d186d70069 0x2f4280850b0a1e) (w 0x1604006841d0016 0x2644da4035800a 0x13c02d805d0fb6 0x1417a8691006a)) (q (w 0x15c285800d05ba 0x14042878036809f 0xde20e800b017a 0x26409a853b0091) (w 0xbd406f84cf0a42 0x434348867505ba 0x15344d74049947e 0x1e2c3988a9f0092))))) (q (q (q (q (w 0x13c18082d50f0e 0xdc348810d006a 0x1400682c50b46 0x2f4285850f013e) (w 0x8da01ac41d0016 0x143c01a80370962 0x107400580bd0a16 0x143c01989ae806b)) (q (w 0x19a019c5010a16 0x273c2bf803b06ce 0x1a4c01981e9123a 0x143c2f9809f000a) (w 0x3420e800b017a 0xf2019c037006a 0x273c05b857f07aa 0x10c0f481d513a6))) (q (q (w 0x3434985a301be 0x143c2f9809f000a 0xd420e800b017a 0x2f2019c0370066) (w 0x26bc20e800b0dae 0xce28580330a1e 0x1bb4040806f01b9 0x1cdc38b83490d7a)) (q (w 0x42400f80070ef6 0x29f40b181050202 0xbac41d81390266 0x14e43c0870f0e62) (w 0x24bc33a827506da 0x35c00282c505ea 0x1e04f819b001a 0x10941eb89991785)))) (q (q (q (w 0x4e409984cd00d6 0x24bc39887d50fde 0x26ac04f800505ea 0x7e00589f70066) (w 0x27c03983311251 0xd600580331356 0x262c1ea80b716b1 0x2b4c4bc81d5006a)) (q (w 0x14dc00f87811702 0xb140cd8007137a 0x35c019800b000a 0x26b2003c00d013e) (w 0xba00fc9af09fa 0x874018802f89fa 0x9241a38a990412 0x1d4404081670286))) (q (q (w 0x266437c871b0e6a 0x92c3088be50f06 0x191c32684b307aa 0x7c29f80e3099a) (w 0x4d408281010212 0xbd449785a3045e 0xdb406b80330256 0xbac39887791426)) (q (w 0x13413a87810faa 0x34162800b000e 0x2a6200fc09f000a 0x9241a3806d15aa) (w 0x1c6c39a81430102 0x4bc4cc816302d2 0xbd449781050212 0x1de4509836d01ae))))))) (q (q (q (q (q (q (w 0xb1413a878105d6 0x1cc02c89a08063 0x2894023828715aa 0x18445f280310602) (w 0x12d41ea80250496 0x1334323864d0966 0x24bc2d1853f01c6 0x284c06b803305ea)) (q (w 0x9d43c087d50ef2 0x27c002800d058a 0x246419880c08063 0x7c018899b00e6) (w 0x2c003804d0066 0x13e45564007813e 0x2f2c005804d000e 0x1b9416840078016))) (q (q (w 0x26ac4f280c51252 0x27c00589bd0066 0x61200fc4f9001a 0x13c427682c70392) (w 0x15fc1698aff09d6 0x1a4c0d683310063 0x27c095800505ea 0x2c019800d05ba)) (q (w 0x15b40028add0bda 0x3404f800b137a 0x1bd400f8beb09f2 0x2c200fc00b1172) (w 0x1b5c00f40358296 0x2dac0148896803f 0x4cc09c810500de 0x1672014c3af031a)))) (q (q (q (w 0xcc00682dd007e 0xd201bc5ed0afe 0x1a4c169857d0826 0xcc005800505ea) (w 0xdc0d685ed0afe 0x7e003801e806b 0xde01984fd133d 0x3404f8033005d)) (q (w 0xd411e402f8662 0x1a4c0c280a5074e 0x17b42bf800505ea 0x74c24a87be806b) (w 0xbd434980308077 0xb7404f812b000a 0x17b4019800b001a 0x104c27680348063))) (q (q (w 0x7240188091177a 0x1a2c353803b095e 0x41408081091196 0x1cc40bb802901fa) (w 0x1a4c2d187810e1e 0xb1416e82f5125e 0x2c0268675000a 0x17b42bf8581098a)) (q (w 0xdc19888ad123a 0xbc006809f01be 0xd60d6816a8063 0x204c01a80111195) (w 0xb2c0048bd30826 0x9e405b80b50072 0x2b4c50581d506b6 0x1a4c456891d0062))))) (q (q (q (q (w 0xcc005800505ea 0x3404f8037098a 0xcc401785ed0afe 0x13e44d7402f89fa) (w 0x352017c02f09fa 0x1c00f802f0016 0x4c198891a803f 0x7c4ce809f0a0e)) (q (w 0x7e40ba40138066 0x4ec19e82c10012 0xbd400c81f7016a 0xb7404f812b000a) (w 0x6f4019800b001a 0x141c003801f1156 0x4c19885ed0afe 0x1b644e640078d26))) (q (q (w 0x7c00389690016 0x26fc00589de800f 0xab2003c01f000e 0x27f2004c00b0daa) (w 0x1b5c005c0090016 0x6600489ee8027 0x3402985071371 0x64003809f000a)) (q (w 0x182a002c00913ae 0x2400289250662 0x2406e80130016 0x23342b189c0800b) (w 0x26198826c800f 0x249412986d50535 0x13f407b400b898a 0x249436a800b1252)))) (q (q (q (w 0xa42005c92517c2 0x414032400d8d0a 0x116455340138d0a 0x20c438786530ca2) (w 0x6606f8829147e 0x2e0058183124d 0x18a00fc0ef00c5 0x7c4031402f8646)) (q (w 0xce0f980628063 0xd5201aca5500c5 0x2e54031403785ba 0xee52780628073) (w 0x2cc201ec6ab00c5 0xb74069403f85ba 0x11e16e80e68087 0x18a024c26300c5))) (q (q (w 0x2ac031404f8216 0x15e068806280a7 0x1661f18a730485 0x8c2688655154d) (w 0x144d94023804a 0xb1460740259376 0x1760848cd480b7 0x183a031c06f0281)) (q (w 0x196162830103fa 0x20e409881590dfd 0x2c0409282a51332 0x167c2fb899d00e6) (w 0x18a42d686510af2 0x7540ed89c90ba2 0x1a3c1628983138a 0x246c1d783030406)))))) (q (q (q (q (q (w 0xd7c00289c30662 0x202425287870372 0x19e3c587310f12 0x37432085d1166d) (w 0x1a3c03381cf05d2 0x270400289c30406 0xebc18182c5072e 0x1294198891b0372)) (q (w 0x8b2033c7891012 0x1ae2e886291906 0x1a417486411392 0x270c101868f03b6) (w 0xebc18182c5000a 0x1b6198891b0372 0x27141af806700c9 0x270c101868f1306))) (q (q (w 0xebc18185c7000a 0x1b4198891b0372 0x1b637089be80cf 0xb9203ac8df00c9) (w 0x16b432082e903aa 0x1a3c16287891012 0x18a42e882730406 0x184401589c11392)) (q (w 0xcc448d81b90d8e 0x144e183af0606 0x302c036407f8702 0xe2c46480fd035a) (w 0xb1454c8baf0602 0x37c05389ac80db 0x271c036807f0196 0x27040e5861d1392)))) (q (q (q (w 0x1b1430886b30056 0x1a3c0dc88f30d8e 0x246c1d783030406 0xe0400289c30662) (w 0x1b41c3898480ff 0x72c07580731392 0x27044df850b0232 0x1acc0158507138e)) (q (w 0x5bc6098c150c22 0x23cc06f80db135a 0x80c34781b90256 0xcc448d83af0606) (w 0x2061ea80051386 0x141c0398985137d 0x194426889ad0232 0x174431485ad0c82))) (q (q (w 0x246c00289c31392 0x1edc3c38a3f07aa 0x80c34787891012 0x246c1d783030102) (w 0x21e00289c30662 0x8b4155806900c9 0x1dfc25280898456 0xd6c1ca80cd05c6)) (q (w 0x40454c8983138a 0x1a3c04383010212 0x2044e485d10406 0xebc18181b9058a) (w 0xcc448d80051386 0x19440df81188123 0x29a425285ad039e 0x1a3c17187790efe))))) (q (q (q (q (w 0x190429140938406 0x1a4116806b0eb2 0x22ac049836900ea 0x1ad412e89c700da) (w 0xe54066861f0d66 0x1ac436386c50c52 0x27144e485d10122 0x7444e0898311e6)) (q (w 0x40454c83d50102 0xb1404383010212 0x246c101868f0372 0xc0c00289c30662) (w 0x19c1734069875e 0x174431485ad0c82 0x1fc45580db1392 0x1e1c3c48a591012))) (q (q (w 0x1a3c0dc82c50256 0x246c1d783030406 0x1a400289c30662 0x36c03382e280d7) (w 0x1a4095807f1156 0x40454c8395019a 0xc040848983138a 0x1a3c0dc82c500d6)) (q (w 0x270c198891b0406 0x19e1d78303000a 0x73c06e85d10111 0x334033877f094a) (w 0xc041ca81010212 0x260c4e2806b1532 0x80c34781b9058a 0xcc448d83af0606)))) (q (q (q (w 0x2732033c0051386 0x19e4e480670daa 0x75c54c839500c9 0x12940e7806583b6) (w 0x1a63bc877f1426 0x92035c6db04ad 0x740f5406d854e 0x1fe00d824480eb)) (q (w 0x1b0a040c3fd05dd 0x19c04b408796aa 0xa24048c9cb0113 0x25e0c982d68127) (w 0x272a038c06700e1 0x9c0494099804e 0x276204fc2a7013b 0x1dc4e540a59776))) (q (q (w 0x29e019803880ef 0x16203ac6d900e9 0x31cc0bf405981ca 0x107403540ab947e) (w 0x34039894c815b 0x2d4c599818f0442 0x19b400d800b015a 0x6c19d40ad8cfe)) (q (w 0xa3c02740af8d3a 0x3f41d083c30312 0x21a058c0c70002 0x2402018c61f0062) (w 0x15dc0a2828d0942 0x31c058803110c2 0xf6c1ea8563015e 0x4440058073026a)))))))) (q (q (q (q (q (w 0x1ccc0398221031a 0x2c2f5869f1062 0x8840cb867f0cda 0x19b400580730bd6) (w 0xc659980ad0cfe 0x21e0b08a511491 0x20c40c7878d0349 0x584043800d1136)) (q (w 0x52056c2c5020a 0xb0c04940af851a 0x9c4424093803a 0x1c2058c4fb0a22) (w 0x1c627d80b1004e 0xa9c28384f70131 0x13fc15340b189ee 0x45c02d40b59666))) (q (q (w 0x11e1ed886d008e 0x32405bc4fd1125 0x27205cc0b50162 0x27605a80b909fe) (w 0x74005815d1335 0x1c408d80890662 0x2b4a044c09d0162 0x1a943df40b580ca)) (q (w 0xd6c26386c50b52 0x282c177842b17e6 0x1ccc52c8a3f0f6e 0x1a3c162872d0e5e) (w 0x81c2e780df0cf6 0xe9c60540b98936 0x50407e88b70396 0x21a41f680b9026a)))) (q (q (q (w 0x27cc48389a908da 0x1c405889bb01be 0x28d446989fb013a 0x28d41b183af0ada) (w 0x21a205cc3af0ada 0x2b640c6819106c6 0x115c2988a88817b 0xbbc17e8bf304ca)) (q (w 0x284c3db8a0b15a6 0x1cac3978a59147e 0x65c031819d0e5a 0x1a3c16282f5125e) (w 0x2fe2e780df0cf6 0x2b1c15a83a7053d 0x2fc45b83810396 0x2e42bb848108fe))) (q (q (w 0x241c4d4846d13f6 0x28d41b1886913e6 0x2f446983af0ada 0x274095833b1376) (w 0x13f403880b105ea 0x278a044c0890ac2 0x2c4044827109fa 0x1427e89c28113)) (q (w 0x4ac1e540b9803a 0x28640ff40bf813a 0x16dc2de83a10c5a 0x2fc15f85f102b6) (w 0x104c05e88d3146a 0x27ac2b0857f0d2e 0x2e408d890713c6 0x15b417a8089004a))))) (q (q (q (w 0x22604e80b1075e 0x91c2ed80fd0591 0x8fc11a89fb10d2 0x55c4fd40b9857a) (w 0x164268805f0326 0x296451f8a050e62 0x19e423687870f16 0x1661ed80df13e6)) (q (w 0x3f427a865f08f1 0x11c41e1838b144a 0x15b451a80590d16 0x104c05c8697075e) (w 0xf6c062800b120e 0x26a44dd856101be 0x224058811b00e2 0xe9c08940bf813a))) (q (w 0x2e405f862d041e 0x37c08d85610826 0x31400588d307b6 0x26a404480b11376) (w 0x54a05cc09d00e2 0x28c6058187023a 0xf0c1fd837508e2 0x5fc5610892))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163),(1,725166958697775132),(2,2040039),(3,8412728730129971986462),(4,136902620815432),(5,1376296),(6,299616552193001333677013278740),(7,16711606324),(8,25692367139172750872272921),(9,299616552193082411114689667089),(10,14631420108),(11,42040648717225507679179721829435736072),(12,113945538598221894226714649),(13,139103321989303),(14,16979255381),(15,86321663090740),(16,287233524986002379870711488553),(17,6896781871367752692412705476255749),(18,116556286443604),(19,2072663),(20,693304758610789744546911821844),(21,3984960646211910934569),(22,13422764104),(23,12953395252),(24,2821350557471269979788301100846383104017014804),(25,125905155432500),(26,139104999415860),(27,100067571884085),(28,1139516819603882036),(29,139104999710772),(30,139102919041076),(31,524947029663308465354104545305),(32,16644489270),(33,8264825944947502260245),(35,266421886784030770645902954952222596335493232713965592),(36,76472970819325192528101428),(37,9335160511064878801074),(38,138555176222816),(39,1139506374780403764),(40,99135754491495030840303621),(41,9334773163559008436276),(42,136352864993385),(43,138551418126388),(44,51678768886263757938761660063717695513),(45,93091568137790504435097629),(46,10330424401798520537095),(47,10330505474288394600455),(49,10330505473189151449105),(50,51509978423461958606037370452352213017),(51,1121513967912140825),(52,420608613777408224050357625126673914839065),(53,991304),(54,1139528367696822356),(56,139103322054849),(58,5839167553),(59,136353804124257),(60,1121519465470361654),(62,84632186827337429963423764),(63,1139534413735862326),(64,56494542842847369755120428590750138374),(65,702645112270397461),(66,8301976199304294498320),(67,4464580470439084851220),(68,626465669593577049211279958069),(69,9150287705672744869909),(70,1013431975909269663),(72,117660697165910),(73,16980295765),(74,1481734860644581396),(75,462801633332154303797860385392543005720580),(76,139104865665144),(78,16980385816),(79,2072790),(80,68009641311114617072746632),(82,16644833400),(83,9335083931724506243124),(84,8486204919017993052181),(85,8458022326779689454908237087744053),(86,1382810918582954328807786286556094600092786708),(87,139103523422412),(88,16980386005),(89,684608721716158485),(90,422001312653388216167025805186986580164633),(91,1013428123859877912),(92,42041865976275977959868354312383406110),(93,126457259827241),(94,41210631961201157467338720013977903129),(95,42041399441235572031605854828303220895),(98,3726625148993387438105),(99,139101174472756),(100,1139528367697231896),(108,138555177042016),(112,1121501866774675520),(116,138552828133500),(117,126457260343401),(120,8744783623816507539616),(122,14228070484),(124,16711868481),(125,1572985),(129,16644735060),(136,10604191774),(141,1139547059529613432),(144,1044961022799651021),(145,9150553421901131186296),(148,5829873772402676318229),(159,34730280319139297086324912641604313245),(163,9076843046387410649286),(164,307041169819187842248950194204),(168,2454463750954141532807764686045201),(173,1139537714687090857),(174,3800421132487614603289),(175,31133566480215799031472148),(178,900805695502098460),(187,84627943648308485461057558),(188,136347764326487),(189,299617156655902133792211673110),(190,9150598490336890331256),(192,126457259958377),(210,421970740409485156754903997205410333556758),(215,1032478869355378396349382189109),(217,10330505459994743455761),(220,16711688244),(221,71636529581036133147615374),(225,16979435581),(229,1139536611484385437),(231,89464311009554755215458329),(236,8120885333),(246,1067476821644779680),(264,1572961),(272,299617157098853675141968330760),(276,31133566480215799031472153),(294,1396146124611641369),(299,917576),(301,107598678099293235598630980),(302,102266259734690),(303,12953509940),(313,16980402364),(317,12953264180),(322,139103657795686),(330,8781695141208259223750),(337,46690999544097253047429879964759146516),(339,16980295801),(347,262474421489152474352848510994),(348,869296994543542434),(349,869296994543485073),(351,1040457422433755271),(353,139102583201877),(356,279805883643336815767372070929),(359,139102583947348),(367,6896281739058667973788143892611076),(375,6896306499370610955911931900362758),(393,136352327729265),(398,16644571256),(404,12544240880419607224340),(413,1116992774421545013),(430,16913268832),(433,1013431975841890449),(464,869299742987010207),(484,136896714375192),(505,105015575683230),(568,1139516821281816738),(614,1531274456545656852),(676,262472608284849956897687650308),(729,262470492295739760873408970758),(735,10367453008382134755353),(773,1572989),(785,130307430383788),(832,16913006716),(854,76471679389625041353441425),(885,15906668685),(893,2433305),(903,3547445),(920,3514649),(921,3547417),(943,3547433),(966,3547447),(987,3481929),(1027,2941225),(1031,257522057164172478927826354196),(1033,1008926177124515936),(1051,1117012568181407864),(1058,900803498021822473),(1067,139104999997644),(1101,36574359943351278141587476),(1140,8744783615018199654548),(1150,2064505),(1151,125357748330601),(1175,1491011),(1220,27808430103891370167140360),(1228,14647012062339038109700),(1282,3416421),(1285,11363577188362450542617),(1289,3383607),(1292,100067437764742),(1293,3456759802112509794809503356636015011421011972),(1306,9150310206077084893214),(1311,3416405),(1318,10201341976),(1321,139104999801005),(1332,3383655),(1334,15033376864),(1336,16643981377),(1343,1040445326731427912),(1344,9334921792243591536797),(1357,8191210140077483212833),(1379,869298093920936096),(1385,11363577185613537116185),(1388,3136194219649335025689),(1391,2924873),(1396,3579051186508106293273),(1401,2029313002488157380616),(1402,16912449633),(1406,279796513545776008663348224020),(1408,89464679944432381115809817),(1412,138555109081201),(1413,16644022392),(1415,12581147876616525348872),(1418,1835073),(1420,11437512784544503373843),(1433,10201538584),(1438,41211057931422660685249863994376003623),(1477,299617157098853675141968347144),(1483,881448370657337264750505599044),(1484,99135754491495030974652441),(1491,15680200863405396246536),(1494,13134604256868827963460),(1496,886400735277397600362400391175),(1501,2031713),(1507,14227873876),(1508,16912351329),(1509,2064481),(1545,139104060186781),(1573,1693419988264484949),(1575,1139534415481462938),(1584,119687567270473414545522717),(1612,9076798001593970114583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612937 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2fc1de80f10d8d 0x28d408d85810882 0x241c46983af0ada 0x96a060c0890162) (w 0x123c308842d15be 0x90403085770d8e 0x19e42c089fb0bf6 0x37c2bd880f03aa)) (q (w 0x2e44f585c907b6 0x31400583bb0772 0xe2c16282fd03f6 0x28d402c868b0182) (w 0x1c44d483af0ada 0x158404e80891376 0x158405e80b10236 0x274058811b1376))) (q (q (w 0x2e6198800a80b3 0x8a44d140bd818a 0x144cd8009122e 0x2f427e82ce8013) (w 0x1c404480590012 0x3d2004c09d0162 0xd8a02cc0090162 0x4fa044c565036e)) (q (w 0xe9c540833b0572 0x72c2bb861f04b2 0xae405f40bd9826 0xcec30f86b50742) (w 0x226c1ad86c70d8a 0x4ac16282f50bca 0x2416186850d3a 0x30604e805901be)))) (q (q (q (w 0x8842e182950301 0x11ec433806f032e 0x15dc45a84a108fe 0xbd405e80c10ac2) (w 0x1a1434e812b00e2 0x158404e80df0cde 0x44400480590586 0x2342037c0090002)) (q (w 0x7040db884902a2 0x19bc342806f031a 0x27402c80df0012 0x2eb45cb809680df) (w 0xf6c00c81e30156 0x25e4148a05147e 0x25c055c6db13c1 0x21c418873300be))) (q (q (w 0x1a141628c4b1136 0x27403780df0cde 0x23fc004805908da 0x17e004807100de) (w 0x16f40b2820f0395 0x1a5c209857f031e 0x23fc000818115b2 0x170c2f585e5124a)) (q (w 0x164161809d00e2 0xd8a037c05f0012 0x4c0068863031a 0x158402f806f015a) (w 0x1ae402c82c301be 0x19bc342809d075e 0x147c0d7400d8012 0xb7c2c584c70292))))) (q (q (q (q (w 0x18444d0801903c6 0x69460980bd0212 0x11b42b682f5114e 0x1584475869d0256) (w 0x21c162889b0586 0x281451f88310f1a 0x23140db8c4b1052 0x19bc34289a5015a)) (q (w 0x2c44cd80df0012 0x3435c83af013a 0x22442c401380e2 0x269405688c5032e) (w 0x27406f866f0d0a 0x2c44cd86b9075e 0x4c00680710012 0x286c63082de80b3))) (q (q (w 0x11401181011332 0xd7c02c822102f6 0x1e343878a3f0026 0x21c418882904ca) (w 0xbd44978c4b1136 0x19bc342846d058a 0x266c06f8009134a 0x2740588071001a)) (q (w 0xe8450c80be8027 0x15fc15f815b0b7a 0x60402a869714fe 0x170c475869d036e) (w 0x2142bb402391fe 0xfc56c81bd0322 0x15840098023118a 0x344cd801d0586)))) (q (q (q (w 0xbd4058809d0012 0x1ac4d4400980e2 0x1c400e899d09fa 0x9c27b899c801b) (w 0x4c006899a8027 0x13b42bb400d80e2 0x18743638147077e 0x4e34b857f0242)) (q (w 0x8e62780370095 0x1a5c01180130029 0xbd447f81810afe 0xde2e1800900e2) (w 0x174c01b82c300d9 0x9c4e44037801a 0x342f2803709ee 0x8c0098836806f))) (q (q (w 0x173c4f586970afe 0xdc2e182f513f6 0x3aa009c009001a 0x278a01fc0050662) (w 0xfc4fd80130bb6 0x3601b800d00e2 0x3404c8071007d 0x16fc031400d806e)) (q (w 0x162a009c35b116e 0x231446683db0032 0xa9a01bc829140a 0x9c048403f89ee) (w 0x26ea013c4f7007e 0x63451a803f95b2 0x1161d7856d09fa 0x12e37580a10c45)))))) (q (q (q (q (q (w 0x16636286b30029 0x1841f9804b0c3a 0x304c1c081350786 0x21a445b8731057a) (w 0x6440c7800b0f16 0x41401f8011049a 0x26a44dd88d301be 0x114004807105ea)) (q (w 0x90201fc4fd004e 0x1ec01181fb0b26 0x48c279830103de 0x1de40c48a1301fa) (w 0xe84505809b0676 0x294c360835b08e2 0x26ec16282f50d8a 0x12b415d86b30d16))) (q (q (w 0x11427e857700e2 0x313c0a68563004e 0x401f8009002a 0x2400a86b310ae) (w 0x304c00986c68047 0x8c253846510d2 0x13f44d489bb0aee 0x1c4022803f0ac6)) (q (w 0x21b2009c0b7004e 0x8e1ad838100b6 0x6f447480cb0651 0xf6c023858b0ca2) (w 0x1b1c308861d1112 0x22044148a05147e 0x20c438788830046 0x1a1403880270d3e)))) (q (q (q (w 0x8c02c866f001a 0x20c438780091106 0x19bc34280270d3e 0x18740554023801a) (w 0xd6c36386110b16 0x1944418870f1416 0x281451f80df09a2 0x19bc342869f1052)) (q (w 0xd6c0048059001a 0x20c4011870f1416 0x3433786850d3e 0x2402c403f8026) (w 0x1c3c0118a0b06b6 0x19bc342869f1062 0x2332022c013001a 0x11941268007011a))) (q (q (w 0x136c02286c70c3a 0x8c505835b0f1a 0x1a1434f88310e1e 0x116009800d0cde) (w 0x2bc023c1ed0d8d 0x2b2025c1b70ac6 0x162c01b83db134a 0x160406f8829140a)) (q (w 0x19bc342869f0032 0x642c4803e8033 0xd6c02285810096 0xebc35c8ad31416) (w 0x1a7c418870f0012 0x34337868500e2 0x4c07a80130046 0x19c4e54009804e))))) (q (q (q (q (w 0x24064801d0586 0x9c00482cf004e 0xccc28489ba8013 0x13fc15384ff0126) (w 0x3613d80098012 0x4e00481b90205 0x4a00cc009005d 0xf6c00b40138162)) (q (w 0x5e4f188931352 0x6ca011c6db0105 0x22c0c7839b0546 0x22dc46989a910d2) (w 0x41409440279126 0x19b45998b8b0442 0x5a017c8450d0a 0xde0c681bd0116))) (q (q (w 0xfe06580490115 0x20dc23d812309e9 0x15dc32c865f003e 0xd4024803d008e) (w 0x65c46988b70ac6 0xdc01f80170322 0x26a44498073018e 0x2c0200bc00b0372)) (q (w 0x3f410181350df6 0x11ec2e084f5050a 0x1584158857708fe 0x197c563801513f6) (w 0x72c139861d0cb2 0x31c6098035007a 0x344498073120e 0x1c400481b91352)))) (q (q (q (w 0x2cf200fc0190016 0x15dc57e847f08f6 0x13c2b082b1158e 0x187c30e801513f6) (w 0x1b1c13986590d66 0x6400580c70076 0x65c03889a9120e 0x34449801f116e)) (q (w 0x21a400b80090372 0x3400980190372 0x23a00fc0710012 0x304c235827d014e) (w 0x7c065808b00a6 0x640dc8869002e 0x1c4004800d0026 0x2c6410085b2803f))) (q (q (w 0x2bcc23685311426 0xb24395868b0736 0x187400a89fb004e 0x1b1c08281390d66) (w 0x28d445b808b0076 0x7c0c681bd036e 0x31c1d7856d002e 0x224c03989f30026)) (q (w 0x2c03889a9001a 0x240dc88690032 0x20dc14c81ba802f 0x15dc2b18561075a) (w 0x1acc35a83bb02fa 0x31c01d86c70d5a 0x5c0e081b9120e 0x240dc82f500aa))))))) (q (q (q (q (q (q (w 0x2aa00bc01900e2 0x19b426886510b16 0x312c4148a05147e 0x1a00fc6850bd6) (w 0xa409a8577020a 0xf6c444803100e6 0x1ccc308801d003e 0x5430e84651062)) (q (w 0x1b1c01d86b3001a 0x17ac6258009018e 0x5c34280190016 0x6dc01740078026) (w 0x124011401d8382 0x5430e80070196 0x1acc06386c7001a 0x6400980090076))) (q (q (w 0x11043114007802e 0x6f400e401f84ee 0x4c0068071031a 0x7600b80190016) (w 0x16dc0e781750151 0x11fc23d8b33011e 0x165c00e85770942 0x75413b801f0066)) (q (w 0x1b1c00680cb0072 0xec32c80c704e6 0x312c418875f0012 0x6400585eb0026) (w 0x158422080170d0a 0x326403e401f800e 0x15dc250847b1666 0x1964038800d003a)))) (q (q (q (w 0x1ccc004803b0cbe 0x17ac0098c4b1062 0x5c34280190016 0xb400f80070ac2) (w 0x46a003c071002e 0x131400382c30372 0x204a003c0090026 0x262b185690ace)) (q (w 0x1e2005c5cb0041 0x1b74536400d82be 0x3ec003807e8027 0x3144f040138026) (w 0x660ae895a802f 0x29c2009c01311f9 0x1a1c034401d81f2 0xa845d3401f8406))) (q (q (w 0x8603283c30f12 0xba2011c21112d5 0x80c00f83a70042 0x1a1c1c081cb058a) (w 0x22d44ad800300e6 0x24bc12b89e913de 0x1437080038002 0x2ba446840218636)) (q (w 0xc6c001402792b6 0x2ec0104003800a 0x9a010c0050a02 0x37c01086e10636) (w 0x8c5e3867b0a6e 0x8c05c801d09f2 0x70c0054021803a 0x26c44a786790056))))) (q (q (q (q (w 0x5c12b400b804a 0x2e418d800b0dc2 0x7427c80230042 0x3f454d400b949a) (w 0xe840bb81390146 0x1cc400a800904ba 0x1acc35a861d0c3e 0x19436286c70f16)) (q (w 0x282c56988cb06b6 0x267c039801f0022 0xc6c4a982030a02 0x26bc021898713a6) (w 0x221c00289d10d0e 0x344e740018002 0x10c00289d10002 0x8c00580b9135e))) (q (q (w 0x2f2c000c01d09f2 0x6052800101b2 0x26003801b12b9 0x2c22005c3dd00a1) (w 0x464bb800d8012 0x13f44fd8001003a 0x13fc05240018002 0x600085030002)) (q (w 0x5625a84b3056d 0x2e1ee80950015 0x29c44fd80110149 0x2e410880e08023) (w 0x4427e8b1509b6 0x12d42018548802f 0x1fcc2678b990ae6 0x1cbc3998a3f0f6e)))) (q (q (q (w 0x262409c83d70e5a 0x2342005c00b00e6 0x2ec0ca819b0006 0x3144f080050cf6) (w 0x2ec2001c6e5134e 0x29a426782ef0ca2 0x1cb43958491147e 0x262409c800b083e)) (q (w 0x2f22005c68700e6 0x2c0d089750006 0x263c4f789a70166 0x19ec370889113d2) (w 0x1405d84f9178e 0x2e58784cc8007 0x1edc26780151731 0x2c396872f147e))) (q (q (w 0x80c05a400b80e6 0x56387878d0d0e 0x1eec3eb80811731 0xc6c4a9805d002a) (w 0x27444e989870016 0x2e33d80df000a 0x8142d888071601 0x124c26682ef083e)) (q (w 0x1f5c00a80788037 0x25ac005863b0036 0x274c4c380bb0dc6 0x19ec4cf888701be) (w 0x275c31484f9135e 0x13f400189d10d0e 0x440008017000a 0x428180108003)))))) (q (q (q (q (w 0x1dc000c0110a02 0xc00689d88007 0x272a001c97713f6 0x1b8c001400b82f2) (w 0x404f400393f6 0x345e5835c801b 0x404f804c801b 0xc00680118ada)) (q (w 0x1b540088002802b 0x6405c400d801a 0x27a44ba83c90636 0x272436c89a7000a) (w 0x54001800d0002 0x420e82568003 0x15c000c013001a 0x4c18e40038d02))) (q (q (w 0x24052400589f2 0x6e40098003000a 0x2a001c001000a 0x132002c0030026) (w 0x27a002c00515ea 0x2c2c001c0050006 0x412f40058026 0x6e4305400992ee)) (q (w 0xe00080050006 0x25d2002c0010371 0x2eec00086e50372 0x4007400b8dc2) (w 0x3600589d68003 0x3400984fd13f5 0xc03a89b8801b 0x27ec0028974801f)))) (q (q (w 0x3c00189b903b2 0x1b8c006c00d1392 0x4c00289d8801f 0x2e005800f12d6) (w 0x1b544ff80070625 0x2c27e800d0026 0x1b5404f80e8800f 0xe00680070006)) (w 0x3c4a380050081 0x4c00440038006 0xc000800f0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h63 h64 h92 h108 h110 h120 h122
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,Z944,Z1774,(R Z2699 u120 120)⟩,⟨⟨(R Z270 u5 5),Z3928,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u57 Z3001 57)⟩,⟨⟨Z515,(R Z4009 u120 120),Z515,Z515⟩,(R Z1365 u28 28),(R u108 Z2257 108),Z3325⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,Z1542,Z2541,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,Z993,Z1822,Z2799⟩,⟨⟨Z344,Z3945,Z344,Z344⟩,Z1182,Z2046,(R u108 (R u92 Z3088 92) 108)⟩,⟨⟨Z555,Z4027,Z555,Z555⟩,(R u92 Z1430 92),(R u37 Z2287 37),Z3399⟩,⟨⟨Z796,Z4106,Z796,Z796⟩,Z1582,(R Z2592 u122 122),Z3632⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,Z1038,(R u101 Z1889 101),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z443 65),Z3965,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1231 u120 120),(R u121 Z2106 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z642 u5 5),(R Z4046 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1449 21),Z2353,Z3470⟩,⟨⟨Z823,Z4125,Z823,Z823⟩,(R u92 Z1649 92),Z2646,Z3665⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u21 Z1078 21),(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨Z477,Z3986,Z477,Z477⟩,Z1305,(R Z2191 u44 44),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z692,Z4065,Z692,Z692⟩,Z1507,Z2413,Z3517⟩,⟨⟨Z901,(R Z4144 u120 120),Z901,Z901⟩,Z1729,Z2662,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,Z1788,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,(R u21 Z1141 21),(R u101 Z1998 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z520,Z4013,Z520,Z520⟩,(R u92 Z1372 92),(R u108 Z2262 108),Z3335⟩,⟨⟨Z775,Z4086,Z775,Z775⟩,Z1547,Z2560,Z3577⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R Z1842 u44 44),(R u63 Z2811 63)⟩,⟨⟨Z376,Z3950,Z376,Z376⟩,Z1194,Z2055,(R u57 Z3111 57)⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,(R u92 Z1434 92),(R u101 Z2322 101),Z3427⟩,⟨⟨Z804,Z4111,Z804,Z804⟩,Z1591,Z2610,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3897,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z455,Z3971,Z455,Z455⟩,(R u57 Z1245 57),Z2135,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z648,Z4051,Z648,Z648⟩,(R u21 Z1467 21),(R u63 Z2385 63),Z3491⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4129 u120 120),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2650,Z3689⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z491,Z3993,Z491,Z491⟩,(R Z1312 u28 28),(R Z2195 u44 44),(R u64 Z3276 64)⟩,⟨⟨Z697,Z4069,Z697,Z697⟩,Z1517,Z2426,Z3524⟩,⟨⟨Z920,(R Z4150 u120 120),Z920,Z920⟩,Z1750,Z2666,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1801,Z2753⟩,⟨⟨(R Z297 u69 69),(R Z3936 u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),Z2016,(R u57 Z3015 57)⟩,⟨⟨Z530,Z4019,Z530,Z530⟩,(R u92 Z1422 92),(R u108 Z2267 108),Z3341⟩,⟨⟨Z782,(R Z4096 u120 120),Z782,Z782⟩,(R u63 Z1560 63),Z2567,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1015 u28 28),(R u108 Z1846 108),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z403,Z3954,Z403,Z403⟩,Z1201,(R u57 Z2067 57),(R u57 Z3124 57)⟩,⟨⟨(R Z586 u28 28),Z4037,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u92 Z1438 92),Z2336,Z3437⟩,⟨⟨Z809,Z4116,Z809,Z809⟩,Z1609,Z2619,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3901,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z463,(R Z3977 u120 120),Z463,Z463⟩,(R u121 Z1265 121),(R Z2141 u44 44),(R u63 Z3237 63)⟩,⟨⟨(R Z665 u69 69),Z4055,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3500⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4134,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3710⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u57 Z2951 57)⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,(R u92 Z1328 92),(R u108 Z2205 108),(R u64 Z3280 64)⟩,⟨⟨(R Z721 u110 110),Z4073,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1524,(R u64 Z2451 64),Z3545⟩,⟨⟨Z927,(R Z4155 u120 120),Z927,Z927⟩,Z1757,Z2677,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z1813,Z2770⟩,⟨⟨Z332,Z3941,Z332,Z332⟩,(R u85 Z1169 85),Z2029,(R u121 Z3040 121)⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,(R u92 Z1426 92),(R u108 Z2273 108),Z3373⟩,⟨⟨Z789,Z4100,Z789,Z789⟩,(R u63 Z1571 63),Z2586,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1026 92),(R u37 Z1873 37),Z2875⟩,⟨⟨(R u1 Z414 1),Z3959,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1219,(R u57 Z2083 57),Z3158⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4041,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1442 92),Z2345,Z3449⟩,⟨⟨Z815,(R Z4120 u120 120),Z815,Z815⟩,(R u92 Z1633 92),Z2642,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u121 Z2935 121)⟩,⟨⟨Z472,Z3982,Z472,Z472⟩,(R u121 Z1280 121),(R (R Z2168 u110 110) u122 122),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z674,Z4059,Z674,Z674⟩,Z1496,Z2400,Z3509⟩,⟨⟨Z896,Z4138,Z896,Z896⟩,Z1724,Z2658,Z3716⟩⟩,⟨⟨⟨Z173,Z3924,Z173,Z173⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u57 Z2955 57)⟩,⟨⟨Z509,Z4002,Z509,Z509⟩,Z1358,(R u108 Z2252 108),Z3319⟩,⟨⟨Z731,Z4077,Z731,Z731⟩,Z1536,Z2488,Z3563⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,Z1765,Z2688,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,Z1775,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z271 u5 5),Z3929,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R u57 Z3002 57)⟩,⟨⟨Z516,(R Z4010 u120 120),Z516,Z516⟩,(R Z1366 u28 28),(R u108 Z2259 108),Z3327⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,Z1544,Z2545,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z1828,(R Z2802 u120 120)⟩,⟨⟨Z346,Z3946,Z346,Z346⟩,Z1188,Z2048,(R u108 (R u92 Z3098 92) 108)⟩,⟨⟨Z556,Z4028,Z556,Z556⟩,(R u92 Z1431 92),(R u37 Z2296 37),Z3403⟩,⟨⟨Z800,Z4107,Z800,Z800⟩,Z1584,Z2594,Z3635⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,(R u21 Z1044 21),(R u101 Z1890 101),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z447 65),Z3966,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2112,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4047,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1452 21),Z2354,Z3471⟩,⟨⟨Z830,Z4126,Z830,Z830⟩,(R Z1656 u128 128),Z2647,Z3666⟩⟩,⟨⟨⟨Z149,Z3912,Z149,Z149⟩,(R u21 Z1080 21),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z478,Z3987,Z478,Z478⟩,(R Z1309 u28 28),(R Z2192 u44 44),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z694,Z4066,Z694,Z694⟩,Z1511,Z2415,Z3519⟩,⟨⟨Z903,Z4145,Z903,Z903⟩,Z1732,Z2663,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,Z962,Z1791,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,Z3933,Z290,Z290⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z521,Z4014,Z521,Z521⟩,(R u92 Z1375 92),(R u108 Z2263 108),Z3337⟩,⟨⟨Z776,Z4088,Z776,Z776⟩,Z1553,Z2562,Z3578⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R Z1843 u44 44),Z2829⟩,⟨⟨Z377,Z3951,Z377,Z377⟩,Z1195,(R Z2058 u120 120),(R u57 Z3112 57)⟩,⟨⟨Z565,Z4034,Z565,Z565⟩,(R u92 Z1435 92),(R Z2325 u110 110),Z3432⟩,⟨⟨Z805,Z4112,Z805,Z805⟩,Z1596,Z2615,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3898,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1052 21),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z459,Z3972,Z459,Z459⟩,(R u57 Z1248 57),(R Z2138 u44 44),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z657,Z4052,Z657,Z657⟩,Z1470,Z2387,Z3493⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4130,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2651,Z3690⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R u21 Z1086 21),(R u101 Z1941 101),(R u57 Z2948 57)⟩,⟨⟨Z492,Z3994,Z492,Z492⟩,(R Z1314 u28 28),(R u108 Z2198 108),(R u64 Z3277 64)⟩,⟨⟨Z718,Z4070,Z718,Z718⟩,Z1518,(R Z2434 u127 127),Z3525⟩,⟨⟨Z922,Z4151,Z922,Z922⟩,Z1752,Z2667,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z1808,Z2764⟩,⟨⟨(R Z298 u69 69),Z3937,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2017,(R u121 Z3027 121)⟩,⟨⟨Z531,Z4020,Z531,Z531⟩,(R u92 Z1423 92),(R u108 Z2268 108),Z3351⟩,⟨⟨Z783,Z4097,Z783,Z783⟩,Z1565,Z2568,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1017 92),(R u108 Z1849 108),(R u64 Z2861 64)⟩,⟨⟨Z404,Z3955,Z404,Z404⟩,Z1206,(R u57 Z2070 57),(R u121 Z3137 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4038,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1439 92),Z2340,Z3439⟩,⟨⟨Z810,Z4117,Z810,Z810⟩,Z1620,Z2630,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨Z466,Z3978,Z466,Z466⟩,(R u121 Z1271 121),Z2142,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z669 u69 69),Z4056,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1484 85),(R u63 Z2394 63),Z3501⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4135,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2655,Z3712⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u57 Z2952 57)⟩,⟨⟨Z504,Z3998,Z504,Z504⟩,(R Z1339 u122 122),(R u108 Z2206 108),(R u64 Z3284 64)⟩,⟨⟨(R Z722 u110 110),Z4074,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1529,(R Z2457 u44 44),Z3551⟩,⟨⟨Z929,Z4156,Z929,Z929⟩,Z1758,Z2681,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,Z1814,Z2777⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u85 Z1170 85),Z2030,(R u121 Z3041 121)⟩,⟨⟨Z550,Z4024,Z550,Z550⟩,(R u92 Z1427 92),Z2276,Z3375⟩,⟨⟨Z790,Z4103,Z790,Z790⟩,(R u63 Z1572 63),(R Z2588 u122 122),Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1029 92),(R u37 Z1879 37),(R u64 Z2879 64)⟩,⟨⟨Z429,Z3961,Z429,Z429⟩,Z1222,(R u121 Z2096 121),(R u64 Z3172 64)⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4042,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,(R u92 Z1444 92),Z2346,Z3456⟩,⟨⟨Z817,Z4121,Z817,Z817⟩,(R u92 Z1637 92),Z2643,Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u37 Z1912 37),(R u121 Z2936 121)⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,Z1282,Z2170,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z681,(R Z4061 u120 120),Z681,Z681⟩,Z1500,(R u63 Z2401 63),Z3512⟩,⟨⟨Z897,Z4139,Z897,Z897⟩,Z1726,Z2659,Z3718⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u57 Z2956 57)⟩,⟨⟨Z511,Z4004,Z511,Z511⟩,(R Z1362 u28 28),(R u108 Z2254 108),Z3321⟩,⟨⟨Z734,Z4079,Z734,Z734⟩,Z1538,(R u57 Z2490 57),Z3564⟩,⟨⟨Z936,(R Z4162 u120 120),Z936,Z936⟩,Z1770,(R Z2694 u120 120),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,Z946,Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3930,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u57 Z3003 57)⟩,⟨⟨Z518,Z4011,Z518,Z518⟩,(R u92 Z1369 92),(R u108 Z2260 108),Z3328⟩,⟨⟨Z773,Z4084,Z773,Z773⟩,Z1545,Z2551,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z999,Z1831,(R Z2803 u120 120)⟩,⟨⟨(R Z349 u69 69),Z3948,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,Z2050,Z3105⟩,⟨⟨Z557,(R Z4030 u120 120),Z557,Z557⟩,(R u92 Z1432 92),(R u101 Z2313 101),Z3408⟩,⟨⟨Z801,Z4108,Z801,Z801⟩,Z1585,Z2598,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z449 65),Z3969,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),Z2117,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z645,Z4048,Z645,Z645⟩,(R u21 Z1456 21),Z2382,Z3488⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4127,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2648,Z3668⟩⟩,⟨⟨⟨Z150,Z3913,Z150,Z150⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z479,Z3988,Z479,Z479⟩,(R Z1310 u28 28),(R Z2193 u44 44),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z695,Z4067,Z695,Z695⟩,Z1512,Z2417,Z3521⟩,⟨⟨Z906,Z4146,Z906,Z906⟩,Z1734,Z2664,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z3934,Z291,Z291⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z3013 57)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,Z1393,(R u108 Z2264 108),Z3338⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,Z1558,Z2563,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),(R Z1844 u44 44),Z2851⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,Z1199,(R Z2060 u120 120),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z567,Z4035,Z567,Z567⟩,(R u92 Z1436 92),Z2330,Z3433⟩,⟨⟨Z806,Z4114,Z806,Z806⟩,(R Z1605 u127 127),Z2616,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3899,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z460,Z3973,Z460,Z460⟩,(R u57 Z1251 57),(R Z2139 u44 44),(R u63 Z3227 63)⟩,⟨⟨Z660,Z4053,Z660,Z660⟩,(R u85 Z1475 85),(R u63 Z2388 63),Z3495⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4131,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2652,Z3707⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z1102,Z1958,(R u57 Z2949 57)⟩,⟨⟨Z495,Z3995,Z495,Z495⟩,(R u92 Z1316 92),(R u108 Z2201 108),(R u64 Z3278 64)⟩,⟨⟨(R Z719 u110 110),Z4071,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1519,Z2435,Z3531⟩,⟨⟨Z923,Z4152,Z923,Z923⟩,Z1754,Z2675,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,Z1810,Z2765⟩,⟨⟨(R Z326 u5 5),Z3938,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),Z2023,(R u121 Z3029 121)⟩,⟨⟨Z532,Z4021,Z532,Z532⟩,(R u92 Z1424 92),(R u108 Z2269 108),Z3359⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,(R u63 Z1566 63),Z2573,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1020 92),(R u108 Z1855 108),Z2863⟩,⟨⟨Z405,(R Z3957 u120 120),Z405,Z405⟩,Z1213,(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4039,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u92 Z1440 92),Z2341,Z3445⟩,⟨⟨Z811,Z4118,Z811,Z811⟩,(R u64 Z1622 64),Z2636,Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3903,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,(R u121 Z1274 121),(R Z2143 u44 44),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R Z670 u69 69),Z4057,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),Z2395,Z3505⟩,⟨⟨Z883,Z4136,Z883,Z883⟩,Z1712,Z2656,Z3713⟩⟩,⟨⟨⟨Z163,Z3922,Z163,Z163⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u57 Z2953 57)⟩,⟨⟨Z505,Z3999,Z505,Z505⟩,Z1341,Z2222,Z3317⟩,⟨⟨(R Z723 u110 110),(R Z4075 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1530,(R u108 Z2468 108),Z3559⟩,⟨⟨Z930,Z4157,Z930,Z930⟩,Z1760,Z2682,Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z989,Z1818,Z2796⟩,⟨⟨Z335,Z3943,Z335,Z335⟩,(R u85 Z1171 85),Z2035,Z3052⟩,⟨⟨Z551,Z4025,Z551,Z551⟩,(R u92 Z1428 92),(R u37 Z2278 37),Z3384⟩,⟨⟨Z794,Z4104,Z794,Z794⟩,Z1574,(R Z2589 u122 122),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1030 92),(R u37 Z1885 37),Z2882⟩,⟨⟨(R u65 Z434 65),Z3963,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,(R u121 Z2100 121),Z3183⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4043,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,(R u92 Z1445 92),Z2347,Z3458⟩,⟨⟨Z819,Z4122,Z819,Z819⟩,(R u92 Z1643 92),Z2644,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,Z1288,Z2187,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z683,Z4062,Z683,Z683⟩,Z1501,Z2409,Z3514⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,Z1727,Z2660,Z3721⟩⟩,⟨⟨⟨Z192,Z3926,Z192,Z192⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2999⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,(R Z1363 u28 28),(R u108 Z2255 108),Z3322⟩,⟨⟨Z754,Z4080,Z754,Z754⟩,Z1539,Z2511,Z3566⟩,⟨⟨Z941,(R Z4163 u120 120),Z941,Z941⟩,Z1771,(R Z2695 u120 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z284,Z3931,Z284,Z284⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z519,Z4012,Z519,Z519⟩,(R u92 Z1370 92),(R u108 Z2261 108),Z3331⟩,⟨⟨Z774,Z4085,Z774,Z774⟩,Z1546,Z2557,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1005,(R Z1839 u44 44),Z2806⟩,⟨⟨Z373,Z3949,Z373,Z373⟩,Z1193,Z2052,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z559,Z4031,Z559,Z559⟩,(R u92 Z1433 92),(R u101 Z2320 101),Z3412⟩,⟨⟨Z802,(R Z4110 u120 120),Z802,Z802⟩,Z1587,Z2604,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1048 21),(R u101 Z1894 101),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z450 65),Z3970,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),Z2122,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z647,Z4050,Z647,Z647⟩,(R u21 Z1461 21),Z2383,Z3489⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4128,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2649,Z3670⟩⟩,⟨⟨⟨Z151,(R Z3914 u120 120),Z151,Z151⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z480,Z3992,Z480,Z480⟩,(R Z1311 u28 28),(R Z2194 u44 44),(R u64 Z3275 64)⟩,⟨⟨Z696,Z4068,Z696,Z696⟩,Z1513,Z2421,Z3522⟩,⟨⟨Z908,Z4148,Z908,Z908⟩,Z1735,Z2665,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1799,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3935,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),Z2011,(R u57 Z3014 57)⟩,⟨⟨Z528,Z4018,Z528,Z528⟩,(R u92 Z1421 92),(R u108 Z2266 108),Z3339⟩,⟨⟨Z778,(R Z4095 u120 120),Z778,Z778⟩,Z1559,Z2565,Z3589⟩⟩,⟨⟨⟨Z61,Z3863,Z61,Z61⟩,(R Z1014 u28 28),Z1845,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z402,Z3953,Z402,Z402⟩,Z1200,Z2064,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z570,Z4036,Z570,Z570⟩,(R u92 Z1437 92),Z2335,Z3436⟩,⟨⟨Z807,Z4115,Z807,Z807⟩,Z1606,Z2618,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u57 Z2925 57)⟩,⟨⟨Z462,Z3975,Z462,Z462⟩,Z1256,(R Z2140 u44 44),(R u63 Z3231 63)⟩,⟨⟨Z663,Z4054,Z663,Z663⟩,(R u85 Z1478 85),Z2389,Z3496⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4133,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3708⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u57 Z2950 57)⟩,⟨⟨Z502,Z3996,Z502,Z502⟩,(R u92 Z1325 92),(R u108 Z2203 108),(R u64 Z3279 64)⟩,⟨⟨(R Z720 u110 110),Z4072,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1523,Z2439,Z3534⟩,⟨⟨Z925,(R Z4154 u120 120),Z925,Z925⟩,Z1755,Z2676,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,Z981,Z1811,Z2766⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,(R u85 Z1168 85),Z2028,(R u121 Z3039 121)⟩,⟨⟨Z538,Z4022,Z538,Z538⟩,(R u92 Z1425 92),(R u108 Z2271 108),Z3372⟩,⟨⟨Z788,Z4099,Z788,Z788⟩,Z1570,Z2580,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1024 92),Z1867,(R u64 Z2874 64)⟩,⟨⟨(R u1 Z408 1),Z3958,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1216,(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4040,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1441 92),Z2342,Z3446⟩,⟨⟨Z813,Z4119,Z813,Z813⟩,(R u64 Z1626 64),Z2641,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R u57 Z2929 57)⟩,⟨⟨Z471,Z3981,Z471,Z471⟩,(R u121 Z1277 121),(R u108 Z2145 108),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z671,Z4058,Z671,Z671⟩,(R u85 Z1493 85),(R u63 Z2399 63),Z3508⟩,⟨⟨Z894,(R Z4137 u120 120),Z894,Z894⟩,Z1723,Z2657,Z3715⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,(R u85 Z1109 85),(R u37 Z1971 37),(R u57 Z2954 57)⟩,⟨⟨Z508,Z4000,Z508,Z508⟩,Z1355,(R u108 Z2250 108),Z3318⟩,⟨⟨Z724,Z4076,Z724,Z724⟩,Z1533,(R (R Z2485 u110 110) u128 128),Z3560⟩,⟨⟨Z931,Z4158,Z931,Z931⟩,Z1761,Z2687,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,Z992,Z1819,Z2797⟩,⟨⟨Z343,Z3944,Z343,Z343⟩,Z1180,Z2042,(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,(R u92 Z1429 92),(R u37 Z2284 37),Z3385⟩,⟨⟨Z795,Z4105,Z795,Z795⟩,Z1580,(R Z2591 u122 122),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1033 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u120 120),(R u121 Z2102 121),Z3193⟩,⟨⟨(R Z640 u5 5),Z4044,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1446 92),Z2348,Z3469⟩,⟨⟨Z822,Z4124,Z822,Z822⟩,(R u92 Z1644 92),Z2645,Z3663⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,(R u21 Z1077 21),(R u37 Z1914 37),(R u121 Z2940 121)⟩,⟨⟨Z475,Z3985,Z475,Z475⟩,Z1296,Z2188,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z687,Z4063,Z687,Z687⟩,Z1506,Z2412,Z3515⟩,⟨⟨Z899,Z4143,Z899,Z899⟩,Z1728,Z2661,Z3722⟩⟩,⟨⟨⟨Z193,Z3927,Z193,Z193⟩,Z1129,(R u101 Z1987 101),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z513,Z4008,Z513,Z513⟩,(R Z1364 u28 28),(R u108 Z2256 108),Z3323⟩,⟨⟨Z763,Z4081,Z763,Z763⟩,Z1541,(R u121 Z2516 121),Z3568⟩,⟨⟨Z943,Z4165,Z943,Z943⟩,Z1773,(R Z2698 u120 120),Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
