import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2728004 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 35738356211743) (lf 3522841) (lf 141838207991812)) (node (lf 12147957909) (lf 14966989007) (lf 1294366) (lf 12147957909)) (node (lf 123705863954585) (lf 140202699612375) (lf 123705863954585) (lf 123705863954585)) (node (lf 169328817643540) (lf 991335) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 11208417415) (lf 11806208975238779502624) (lf 3359063) (lf 11208417415)) (node (lf 118209782161559) (lf 14430134419) (lf 138550679928886) (lf 118209782161559)) (node (lf 1368103) (lf 15436906723) (lf 1368103) (lf 1368103)) (node (lf 855785096552530070) (lf 16980599003) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 11342651529) (lf 13758931077) (lf 83572547584016) (lf 11342651529)) (node (lf 720660063086346376) (lf 122060220711062) (lf 139653010145376) (lf 720660063086346376)) (node (lf 101716705222823) (lf 66527500755045) (lf 101716705222823) (lf 101716705222823)) (node (lf 136901614280873) (lf 1720444884026638398) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 12013756563) (lf 114362498449544) (lf 138548666662936) (lf 12013756563)) (node (lf 18144022470673) (lf 139103322218701) (lf 18144022470673) (lf 18144022470673)) (node (lf 11879702671) (lf 139104127590573) (lf 11879702671) (lf 11879702671)) (node (lf 68723570810909) (lf 141303956119745) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 9798992004) (lf 106115691405495) (lf 3244331) (lf 9798992004)) (node (lf 6641530511650192507012) (lf 16040845519) (lf 117659019165736) (lf 6641530511650192507012)) (node (lf 123705863905425) (lf 140202699579551) (lf 123705863905425) (lf 123705863905425)) (node (lf 846777897163571364) (lf 1040471) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 1122313) (lf 1441187618913386528) (lf 3539301) (lf 1122313)) (node (lf 100615985488007) (lf 14161584277) (lf 138551351017536) (lf 100615985488007)) (node (lf 100617059377319) (lf 1062977070778040484) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107974313) (lf 1144052860663316666) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 927837190414786694) (lf 14430101703) (lf 123154966773776) (lf 927837190414786694)) (node (lf 828750302635262088) (lf 16846135515) (lf 1884262) (lf 828750302635262088)) (node (lf 8560118009301034123428) (lf 136904835916005) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 136901614182553) (lf 140204578824383) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 29139004465171) (lf 127557309071496) (lf 100066027552796) (lf 29139004465171)) (node (lf 53328528793625) (lf 139103053652125) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040452239) (lf 1957999) (lf 16040452239) (lf 16040452239)) (node (lf 139100906021045) (lf 3162371) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 10000375941) (lf 140200686117039) (lf 3522869) (lf 10000375941)) (node (lf 47830836387863) (lf 15101206733) (lf 100067638165556) (lf 47830836387863)) (node (lf 55528894308389) (lf 12986944728738600452128) (lf 55528894308389) (lf 55528894308389)) (node (lf 846777897163456660) (lf 712759) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 84122371432583) (lf 1613893) (lf 3506553) (lf 84122371432583)) (node (lf 7895918115861830975622) (lf 14765555860) (lf 126458199326806) (lf 7895918115861830975622)) (node (lf 127004935774343) (lf 127008828350631) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115288719513) (lf 141304224768237) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 7674566190327676371080) (lf 14430036103) (lf 98966247473176) (lf 7674566190327676371080)) (node (lf 85837127663781805736280084) (lf 9224371956933029675162) (lf 2031736) (lf 85837127663781805736280084)) (node (lf 1532079) (lf 15638257833) (lf 1532079) (lf 1532079)) (node (lf 16845873339) (lf 1153061708313116862) (lf 16845873339) (lf 16845873339))) (node (node (lf 10268876947) (lf 7315628109) (lf 126454307012636) (lf 10268876947)) (node (lf 53328528777241) (lf 53332690001951) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751766697) (lf 131407076245678) (lf 106114751766697) (lf 106114751766697)) (node (lf 139101174472877) (lf 3416479) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 10134560903) (lf 140200551833759) (lf 3408193) (lf 10134560903)) (node (lf 118207768879251) (lf 1761491) (lf 125356540198966) (lf 118207768879251)) (node (lf 125906229502117) (lf 1153045214564941984) (lf 125906229502117) (lf 125906229502117)) (node (lf 101717107957911) (lf 140754200363192) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 9731907717) (lf 1876165) (lf 3416479) (lf 9731907717)) (node (lf 10330573015638421454868) (lf 122609976533143) (lf 139652339056726) (lf 10330573015638421454868)) (node (lf 1035923583082487942) (lf 1044962122311188646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 136901614297241) (lf 1153060609606910140) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013707411) (lf 1035945575865442438) (lf 123155503644696) (lf 12013707411)) (node (lf 52231030431771) (lf 16980353243) (lf 139654620758136) (lf 52231030431771)) (node (lf 15906218149) (lf 16712016041) (lf 15906218149) (lf 15906218149)) (node (lf 35738221977629) (lf 141304358969569) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 86321931657349) (lf 14832738501) (lf 139648446742556) (lf 86321931657349)) (node (lf 35736342700049) (lf 123710025162959) (lf 35736342700049) (lf 35736342700049)) (node (lf 12550824083) (lf 1859795) (lf 12550824083) (lf 12550824083)) (node (lf 9298023808194401632412) (lf 3178765) (lf 9298023808194401632412) (lf 9298023808194401632412))))) (node (node (node (node (lf 1106053) (lf 69823350956087) (lf 3490077) (lf 1106053)) (node (lf 10537312389) (lf 16040730831) (lf 136350046027806) (lf 10537312389)) (node (lf 123705863938201) (lf 122610245099679) (lf 123705863938201) (lf 123705863938201)) (node (lf 169328347742228) (lf 991319) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 13355901063) (lf 1441187619047702576) (lf 3408225) (lf 13355901063)) (node (lf 100615985488019) (lf 14698569875) (lf 139650191573046) (lf 100615985488019)) (node (lf 30239724216359) (lf 1603338648727093284) (lf 30239724216359) (lf 30239724216359)) (node (lf 828762948696850582) (lf 17114816731) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 9887797121270329483268) (lf 125907840311429) (lf 85771570872336) (lf 9887797121270329483268)) (node (lf 828750302635278484) (lf 53332287348761) (lf 126459138850916) (lf 828750302635278484)) (node (lf 101716168335497) (lf 57731273498665) (lf 101716168335497) (lf 101716168335497)) (node (lf 136901614280857) (lf 141304358985967) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 7748434236364146507923) (lf 1044949476048404616) (lf 139648178307096) (lf 7748434236364146507923)) (node (lf 35736342749213) (lf 16980353229) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226791) (lf 138554371768524) (lf 12819226791) (lf 12819226791)) (node (lf 106115557187765) (lf 1157564759124410592) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 10000343173) (lf 140200686117051) (lf 3391797) (lf 10000343173)) (node (lf 1237015) (lf 16040714383) (lf 126455112319016) (lf 1237015)) (node (lf 8265006124671624773784) (lf 140202699514015) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 846777897163571348) (lf 1040439) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 22541666164743) (lf 106115691421857) (lf 3178861) (lf 22541666164743)) (node (lf 118208171532423) (lf 14765670596) (lf 139650862661696) (lf 118208171532423)) (node (lf 127005338443943) (lf 1044961022799544484) (lf 127005338443943) (lf 127005338443943)) (node (lf 101717107974297) (lf 2072701) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 927837191354310790) (lf 15503843527) (lf 1179664) (lf 927837191354310790)) (node (lf 87421711769747) (lf 14832853147) (lf 136354877866086) (lf 87421711769747)) (node (lf 163831125229612) (lf 15638257893) (lf 163831125229612) (lf 163831125229612)) (node (lf 7084382990303170461848) (lf 1153061709118554334) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 29139004497941) (lf 1794255) (lf 105563585773596) (lf 29139004497941)) (node (lf 53328528793617) (lf 9298167940976811278492) (lf 53328528793617) (lf 53328528793617)) (node (lf 35737416605737) (lf 140203773452495) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557138605) (lf 3187075) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 11074183301) (lf 105015911309471) (lf 3359031) (lf 11074183301)) (node (lf 47832447000599) (lf 14027432081) (lf 1474612) (lf 47832447000599)) (node (lf 99517413531813) (lf 12986944727638820388896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191))) (node (node (lf 9731907719) (lf 1679557) (lf 3539321) (lf 9731907719)) (node (lf 7896026202252887867526) (lf 1761367) (lf 1753174) (lf 7896026202252887867526)) (node (lf 127005875364007) (lf 131407143297191) (lf 127005875364007) (lf 127005875364007)) (node (lf 136902151184567) (lf 141304224653533) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7674638256168252833928) (lf 15503777927) (lf 100065759117336) (lf 7674638256168252833928)) (node (lf 85837127663781805736230924) (lf 1810525) (lf 2064508) (lf 85837127663781805736230924)) (node (lf 12483674284) (lf 16712016101) (lf 12483674284) (lf 12483674284)) (node (lf 12550824091) (lf 1148555359906676926) (lf 12550824091) (lf 12550824091))) (node (node (lf 99516339626131) (lf 14027432133) (lf 1277980) (lf 99516339626131)) (node (lf 35736342732817) (lf 69825498701855) (lf 35736342732817) (lf 35736342732817)) (node (lf 12282405043) (lf 139654017433774) (lf 12282405043) (lf 12282405043)) (node (lf 103915996946589) (lf 3514795) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 11208302727) (lf 140200551768223) (lf 3440961) (lf 11208302727)) (node (lf 87421443301511) (lf 1794259) (lf 126456051843126) (lf 87421443301511)) (node (lf 125906229436549) (lf 1153045214564843680) (lf 125906229436549) (lf 125906229436549)) (node (lf 101717107859607) (lf 17181909176) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10268778629) (lf 1613957) (lf 3441021) (lf 10268778629)) (node (lf 10330573015638421454856) (lf 122060220809414) (lf 126458870415456) (lf 10330573015638421454856)) (node (lf 1384489) (lf 1071984270166769830) (lf 1384489) (lf 1384489)) (node (lf 106115288703145) (lf 1153060609606779068) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 14161191059) (lf 15637995717) (lf 126454038577176) (lf 14161191059)) (node (lf 8191075032088930599054) (lf 14832853149) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15906349229) (lf 1117020816129425576) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311925) (lf 141304358969537) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10537345173) (lf 15906480325) (lf 105563719991326) (lf 10537345173)) (node (lf 53328528744465) (lf 140202833862871) (lf 53328528744465) (lf 53328528744465)) (node (lf 837769598330101906) (lf 1728691) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9298023808193998979228) (lf 3375385) (lf 9298023808193998979228) (lf 9298023808193998979228))))) (node (node (node (node (lf 1204357) (lf 35738356146207) (lf 3424553) (lf 1204357)) (node (lf 12147990677) (lf 14966972615) (lf 139648580960286) (lf 12147990677)) (node (lf 106113677893777) (lf 140202699579599) (lf 106113677893777) (lf 106113677893777)) (node (lf 1387141674136010772) (lf 991287) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 13356032135) (lf 1441187619047702560) (lf 3490145) (lf 13356032135)) (node (lf 118208171532435) (lf 14832787653) (lf 117660629778496) (lf 118208171532435)) (node (lf 30239321546759) (lf 130307766132901) (lf 30239321546759) (lf 30239321546759)) (node (lf 855784546461073558) (lf 17114816699) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 112709673787525) (lf 15369543813) (lf 86871082516496) (lf 112709673787525)) (node (lf 828746454143238280) (lf 66526963769369) (lf 1867876) (lf 828746454143238280)) (node (lf 101716168319113) (lf 66527500754985) (lf 101716168319113) (lf 101716168319113)) (node (lf 136902151184553) (lf 141304358887647) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1220629) (lf 127556637982856) (lf 86871887822876) (lf 1220629)) (node (lf 53328528793629) (lf 14832738461) (lf 53328528793629) (lf 53328528793629)) (node (lf 16040452263) (lf 130307430383788) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472891) (lf 1157564759124213952) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 11074084997) (lf 106115691372719) (lf 3424565) (lf 11074084997)) (node (lf 47830433718291) (lf 1712209) (lf 1376296) (lf 47830433718291)) (node (lf 8265006124671490523280) (lf 1843297) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 828761849185206420) (lf 843863) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 22541666164741) (lf 7121298999747529801888) (lf 3408249) (lf 22541666164741)) (node (lf 118209782210711) (lf 14765670548) (lf 123159664394326) (lf 118209782210711)) (node (lf 100616656707719) (lf 1892455) (lf 100616656707719) (lf 100616656707719)) (node (lf 136901614297269) (lf 208915598770236) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 114908697059469) (lf 13893165191) (lf 85772107743256) (lf 114908697059469)) (node (lf 120407060603027) (lf 16846151899) (lf 138553901154406) (lf 120407060603027)) (node (lf 1433773) (lf 16712016103) (lf 1433773) (lf 1433773)) (node (lf 1414164371881811994) (lf 1153061709118554302) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 29139004465157) (lf 14631420108) (lf 117658213859356) (lf 29139004465157)) (node (lf 53330676293663) (lf 1826911) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737416572945) (lf 140203773452463) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557138589) (lf 3227907) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13221666949) (lf 140200551866551) (lf 3359035) (lf 13221666949)) (node (lf 30238650327047) (lf 123709085556881) (lf 117659958689846) (lf 30238650327047)) (node (lf 125905692598437) (lf 141302345490653) (lf 125905692598437) (lf 125905692598437)) (node (lf 1396149973036613654) (lf 206716307046488) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 10268778631) (lf 15369609413) (lf 3187075) (lf 10268778631)) (node (lf 1253401) (lf 12617996333166656798742) (lf 136353804124246) (lf 1253401)) (node (lf 127005875298439) (lf 1071984270166999238) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107875993) (lf 141304224522429) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10134659219) (lf 127008023109831) (lf 105563317338136) (lf 10134659219)) (node (lf 121508719763613) (lf 68725987057693) (lf 2080894) (lf 121508719763613)) (node (lf 12685025453) (lf 136904835899561) (lf 12685025453) (lf 12685025453)) (node (lf 16845856923) (lf 141304359002361) (lf 16845856923) (lf 16845856923))) (node (node (lf 10537312403) (lf 14832771277) (lf 136349911810076) (lf 10537312403)) (node (lf 53328528777233) (lf 123710025195735) (lf 53328528777233) (lf 53328528777233)) (node (lf 12148170899) (lf 2056403) (lf 12148170899) (lf 12148170899)) (node (lf 139100905971885) (lf 3547567) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 13355786375) (lf 9371810785588751483038) (lf 3522881) (lf 13355786375)) (node (lf 100615582834823) (lf 1728659) (lf 1490998) (lf 100615582834823)) (node (lf 810742502202318980) (lf 1153045214430625952) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 105015642742935) (lf 16712007864) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 11342520453) (lf 15369543813) (lf 3383707) (lf 11342520453)) (node (lf 10330573015638421438472) (lf 122060220809366) (lf 1835104) (lf 10330573015638421438472)) (node (lf 10920940892388331929608) (lf 1071983720075411622) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115288703129) (lf 1153060608667254972) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 12013723795) (lf 13356277897) (lf 1245208) (lf 12013723795)) (node (lf 8191210140627843072142) (lf 15101305037) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8707709976289488437388) (lf 1639370194458083372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 35738221912093) (lf 141304358772929) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 99516071190661) (lf 15906611405) (lf 117658348077086) (lf 99516071190661)) (node (lf 53330676293657) (lf 140202833862863) (lf 53330676293657) (lf 53330676293657)) (node (lf 1482805) (lf 137454121795762) (lf 1482805) (lf 1482805)) (node (lf 1564735) (lf 3408153) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1204359) (lf 69823350956063) (lf 3162411) (lf 1204359)) (node (lf 12147925125) (lf 16040714439) (lf 100066832859176) (lf 12147925125)) (node (lf 106113677861009) (lf 122609976598687) (lf 106113677861009) (lf 106113677861009)) (node (lf 101716973625493) (lf 1040487) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 7305658333200028598407) (lf 1441187619047604256) (lf 3514795) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 14832787605) (lf 1572928) (lf 118209782145171)) (node (lf 56628540153895) (lf 1062977070778040516) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115288719541) (lf 16846119099) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 87420906365063) (lf 1630279) (lf 105562780467216) (lf 87420906365063)) (node (lf 828750302635278472) (lf 14967087323) (lf 136354743648356) (lf 828750302635278472)) (node (lf 6789194545579406164104) (lf 66527500738601) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 136902151184537) (lf 141304358887615) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 29138736029715) (lf 127557309087880) (lf 98966515908636) (lf 29138736029715)) (node (lf 35736342749209) (lf 16980353181) (lf 35736342749209) (lf 35736342749209)) (node (lf 16040583343) (lf 138554371571884) (lf 16040583343) (lf 16040583343)) (node (lf 103916399665309) (lf 1157563659344150720) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 13221568645) (lf 140200686117047) (lf 3506485) (lf 13221568645)) (node (lf 30238650343447) (lf 15101206735) (lf 136350717116456) (lf 30238650343447)) (node (lf 29140078370853) (lf 12986944728738600517664) (lf 29140078370853) (lf 29140078370853)) (node (lf 846776247694688404) (lf 843831) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 22541666230281) (lf 9445602263833815416992) (lf 3449251) (lf 22541666230281)) (node (lf 118209782145159) (lf 14094467220) (lf 125358687682646) (lf 118209782145159)) (node (lf 127005875314855) (lf 128108608413863) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115288719529) (lf 208915598639164) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 114909770817677) (lf 15503909063) (lf 86871619387416) (lf 114909770817677)) (node (lf 51129237069845) (lf 14967070875) (lf 139653412798566) (lf 51129237069845)) (node (lf 1532077) (lf 136904835915945) (lf 1532077) (lf 1532077)) (node (lf 12819341499) (lf 1153061709118423230) (lf 12819341499) (lf 12819341499))) (node (node (lf 99516071190675) (lf 5436448781) (lf 123155772080156) (lf 99516071190675)) (node (lf 35736342732825) (lf 69825498701911) (lf 35736342732825) (lf 35736342732825)) (node (lf 106114751783081) (lf 140203773255855) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472885) (lf 3252619) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 13221798021) (lf 140200551833775) (lf 3375425) (lf 13221798021)) (node (lf 100615582834835) (lf 1008921229322190992) (lf 123157516910646) (lf 100615582834835)) (node (lf 99517145063557) (lf 1153045214564942032) (lf 99517145063557) (lf 99517145063557)) (node (lf 101717107957927) (lf 17181909224) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 11342520455) (lf 13758931077) (lf 3391869) (lf 11342520455)) (node (lf 10330320810210796666888) (lf 118211661586583) (lf 138552827412566) (lf 10330320810210796666888)) (node (lf 819750800968704134) (lf 1071984270166999206) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 136901614297257) (lf 1153060609606910172) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403094675) (lf 127008023044231) (lf 117657945423896) (lf 10403094675)) (node (lf 34636696870935) (lf 15101305051) (lf 138555109113976) (lf 34636696870935)) (node (lf 12684992677) (lf 15638241449) (lf 12684992677) (lf 12684992677)) (node (lf 1548349) (lf 141304359002305) (lf 1548349) (lf 1548349))) (node (node (lf 12147925139) (lf 15906513101) (lf 138548935098396) (lf 12147925139)) (node (lf 53330676293661) (lf 140202833862875) (lf 53330676293661) (lf 53330676293661)) (node (lf 12282388627) (lf 2056371) (lf 12282388627) (lf 12282388627)) (node (lf 9298023808194401697948) (lf 3383707) (lf 9298023808194401697948) (lf 9298023808194401697948)))) (node (node (node (lf 13355835527) (lf 1581121) (lf 3547567) (lf 13355835527)) (node (lf 118207768879239) (lf 14698602707) (lf 136351656640566) (lf 118207768879239)) (node (lf 1026915284316102788) (lf 15504023779) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 855785096552530086) (lf 17114833147) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 10268844169) (lf 15369609413) (lf 3539327) (lf 10268844169)) (node (lf 101715631349909) (lf 118211594469526) (lf 136354475212896) (lf 101715631349909)) (node (lf 101716168335525) (lf 1908841) (lf 101716168335525) (lf 101716168335525)) (node (lf 136902151184565) (lf 2089087) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 14161207443) (lf 127557309087940) (lf 136349643374616) (lf 14161207443)) (node (lf 1318945) (lf 16980386013) (lf 1318945) (lf 1318945)) (node (lf 12819243183) (lf 139104127590605) (lf 12819243183) (lf 12819243183)) (node (lf 68723839311901) (lf 141304224751841) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10268876933) (lf 14027448519) (lf 123155906297886) (lf 10268876933)) (node (lf 88521357598865) (lf 140202833862815) (lf 88521357598865) (lf 88521357598865)) (node (lf 169328817643556) (lf 1040505) (lf 169328817643556) (lf 169328817643556)) (node (lf 35738356244511) (lf 3490073) (lf 35738356244511) (lf 35738356244511))))))
set_option maxRecDepth 65536 in
private def p2728004 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136e07182010449 0x54a26ec1730341 0x22105c20b0422 0xad2108c0350076) (w 0x2ec1fd83f70842 0x62a15ac2f10586 0xc1415d43f7837a 0x104e21e841287f7)) (q (w 0x108c210c439086d 0x1260b4804889bf 0x540b4c0750011 0xaba270c2ab055a) (w 0x139604384e38476 0xeea273c06b0301 0x1062274c39f07ae 0xd341ce44eb8872))) (q (q (w 0x13be1ea839689db 0xc9a206c42f0819 0x93c19c44f186ae 0x1096213842489e7) (w 0xc4227ac4eb0815 0x93c15f44f78846 0x13ee11982aa89f3 0xb0227ec39f0771)) (q (w 0x105a27fc30904a2 0x5c40a945018826 0x140e11982b082e3 0x100a282c3590739) (w 0x20424943f387e6 0x1dc0ba818a8807 0x142603b80088a0f 0xab2285c2510011)))) (q (q (q (w 0xe2426c450d8532 0x144617382ac8a1f 0x144e16d82e504d9 0x1456132827304cd) (w 0xafa28bc4390815 0x1d4158451984a2 0x54a28dc23305ca 0x3341684215842a)) (q (w 0xb5406940cd8546 0x1036206843a81a7 0xb540f083af0302 0x144c270443b80d6) (w 0x147620683ae89c3 0x21c284451f830a 0x148e16a83ae8a43 0x63a292c27d04d9))) (q (q (w 0x9d40fc8269001a 0x2411982b105c6 0xdec14d829d04da 0x14a6164837c8a4f) (w 0x8cc004826d02ea 0x149c15782ad0476 0x20c15845278a42 0x9b400482e50466)) (q (w 0x14ae270829b053a 0x9b4296c2e50a05 0x9d4158452f8536 0x9b4108823304d2) (w 0xf92298c29b053a 0xb1c16c82c907a6 0xabc156823304da 0x1c400445318a62))))) (q (q (q (q (w 0x14c429ac07f0a67 0x14de01f80c68a63 0x80426d85010329 0x11440d6845289b7) (w 0x6e40e1849088a3 0x13ac21b445188a2 0x1e40644491844a 0xfc4205817e80f3)) (q (w 0x106a275c2250832 0x14c2202c405085e 0xccc19780250496 0x106e11c832a8667) (w 0x14ba1d3c3a706f9 0x54429384e1010a 0x7040d68137029a 0x113a217c39d037e))) (q (q (w 0x5641b344e181da 0x54a280c3270656 0xeba0f4c1e903ea 0xeba0fac3f1086e) (w 0x914280443789be 0x14be0b9818c8a4f 0x18a298c35f064d 0x55c0a9453982ea)) (q (w 0x13740c6818b0426 0xe841be421382e6 0x124624883ae8a77 0x14f60c084f50449) (w 0xe5a21bc437061d 0xe940a9453f865e 0x150e1c484d48a83 0xad22a2c38b0939)))) (q (q (q (w 0xfd420042b58122 0xfbc1f680008803 0xfbe01780ba87db 0x54a2a3c1730311) (w 0xfd4208412b8256 0x10460d6852e87eb 0x54a204c4090295 0x79c0a941e383c6)) (q (w 0xf5426941e783e6 0xff2297c4d503e7 0x62a21cc40b0872 0x1840bd454982ae) (w 0x5ee0d6854680c3 0x22a5c1ad09b9 0xad2000c3eb07d2 0xa6415e42b581d2))) (q (q (w 0xfae1c484b287d3 0x14fc1d5852f049e 0x94125842e8a9b 0xcaa198c331065e) (w 0x94295442f848a 0xfc420581808a57 0x102e1c884b287e3 0x153425b83890a5d)) (q (w 0x5dc1be454d849e 0x32c031454f853a 0xcc4249455180ea 0x103e20781808663) (w 0x11cc198843b08b9 0xe5c2a6824b0a56 0x7642394331865e 0x15360e4839c8a57)))))) (q (q (q (q (q (w 0x7560ea81d306f9 0x4dc0b1830d0665 0x940dc81c9038e 0xcc6197839d0662) (w 0x11aa199c16d0451 0x70c1ce455383c2 0x155e0e184928aab 0x7e20f1c1eb03c5)) (q (w 0x53c0fd415782ae 0xcc41cb41eb83ee 0x6b41cc41f7865e 0xcbe13d832883f7) (w 0xaba198c00d04d1 0xf6425e43998532 0x7dc29f84d50ab3 0xd2418f83388a7f))) (q (q (w 0x1400180b08ab7 0x2c61f0839a800b 0xf8614f82f50575 0x29c2aec2a1057d) (w 0x158605380088abf 0x158e10782fb079d 0x159601180250345 0xcda2b3c28706e5)) (q (w 0xec03c4569863e 0x15ae1a4839c80f3 0x6340c581cf02ad 0x15b6107819e82af) (w 0x4da2b1c3dd0ac5 0x15be0b1819d0042 0xaba2b8c01d0671 0x9dc18e45738102)))) (q (q (q (w 0xd1e1a384c48aeb 0x85210ec1cf0439 0x5440fc4215842e 0xf340b2819e8aef) (w 0x68a2bcc39f042e 0x15ee0b984dd02c6 0x99a10ec4dd043a 0x15240c6457d84a6)) (q (w 0x15fe0b6844a8a93 0x87220ec41f0839 0x5cc0c5857b0426 0x87610784dc8427) (w 0x7a60b9857903d1 0x6341578239023d 0x1376010819e883f 0x7960f881e502a5))) (q (q (w 0x122287c3830a1d 0x74c03040498516 0x74e0d3821c80c3 0x52a10ec0ab09fd) (w 0x10540e6414b880e 0x109c1ff41cd887a 0x52e21a814a8517 0x5fa1ffc1110305)) (q (w 0x76c23b417f8222 0x145c0bf440783b2 0xd940ad83ba882b 0x15240fc818a884f) (w 0x6820fcc377074a 0x45c0c643a5842a 0xd061a084c8886b 0x10f60ed81df08cd))))) (q (q (q (q (w 0x9ec213c427076d 0x4c0c444678556 0x13fe1cf83ce88ef 0x18a2bcc375057d) (w 0x32c0ba82a1014a 0x69c2a3407380e6 0x15ee180826c8197 0xab22c0c2510a11)) (q (w 0x16161738583810a 0x9822c3c3090575 0x9f41dd424d849a 0xfee12483fa8777) (w 0xab22c4c2e309f5 0xf5c27f458b810e 0x163e0d381a08b1b 0xf8a238c24f08e1))) (q (q (w 0x8b6117822d041e 0x1582055c0ab0a31 0xf5c27e422f815e 0x158612782ba87c7) (w 0x16460b981a70315 0xfa22c9c58508f1 0x13941174595815a 0x166614c83e90b2f)) (q (w 0x11ee23d83090955 0x10ca255c1ef0b21 0x7bc2a3459b8802 0x9bc02141ef834e) (w 0x9be1eb84a68087 0xcd22cdc59b0729 0xb4c286459d849e 0xa642c1459f80ca)))) (q (q (q (w 0x163e0b9858e8b07 0x165a2d0c0170011 0xa6427c45978532 0x165618485948b47) (w 0x160415f45a589aa 0x160614c84e5055a 0x1942cdc59b0171 0xb142c0808b0a1a)) (q (w 0x160c239458185a6 0x16062c080f105a6 0xbb42cc83850939 0xe542188425061e) (w 0xbaa2c0c581058a 0x222c1c2af04f2 0x120403984e5043a 0x22039c4d50532))) (q (q (w 0xaf4272821d014a 0x1cc23284790612 0x160407480f10532 0x876019826080e7) (w 0x1ce1a3837f00e5 0x12e223cc3810961 0xe1424a458186fe 0x1ce03984b2892b)) (q (w 0x4f611384050279 0x7d611481f50831 0x5d403b8549083d 0x2bc15f422789ca) (w 0x1cc268440584a2 0x107e1c5849e80e7 0x7b60f680850b21 0x12422b0c2990ac1))))))) (q (q (q (q (q (q (w 0x13f22c8c2d503be 0x95c15f44fd87aa 0x169e124826c8b33 0x143411982db04d9) (w 0x11cc14c8085055e 0xf922d4c29907f6 0xa6418685a90b26 0xf942c284728b27)) (q (w 0xc3414c8593077e 0x7ce2c881f28b0b 0x93c2b083c50675 0x7ce10081f28b27) (w 0x16a60d6849d094e 0x12742d5c38b09a9 0x161424081ad0b52 0xa6427245a980e6))) (q (q (w 0xa4c11b82688b5b 0x92418382ba846f 0xb3c11985a6860f 0x18c15783e9057e) (w 0xa640ba8077014a 0x18c055800880c7 0x16a4031c2990b5a 0x2ae2d68008814b)) (q (w 0xce419a8165026d 0xe601c8236859f 0x8de1338515052d 0x222d4c16d094d) (w 0x142415745af8abe 0x10142d7825b84b6 0xe7424e85ad0532 0x22284c073014a)))) (q (q (q (w 0x16b414c8405044e 0x12022d7c13b093a 0x87400441f383e6 0x9b411382930466) (w 0xaec18081f3088e 0xa641fd85ad0276 0x874128825a843b 0x16b414c839d0b0a)) (q (w 0x1dc157421d80c6 0x87610e85aa844f 0x18c2c281f3094d 0x804093813c83e7) (w 0x129c1c58485099e 0x87401785a903e6 0xd3419f850900c6 0x29603980a5073a))) (q (q (w 0x1322093c4770315 0x12741a6813d871e 0x7ce1cb839b035a 0x13f210ec16706e1) (w 0x64130425b8776 0x1cc05281f28777 0x7ce16483a8814b 0x16ba164c2a10011)) (q (w 0x111e03980a5037e 0x6fc1cd83db0b55 0x1ce03980a5088e 0x1cc07480630901) (w 0x2140f3818a80c7 0x18e03184b280e7 0xdca047c08f08f9 0x4a40cf40a58506))))) (q (q (q (q (w 0x111e18082ba83cf 0xcd423bc53f066d 0x76c1d64509877e 0x14fe147831a875b) (w 0x3222c2c3d90735 0x15c203ec03b00fa 0x137c18845718036 0x68c00d80c489bf)) (q (w 0x16be01a80088b53 0x31a2d8c3530739 0xc601880ff0136 0x26e19a81f7066d) (w 0x3fe1a4831f064d 0x156a0fbc299057d 0x13742a545b3826a 0xc7c04d44dd82e6))) (q (q (w 0x93c12f454b8692 0x16de14c82aa8b6b 0x7da2dcc2390555 0xc7c1be45bb815e) (w 0xaac00a82ac8b7b 0x62c0ba85a08b7f 0x8ec15841918322 0x92c19a45c18106)) (q (w 0xbf41e845c386d6 0x17160ac811c85fb 0x9922e3c239055d 0x7c41dc45c9849e) (w 0x10a20f8c361073e 0xa1415f436187ea 0xd341cb4285857a 0xab413c82ae8773)))) (q (q (q (w 0x10a62c182ac84f3 0xaf22c1c349072d 0xa642e5c2bb0046 0xa0414f826c8b9b) (w 0x99c28a82bf0582 0xafa2e7c01b0042 0x8741e745d18042 0xa642c4421d8796)) (q (w 0x174e074830e8797 0xef22eac25304c9 0x8e415843bd8aea 0xa742e345758102) (w 0x176601d82608baf 0x176e1a8824f0675 0xe722eec29f0b95 0xa8427c45df869e))) (q (q (w 0xb3c2e783388bc3 0x97a2e7c34d049e 0xa0413045e38472 0x179604f82c1006a) (w 0x14322f3c2f1061d 0x8e42db45e98102 0x17b614f82bc8bd7 0xde419585c5064d)) (q (w 0x175e03885d68b8b 0x274063c035018d 0x16a604e85a88bdf 0x8922f8c3d50735) (w 0x95c16445f383b6 0x5c2164c2c1057a 0x5c08e416f82de 0x138607e84e082e3)))))) (q (q (q (q (q (w 0xa3e147829104d9 0x17d603582e708e5 0x148a223c29f088d 0xb7427d452383c2) (w 0x79e10681e68bef 0x6a40b980870869 0x17e60718224886b 0x6322b4c1330ad1)) (q (w 0xa642e345fb86f6 0x167618f859c8bfb 0xe6a0a4c1130291 0x3a42f345ff8386) (w 0x180613b82688bcf 0xe72301c277064d 0xa0418e4605836e 0x178604c85e08c0f))) (q (q (w 0x13721dec2e10779 0xf5c0f844dd835a 0x7e61cf81f883e3 0x164212dc39f04b5) (w 0xf5412d40f781ee 0x157602a855c84b7 0xc8a0f7c11303dd 0xab2191c18306c2)) (q (w 0x1bc06143618a42 0xbc425c406f8132 0xbbc24240c385e6 0x128a061c0c308fa) (w 0xdf2177c37f070a 0xe0c24a44858786 0x127c1c884b4892b 0x3d42324495892a)))) (q (q (q (w 0x3ac22140f5888a 0xc6207ac0f501ca 0x4bc2b644438c0e 0x93c1f044a3835e) (w 0x24407380ba87c3 0x12e61aa86048177 0x16722c8c23b04c9 0x6dc2ef459d8696)) (q (w 0x123c08884ea8c0f 0x123c09785da891f 0x132c24f859d098e 0x1244250448f896a) (w 0x11a4156851105a6 0x14f4229806500d6 0xde4302839d0392 0x1412229c34f0136))) (q (q (w 0x123c229849b036e 0xe241c3837f0716 0x3b417983c106d2 0x17f42614453840e) (w 0x11a624584b10222 0x168c127819b0675 0x12bc08884888917 0xd3424584ec8923)) (q (w 0x121c08884988917 0x11a42a584910916 0x114c29e84eb00ca 0xe1c1bf838b091e) (w 0x81c1e083690712 0x8921b4c0ed05e6 0x81c1b4843f083a 0x9d4130420781da))))) (q (q (q (q (w 0x9e42df800b044b 0xe0426743698466 0x2841f443c186fe 0x10fe0de807c883b) (w 0x114e11d807f0561 0x8ec158800b04c1 0xca40b8832688d3 0x26403880c482e3)) (q (w 0x5402b8008890f 0x15e0b9819e802b 0x1742111c4f50445 0x28c2a8448f804a) (w 0xfb2051c29d02ee 0x17ca092c409024a 0x1fc062449181fa 0x6c410781a08933))) (q (q (w 0x12be09a8338893f 0x12c6104820d02a5 0x11c01344c38342 0x7fc1028408804f) (w 0x1026107858c808f 0x84a263c3dd0979 0x130e0b985490986 0x132e0b981e703c5)) (q (w 0xe5a1b7c36f07a5 0x9fc12c44f587b2 0x11ca12cc26504d2 0x10e405c45058206) (w 0x15962b280088aa3 0x16361c683910935 0xf3c0f8c1f10415 0xf3414484fe8417)))) (q (q (q (w 0x3ec1f743cd873e 0x13fe1a9839687df 0x12c22e8c3470919 0x10e40c241ef83de) (w 0x14c611a85308873 0xba61af82e9076d 0x179a1afc36d0ad1 0x6ec265436d8586)) (q (w 0x70e0e184ec8377 0x86e185821b06dd 0x1312185c3450919 0xe5c26843418682) (w 0x2342a88182868b 0x13441ea8542811b 0xd342684183868a 0xa7428841838306))) (q (q (w 0xcc013407580ea 0x9e09a82530152 0xac2019c20f0799 0x91421780a98026) (w 0x124c1ff84c4868b 0x60e1c1818286df 0xffe18f834b0835 0x6020afc15f02a5)) (q (w 0x8fc136418183ae 0x132e1c184d0847f 0x9ce139828304d9 0xaaa111c22302fd) (w 0x150e16c85118536 0x154616c82e304d9 0x76403584390179 0x10e61d0826c817b)))))))) (q (q (q (q (q (q (q (w 0x13221fbc08107ed 0x10e421345db8702 0xdc61b883d0884f 0xc5a1e8c0550111) (w 0x44405e43178522 0x6cc1cd40bd81de 0xdb4072844c81df 0xfc134436d861e)) (q (w 0xc2e18584c88bcf 0x7760ee816b0451 0x106a2d7c5af04c1 0xdfc26a441b86ae) (w 0x181603f85c48be7 0x1826134801d04bd 0x109a305c38709a9 0x7642fc44278886))) (q (q (w 0x4bc0d480568887 0x17e605084f880af 0xdd4306c2fb0575 0xb9c286460f8ac6) (w 0x126601d849885cf 0x96c192815906c9 0x7ec0f4817b09fa 0x7a614c82ba82f7)) (q (w 0x4920fdc34d0669 0x2540ca41238246 0x73421581230002 0xebc13880cf06ba) (w 0x104c034806d075a 0x43c0888443082e 0x38c29e80e309d6 0x622184190842)))) (q (q (q (w 0x1a625e83d90b55 0x1b615886050555 0x1a60dc80690939 0x120423982010001) (w 0x14bc20381c9091a 0xefc0dc8557093a 0x71c034830d07ca 0x1a60b981a28003)) (q (w 0xcdc19a8025026d 0x2560cd8336804b 0x33e17c82490575 0xcf2071c2f90a7d) (w 0x139a087c2bb06f2 0xd2419a412383c2 0x7641034125863e 0x6561a4832a826f))) (q (q (w 0xcca0e6c1db040d 0x18c24440f981f2 0x96e182857a840f 0xfa2138c40d0a45) (w 0x5941b9432585f6 0xb3a199c339066a 0xd54280433d869a 0x97c301850086ab)) (q (w 0x474006826286bb 0x1404193815904ee 0x98e03f82ae801b 0x69c0e980210ad9) (w 0x2040c541d382e6 0x2a600b80a88103 0xd962e382390b89 0xaba1d6c1db09d5))))) (q (q (q (q (w 0x4e14c80170026 0xaea00bc4f90781 0xb021d7c3350512 0x612206c2870512) (w 0x89a035c06b03c2 0x3cc1144185853a 0x44419140f383be 0xc8e17a85ec844f)) (q (w 0x98a0cac31f0329 0xb6c15642638476 0xa7403b82ac8827 0xc7c23b8124882f) (w 0x10ae1a985e28843 0xfa418185a7057d 0x2b605682990796 0xaf4166c2cd06f9))) (q (q (w 0x7a2181c05500b2 0x7c41e6444384fe 0x82e1eb820a83e3 0xf2c11c85a704bd) (w 0x5dc05381a2879b 0x139e041816888ef 0x17341f480550011 0xbce17985d289fb)) (q (w 0x56155801505a1 0x9b4168c3a30439 0x16fc27e850c8a7b 0x59c1b944fd8532) (w 0x8ec11785a28a7f 0xce412e81948adb 0xc7c1a98143028a 0x73c0aa815e828b)))) (q (q (q (w 0x57e287858082ab 0x52e10281ff0295 0xe9a0e7c2a30a51 0x66c29c41ff8546) (w 0x692102c1730316 0x59e099856902ce 0x150419c8567066d 0xc7c0b9829d06fa)) (q (w 0x8120a8c14f02a2 0x7540e8815100ee 0x5cc18f829d06fa 0x56c03b818e82a3) (w 0x4cc0a981190652 0x7460a88173063e 0x6941be83c90a7d 0xa1c0b9805500b6))) (q (q (w 0xc7c0e883370672 0xca40ad818e80ab 0x14c421c415b8232 0x63c0f98360831f) (w 0xd7c0b3805f06fa 0xa1c02a815b02a6 0x5440e88339066e 0x1560b9831f000e)) (q (w 0x2408d842f0011 0xc7c19b813500bf 0xaa4195411b80aa 0x8541be811902b6) (w 0x59c0d285670792 0x17c09a83390046 0x46c02a8173063e 0x17e12b84ae80ab)))))) (q (q (q (q (q (w 0x15208dc29f0a75 0x3e422540558696 0xdca07cc48d094e 0x32a09ac3a904d6) (w 0x32e25881e30232 0x5cc2a483a50425 0x5462bf84a68233 0x3ca0a9c2530011)) (q (w 0xd2421040f382da 0x59e0d781e682b7 0x128c1ee82fb06e1 0x57a0b3c167041e) (w 0xf5c019415f8726 0x5b616e83168067 0x5ea065c20d0195 0x9541d7417b87aa))) (q (q (w 0x6961408442831f 0x2320d7c343044d 0xbc41b6406780ce 0x1440b0804a811b) (w 0x5bc0a4404b80a6 0x4bc02b82090962 0x14e0a6857680a3 0x13ca02bc09f0011)) (q (w 0x14020a4c31f0696 0x58618f82b104fa 0x124a0e0c1c10bbd 0x9d418d41d18bfe) (w 0xb5c2dc41d58632 0x8e400641e38536 0x31a006c31f07fe 0x41c29b40c7813e)))) (q (q (q (w 0x79e1a685b4820f 0x59a0f9c2410561 0x158c30783770492 0x361a5800c82cf) (w 0x1332102c26b05a1 0xe8c1e7420d8702 0x93c2b68264841f 0x7ca109c03d06a2)) (q (w 0x27c2cc422785ba 0x7e60fc84928483 0x95e1c384ed0991 0x2401d85350191) (w 0xa4429e40c9812e 0xbec27a831b069a 0xc0410240e381c6 0xe3c077849c84bb))) (q (q (w 0x3bc1dc84c881df 0x13540d9854481df 0xf6c26a825707b6 0x20c27140ef81de) (w 0xa1e21d847284af 0x1322138c27100d5 0xe0c259429f8c16 0x1942fa850c8553)) (q (w 0x9740b685a685a3 0x12f426382fb0c1a 0xe14268416d8532 0x93c2d7431781de) (w 0x31c00443198bc2 0x1be0de807d00de 0x149203ec1910731 0x82c1f181f1058e))))) (q (q (q (q (w 0x87c13784e9073e 0x163c11583f6818f 0xaa424981730142 0x165c2c7419189a2) (w 0x32e26882a90196 0x124a0dec1a70a0d 0x7c618b849d086a 0x74e24981d30be5)) (q (w 0x12740e981f10011 0x74e07784d1062e 0x124c0e981bb0379 0x18a0dec317093a) (w 0x32c0de848d0706 0x1344249819108ba 0x12f418b849d01de 0x6f62d185da8323))) (q (q (w 0xfbc04580910966 0x48c23981050896 0xe54219840107ea 0x1344162848d09a6) (w 0x31c1b7409181de 0x416246817d0302 0xbcc16985eb06dd 0xfd4212810509aa)) (q (w 0xb441ca84330862 0x5f404883830966 0x11741628191091a 0x24625e80ef09a2) (w 0xccc052826b0799 0x52409981e5018e 0xe0c259824f0b3a 0xaa2063c31f09a2)))) (q (q (q (w 0xc2c063800d049e 0x1274048833f0ba2 0x3bc268817d062e 0x2840de40918322) (w 0x134404883830966 0x24618b849d01de 0x31e07781bd09a1 0x29c00482130bb5)) (q (w 0x101407784d1018e 0x24418b849d0532 0x24607784d10552 0x24063c5130b81) (w 0x157c2dd83fb020b 0x11cc12781238532 0xe0426a843b0992 0x134c1c1837f0966))) (q (q (w 0x3bc2688317093a 0x15ec2044133897a 0x12cc1e585f30066 0xc5c24e81330706) (w 0x1342019c0ef09a2 0x274064413386fe 0x17bc00440c98362 0x32424f81770932)) (q (w 0x11740d8813309aa 0xc5c24e80ef0066 0x1bc15440338122 0x5bc116406f89a2) (w 0x12340dd820903de 0x69c25e80630b1e 0x1bc22e80cb0706 0x1441a0406f89a2))))))) (q (q (q (q (q (q (w 0x1460d3833f0ba2 0x12cc26982d50119 0x11cc03b80a70956 0x2bc055408d83da) (w 0xb1404683830966 0xe54268408d88ba 0x10c4212808c8157 0xb1406580510156)) (q (w 0x127407784d108ba 0x10fc0044051862e 0x1bc028809d012e 0x3bc04880330926) (w 0xce25e8317093a 0x1344259837f0b49 0xc5c24e80330902 0x3bc268838301de))) (q (q (w 0x29c19280168067 0xd6c13440178532 0x89c234800b049e 0x14611d829105ba) (w 0x9b41f0816d0781 0x4ec268830d00a2 0x78c2fb826c80a3 0x101400b800900a2)) (q (w 0x12cc2688299019e 0x17ca00bc49d0996 0x5c24682a902ce 0xc5c019849d09a2) (w 0xbe40f4401781de 0xe0c23c40338492 0x61c0b080fe80a3 0x15ac1a483ff0472)))) (q (q (q (w 0x2360ff826c80df 0x149c122827d01fd 0x2461a4831f068a 0x153c00481530b65) (w 0xc7c04d83c30122 0xc342c183e50692 0x2440044097843e 0xd7204ec31f0a9e)) (q (w 0x2ae18f824f047a 0x22064c36702e1 0xec41d9854f068a 0x63c1b9814d02e2) (w 0x12e41cb805f0532 0x32e18f834900aa 0x4ce04b81830965 0x26c09984ef0195))) (q (q (w 0x127404b8349063e 0x5dc15085bc812f 0xd2418f805f0b42 0x25e04b84a680bf) (w 0x127404dc1b30ad5 0x4c08e4097812e 0x15407f819502b2 0x159c0a680c88197)) (q (w 0xadc13684850236 0x6640cd855b04aa 0xd2418f85830ad6 0x90c2b5809500aa) (w 0x32c1a4831f045e 0x46c19183e4812b 0x160c2b58197047e 0xcdc04a80cb0136))))) (q (q (q (q (w 0xd2419a82550a12 0xf0c2b3411b863e 0x5c402f814d0af2 0x1541a4831f0652) (w 0x5342b3405f8b06 0xf7c27a80c90666 0x103402f827b097a 0x32c04a811b0b06)) (q (w 0x25c02a8349063e 0x16cc04e405f893a 0x5340a78567026a 0xc7c1ef80c9012b) (w 0x2762c180550692 0x32e256818307c9 0x5c204ec27b0139 0x32c1ef809d012a))) (q (q (w 0x26c1a48583063e 0x2562c1855900aa 0x3fc0ac80910239 0x12b202ac19500aa) (w 0x56a04dc18307be 0x26c02a809507d6 0xbdc10740558b06 0x25c02f8054812b)) (q (w 0x15624e84b9093a 0xaaa02fc6070939 0x15842b68299062a 0x13d426a83eb0772) (w 0x13b204bc49d069a 0x5c253409b835a 0xb1c144826c813b 0x93c2b0848b06d2)))) (q (q (q (w 0x13e2065c2990b7e 0x32e14c80cb045e 0x120405180270011 0x10641fe80f90176) (w 0x2f42398415094e 0x2ee25381db091a 0x2207cc1db0829 0x10ec01384730146)) (q (w 0x12440b580470902 0x112c07c84190452 0xb4015802f07da 0x44416180670176) (w 0x123425380fd03b6 0xc4c1698510804f 0x92c146829304da 0x994134844b0846))) (q (q (w 0xb0c014802f01f2 0x144a015c0fd069a 0x95c2e083790b86 0x8ec01580bd08e6) (w 0xd341dc83e5004e 0x134c25e82c3091a 0x32c2598183094e 0x13b40dc81b308ba)) (q (w 0x154262809b0926 0x9e04b849d00be 0x13e2015c0630925 0x294133402f86f2) (w 0x156c19e81650036 0x6e18f80270326 0x72a023c0ef0395 0x15622982b1010e)))))) (q (q (q (q (q (w 0x7ca02fc1c50bbd 0x9a033c26d0a26 0x153422e40978722 0x29613982668137) (w 0x26a05dc2650676 0x71c058409b869e 0x6a058c45d097a 0x9c0c980250ace)) (q (w 0x129a012c349063e 0x2f601384d50406 0x1202065c36b05f9 0x75413640f985fe) (w 0x80407c84810202 0xf6404a80cb094e 0x2f425e81fd004e 0xef204ac0b108ba))) (q (q (w 0x2f60eb81d90a0a 0x37c084857f0441 0x88c14a857e8197 0x2f617080bd063a) (w 0x131405e82df084d 0x40c29584ea817b 0x131408880bd01be 0xf7c0e88583091a)) (q (w 0xe4407184b2817b 0x145c20c80cb07b2 0x13540ed84c502fe 0x26c05e84d30716) (w 0x117425e8027012a 0xe2c26a83d90b06 0x26c24684bd004e 0x15e02b82c8812b)))) (q (q (q (w 0x25405ec1c30925 0x25605884a708ba 0xb2203ec07d0925 0x129a02bc0570132) (w 0xa6c209409981de 0x32e19781948163 0xeb2071c5710af9 0x102c01340f98222)) (q (w 0xde42c383e48203 0x64c2e7824f0772 0x254186809b004e 0x4041d58099043e) (w 0xbc2e741038902 0x15a017c0270326 0x160c1f283c50122 0xeac10f830d0a96))) (q (q (w 0x40422e80950132 0x131407c80bc80af 0x3b422e848d00ae 0x9c04d81030402) (w 0x16aa02bc099012a 0x24601383b907aa 0x49202bc05709a6 0x23a00dc34d0036)) (q (w 0x13d42d5408f8126 0x1202049c027069a 0x37425e84b3056a 0xa41e383c50092) (w 0xf9408682690a12 0x9b4171803904ea 0x2cc123824b00ce 0x9c0c98009067a))))) (q (q (q (q (w 0xee40e08057016a 0xde41a6839d037e 0xa9c14e82990536 0x15c41324029854a) (w 0xde4152802904a6 0x14841574029869a 0x70404b82068073 0xe411c84bd00ae)) (q (w 0xe6014824f04a6 0xb1c13683fb0b55 0x9c03184890ac2 0x8e411981c100ae) (w 0x9c25e8391030a 0x123c2c940498052 0x2403780630912 0xee40e0805707aa))) (q (q (w 0x1722037c4e5069a 0x64163833b014a 0x240178561091e 0x1bc00d80630912) (w 0xd3427281c100ae 0x12401c8029012e 0x24c25e84930126 0x6401080ba8037)) (q (w 0xa611d80548043 0xcd2017c39100c5 0xac41bc829b04e6 0x25c0314039855a) (w 0x1bc2d5404980ae 0x12404b84890532 0x9c01c818707fe 0xd3420b839d0382)))) (q (q (q (w 0x9c017848c8073 0xe421581c100ae 0x105c0148153097a 0xe740df80930036) (w 0x7040138193069a 0x2a42fd401b8926 0x32a014c58b010e 0xd52017c349063e)) (q (w 0x72c18f80910472 0x9c0c9858307b6 0x2d42b5801b02fa 0x180407f403980ae) (w 0x72c0a28039046a 0x2d4013819307b6 0xd3400d817d00ae 0x47201cc5830ad6))) (q (q (w 0x8d401782770662 0x940a680c902e2 0x5f401c83e500be 0xc7c1a680910036) (w 0x5e404640258b06 0x11b421e84da805f 0x25c25b84a508fa 0x13c02680db011e)) (q (w 0x17405881eb02ba 0x99c11b806100b2 0x4ac1ed8485088e 0x48409f81430282) (w 0xce419982cf078a 0x6c0be819303f6 0xe740488057004e 0xa8c00383b9069a))))))))) (q (q (q (q (q (q (q (w 0x12612781008073 0x9404883630072 0x9a012c26d005e 0x1644004402f862e) (w 0x12419c81310286 0x64c012802f0396 0x5f402b80b5004e 0x961a6839d0036)) (q (w 0x17c14180e3059d 0x170c12583e503f6 0x9c0c983b9004a 0x16aa012c34d0122) (w 0x11a017c027088e 0xa0419d82670286 0x5f405a81930512 0xe7402b80270036))) (q (q (w 0x6e12782bb069a 0x93c00d802f04d9 0x96012810106f2 0x8cc2db827503cd) (w 0x960128101004f 0x9c14c801b04d9 0x6e080802507c2 0x155412c800306c9)) (q (w 0x8e41a9801b0422 0x5415640038bae 0x114a00ac3a105b2 0x1ec296402584ea) (w 0xbe0938492804f 0x179201cc375055d 0x8e403640478492 0xda42ae80088093)))) (q (q (q (w 0x892026c29904f2 0x8cc02682ab0032 0xa641fd826d03ee 0x214249404d888e) (w 0x1560ba8492809f 0x124a02bc1130925 0x63424940598312 0x17e0c5849280bb)) (q (w 0x222030c1ad0925 0x1dc249406382fa 0x1be043849280db 0x124a03bc1170925) (w 0x6ac24940858352 0x2260b98492810f 0x472046c17d0395 0x151c249408f82fa))) (q (q (w 0x24e20884928123 0x124a04ac5730925 0x55c24940978a92 0x1ce03984928133) (w 0x124a04dc4dd0925 0x16b424940a58aea 0x2c62f484928153 0x124a059c3610925)) (q (w 0x130c24940bb8a42 0x3260bd8492817b 0x124a065c17d07a1 0x61424940818102) (w 0x38e283849281bb 0x124a076c1190925 0x5f4006406980d2 0xa60148492801b))))) (q (q (q (q (w 0x1272024c17d0091 0x6c26480f9871e 0x93c2ec831881ff 0x43c2b783d28203) (w 0xb042e1836b06a2 0x93c15d837906ea 0xb5426f85228207 0x4362e081688213)) (q (w 0x13f2087c29907f5 0xe1424d411385ea 0xcc089826c822f 0x7da019c29909f6) (w 0x33c13641138776 0xcc16e82d70532 0x33e0af84b48067 0x171a084c0e50211))) (q (q (w 0x144268411980f6 0x9a41a9811b8696 0xa642eb82110472 0x48613a82ea823b) (w 0x124092c35309a1 0xa6c08e828f0242 0x45413b8366824f 0xde411c841b09e2)) (q (w 0xc2684115823a 0x45414c812700f6 0x45613f826c80f7 0x9b413f800d00a1) (w 0xa6408e829b04ea 0x7841f8400d80f6 0x1241a58050824f 0x3603d8299001a)))) (q (q (q (w 0x13c413282770229 0xa6c1bc823906ae 0x12608e85d70422 0xde413285310229) (w 0xa6415484d080f7 0x8e4006807b06a6 0x175c14d811d0422 0x46c132400d8092)) (q (w 0x9d4001826d04fe 0x12400680a50806 0xa6c14c8211023a 0x9b2001c5d70472) (w 0x78c16e828f049a 0x2401a85b90472 0x3600182630bae 0x482024c34b0ba9))) (q (q (w 0xb041308551058e 0xd404f8251008e 0xd40248051008f 0x98c2eb8009001a) (w 0x8e400181190b72 0x120c061810880a3 0x81425f847509ae 0xbc427b407b89fe)) (q (w 0x135c241812701ca 0x272052c4bf08ea 0x36c03d80a50002 0x62598065017e) (w 0x41c01883e700f5 0xb1c16580010b62 0x7c2a8829704da 0x171c04a827f0046)))))) (q (q (q (q (q (w 0x11c01a804905a6 0x98c2eb8009001a 0xa3402882390232 0x600185b904ea) (w 0xd4000812504c9 0x98c2eb800900a2 0x9a2000c2390006 0xd40288001024a)) (q (w 0x98c11c85d70012 0xe0422d40018006 0x1b400440038876 0x322006c5fd0152) (w 0x1774004401f80c2 0xb6c18083a3019a 0x169c18080148047 0xc62c4804d04a2))) (q (q (w 0xe62023c37f08c5 0xdec02f400b8016 0x27c062801d057e 0x11bc0708448803b) (w 0xeda024c0f508fe 0x542d3404d88ce 0x5612882990796 0x1162028c0610b09)) (q (w 0x17e270847f01ce 0x40a033c08300cd 0x16c181407b860a 0x2561a580aa80b7) (w 0x1232052c1c90919 0xd64246405780ae 0x2fe1a8848c8157 0x1232061c1b70919)))) (q (q (q (w 0xdc24640418082 0x1de03b848c806f 0x1232064c1b50919 0x4a42464085810a) (w 0x36e097848c819b 0x123201ec03d0919 0x51c24640e1825a 0x40e09d813881cf)) (q (w 0x23a083c13b023d 0x4ec1ad408f8276 0x23609d808c8213 0xc9c1958159011d) (w 0x2240438080811f 0x10140b482b08103 0x37400441158532 0xb342d341198152))) (q (q (w 0x240fb832102ee 0x8cc117856d057a 0x46e14c84050476 0x8e08780c70045) (w 0x11dc0d082170205 0xd400485e102ee 0x284062803b0082 0x14c081819e806b)) (q (w 0x22404085a90132 0xee2018017010e 0x266128801903ed 0x22062c11b0231) (w 0x24a08cc5650b76 0xe72009c06f0026 0x3406240938156 0x24a062c299080a))))) (q (q (q (q (w 0x20c00440c38186 0x2a03ac2e700ea 0x21c05e400b801e 0x6840b18102801f) (w 0x20e0bb80a708ee 0x21407080af00d1 0x6740aa80e680d3 0x2be1c08116814f)) (q (w 0x111c03d851504d9 0x1ee12780bf0082 0x2f623d80e908a9 0x100c1da801d00f9) (w 0xa64018401d8162 0x2401b82608063 0x37428981210a16 0x8cc14c80a90556))) (q (q (w 0x49c226403784da 0xe542cd842d08c2 0x9a4025833f0092 0x44032810b0242) (w 0xe406385bf0016 0x107410e808b045e 0xa64202859507d2 0xf9c12e826d0466)) (q (w 0x2e08783930062 0x126415f84870a15 0xa6406480a10082 0xb4c2e081148023) (w 0x1261c084708083 0x134c045843b057e 0xac4032810d0172 0x1004212830f05a6)))) (q (q (q (w 0x10141ca84330862 0x11ca03ec2330532 0xd0421d85eb0a26 0x17c03e40b189a6) (w 0x104235405f8022 0x12a405e843b061e 0xe54218842500be 0x4422e83bf0162)) (q (w 0x9b4119800b05da 0xe4c1f3825d006e 0x2bc0188595021e 0xb1425e400b897a) (w 0x142c28d85a6806f 0x8e08780c70046 0x10a2020c3850941 0x1584057405f839e))) (q (q (w 0x2e601884d280fb 0xaec011828708b9 0x2e403e841d0532 0xc024407d897a) (w 0xaec00a84d28007 0xc8402f40158532 0x8c05d80b300aa 0x172c15d850b001a)) (q (w 0xeac14c85610152 0x56019807d002a 0x1fc004809f0a31 0x9b202ac29900e2) (w 0x5418283010a06 0x1ec00880ae80bf 0x17e4106401188ba 0x9b414c83cb0082))))))) (q (q (q (q (q (q (w 0x10600a83050602 0x4842f3815103e9 0x12416a805500be 0x42405780a1057e) (w 0xeac17d82990726 0x9c00082330082 0x54182830104da 0x40401280088093)) (q (w 0x8cc14c82410bc2 0x9402484a6804b 0x54182830104da 0x940ed8552804b) (w 0xc14180826d004e 0x4422e8041002a 0x1142994011802e 0x94415c804b0182))) (q (q (w 0x3d401f829304c2 0x9b41848233004e 0x37c00a83050602 0x98400c8008804b) (w 0x8c28d806703ee 0x8cc220844d0526 0x9422780eb01ca 0xc0413683090022)) (q (w 0x44a008c015060a 0x13c05d850b0242 0x8cc13c80dd0556 0x44012c0a90796) (w 0xc0413682fb0532 0x2a008c015060a 0x1942cd808b0b46 0x109418782d30562)))) (q (q (q (w 0xdc17683950862 0x9b411982fb0022 0x2e00a83050602 0x9d4156810d0195) (w 0x99412f8021007a 0x8cc14c824f0b46 0xf2c005833f0162 0x54182830104da)) (q (w 0x134a005c011016a 0x168c15f80230006 0xac4032859b0116 0x10c4212830f05a6) (w 0x2d41768299072a 0xf2c00882fb006e 0xc14180826d0466 0x2540474003802a))) (q (q (w 0x441a380b1063e 0xc0413682330796 0xc19f8015060a 0x44a001c0170016) (w 0x8c296810d0526 0x1194222823305ca 0xc2407880fb01d2 0x2e182830104da)) (q (w 0x4400580030049 0xc0413682fb0532 0xbec25e8015060a 0xba40264003802a) (w 0x1354297839f04b6 0x2e27e82990756 0x134400580c30a89 0xc8402d400b85a6))))) (q (q (q (q (w 0xa141e585eb04da 0x4614c80cb00c6 0x4400ac0a50125 0x6c14c850d0b7e) (w 0x2e169800b09a2 0xe5c119825b07c9 0xb4c27e85b70156 0x2c268821f061a)) (q (w 0x4600d84c88017 0x6bc262402189a2 0xb4c2db82310bd6 0x2e010800b0b3e) (w 0x2c010c0330979 0x6c00380828017 0x2e005809c800f 0x412012c51d00d5))) (q (q (w 0xa640518405060e 0x11cc09b8480804f 0x169c14081e8806f 0x17ac2a18551079a) (w 0xf614c85890472 0x6c26480c301f1 0x1822020c4d1007f 0xd4c28984e7034a)) (q (w 0x1162f582390bfa 0xf92024c01b0279 0xc3427f8353007a 0x1d401b403d843e) (w 0xde14c8405015a 0x9c4240802708e5 0x44401b84d3039a 0x127422e803d098a)))) (q (q (q (w 0x27426880410092 0x10a013c02109aa 0x2dc18883f9005a 0x3cc06b80d90296) (w 0x3dc06980d103ba 0xa2c1f984250832 0x103c1f884730902 0x1654032840709a6)) (q (w 0x13fc1ea85fd008a 0x87c2d8808d01fa 0x444012402d813a 0x8c091402583b6) (w 0x134c262802508e6 0x27401680ff0062 0x104013845d0042 0xa7a010c4d10016))) (q (q (w 0x401040238036 0x8e01184d08003 0x19426981db0a3d 0x12740dc80350be2) (w 0x54088809d071e 0x40118011098a 0x12cc268800b0042 0x6c1c684c88003)) (q (w 0x12f2000c00109a2 0x3340cf400b8586 0x561bf80008023 0x8625680030981) (w 0x54259800309a9 0x600083830002 0x11a00ac0330965 0x3a011c4570006)))))) (q (q (q (q (q (w 0x155c00e400f8142 0x127200ec00103a2 0x414c800d080a 0x992012c2a9070a) (w 0x3412883530132 0x1342006c0010472 0x100c0074025804a 0x4062400f8002)) (q (w 0x12cc0068024804f 0x36012801b0b1a 0x9403085b10049 0x162006c001001a) (w 0x402e40258002 0xc6000804e805b 0x1ba019c00100d9 0x404440358002))) (q (q (w 0xf60008402806f 0x1142020c0010121 0x404b40438002 0x11e00081f8808b) (w 0x1ca015c0010055 0x404d40498002 0xbe000802e8097 0x38a00fc001003d)) (q (w 0x4076404d8002 0x1560008086809f 0xa202cc00100c1 0x403b40298002) (w 0x146000805080b7 0x15a02ec0010109 0x404040578002 0xee000803a80bf)))) (q (q (q (w 0x4a030c00100d1 0x14c08140018002 0x14e1bf841e8027 0xbe026802f0011) (w 0x13601980350011 0xd601a805b0059 0x8bc0048033009d 0xac02e8061006a)) (q (w 0xdc1bf800f08be 0x33c00683bf00a6 0x9c256400f877e 0x3e00b8053001e) (w 0xe2c0214027807e 0xe6a019c00d0056 0x9c1df803307ca 0xac22e4033801e))) (q (q (w 0x3bc0138033003a 0x46200ec00d001e 0xdc02c80070002 0x7425d838f092e) (w 0x12cc013800f0036 0x35401440018712 0x114083400780f2 0xe2400a8000801f)) (q (w 0x34007802c8003 0x67c009802e801f 0x16401b801b0096 0x134419680ae8027) (w 0x24023854e803b 0xdc10b80108013 0x134004401180ba 0x15c05380408013))))) (q (q (q (q (w 0x68c0cf8019042a 0xd4024800901c2 0x26008805d006e 0xc8400e838109b2) (w 0x34000821f065a 0xbbc00184948023 0x24267400389a2 0x2600680010642)) (q (w 0x13200ec00109a9 0x9401680a70032 0x67c00e821500ae 0x87c00480db0346) (w 0xc02e80370022 0xac410d85128013 0xfc00440118072 0x8c22f4009813a))) (q (q (w 0xe07f80028033 0x15402780a10965 0xe0c00c8017007a 0x3a00bc4d10006) (w 0xf402f803b000e 0x6c02c801f08ba 0x740018037002e 0xe0c01540078012)) (q (w 0x24006802a802f 0xacc205849c8033 0x6625e80070032 0x340048017000d) (w 0x5c1c18020802f 0x7c26940018002 0xbc421b401789a2 0x8ec00880048037)))) (q (q (w 0xc4024800f009e 0x1202002c009006e 0xb540ef82190036 0x16400284730026) (w 0xac159800b09a2 0x1c05a821f01fa 0x6400080170756 0x12f40068009003a)) (w 0x132c00a4001813a 0x400e800300a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2728004 : (runProg 5 (evenMask 217) (s2728004,get4 s2728004 0) p2728004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u100 := (R (R (R Z4110 u36 36) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2728004 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1559,Z3439,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u106 Z501 106),(R u101 Z1986 101),(R (R Z3977 u56 56) u120 120),(R u106 Z501 106)⟩,⟨Z810,Z2420,Z810,Z810⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u59 (R u57 Z3001 57) 59),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1627 u28 28),Z3716,(R u65 Z128 65)⟩,⟨Z548,(R u121 Z2106 121),Z4063,Z548⟩,⟨Z936,(R (R (R Z2537 u81 81) u97 97) u117 117),Z936,Z936⟩,⟨(R Z1390 u123 123),(R u121 Z3137 121),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u100 Z187 100),(R u106 Z1756 106),Z3895,(R u100 Z187 100)⟩,⟨(R Z613 u108 108),(R (R Z2221 u108 108) u123 123),Z4140,(R Z613 u108 108)⟩,⟨Z1020,Z2649,Z1020,Z1020⟩,⟨Z1435,(R (R Z3235 u61 61) u64 64),Z1435,Z1435⟩⟩,⟨⟨(R u65 Z449 65),(R (R u100 Z1866 100) u108 108),Z3938,(R u65 Z449 65)⟩,⟨Z779,Z2369,Z779,Z779⟩,⟨(R u85 Z1158 85),Z2797,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1519,Z3309,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1580,Z3521,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z506,(R u101 Z1998 101),Z4024,Z506⟩,⟨Z821,Z2427,Z821,Z821⟩,⟨(R Z1336 u122 122),(R u59 (R u57 Z3011 57) 59),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z141,(R (R Z1632 u28 28) u64 64),Z3783,Z141⟩,⟨Z555,(R u106 Z2152 106),Z4077,Z555⟩,⟨Z967,(R Z2589 u122 122),Z967,Z967⟩,⟨Z1422,(R Z3155 u117 117),Z1422,Z1422⟩⟩,⟨⟨(R Z349 u69 69),(R u100 Z1796 100),Z3909,(R Z349 u69 69)⟩,⟨(R Z617 u108 108),(R u101 Z2310 101),(R (R Z4150 u56 56) u120 120),(R Z617 u108 108)⟩,⟨Z1037,Z2675,Z1037,Z1037⟩,⟨Z1440,Z3252,Z1440,Z1440⟩⟩,⟨⟨Z465,(R (R u100 Z1870 100) u108 108),Z3945,Z465⟩,⟨Z784,Z2375,Z784,Z784⟩,⟨(R u85 Z1171 85),Z2806,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1533,Z3317,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1588,Z3570,(R u65 Z66 65)⟩,⟨Z519,(R u100 Z2048 100),Z4034,Z519⟩,⟨Z898,(R Z2459 u64 64),Z898,Z898⟩,⟨(R Z1340 u122 122),(R u59 (R u57 Z3015 57) 59),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z172,Z1712,Z3863,Z172⟩,⟨Z560,(R (R (R u106 Z2169 106) u108 108) u122 122),Z4126,Z560⟩,⟨Z972,Z2636,Z972,Z972⟩,⟨Z1426,Z3186,Z1426,Z1426⟩⟩,⟨⟨Z401,(R u100 Z1800 100),Z3923,Z401⟩,⟨Z694,Z2325,(R (R Z4162 u56 56) u120 120),Z694⟩,⟨(R u85 Z1066 85),(R u100 Z2683 100),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R Z3262 u123 123),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u106 Z489 106),(R u37 Z1913 37),Z3954,(R u106 Z489 106)⟩,⟨Z790,Z2389,Z790,Z790⟩,⟨Z1219,(R (R Z2855 u117 117) u120 120),Z1219,Z1219⟩,⟨Z1541,Z3331,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1598,Z3615,(R u65 Z116 65)⟩,⟨Z542,(R u121 (R u106 Z2093 106) 121),Z4057,Z542⟩,⟨Z927,(R Z2484 u108 108),Z927,Z927⟩,⟨Z1370,(R (R Z3100 u122 122) u123 123),Z1370,Z1370⟩⟩,⟨⟨(R u100 Z180 100),(R u106 (R u100 Z1752 100) 106),Z3875,(R u100 Z180 100)⟩,⟨(R Z588 u28 28),Z2214,Z4132,(R Z588 u28 28)⟩,⟨(R Z985 u81 81),(R Z2644 u123 123),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1430,(R Z3206 u122 122),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z440 65),(R Z1817 u97 97),Z3931,(R u65 Z440 65)⟩,⟨Z740,(R u106 Z2361 106),Z4166,Z740⟩,⟨(R u85 Z1109 85),(R u100 Z2693 100),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1512,Z3296,Z1512,Z1512⟩⟩,⟨⟨Z496,(R u101 Z1936 101),Z3960,Z496⟩,⟨Z794,Z2413,Z794,Z794⟩,⟨(R u121 Z1280 121),(R u121 Z2942 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1550,Z3372,Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1560,Z3456,(R u65 Z19 65)⟩,⟨(R u106 Z503 106),(R u101 Z1987 101),Z3978,(R u106 Z503 106)⟩,⟨Z816,Z2421,Z816,Z816⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u59 (R u57 Z3002 57) 59),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1628 u28 28) u64 64),Z3759,(R u65 Z129 65)⟩,⟨Z550,(R u121 Z2109 121),Z4064,Z550⟩,⟨Z941,(R (R Z2565 u49 49) u58 58),Z941,Z941⟩,⟨(R Z1391 u123 123),(R u121 Z3143 121),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R Z270 u5 5),Z1757,Z3896,(R Z270 u5 5)⟩,⟨(R Z614 u108 108),Z2230,Z4141,(R Z614 u108 108)⟩,⟨Z1023,Z2651,Z1023,Z1023⟩,⟨Z1436,Z3239,Z1436,Z1436⟩⟩,⟨⟨Z455,(R u100 Z1867 100),Z3939,Z455⟩,⟨Z780,(R u106 Z2372 106),Z780,Z780⟩,⟨(R u85 Z1166 85),(R (R Z2800 u117 117) u120 120),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1527,(R Z3311 u120 120),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1583,Z3564,(R u65 Z63 65)⟩,⟨Z512,(R u101 Z2000 101),Z4027,Z512⟩,⟨Z826,Z2428,Z826,Z826⟩,⟨(R Z1337 u122 122),(R u59 (R u57 Z3012 57) 59),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨Z149,Z1635,Z3810,Z149⟩,⟨Z556,(R (R (R u106 Z2164 106) u108 108) u122 122),Z4078,Z556⟩,⟨Z969,(R Z2591 u122 122),Z969,Z969⟩,⟨Z1423,Z3158,Z1423,Z1423⟩⟩,⟨⟨(R Z352 u69 69),(R u100 Z1797 100),(R (R Z3914 u56 56) u120 120),(R Z352 u69 69)⟩,⟨Z645,(R u101 Z2311 101),Z4151,Z645⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2676 100),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1441,(R Z3258 u123 123),Z1441,Z1441⟩⟩,⟨⟨Z471,(R u101 Z1895 101),Z3946,Z471⟩,⟨Z786,Z2379,Z786,Z786⟩,⟨Z1193,Z2849,Z1193,Z1193⟩,⟨Z1537,Z3318,Z1537,Z1537⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1591,Z3572,(R u65 Z69 65)⟩,⟨Z522,(R u100 Z2050 100),(R (R Z4046 u56 56) u120 120),Z522⟩,⟨Z920,(R Z2461 u64 64),Z920,Z920⟩,⟨Z1341,Z3052,Z1341,Z1341⟩⟩,⟨⟨(R u100 Z174 100),(R u106 (R u100 Z1749 100) 106),Z3864,(R u100 Z174 100)⟩,⟨Z562,Z2170,(R (R Z4129 u56 56) u120 120),Z562⟩,⟨Z980,Z2639,Z980,Z980⟩,⟨Z1427,Z3198,Z1427,Z1427⟩⟩,⟨⟨Z405,(R u100 Z1801 100),Z3924,Z405⟩,⟨Z697,Z2329,(R (R Z4163 u56 56) u120 120),Z697⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2687 100),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1490 85),(R Z3263 u123 123),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z491,(R u101 Z1932 101),(R (R Z3957 u56 56) u120 120),Z491⟩,⟨Z791,Z2392,Z791,Z791⟩,⟨(R u121 Z1265 121),(R (R Z2856 u117 117) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1543,Z3337,Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1599,Z3616,(R u65 Z117 65)⟩,⟨Z543,(R u121 (R u106 Z2096 106) 121),Z4058,Z543⟩,⟨Z929,(R Z2486 u108 108),Z929,Z929⟩,⟨Z1375,(R (R (R Z3101 u108 108) u122 122) u123 123),Z1375,Z1375⟩⟩,⟨⟨(R u100 Z182 100),(R u106 (R u100 Z1753 100) 106),Z3876,(R u100 Z182 100)⟩,⟨(R Z590 u28 28),(R (R Z2217 u108 108) u123 123),Z4134,(R Z590 u28 28)⟩,⟨Z989,(R Z2645 u123 123),Z989,Z989⟩,⟨Z1431,(R Z3207 u122 122),Z1431,Z1431⟩⟩,⟨⟨(R u65 Z441 65),(R u100 Z1847 100),Z3933,(R u65 Z441 65)⟩,⟨Z772,(R u106 Z2362 106),Z772,Z772⟩,⟨(R u85 Z1111 85),(R Z2695 u120 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1513,Z3297,Z1513,Z1513⟩⟩,⟨⟨(R u106 Z498 106),(R u101 Z1937 101),Z3966,(R u106 Z498 106)⟩,⟨Z795,Z2414,Z795,Z795⟩,⟨(R Z1282 u81 81),(R u121 Z2944 121),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1552,Z3432,Z1552,Z1552⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1561,Z3510,(R u65 Z21 65)⟩,⟨(R u106 Z504 106),(R u101 Z1995 101),Z3980,(R u106 Z504 106)⟩,⟨Z817,Z2425,Z817,Z817⟩,⟨(R (R Z1314 u28 28) u58 58),(R u59 (R u57 Z3003 57) 59),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1629 u28 28) u64 64),Z3762,(R u65 Z130 65)⟩,⟨Z551,(R u106 Z2148 106),Z4069,Z551⟩,⟨Z944,Z2580,Z944,Z944⟩,⟨(R Z1393 u123 123),(R u121 Z3144 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z286,(R u106 Z1758 106),Z3897,Z286⟩,⟨(R Z615 u108 108),Z2242,(R (R Z4144 u56 56) u120 120),(R Z615 u108 108)⟩,⟨Z1029,Z2656,Z1029,Z1029⟩,⟨Z1438,Z3245,Z1438,Z1438⟩⟩,⟨⟨Z459,(R (R u100 Z1868 100) u108 108),Z3940,Z459⟩,⟨Z781,(R u106 Z2373 106),Z781,Z781⟩,⟨(R u85 Z1168 85),(R (R Z2802 u117 117) u120 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1530,(R Z3314 u120 120),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1584,Z3566,(R u65 Z64 65)⟩,⟨Z516,Z2011,(R (R Z4030 u56 56) u120 120),Z516⟩,⟨Z829,Z2435,Z829,Z829⟩,⟨(R Z1338 u122 122),(R u59 (R u57 Z3013 57) 59),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨Z155,Z1653,Z3859,Z155⟩,⟨Z557,(R (R (R u106 Z2166 106) u108 108) u122 122),Z4124,Z557⟩,⟨Z970,Z2594,Z970,Z970⟩,⟨Z1424,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1424,Z1424⟩⟩,⟨⟨Z383,(R u100 Z1798 100),Z3918,Z383⟩,⟨Z651,(R u101 Z2316 101),Z4152,Z651⟩,⟨(R u85 Z1060 85),(R u100 Z2681 100),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3259 u123 123),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z476,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3951,Z476⟩,⟨Z787,Z2382,Z787,Z787⟩,⟨Z1199,Z2850,Z1199,Z1199⟩,⟨Z1538,Z3321,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1592,Z3589,(R u65 Z70 65)⟩,⟨Z529,Z2052,Z4055,Z529⟩,⟨Z922,Z2464,Z922,Z922⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1750 100),Z3866,(R u100 Z176 100)⟩,⟨Z565,(R Z2192 u41 41),Z4130,Z565⟩,⟨Z982,(R Z2641 u123 123),Z982,Z982⟩,⟨Z1428,Z3200,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z434 65),Z1808,Z3925,(R u65 Z434 65)⟩,⟨Z713,Z2345,(R (R Z4164 u56 56) u120 120),Z713⟩,⟨(R u85 Z1104 85),Z2688,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1493 85),Z3291,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u106 Z492 106),(R u101 Z1933 101),Z3958,(R u106 Z492 106)⟩,⟨Z792,Z2409,Z792,Z792⟩,⟨(R u121 Z1271 121),(R u121 Z2940 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1544,Z3339,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1603,Z3619,(R u65 Z118 65)⟩,⟨Z546,(R u121 (R u106 Z2100 106) 121),(R (R Z4061 u56 56) u120 120),Z546⟩,⟨(R Z930 u81 81),(R Z2487 u108 108),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1384,(R (R (R Z3102 u108 108) u122 122) u123 123),Z1384,Z1384⟩⟩,⟨⟨(R u100 Z183 100),(R u100 Z1754 100),Z3881,(R u100 Z183 100)⟩,⟨(R Z591 u28 28),(R (R Z2219 u108 108) u123 123),(R (R Z4137 u56 56) u120 120),(R Z591 u28 28)⟩,⟨(R Z1014 u28 28),(R Z2646 u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1432,(R Z3210 u122 122),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z446 65),(R u100 Z1848 100),(R (R Z3936 u56 56) u120 120),(R u65 Z446 65)⟩,⟨Z775,(R u106 Z2366 106),Z775,Z775⟩,⟨Z1128,(R (R Z2776 u53 53) u56 56),Z1128,Z1128⟩,⟨Z1514,Z3300,Z1514,Z1514⟩⟩,⟨⟨Z499,(R u101 Z1939 101),Z3971,Z499⟩,⟨Z796,Z2416,Z796,Z796⟩,⟨Z1288,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1288,Z1288⟩,⟨Z1553,Z3433,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1563,Z3517,(R u65 Z25 65)⟩,⟨(R u106 Z505 106),(R u101 Z1996 101),Z4018,(R u106 Z505 106)⟩,⟨Z820,Z2426,Z820,Z820⟩,⟨Z1328,(R u59 (R u57 Z3010 57) 59),Z1328,Z1328⟩⟩,⟨⟨Z139,(R (R Z1631 u28 28) u64 64),Z3763,Z139⟩,⟨Z554,(R u106 Z2150 106),(R (R Z4075 u56 56) u120 120),Z554⟩,⟨Z945,(R Z2588 u122 122),Z945,Z945⟩,⟨Z1421,(R u121 Z3150 121),Z1421,Z1421⟩⟩,⟨⟨Z331,Z1765,Z3903,Z331⟩,⟨(R Z616 u108 108),(R u101 Z2304 101),Z4145,(R Z616 u108 108)⟩,⟨Z1036,Z2662,Z1036,Z1036⟩,⟨Z1439,Z3246,Z1439,Z1439⟩⟩,⟨⟨Z462,(R (R u100 Z1869 100) u108 108),Z3944,Z462⟩,⟨Z783,(R u106 Z2374 106),Z783,Z783⟩,⟨(R u85 Z1170 85),(R (R Z2803 u117 117) u120 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1532,(R Z3316 u120 120),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1586,Z3569,(R u65 Z65 65)⟩,⟨Z518,(R u100 Z2042 100),Z4031,Z518⟩,⟨Z894,(R Z2458 u64 64),Z894,Z894⟩,⟨(R Z1339 u122 122),(R u59 (R u57 Z3014 57) 59),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z158,Z1658,Z3861,Z158⟩,⟨Z558,(R (R (R u106 Z2167 106) u108 108) u122 122),Z4125,Z558⟩,⟨Z971,Z2630,Z971,Z971⟩,⟨Z1425,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1425,Z1425⟩⟩,⟨⟨Z394,(R u100 Z1799 100),Z3919,Z394⟩,⟨Z678,(R u101 Z2317 101),Z4153,Z678⟩,⟨(R u85 Z1062 85),Z2682,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R Z3260 u123 123),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z488,(R u37 Z1909 37),Z3952,Z488⟩,⟨Z789,Z2388,Z789,Z789⟩,⟨Z1213,Z2852,Z1213,Z1213⟩,⟨Z1539,Z3322,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1597,Z3614,(R u65 Z71 65)⟩,⟨Z541,(R Z2061 u120 120),Z4056,Z541⟩,⟨Z923,(R Z2482 u108 108),Z923,Z923⟩,⟨Z1369,(R (R (R Z3099 u108 108) u122 122) u123 123),Z1369,Z1369⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1751 100),Z3874,(R u100 Z177 100)⟩,⟨(R Z586 u28 28),Z2211,Z4131,(R Z586 u28 28)⟩,⟨(R Z983 u81 81),(R Z2642 u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1429,(R Z3205 u122 122),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z437 65),Z1811,Z3930,(R u65 Z437 65)⟩,⟨Z736,(R u106 Z2356 106),Z4165,Z736⟩,⟨(R u85 Z1107 85),(R u100 Z2689 100),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1500,Z3294,Z1500,Z1500⟩⟩,⟨⟨(R u106 Z495 106),(R u101 Z1934 101),Z3959,(R u106 Z495 106)⟩,⟨Z793,Z2411,Z793,Z793⟩,⟨(R u121 Z1277 121),(R u121 Z2941 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1549,Z3341,Z1549,Z1549⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1606,Z3620,(R u65 Z127 65)⟩,⟨Z547,(R u121 Z2102 121),Z4062,Z547⟩,⟨(R Z932 u81 81),(R u121 Z2516 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1389 u123 123),(R u121 Z3132 121),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u100 Z185 100),(R u106 Z1755 106),Z3886,(R u100 Z185 100)⟩,⟨Z603,(R (R Z2220 u108 108) u123 123),Z4138,Z603⟩,⟨Z1017,Z2647,Z1017,Z1017⟩,⟨Z1433,Z3211,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z447 65),(R (R u100 Z1865 100) u108 108),Z3937,(R u65 Z447 65)⟩,⟨Z777,(R u106 Z2367 106),Z777,Z777⟩,⟨(R u85 Z1157 85),Z2796,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1516,Z3302,Z1516,Z1516⟩⟩,⟨⟨(R u106 Z500 106),(R u101 Z1985 101),Z3972,(R u106 Z500 106)⟩,⟨Z808,Z2418,Z808,Z808⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u59 (R u57 Z3000 57) 59),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1556,Z3437,Z1556,Z1556⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2728004 ok2728004)
