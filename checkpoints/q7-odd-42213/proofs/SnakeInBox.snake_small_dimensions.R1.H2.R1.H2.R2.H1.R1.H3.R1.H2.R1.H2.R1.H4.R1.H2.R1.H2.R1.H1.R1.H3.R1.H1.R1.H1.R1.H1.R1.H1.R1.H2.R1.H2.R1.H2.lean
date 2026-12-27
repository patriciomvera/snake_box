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
private def s2728312 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 136350717116456) (lf 35736342700049) (lf 35736342700049)) (lf 35738222026781) (lf 139103322218715)) (node (node (lf 9887797121270329483268) (lf 3277119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100616656707719) (lf 1638507) (lf 100616656707719) (lf 100616656707719)) (lf 140200551833759) (lf 1153045214564941984)) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (lf 15906218149) (lf 114912455598217) (lf 68726792429613)) (node (node (lf 828750302635262088) (lf 15771861020) (lf 828750302635262088) (lf 828750302635262088)) (lf 103915996995749) (lf 123709085573321) (lf 16980599003))) (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938201) (lf 139650057355316) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 1826911)) (node (node (lf 96216999387271) (lf 3260747) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920940888539839889416) (lf 15772418144) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 141300197744801) (lf 1062975421309026468)) (node (node (lf 30238650343447) (lf 98965710602256) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 1679555) (lf 17114718439)) (node (node (lf 51131384569869) (lf 126454441230366) (lf 51131384569869) (lf 51131384569869)) (lf 101717107859607) (lf 1794259) (lf 1153060609606910172))) (node (node (node (lf 10134610055) (lf 3408169) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 13423345728) (lf 1368227) (lf 1368227)) (lf 9298023808194401632412) (lf 123710025162911)) (node (node (lf 7674566190327676371080) (lf 3293533) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8560081976655523119240) (lf 16644923512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1728707) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 10939990040) (lf 118209782161559) (lf 118209782161559)) (lf 11215908654132681342992) (lf 7315628109) (lf 1153052362330144976)) (node (node (lf 1302559) (lf 1597603) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 122609976631447) (lf 1153061708313116862))) (node (node (node (lf 92919001325703) (lf 3391797) (lf 92919001325703) (lf 92919001325703)) (node (lf 125905424130181) (lf 15301640259) (lf 125905424130181) (lf 125905424130181)) (lf 96114251527134608588390430) (lf 53332690051153)) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1532079) (lf 127007486189767) (lf 136904835899561)) (node (node (lf 10330573015638421454856) (lf 139648178307096) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550840499) (lf 6375989263) (lf 991287)) (node (node (lf 18144022470681) (lf 16912449571) (lf 18144022470681) (lf 18144022470681)) (lf 4228358203) (lf 14967087323) (lf 17249050817)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 105565196386356) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 139103053766813)) (node (node (lf 112709673787525) (lf 3440961) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875364007) (lf 17047289982) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548574) (lf 15504023779)) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (lf 8707709976289488437388) (lf 1044945627757707400) (lf 15906676941)) (node (node (lf 87421711769747) (lf 10603487262) (lf 87421711769747) (lf 87421711769747)) (lf 101716973625493) (lf 14027448465) (lf 16846119099))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (node (lf 123705863905425) (lf 13423263798) (lf 123705863905425) (lf 123705863905425)) (lf 106115557138605) (lf 53332690001999)) (node (node (lf 96217938911367) (lf 3211601) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716168335525) (lf 126459138850916) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 131407277777063)) (node (node (lf 47832447000599) (lf 13087408144) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 1794255) (lf 17114718383)) (node (node (lf 85837127663781805736280076) (lf 138549069316126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 828762948696850582) (lf 14698569875) (lf 1153060608667254972))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13355901063) (lf 13355901063)) (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 140202699612375)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 385069) (lf 17047576702) (lf 385069) (lf 385069)) (lf 13758963909) (lf 128108608659657)) (node (node (lf 100615985488007) (lf 105563317338136) (lf 100615985488007) (lf 100615985488007)) (lf 12953460911) (lf 15906513101) (lf 1153052362061512880)) (node (node (lf 86441664369572614550798358) (lf 14362632278) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101716973658265) (lf 122060220809366) (lf 141304359002337))) (node (node (node (lf 92918464454789) (lf 3522869) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526040113757855906) (lf 1925187) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 140200686117051) (lf 12986944728738600452128)) (node (node (lf 29139004465171) (lf 3285391) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 127007083520135) (lf 15638012073)) (node (node (lf 101715094462613) (lf 92369446043676) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 16040730831) (lf 843863)) (node (node (lf 18144022437905) (lf 98967321215016) (lf 18144022437905) (lf 18144022437905)) (lf 12819341499) (lf 14967070931) (lf 17248821441)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 88521357598865) (lf 117659824472116) (lf 88521357598865) (lf 88521357598865)) (lf 68723839311917) (lf 139103322218701)) (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322021408760414342) (lf 14362173526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208975238779502624) (lf 1603340847951945764)) (node (node (lf 12147990677) (lf 3359103) (lf 12147990677) (lf 12147990677)) (lf 3288719375) (lf 630851) (lf 15906480301)) (node (node (lf 102815008776339) (lf 100066161770526) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 15101206733) (lf 208915598770268))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 126456051843126) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 69825498701855)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 101716168335497) (lf 138553766936676) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 1071984270166999238)) (node (node (lf 87421443301523) (lf 125353990062096) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 121506840682645) (lf 12080021539) (lf 121506840682645) (lf 121506840682645)) (lf 101717107974313) (lf 14765670548) (lf 141304358985919))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 13745036271623) (lf 13745036271623)) (node (lf 88253503491431971867082756) (lf 138551351017536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 122609976598687)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (lf 483375) (lf 13490495621) (lf 15638257833)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766673) (lf 13758931085) (lf 2056371)) (node (node (lf 122606352326807) (lf 15302156388) (lf 122606352326807) (lf 122606352326807)) (lf 136902151184553) (lf 66526963769431) (lf 141304358969537))) (node (node (node (lf 110512261111941) (lf 3178813) (lf 110512261111941) (lf 110512261111941)) (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (lf 106115691307167) (lf 123710025212065)) (node (node (lf 29139004465157) (lf 3375481) (lf 29139004465157) (lf 29139004465157)) (lf 7315267629) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 88520954912905) (lf 10469531676) (lf 88520954912905) (lf 88520954912905)) (lf 1387141674136010772) (lf 16040845519) (lf 206716307046488)) (node (node (lf 53328528793617) (lf 13087604776) (lf 53328528793617) (lf 53328528793617)) (lf 12819325107) (lf 1810525) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 12080472116) (lf 123705863954577) (lf 123705863954577)) (lf 95507501207548606221221916) (lf 14832738461)) (node (node (lf 43432789794823) (lf 3342661) (lf 43432789794823) (lf 43432789794823)) (node (lf 26940786663433) (lf 139652339056726) (lf 26940786663433) (lf 26940786663433)) (lf 1441187618913386528) (lf 130307497435301)) (node (node (lf 17044108140563) (lf 85771570872336) (lf 17044108140563) (lf 17044108140563)) (lf 91277957943850287122137102) (lf 876623) (lf 9298226494919463764140)) (node (node (lf 51131384569883) (lf 13423067166) (lf 51131384569883) (lf 51131384569883)) (lf 101717107957927) (lf 14027399313) (lf 1711436585126035516))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 140202833862875)) (node (node (lf 82209907356971112272592904) (lf 3178841) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 128104447385737) (lf 136354877866086) (lf 128104447385737) (lf 128104447385737)) (lf 565315) (lf 1071983720075411622)) (node (node (lf 100615985504407) (lf 139647641436176) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 7315529805) (lf 17248936145)) (node (node (lf 6936696433977169445004) (lf 12885426211) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719513) (lf 1761367) (lf 140203773386943))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119098552453) (lf 14362001475) (lf 95119098552453) (lf 95119098552453)) (lf 69823350956063) (lf 8265145767599913156766)) (node (node (lf 14161191059) (lf 3539301) (lf 14161191059) (lf 14161191059)) (lf 1433773) (lf 15369543813) (lf 16712016101)) (node (node (lf 13745439023113) (lf 10201423896) (lf 13745439023113) (lf 13745439023113)) (lf 11879653521) (lf 1695823) (lf 137454121795762)) (node (node (lf 8191075032088930599054) (lf 1335403) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9150418326558640242840) (lf 1549304248486510616) (lf 17249050873))) (node (node (node (lf 6198790635083801870468) (lf 3309885) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 14362935382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 123709890896033)) (node (node (lf 10268876947) (lf 3473785) (lf 10268876947) (lf 10268876947)) (lf 12685025453) (lf 128106595147973) (lf 1925347)) (node (node (lf 720660063086346376) (lf 123155772080156) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387141674136010772) (lf 1712209) (lf 17181909176)) (node (node (lf 53328528777241) (lf 125355600674856) (lf 53328528777241) (lf 53328528777241)) (lf 16845856923) (lf 53332555702301) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528744465) (lf 138549740404776) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311931) (lf 123709890977949)) (node (node (lf 9887797121271134789636) (lf 3350935) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005875314855) (lf 1925320) (lf 127005875314855) (lf 127005875314855)) (lf 140200551768223) (lf 9445746397716005126304)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 12684992653) (lf 1044949476249747652) (lf 13429720636300764741676)) (node (node (lf 1269787) (lf 136349911810076) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 14027448521) (lf 16980598971))) (node (node (node (lf 4630814725) (lf 3473689) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893777) (lf 105565330604086) (lf 106113677893777) (lf 106113677893777)) (lf 103916399665309) (lf 53332690034775)) (node (node (lf 113809185431687) (lf 3293515) (lf 113809185431687) (lf 113809185431687)) (node (lf 10920940892388331929608) (lf 136354475212896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 141300197728441) (lf 1062977070777794724)) (node (node (lf 47830836387863) (lf 100065222246416) (lf 47830836387863) (lf 47830836387863)) (lf 11745419407) (lf 1794253) (lf 16040911055)) (node (node (lf 85835946946058649289785356) (lf 10604077086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642742935) (lf 1728659) (lf 1153060609606910140))) (node (node (node (lf 11208351879) (lf 3424553) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 117660629778496) (lf 1466531) (lf 1466531)) (lf 9298010295745849426076) (lf 140202833862863)) (node (node (lf 7674638247921714299016) (lf 3162463) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8560118005452542083208) (lf 16912449643) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1859779) (lf 66527500738601)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 7315496973) (lf 1153052362330144944)) (node (node (lf 52231030431767) (lf 1638435) (lf 52231030431767) (lf 52231030431767)) (lf 106115288703145) (lf 118211661586583) (lf 1148555359906676926))) (node (node (node (lf 110511187370119) (lf 3424565) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229502117) (lf 15302418532) (lf 125906229502117) (lf 125906229502117)) (lf 96114251522628260181950494) (lf 53332690051105)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 1925295) (lf 113812943986823) (lf 128108474212521)) (node (node (lf 10330573015638421438472) (lf 86871887822876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12148170899) (lf 7449731087) (lf 1040487)) (node (node (lf 18144022470673) (lf 16912769148) (lf 18144022470673) (lf 18144022470673)) (lf 4094124059) (lf 14832853203) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 88521357631633) (lf 12080144436) (lf 88521357631633) (lf 88521357631633)) (lf 35738221977629) (lf 15101305037)) (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298439) (lf 123159664394326) (lf 127005875298439) (lf 127005875298439)) (lf 9371810785588751483038) (lf 8634112179769926238370)) (node (node (lf 12147957909) (lf 3473789) (lf 12147957909) (lf 12147957909)) (lf 1433647) (lf 1044949476249747592) (lf 15906676909)) (node (node (lf 102815008792731) (lf 10940039198) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571364) (lf 123709085556937) (lf 9372081034554964132026))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454617) (lf 117659958689846) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 69825498701911)) (node (node (lf 927828394321764486) (lf 3244369) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92919941079177) (lf 15301697636) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 128108608413863)) (node (node (lf 30238650327047) (lf 13422952464) (lf 30238650327047) (lf 30238650327047)) (lf 16040452239) (lf 1925327) (lf 16040714415)) (node (node (lf 85837127663781805736230924) (lf 139648580960286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855785096552431766) (lf 14832787653) (lf 2089087))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 55528357437477) (lf 12885778496) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 122610245099679)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 483373) (lf 138555109113976) (lf 483373) (lf 483373)) (lf 125907840344261) (lf 128108608659625)) (node (node (lf 118208171532423) (lf 10201096216) (lf 118208171532423) (lf 118208171532423)) (lf 11879702673) (lf 14027432077) (lf 1153051262549885104)) (node (node (lf 86441664369572614550798350) (lf 15033172003) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614280873) (lf 118211594469526) (lf 141304359002305))) (node (node (node (lf 110510650499205) (lf 3359031) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412490009117514285188) (lf 1597547) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372719) (lf 12986944728738332016672)) (node (node (lf 15944596496389) (lf 3342703) (lf 15944596496389) (lf 15944596496389)) (lf 3288703013) (lf 127008023109831) (lf 136904835670185)) (node (node (lf 88520954929289) (lf 98966515908636) (lf 88520954929289) (lf 88520954929289)) (lf 6863008549520194945170) (lf 14966972615) (lf 843831)) (node (node (lf 35736342749209) (lf 100066832859176) (lf 35736342749209) (lf 35736342749209)) (lf 12685107379) (lf 16846151899) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 123709890863261)) (node (node (lf 918828891648401540) (lf 3195205) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322024707295297670) (lf 15772336214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1441187619047702576) (lf 1603338648727093284)) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (lf 7449485359) (lf 745549) (lf 139104127590605)) (node (node (lf 981886983952629915) (lf 105563719991326) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 14027432081) (lf 208915598770236))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773784) (lf 12214689846) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103915996946589) (lf 69825364418591)) (node (node (lf 26939175837705) (lf 3359063) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318121808009) (lf 139653278580836) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933327044768) (lf 1071984270166999206)) (node (node (lf 100615582834835) (lf 15771762704) (lf 100615582834835) (lf 100615582834835)) (lf 26941189333009) (lf 1679437) (lf 17248936173)) (node (node (lf 121508719763613) (lf 12080930868) (lf 121508719763613) (lf 121508719763613)) (lf 101717107974297) (lf 14094467220) (lf 141304358887647))) (node (node (node (lf 22541666164743) (lf 3326251) (lf 22541666164743) (lf 22541666164743)) (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956087) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (lf 876591) (lf 125907571875973) (lf 136904835915977)) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953460909) (lf 15906611405) (lf 1859795)) (node (node (lf 122608365609119) (lf 15435874339) (lf 122608365609119) (lf 122608365609119)) (lf 136902151184537) (lf 53332287348761) (lf 17249067233))) (node (node (node (lf 110511187435657) (lf 3195197) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724216359) (lf 16913031292) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 141302345490641)) (node (node (lf 10182836931262867980292) (lf 3408249) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094009381) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 101715631349909) (lf 13087506460) (lf 101715631349909) (lf 101715631349909)) (lf 169328817643556) (lf 14966972559) (lf 141303956185273)) (node (node (lf 53330676293663) (lf 13423149096) (lf 53330676293663) (lf 53330676293663)) (lf 12819325083) (lf 68725987057755) (lf 3227907)))) (node (node (node (node (lf 1409359877) (lf 3277079) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454623) (lf 15772057652) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 16980353181)) (node (node (lf 9961593097067841052678) (lf 3162443) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 26940786647049) (lf 125359358771296) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 1062977070778040516)) (node (node (lf 30238247673875) (lf 86871082516496) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 745539) (lf 1957999)) (node (node (lf 33537050976269) (lf 117658348077086) (lf 33537050976269) (lf 33537050976269)) (lf 101717107957911) (lf 15101206673) (lf 141304224768221))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 139650191573046) (lf 303139) (lf 303139)) (lf 7084401006900703232156) (lf 123710025195679)) (node (node (lf 82209907429036952849055752) (lf 3342681) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 128105521160329) (lf 138553901154406) (lf 128105521160329) (lf 128105521160329)) (lf 581699) (lf 1908841)) (node (node (lf 118208171548823) (lf 85772107743256) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605713) (lf 5436448781) (lf 17248936113)) (node (node (lf 8117288054694580748428) (lf 12886237248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184567) (lf 52232775720983) (lf 1153061709118554334))) (node (node (node (lf 84122371432583) (lf 3244337) (lf 84122371432583) (lf 84122371432583)) (node (lf 125905692598437) (lf 14362894422) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 9371954918371161129118)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 1532077) (lf 8412634141899923931268) (lf 15638241481)) (node (node (lf 18143619751945) (lf 15771828248) (lf 18143619751945) (lf 18143619751945)) (lf 12953460881) (lf 5436465223) (lf 1040505)) (node (node (lf 8191210140627843104918) (lf 1925283) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 1794139) (lf 141304224751841))) (node (node (node (lf 7379454313395251101828) (lf 3162431) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 15034024032) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 141302345474209)) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (lf 15906250925) (lf 110514274869385) (lf 2056427)) (node (node (lf 828750302635278484) (lf 125354795368476) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916265447603) (lf 53331750412305) (lf 16712007864)) (node (node (lf 35736342732817) (lf 126455112319016) (lf 35736342732817) (lf 35736342732817)) (lf 9224227824150620029082) (lf 68725987057693) (lf 3293443))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 139649252048936) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 16980353243)) (node (node (lf 86321394720901) (lf 3375425) (lf 86321394720901) (lf 86321394720901)) (node (lf 127004935774343) (lf 16644636792) (lf 127004935774343) (lf 127004935774343)) (lf 7084410014100092207262) (lf 1153045214564843680)) (node (node (lf 10537345173) (lf 3391869) (lf 10537345173) (lf 10537345173)) (lf 15906349229) (lf 936859236700815496) (lf 13429788191944845393964)) (node (node (lf 10404369013426366930962) (lf 138548935098396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916265447589) (lf 114912858284177) (lf 17114816731))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454621) (lf 12214362166) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 69825498701915)) (node (node (lf 96217938927759) (lf 3342667) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940892388331913224) (lf 138553498501216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115557105825) (lf 1892455)) (node (node (lf 30238247673863) (lf 105562780467216) (lf 30238247673863) (lf 30238247673863)) (lf 16040452263) (lf 1925325) (lf 16040911023)) (node (node (lf 85837127537679366701088780) (lf 15771877406) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 855785096552530086) (lf 14698602707) (lf 1153060609606779068))) (node (node (node (lf 13355835527) (lf 3457321) (lf 13355835527) (lf 13355835527)) (node (lf 1859747) (lf 123158187999296) (lf 1859747) (lf 1859747)) (lf 9298023808193998979228) (lf 123710025097375)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8560118009301034123400) (lf 16913358972) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 15638257893)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 11879702697) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 86440483642843358226989070) (lf 1638563) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288703129) (lf 122609976533143) (lf 141304359002361))) (node (node (node (lf 110512261111943) (lf 3473717) (lf 110512261111943) (lf 110512261111943)) (node (lf 125906229436549) (lf 15435874371) (lf 125906229436549) (lf 125906229436549)) (lf 106115691405495) (lf 53332555800609)) (node (node (lf 15944596496403) (lf 3342701) (lf 15944596496403) (lf 15944596496403)) (lf 1532067) (lf 127008023060679) (lf 16712016073)) (node (node (lf 88520954929301) (lf 10469269532) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 14027448519) (lf 1040471)) (node (node (lf 35736342749213) (lf 17046683683) (lf 35736342749213) (lf 35736342749213)) (lf 4228341787) (lf 16846135515) (lf 17249018049)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311925) (lf 16980386013)) (node (node (lf 112710479126669) (lf 3522881) (lf 112710479126669) (lf 112710479126669)) (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588483047582) (lf 59930430971941)) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 1044949476249731208) (lf 16980484301)) (node (node (lf 120407194837147) (lf 92369580261406) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571348) (lf 14027432137) (lf 2072701))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472885) (lf 53332690001951)) (node (node (lf 927837190414786694) (lf 3260753) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128104447402149) (lf 15772450916) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 127008828350631)) (node (node (lf 47830836371463) (lf 117657408552976) (lf 47830836371463) (lf 47830836371463)) (lf 8781505959783715618958) (lf 1794243) (lf 140203773452495)) (node (node (lf 86322065875085) (lf 11274616867) (lf 86322065875085) (lf 86322065875085)) (lf 855784546461073558) (lf 14832672917) (lf 1720444884026638398))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 55528894308389) (lf 15772155968) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 876589) (lf 139654620758136) (lf 876589) (lf 876589)) (lf 112713432342661) (lf 16712016103)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 14832738501) (lf 2056419)) (node (node (lf 86441664369572614550765582) (lf 15033720928) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614280857) (lf 122060220711062) (lf 17249067257))) (node (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 16643981379) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372703) (lf 12986944727638820388896)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 4094042157) (lf 118211393151111) (lf 9150634525732254580904)) (node (node (lf 101715631349911) (lf 100066027552796) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 16040714439) (lf 712759)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (lf 12685107355) (lf 14967070875) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 139103322218653)) (node (node (lf 918828892453707908) (lf 3227973) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 1441187619047702560) (lf 13134568226422339960868)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 876621) (lf 139104127590573)) (node (node (lf 1286173) (lf 10603749406) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 15101206729) (lf 208915598639164))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 8265006124671624773776) (lf 15772074038) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 105785658223678075989245982)) (node (node (lf 44532435656713) (lf 3408215) (lf 44532435656713) (lf 44532435656713)) (node (lf 101716168319113) (lf 15435915366) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 1044962122311188646)) (node (node (lf 118207768879251) (lf 136349106503696) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622097) (lf 5436448837) (lf 16040960209)) (node (node (lf 103914386137229) (lf 12214255651) (lf 103914386137229) (lf 103914386137229)) (lf 136901614297269) (lf 120960373522580) (lf 141304358756543))) (node (node (node (lf 13745036271621) (lf 3440943) (lf 13745036271621) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 1638467) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356146207) (lf 140202699514015)) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (lf 876603) (lf 15369609413) (lf 136904835915945)) (node (node (lf 7896026205551422750854) (lf 125354526933016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11879686289) (lf 15906480269) (lf 1859763)) (node (node (lf 122606218043535) (lf 15436374118) (lf 122606218043535) (lf 122606218043535)) (lf 136901614182553) (lf 66526426882073) (lf 17249067201))) (node (node (node (lf 110512261177481) (lf 3244349) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239321546759) (lf 17046683715) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117023) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (lf 7315365933) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 101715094446217) (lf 13423050780) (lf 101715094446217) (lf 101715094446217)) (lf 169328817643540) (lf 16040714383) (lf 17181909224)) (node (node (lf 18143888220177) (lf 117659019165736) (lf 18143888220177) (lf 18143888220177)) (lf 16845889723) (lf 53332555816989) (lf 3252619)))) (node (node (node (node (lf 1409392645) (lf 3375385) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 136351522422836) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 139103053652125)) (node (node (lf 9961593105863934074886) (lf 3195211) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 10920688686960707141640) (lf 126458870415456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691389105) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 9663963152) (lf 47830433718291) (lf 47830433718291)) (lf 12819243183) (lf 12175328519692063703106) (lf 13503584176538450182222)) (node (node (lf 51129237020685) (lf 123155906297886) (lf 51129237020685) (lf 51129237020685)) (lf 105015777091751) (lf 8265082710607389065360) (lf 141304224522429))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (lf 9298023808194401697964) (lf 123710025162959)) (node (node (lf 97317584773257) (lf 3244381) (lf 97317584773257) (lf 97317584773257)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1614019) (lf 66527500755045)) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (lf 35737416572945) (lf 6241755205) (lf 17248919761)) (node (node (lf 8117414157133615939732) (lf 1597475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 6376054807) (lf 1153061709118554302))) (node (node (node (lf 92918464454791) (lf 3309873) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517145063557) (lf 15033172035) (lf 99517145063557) (lf 99517145063557)) (lf 96114251527134608856891438) (lf 9371950412022486253726)) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (lf 1925293) (lf 1630279) (lf 15638241449)) (node (node (lf 10330320810210796666888) (lf 136349643374616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7084346957107568115856) (lf 6376005711) (lf 991335)) (node (node (lf 8191210140627843072142) (lf 16643981347) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9150449853405299277976) (lf 6376104027) (lf 141304224751809))) (node (node (node (lf 1155085) (lf 3211583) (lf 1155085) (lf 1155085)) (node (lf 96218610196615) (lf 15302459492) (lf 96218610196615) (lf 96218610196615)) (lf 105015642808479) (lf 1153045214564942032)) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (lf 12684992677) (lf 114912455614601) (lf 1941613)) (node (node (lf 828746454143238280) (lf 126454307012636) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973740197) (lf 53331750395921) (lf 140754200363192)) (node (node (lf 53328528777233) (lf 11275165736) (lf 53328528777233) (lf 53328528777233)) (lf 1548349) (lf 12839492372788972978204) (lf 3326211))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 100067638165556) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 14832853149)) (node (node (lf 95117487743109) (lf 3408193) (lf 95117487743109) (lf 95117487743109)) (node (lf 100617059360903) (lf 16913072252) (lf 100617059360903) (lf 100617059360903)) (lf 9371810785588751548590) (lf 1153045214430625952)) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (lf 15906218125) (lf 8560226109437932765320) (lf 16980484325)) (node (node (lf 10404369013426501148690) (lf 139648446742556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916265447573) (lf 15101206735) (lf 17114816699))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 13087719478) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021021) (lf 53332690034719)) (node (node (lf 113810124972175) (lf 3178833) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318121824421) (lf 139653010145376) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 13208364209916567142438)) (node (node (lf 47830433718279) (lf 9664225296) (lf 47830433718279) (lf 47830433718279)) (lf 12819226767) (lf 1695939) (lf 17114718415)) (node (node (lf 85837127663781805736280084) (lf 136350046027806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855785096552530070) (lf 14430134419) (lf 1139548160517701820))) (node (node (node (lf 11208417415) (lf 3522857) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 140202833862815)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8560118009301034107016) (lf 17046683755) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1459208065340948484) (lf 136904835916005)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783057) (lf 14832771277) (lf 1153052362329948336)) (node (node (lf 86441664234464075638292494) (lf 14362001443) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136902151184565) (lf 122060220809414) (lf 17249067261))) (node (node (node (lf 84122371432581) (lf 3506485) (lf 84122371432581) (lf 84122371432581)) (node (lf 6641602578041397330052) (lf 15436636262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 12986944728738600517664)) (node (node (lf 29138736029715) (lf 3162479) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430754) (lf 118210990497927) (lf 16712016041)) (node (node (lf 84122774184073) (lf 10940022812) (lf 84122774184073) (lf 84122774184073)) (lf 12282388627) (lf 14966989007) (lf 1040439)) (node (node (lf 53328528793629) (lf 17046986878) (lf 53328528793629) (lf 53328528793629)) (lf 1414164371881811994) (lf 14832853147) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 13423247412) (lf 123705863954589) (lf 123705863954589)) (lf 35738221912093) (lf 15101304989)) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 1603340847951945796)) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (lf 4228259887) (lf 647245) (lf 16980484269)) (node (node (lf 120407060603027) (lf 98966650126366) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 114912724066449) (lf 68726792364093))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 125356540198966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557073053) (lf 53332689936415)) (node (node (lf 927837191354310790) (lf 3293521) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101716705222823) (lf 136354743648356) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 131407143297191)) (node (node (lf 84023517546408279781031942) (lf 123154966773776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1450033) (lf 1925339) (lf 140203773452463)) (node (node (lf 103914654638229) (lf 11275624488) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719541) (lf 14765670596) (lf 141304358985951))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 55528088969221) (lf 136352327729216) (lf 55528088969221) (lf 55528088969221)) (lf 35738356211759) (lf 140202699579599)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 385059) (lf 139654889193596) (lf 385059) (lf 385059)) (lf 15369576645) (lf 15638257865)) (node (node (lf 118209782145159) (lf 13423018008) (lf 118209782145159) (lf 118209782145159)) (lf 11879686313) (lf 15906480325) (lf 2056403)) (node (node (lf 105014166282391) (lf 15301640227) (lf 105014166282391) (lf 105014166282391)) (lf 106115288604825) (lf 999917328870719638) (lf 141304358969569))) (node (node (node (lf 110511187370117) (lf 3359035) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 16644595832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 123710025212113)) (node (node (lf 29138736029701) (lf 3252619) (lf 29138736029701) (lf 29138736029701)) (lf 3288702989) (lf 127008023044231) (lf 1925227)) (node (node (lf 101715094462601) (lf 105563585773596) (lf 101715094462601) (lf 101715094462601)) (lf 33538661720085) (lf 13893165199) (lf 2039929)) (node (node (lf 35736342749201) (lf 11274838056) (lf 35736342749201) (lf 35736342749201)) (lf 16845873339) (lf 9224371956933029675162) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 3522833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910161) (lf 126455917625396) (lf 106113677910161) (lf 106113677910161)) (lf 68723570745373) (lf 16980353229)) (node (node (lf 17043571204103) (lf 3293509) (lf 17043571204103) (lf 17043571204103)) (node (lf 22542605918217) (lf 138552827412566) (lf 22542605918217) (lf 22542605918217)) (lf 1441187619047604256) (lf 128108474179749)) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (lf 7449468943) (lf 745551) (lf 139104127393965)) (node (node (lf 51129237069845) (lf 13087522846) (lf 51129237069845) (lf 51129237069845)) (lf 1396149973036613654) (lf 123709085524113) (lf 1711436585126035516))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 8265006124671490523280) (lf 136351656640566) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 123710025195735)) (node (node (lf 44533509398537) (lf 3539287) (lf 44533509398537) (lf 44533509398537)) (node (lf 128105521160357) (lf 15772467302) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 1071984270166769830)) (node (node (lf 87421443301511) (lf 138548129792016) (lf 87421443301511) (lf 87421443301511)) (lf 35737416605737) (lf 6241787981) (lf 16040927441)) (node (node (lf 121508719730829) (lf 12215148598) (lf 121508719730829) (lf 121508719730829)) (lf 106115288719529) (lf 14765555860) (lf 140204578824415))) (node (node (node (lf 22541666164741) (lf 3178801) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517413531813) (lf 1638595) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 9371954918371161194702)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 10994736881380318609442) (lf 13758931077) (lf 128108608430249)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 12953460905) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 7010483411371519295630) (lf 1925155) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 7084382990303170461848) (lf 66526963769369) (lf 141304358772929))) (node (node (node (lf 110512261243017) (lf 3277117) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613383) (lf 17047249022) (lf 56627600613383) (lf 56627600613383)) (lf 105015911309471) (lf 141302345474257)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 11879686309) (lf 114912455614661) (lf 1958123)) (node (node (lf 101715631349897) (lf 117658213859356) (lf 101715631349897) (lf 101715631349897)) (lf 169328347742228) (lf 8781650092566125265038) (lf 140754200363192)) (node (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (lf 12550824091) (lf 68725987057741) (lf 3260675)))) (node (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (node (lf 106113677893785) (lf 138550545711156) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 9298167940976811278492)) (node (node (lf 87420906365063) (lf 3244363) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920940892388331929636) (lf 15033262176) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 141300197744817) (lf 1044961022799544484)) (node (node (lf 17044108140551) (lf 10939924496) (lf 17044108140551) (lf 17044108140551)) (lf 11879702671) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 51131384569877) (lf 125354929586206) (lf 51131384569877) (lf 51131384569877)) (lf 105015777091735) (lf 1761491) (lf 139104127525053))) (node (node (node (lf 13355786375) (lf 3326247) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 13087801408) (lf 1351843) (lf 1351843)) (lf 9298023808194401697948) (lf 140202833862871)) (node (node (lf 6493974569610265067656) (lf 3277149) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8560118009301034123428) (lf 16643981419) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630403) (lf 57731273498665)) (node (node (lf 118207768879239) (lf 10200834072) (lf 118207768879239) (lf 118207768879239)) (lf 11215841098488869093392) (lf 7315497029) (lf 17248886993)) (node (node (lf 8117414157133615890572) (lf 1335363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614297257) (lf 12617996333166656798742) (lf 1153061709118423230))) (node (node (node (lf 110510650499207) (lf 3375413) (lf 110510650499207) (lf 110510650499207)) (node (lf 125906229469349) (lf 15033983072) (lf 125906229469349) (lf 125906229469349)) (lf 96114251527134608856891422) (lf 1843297)) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (lf 1433763) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 10330573015638421454868) (lf 138548666662936) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12282405043) (lf 5436465167) (lf 991319)) (node (node (lf 1318945) (lf 16644333688) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 6376087579) (lf 17249050849))) (node (node (node (lf 15944059559941) (lf 3244351) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 15436677222) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 1013431976714698912)) (node (node (lf 12147925139) (lf 3187075) (lf 12147925139) (lf 12147925139)) (lf 11611185293) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 828750302635278472) (lf 10469859356) (lf 828750302635278472) (lf 828750302635278472)) (lf 101716973740181) (lf 1513254010252525584) (lf 17114833147)) (node (node (lf 53330676293661) (lf 15771959336) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 15101305051) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b460f284510929 0x2b4e41088f71199 0xb9a56ac35f074d 0x5a234c46908e6) (w 0x235256bc06300de 0x154404948d5920e 0x18b42e985be8127 0x2b6e1e2838c95b3)) (q (w 0x22ca56ec64f0b8d 0x244c4354adf9226 0x2b8e483890495c3 0x199c3c88ae59196) (w 0x1aca573c6ff0bee 0x28c0614ae98eaa 0x1eea04ac531012a 0xc426d40a38e9e))) (q (q (w 0x1e842d785b10e0e 0x5a575c5a10f02 0x16bc2d8803101fa 0x2bbe3a785b095db) (w 0x1dfc3d04af18f42 0x2bd609d85c895e7 0x1732488c9131221 0x16ca57bc63d09be)) (q (w 0x2bee0898af989a2 0x48c56c4afd8e9e 0x20f6474883c95b3 0x2bfe52783d513d9) (w 0xb9a580c7c515e5 0x1e92233c46708e2 0x16c2581c77f0f96 0x241c4434b058216)))) (q (q (q (w 0x2c261e98afe960f 0x1df2585c6e51511 0x240444e4b0d9612 0x2c241e78a00961f) (w 0x1dfc3d24aff95fe 0x2c462168b029613 0x1dea589c9131191 0x17443354b158da6)) (q (w 0x2c6647b8862962f 0x13258dc6530b91 0x1c843de4b1d89ce 0x2c863bf846f163f) (w 0x26444d089a91356 0x2c9624083aa9647 0xe9a593c6eb0ef9 0x1c1c34d4b298902))) (q (q (w 0x2cb6371869a9657 0x1ad2459cb131165 0x23444674b1389ca 0x2182598c88b165f) (w 0xdc42488b33960e 0x2cd627285ca86e3 0x250c4a483d112b9 0x13242d74aff95fe)) (q (w 0x2ce63bf87a2966f 0x194c59dc4e70b99 0x1fe63fc8814967b 0x2c2240ac63f1675) (w 0x1af454d4b3f8f92 0x2d0e57088849683 0xb9a5a2c6e50ef9 0x42c4b54b4784ae))))) (q (q (q (q (w 0x2d2e1a682e69693 0x1a1a5a6c4c90b6d 0x42c5034b4f8b2a 0x2d4e375877a96a3) (w 0x5f25aac7070f51 0x20144154b578216 0x214446388a2900b 0xb9a415c2d70a3a)) (q (w 0xea25acc6f70e52 0xd8c1c64b5b8502 0x3fc00b4b5d81fe 0x2d861ab84ac96bf) (w 0x1e925b1c4e7002d 0x6940d185f107fa 0xb5c3ff885296cb 0x2d9e2cf85b090a7))) (q (q (w 0x2da623682810755 0xb9a5b5c4370f49 0x2db623c847f0e1e 0x125a5b7c7651599) (w 0x194c57a4b71888e 0x2d260828b4895eb 0x14c25b9c61b0b61 0xe325bac6070c32)) (q (w 0x15142854b7786be 0xbdc1734b798a12 0x2df6483886096f7 0x29be4ef8a6f002d) (w 0x18745bfc70d0f51 0x2e0e46888669703 0x16da5c2c4e70b95 0x2e1e264861901fa)))) (q (q (q (w 0x2dae30d877f16d5 0x1ada5c4c367002d 0x10dc1c64b8b8506 0x2e3e23c82e6971b) (w 0x2d8a5c8cb330931 0x23dc47a4b63897e 0x5e25cac8891727 0x244c46d4b978442)) (q (w 0x2e663ab83a891b7 0xb5a0ebc0d503ad 0x191c342485190a2 0x15b43984215842a) (w 0x13a45c483a89737 0x15342984b898506 0x63c2f74b9d8bc2 0x4d400b4b9f8b52))) (q (q (w 0x40c0c04ba1827e 0x265c00b4ba3843e 0x17ec0d549979316 0x90c1d489b6974b) (w 0xd7c5c64ba78482 0x1ba41ab82c4971b 0x13ac2708a789753 0xa34170836a9757)) (q (w 0x2eb612083d1078e 0x1f0c5d7c7671511 0x28a41b583f11763 0xa341908bb087e3) (w 0x1d6406e83f10796 0x16cc2a685310bca 0x28a454182410b62 0x1f1454340dd8742)))))) (q (q (q (q (q (w 0xe5c2298a890f2a 0x2024401886b1212 0x102c1ba885f10c6 0xb842f2878a87e3) (w 0x1f745d6828d0eb2 0xfc452083d10fa2 0x25d42d78a0f0be2 0x5c08780310226)) (q (w 0x28a406e80e301a6 0x9042e481170742 0x1dec2cf8a8304e2 0x2c6448440dd8eea) (w 0x1e54404c37507e3 0x3b442fc5fb082a 0x2bb65ba8aec90d7 0x1e5258cc8f71211))) (q (q (w 0x2eb61bc8b7587e2 0x44c5af4bb1849a 0x16cc4358a0f16bf 0x14c430b854d150e) (w 0x167c57689750bc2 0x2a1a5d9c2411506 0x3fc507886b0fb2 0x16c42d78031002e)) (q (w 0x37457689751766 0x2a0c278859f0eea 0x1aac0258241097e 0x2a6206ec6ad0d5e) (w 0x221c24a84530f9a 0x290c1ba88611002 0x2ece14183d11456 0x2a5c5dac5fb0f29)))) (q (q (q (w 0x218c40189090fb2 0x2ecc4fa824d06f2 0x2a5c3ee8a429767 0x14c25dbc4150816) (w 0x16cc2db85a10aa6 0xaa41808267005e 0x2a34267869b0d3e 0x28440768bb71766)) (q (w 0x1dd43bd8a930482 0x9c1c84bb383f2 0x185c2a384410a1a 0x14c400b84c90b6e) (w 0x2ede3ab85a10b46 0xd8c5dcc5e50eb1 0x134426480170a62 0x2d7c5db85b30b62))) (q (q (w 0xa3416c82e1176f 0x2ecc1e383cb076a 0x1dec5498241032a 0x2eee08785b69767) (w 0x14c400b86190992 0x2ef657685a10b46 0x13945498bb312ee 0x90425f8bab01ba)) (q (w 0x2ece35686ab0096 0x14c45dfc6191699 0x151c2db4bc18b42 0x14c456b84c90a1a) (w 0x1d1256bc5a10b46 0x14c43028bc38e32 0x16c426484cf09ee 0x13de25f8ad70b66))))) (q (q (q (q (w 0x2b5e08480f9002d 0x5e227bc4bf09ee 0xc6c27b4bc580e6 0xf541e0828d05b2) (w 0x1aac02582410ef6 0x2ecc4a884e10d5e 0x5fa5e3c4e51526 0x17c43ca4bc980e6)) (q (w 0x2f3626c85b29797 0x2bb426b85e50c3d 0x1d645e7c5b30b62 0x4d45e8cba106d6) (w 0x2e742d84bd382d2 0x2b5e56b8b9d8b66 0xb842f587af0f15 0xdfc3ac47af85c6))) (q (q (w 0x2f5617187af173a 0x11445688b43072d 0xe5c570890295a3 0x1f0c4b084530f2a) (w 0x51400b8113179e 0x17ec08b8ad1127a 0x2f5449d85c90826 0xf5c4af859f15da)) (q (w 0xb8c1ca848f0cbe 0x4d42e18bd09207 0xe5432f84bf02d2 0x167c56b85c88b87) (w 0x240c1e685c315a3 0xb8c1708295097e 0x5a45e78ba09207 0xc844814ad78b3e)))) (q (q (q (w 0x9c41208395051a 0x251a481c2950096 0x281a5a1c945076a 0x2d0e5a183c1079a) (w 0xa3456882e117a5 0x167c12083c1146a 0x1d1438489549743 0xde41978579049a)) (q (w 0x232c43184990cd2 0x24244008803110e 0x1e540718531120a 0x17ec3108b9d0bd6) (w 0x24ec2e4875903fe 0x2bb420683a10732 0x2e844ad895f128e 0xa54120865f0b3e))) (q (q (w 0x12fc4818b4306da 0x1e6c3ac49038096 0x5a409a85b106d6 0x240a5e7c59f15a2) (w 0x1d62481c77b0fb2 0xb845e7836b15ae 0xf041e68135051a 0x9044a48a4d15a2)) (q (w 0x1d9c4b04ad78b3e 0xeec3e8894717a3 0x240c3bd8ad707a6 0x12c32f84bf052a) (w 0x2ecc5e38a7909d6 0x240e35586af0d5a 0xb845688bcf0b85 0xf544f5828d13fe))))))) (q (q (q (q (q (q (w 0x1dec4a783c1079a 0x13ac0258241097e 0x1ab45d98bc714f2 0x24122e1c9030d56) (w 0x2b4624a8903960e 0x170e35585c30ee9 0xdca56bc1010301 0x1254443880110c2)) (q (w 0x1d643cd85b0960f 0x90427084f68f37 0x13de35786ab0096 0x28a45d9c7cd175d) (w 0xb64171831b09ee 0x9041e083d5051a 0x1aac3bd87750096 0x251c3e68bd0978f))) (q (q (w 0x174c5e386ab0eea 0x133c34f4bcf8b86 0x245c2c7853097a7 0xcbc19e85a10e8a) (w 0x199449d849915da 0x1e4c3ca86fd0bf6 0x200440188871212 0x19964ad886110c6)) (q (w 0x91c1268bd312a9 0x1f64332895e9007 0x153c5dd466586e6 0x168c3d38531002e) (w 0x1e0c576861b0b42 0x1034205895f1276 0x1d62431c95b07fa 0x218c3324bbb8f12)))) (q (q (q (w 0xa244a182e71006 0x90425f8bcf077e 0x1dd435686af0096 0x13844ad86ab0ef6) (w 0x170c2e98bc7129e 0x904401866490c7 0x163428646658eea 0x2e725eac4c9179f)) (q (w 0x1d643e1836b01ae 0x16843b389610f0a 0xa0c4a38bd50a62 0x90433289430562) (w 0xb6c1b6895b0ef6 0x1e9c38b85308ccb 0x2bb430d874f0b42 0x1034205895f1276))) (q (q (w 0x12fc431866507fa 0x1abc355804b0482 0x253c270895b0d5a 0x19962e185d3178e) (w 0xe7438bc76d128d 0x2f1c355877b0cca 0x2f02332c5c30ba6 0xb845db8aed0222)) (q (w 0xf2c431c28d05b2 0x19945a18945072a 0x12c12084bf091e 0x256c355877b0d5a) (w 0x174c5e3894f09c2 0x2dd41b946658b86 0x2ede20a85fb173b 0x200c5db8bbd1275))))) (q (q (q (q (w 0xf1c3ee894512be 0x13843328aff1292 0x1dd45e3895b129e 0x1dbc2e185d30ef6) (w 0x1aac0258241097e 0x200c5db45c38d5a 0x2f52401c9450ccb 0x200e40189430562)) (q (w 0x200c4af87c517a1 0x1f64332895e9007 0xf2c1da88628ccb 0x218e3bd8241078e) (w 0x251c1df86651285 0x25143bd87751006 0x1e143b289608ccb 0x1d641cc87169007))) (q (q (w 0x199429885a11006 0x1dec5de893b10c6 0x12fc27284e112a2 0x1ab4355804b0482) (w 0x34c00b439992b6 0x16bc2d885c90062 0x19962cf85e50bd6 0xa7a38bc1f31279)) (q (w 0x167c5764803848e 0x12c12084bf09e2 0x2f063bf87ba9293 0xb9a5e3c8ef0fe5) (w 0x23dc4214bd1886a 0x10962128bd09087 0x14740018bc7113d 0x20044828794978f)))) (q (q (q (w 0x2f465728794920b 0x2d1c1c74bd78cda 0x2f661af838e968f 0x1a6a1ccc399129d) (w 0x10e417347138e26 0xfcc2434427884e 0x1ff2243c1dd03b2 0xd8c07047fd8ffe)) (q (w 0x11dc17e82e68fff 0xd7c56a838f071a 0x2f761b2875897b7 0xa7a5efc0fb1719) (w 0xd941734be1849a 0x2e360868b8c97c7 0x19b25f2c7810eb1 0x2b443ca4ae595ca))) (q (q (w 0xdd4599849495a3 0x1594388853097cf 0x2fa625f87490e86 0x1d025e8cbd10ccd) (w 0x1c645f5c74905f6 0xabc1464bed8e82 0x1aac3ba4bef8636 0x2fce3c382e697e3)) (q (w 0x12645fac9030f25 0x201c4134bf7881a 0x1fd43f98002904f 0x1d242a487188fe7) (w 0x62c0ed47f58e86 0x2fee02c816097f3 0x57a5ddc5a51775 0x15e43a24bfd822e)))))) (q (q (q (q (q (w 0x30061af838a97ff 0x21b2423c807108d 0x9fc173486d900e 0x201e40388689807) (w 0xb5a434c3b517b1 0x227c28e484d909a 0x2f6620e82e6913f 0xb9a602c7671451)) (q (w 0x25bc211c4330846 0x1f345644433949a 0x1d441f78b46980f 0x1f645674b478df6) (w 0x1e0c5ee4c098f9a 0xc6c15782e7051a 0x302e120874917d6 0x1e14326818d0bdd))) (q (q (w 0x2184483881e981b 0x303e46a8840920f 0xe32608c02f0719 0x22c1844c1385fa) (w 0x305e1da8c00982b 0x58c60ccad30cd9 0x30761da8ad49837 0x307e10281f912dd)) (q (w 0x1fb63f787ed0005 0x21123f7c8870931 0x3086411884591da 0x16fa611c1f90ccd) (w 0x1bec5f94c25822e 0x1e1432687c297e7 0x30a63108666984f 0x2082615c12502c1)))) (q (q (q (w 0x23de444882191ee 0x1ef2616c0e302bd 0x9045f74c2f8efe 0x38c2f885b097df) (w 0x30ce2cf85c89863 0x28d261ac7d917e1 0x1d945214c378ece 0x20d647f88349873)) (q (w 0x3022431c4e110c5 0x12fc4314c3b8f1a 0x218e35686ab0096 0x30f635583cb0ef5) (w 0x1abc3c587cd0f81 0x13c42b58529186a 0x1a7a61fc04b097e 0x5c5e18c4189b2))) (q (q (w 0x30fc3ac85a31887 0x1abc355837b070a 0xb6461a82410d5a 0x147c18d832105c2) (w 0x218c25f84f10aca 0x2a221bdc04b05c6 0x1d945d54c3f980a 0x15ac3e18c459512)) (q (w 0xc8443184bf09e2 0x311e02586af05c6 0x1ddc62387cd0f15 0xb8461a86ab06f6) (w 0x218c25f84f10a52 0x11021bdc04b05c6 0x167c576877b078e 0x90425f837b09d6))))) (q (q (q (q (w 0xb6461a86ab0096 0x3721bdc2e305c2 0x218c1cc8aed89d6 0x9945e14c4785c6) (w 0xe4c1b180171787 0xd8c6214c49871a 0x1a643a2437d86fa 0x5c13585a30b66)) (q (w 0x31241be83911786 0x2d7c35686af0d56 0xb6461a8c3d0482 0x159428f837b0636) (w 0x218c25f8c4709e2 0x5821bdc04b05c6 0x2a221bec49911ee 0xed43bd46998eca))) (q (q (w 0x30f41bd828d10c7 0xdee355804b0482 0x58a5afc4810f85 0x13945764bc381de) (w 0x6240de4aed8732 0x12fc5de84f0987b 0x28aa5dec04b0482 0x311e3b38c438eca)) (q (w 0x21841ba4aed95da 0x13944a448019002 0x1f3451d4861977a 0x21825decaed1293) (w 0x1db454c4c49980e 0x312427587cd1897 0x261a5decbbd15da 0x2ef45768c498f9a)))) (q (q (q (w 0xdd25dec39910d6 0x30225c1c8251706 0x19aa576caed177a 0x16da5dec5bf1166) (w 0x1d946044c4d89b2 0x2a1a627cc35152e 0x313e61a8c4f09ca 0x1d62628cb8302bd)) (q (w 0x3112629c5a306ce 0x382622c7cd09c2 0x315e07e8c558312 0xe62622cc4517e1) (w 0x288206ecc4501ba 0x316e3158c598f9a 0x2bb4503876d1421 0x374272877506f6))) (q (q (w 0x1bf43cb4aed8d56 0xcf449085990e8a 0x222c4868499065e 0x316c33388cf11a2) (w 0x8144b585fb0826 0x286c4f48a0910c2 0xe642e186af1422 0x1394622877506f6)) (q (w 0x1dec57683bb077e 0xdd21bdc6ab01ba 0x21ac1cc45c390ce 0x1d94624437b86f6) (w 0x1394430837b12ee 0x1aac06e8c450eea 0x2a4c3b28c0686f7 0x374272877506f6)))))))) (q (q (q (q (q (q (q (w 0x1aac3ba8c4f0d56 0xdee3b38a2081bb 0xe6651c87671811 0x1dea430c0670181) (w 0x37435588cf8782 0x24863ec8774921b 0x1dd44868c350731 0x1f94529490d8d56)) (q (w 0x231c457857e9437 0x10540f38bd095db 0x30d61ea877a980f 0xfde1fc83f70eb1) (w 0x37435588cf188d 0xf543b38ba087f3 0x12fc1fc84eb0ef6 0x197c35686ab0096))) (q (q (w 0xdb4486878d01ba 0x2b2427b8a8887f3 0xf545f7828d05b2 0x37402582410782) (w 0xfe6355877b07f2 0x18d428e8b0f1189 0x1ab6042886089ef 0x2b21f6c3ed0879)) (q (w 0x1dc0c048618646 0x243619e8498918b 0x1dea1fcc7cd07f1 0xdec5a14b0f879a) (w 0xf343b38c5886f7 0xfe406e81571686 0x2f6206ec6ab0ef6 0xbf422043f98852)))) (q (q (q (w 0x10fc16d844485fb 0x1aac06e8774887f 0x11163f18aa681bb 0x16ca5d0cbf101ba) (w 0x7dc24c4bd98b3e 0x1f345d04c458826 0x15243a14ba197e2 0xc8c0574bf18e92)) (q (w 0x312605280c6988f 0x1412627c5970a09 0xb6c2454c5b8b2a 0x1a2435a4c5d85b2) (w 0x140a94c5f8d8e 0x18f42e34c61800e 0xd7c6088c1698c7 0x95441a88489823))) (q (q (w 0x18dc2e3425585ae 0x169c2e548358b4a 0x29ba632c147182f 0x31a60238c67828e) (w 0x31ae3a386a90e95 0x31b6237863f0f7d 0xfe2637c0591255 0xb9a638c42d158a)) (q (w 0x224a20fc41f085e 0x31ce45488939202 0xb6c1b0826b0715 0x31de36f8a2898eb) (w 0x31e6024804b0751 0xa3a63dc6890d65 0xf40bf4c7d8642 0xe9c63c8c7c98ff))))) (q (q (q (q (w 0x31f60a085cb0752 0x41c0c08027071d 0x320e1a484b29903 0x12cc25a846b083d) (w 0x321e2c58686990b 0x28ba644c6e51505 0x161c3424c7798ee 0x323632086849917)) (q (w 0x31f4647c141174d 0x161c31e868498fb 0x2b5e0378ad69923 0x11bc3de86a90749) (w 0x172c35583a88d53 0x45c1d44c938282 0x23b446b4c9584e2 0x5fc012817a91af))) (q (q (w 0x325e363877a91db 0x32663f186cd0ef9 0xe3c1c683e905f9 0x11ac1a982e685fb) (w 0x326e25784b508ca 0x23d264ec2890749 0x62c1fd48f59632 0x327e23783a49633)) (q (w 0x328601280270725 0x6f2636c7d718d9 0x1b0453f418b8316 0xe8c023828c837b) (w 0x1c1c3d14ca38642 0x2dee18e8b7a994b 0x16ca653c03f0d69 0x1d343de4ca98216)))) (q (q (q (w 0x167c6544cab8d72 0x1b6c2ca8748995b 0x1ff63fe8002995f 0x32c634486c50d69) (w 0xfe2659c34907f1 0x32d625a84b308d6 0x122a65bc09f018d 0x1c841474cb987d2)) (q (w 0x32ee3de83a50e52 0x11025c7c47f171d 0x9941c74cbd85c2 0x1ef419283a4997f) (w 0xea2660c77f08fe 0x330e1af8ad50642 0xe3a65ccad51972 0x18fc2e44c139826))) (q (q (w 0x1c0028154998b 0x2236447888c998f 0x32e2664cb8f15a9 0xd7c1c68cc317b6) (w 0x32e62378ad497b7 0x33061af8cc10849 0x9aa665cbf30f79 0x33361c785b3099e)) (q (w 0x333e2ca86cf0a15 0x334601e8043017d 0xe3a647c395191d 0x8fc1218cd38216) (w 0x335e30685b099ab 0x336638484cb0d35 0x336e218842105cd 0x110e16c82e10885)))))) (q (q (q (q (q (w 0x1ac266ec7510f79 0xa42d94cdf8d12 0x20ce447883299c3 0x333a671c75f16dd) (w 0x2e5424b4ccf89d2 0x28e4209896c99cb 0x1efc3948bf299cf 0x4e45944ce98f82)) (q (w 0x32cc64d4ceb86be 0xd4c25a4cb3996a 0x11ec3df4cb58852 0x552676cbf305ce) (w 0x9aa0aac35f06c6 0x24a677c02b05fe 0x10c6234093805a 0x10e0218860988f))) (q (q (w 0x33ba430c2411945 0x9041484ca3847e 0xdae121836a8523 0x1cc23c5c6fb0f15) (w 0x12fc27a47318dee 0x13ce25f84f289eb 0x13c2345c4c30d15 0x12f426d44f1897e)) (q (w 0xa36120828c89b7 0xa3a149c2410525 0x1bd438c428f8482 0x9ae11f826a8e33) (w 0x9b2133c23f04cd 0x8fc137426d847e 0x9a611f826884df 0x32e25cdc6f71735)))) (q (q (q (w 0xecc6754cb9875e 0x2dee11f8b7a99d7 0x1c12677c7e31689 0x1bc438147058de2) (w 0x9e611e82788e07 0x131a128c23b04a1 0x1bcc38e44c78972 0x1bce379871e8e3b)) (q (w 0x2da2129c23b04a5 0x52c59e471f8292 0x2da61e28ba2967b 0x3042219c9bb0865) (w 0x8743564ba3876a 0x2c363b78b0c8d5b 0x31d25f4c2dd17d1 0x14b45754c1185ca))) (q (q (w 0x2e2625f8b8895d7 0x301a332c52d0cc9 0xe5463e4c078bf6 0x256008809498eb) (w 0xa3fdc7fb0005 0x1fdc00147f18fe2 0x1fde42482d68007 0xb5a424c84b05ad)) (q (w 0x215418c42d7909e 0xf9e43783e68633 0x1472425c89b0a39 0x228428e484f913a) (w 0x21be451851c90ab 0x20ba28ec8a50a39 0x244c1f3482f9226 0x2096468882487cf))))) (q (q (q (q (w 0x205a416c88f1059 0x23fc43d4817911e 0x204647f881090f7 0x230a41cc8ff1071) (w 0x23fc473488f91fe 0x1fde47f87f69137 0x2032425c8ff1095 0x2404439480d9202)) (q (w 0x227648088de90e7 0x21223f8c9010fe1 0x240442748499202 0x20de4778836909f) (w 0x22b244ac8ef1129 0x23a400148a191d2 0xb5e47482d68007 0x225a42ac8e910a9))) (q (q (w 0x231c4574897918e 0x229646388c09147 0x21ba3fdc8c70ff5 0x220c41f486f918e) (w 0x203e441880e907f 0x5a293c527002d 0x12f400b44c18982 0x220e4de8016897b)) (q (w 0x5a456ca6b002d 0x12fc00b44b7896e 0x130e2618016897f 0x5a290c521002d) (w 0x27c400b452d8a5a 0x23065318016915f 0x5a461ca57002d 0x29cc00b48c7947e)))) (q (q (q (w 0x237e53b801691a3 0x5a473ca5b002d 0x299c00b48e9944e 0x23fe4a6801691df) (w 0x5a480ca5f002d 0x24a400b4913941a 0x5e4b980169253 0x14c200ac0150a61)) (q (w 0x2c298494d9382 0x4600885308017 0x1a2a298c9db1299 0x8e4441468b848a) (w 0x22b64ec88ac9107 0x130a25bc9bf096d 0xedc38f44c3848a 0x22be4d788ae8e3f))) (q (q (w 0x230a460c9d11181 0x26ec46348c3938a 0x23464f188d0918f 0x239a46fc9e711bd) (w 0x26dc47448e79392 0x23be4ea88ee91d3 0x240247fc94111fd 0x26cc4894901939a)) (q (w 0x24a648f89289227 0x2baa00bc967002d 0x1404a494d8a46 0x25ce1268376812b) (w 0x26f6008800b0981 0x27062d180a30e4e 0x26f24edc24d06e5 0x1bd438689c10c86))))))) (q (q (q (q (q (q (w 0x16c457885a30b42 0x18c66749bd8c1a 0x102c20689849383 0x28363618a7c93e3) (w 0x289e36d84cf0a19 0x9c1354a3f8b2a 0x276a52bc38f1826 0x545374a5b96fa)) (q (w 0x297e560800b0022 0x298e09e81330979 0x299e09e813314dd 0x1d02535c2830d69) (w 0x1e92539c7090b22 0x11041c64a77860a 0x2bae3a887871826 0x2bc612f8363071d))) (q (q (w 0x125263ecb8f074d 0x4244574ccf972a 0x14fc4154cf181f2 0x1a4434986f105e2) (w 0x1b4439087428a7f 0x11642288a3a99e7 0x33de12e838e99eb 0x33e6206841312d5)) (q (w 0x33ee32185870cf9 0x33f639086d115d1 0x1aca67fc4c50d1d 0x340e3908d018506) (w 0x12ca5c8cb9106e5 0x13142da4d0588d6 0x53c66883a89a0f 0x342e017838a9a13)))) (q (q (q (w 0x1a42608cc1106c2 0x1dfc3df4d0d91aa 0xbc180826a9a1f 0x1e943a8838b071a) (w 0x9c414f4d118f52 0x30441c64d13848e 0xd1c1734c1186c2 0x13c064434786a2)) (q (w 0xa541238ca3054a 0x345608d87f286a3 0x2c6268bc6270ccd 0xd1c3c18b1986c2) (w 0x8ec14f4d198962 0x5140704d1b847a 0x6241b18d1d8b4e 0x26dc1a340fb81f6))) (q (q (w 0x206a1a3c923146a 0x25b2097c12f0006 0x1ff240dc9230446 0x11b41d34d1f824a) (w 0xd7c1d78d21829a 0x3496139884c9a47 0x7b4255846d1335 0x18943334d2783be)) (q (w 0xa7c64a815e9a53 0x1a3c37e8b38992b 0x34ae25c8a6114ea 0x117e22f82d108c1) (w 0x118651d84751321 0x1184236846f1355 0x261c111893888c3 0x34be08c815e9a5b))))) (q (q (q (q (w 0x297a698c3af1801 0xb5c43b4d338c92 0x27c25e4d358836 0x206600188189a6f) (w 0x12f2694c5f51a51 0x34e61b185c90296 0xe441a882f704d5 0x134433386211a72)) (q (w 0xa542d885b30be2 0x2cbc47e88470b3e 0x3fc25e4d3b91f6 0x93c2634d3d89ce) (w 0x325269fc68f0d22 0x30041c6824701c6 0x69264ac35f075e 0x82c4b74d4181ca))) (q (q (w 0x4442d84d43924a 0x351e2cf861b1a8b 0x57a6a4c113118d 0x34d208dc11b01ca) (w 0x138c2824d4b85ea 0x353e2a68a5e9a9b 0x2b726a8c5530f49 0x185c59b4d5389be)) (q (w 0x355e08985b09aab 0x3566328864b14bd 0x167c6aa814d0b92 0x4400a88c69ab7) (w 0x4446f4d5d8016 0x3226afcac90016 0x32da6b0c08500d6 0x11d42584cb780be)))) (q (q (q (w 0x2c2c280c89ac7 0x1326b2c08500d6 0xe9a026c4e719a2 0x348c4b64d67875e) (w 0x265a6b4c1f9183e 0x2e345ef8ca31a12 0x246c1af83af1802 0x2e364b189931322)) (q (w 0x2f7e5238d23145d 0x582684c3af1a4d 0x248a693c053023e 0x273a6b5c2171a46) (w 0x2ba6b6c23b0d22 0x34526b7c0c50022 0x13944be4d15824a 0x53c46f4d7192ea))) (q (q (w 0x2cee0a58b3a9ae7 0x46c0b080eb1a3d 0x35a44b14d1f82c6 0x2b0a6b4c1f903da) (w 0x25ba6bac6f10f26 0x2e126bbc59f1a8a 0x15c2634d798296 0x17326bdc2a50d2a)) (q (w 0x139c0088d7d8ca2 0x186426888c10296 0x167c2d885b30c0e 0x101c3ca4d7f955a) (w 0x358465b8a6e880f 0x5140a58a6e9b03 0x319e0a78c669b07 0x248c47485991ac1)))))) (q (q (q (q (q (w 0x2e3407d8d230296 0x22c6684d85886e 0x1f2c59c4b1d963a 0x358465b88d099a3) (w 0x2c726c3c0fb0b32 0x23a4233805f013e 0x1f842cc8d611a32 0x36144918a35136e)) (q (w 0x2c7669180fb086e 0x2f1a6c2c71b0e8d 0x11a46874bc7823e 0x1f846c4ccd10e1e) (w 0xe441af83da9b17 0xdc1504d8d8726 0x211c413805302c2 0x36462408d0e9b1f))) (q (q (w 0x26144d48d87126d 0x77c0fc81ed0406 0x364e69189a89b0f 0xd04382889d10b1) (w 0x36560a685ca90b3 0x365e42588dd0e09 0x365a6ccc0570541 0x2c745c64d978de2)) (q (w 0x35a258ec761085a 0x7e40ef8b1d0ec2 0x2c7610181ed040a 0x35da5c6c4670961) (w 0x8140fc8c1f0c36 0x25d258ecd87163a 0x365a6c3c1f91a8e 0x1f546b14d9b85e2)))) (q (q (q (w 0xd043fb88569ac7 0x367e01086949b3b 0xa5458e8d87150d 0x212c4534b1d865e) (w 0x224c69f4d878afe 0x171a6d0c57f1152 0xbc43824da389ca 0x22a444e8da11b4b)) (q (w 0x23cc46a855d0afe 0x36a629c868e9b4f 0x23cc46a8da70a6a 0x22626d3c5d70ee2) (w 0x846d5c4c70ffa 0xebc1c64dad8972 0x1f1c5e04daf86be 0x28c451d87211b63))) (q (q (w 0x36d60a68c329b67 0x30ca6dbc02102c5 0x36ee0b08db9822e 0x209c6d38dbd80b2) (w 0x199c310866d11fa 0x1dc447d8b2f163a 0x26dc6c54b1d8bae 0x10926c5ca3b146a)) (q (w 0x1c843454da78512 0x1f1c5e0835f0eb2 0x343a6dfc59f0efe 0x36fc5294dc18f8e) (w 0x2af26dfca4d1446 0x369e1208ac91b4e 0x90437b83250849 0x12b42148ce89b87))))) (q (q (q (q (w 0x37163ea83af08de 0x371e0a7814711a1 0x37262cf8c3315f6 0x2a1a5e3cbc709ed) (w 0x358c4c84dc99b92 0x10ac25583af1476 0x27c4634dcb88c2 0x3ec0ee85991ac2)) (q (w 0x294c511814d0902 0x372c5208993124a 0x7b410281df1ad2 0x1bc43c84dcd8406) (w 0x1d6c3b08dcc9b9f 0xa826e8c621065e 0x1e626e9c23d0476 0x375e3808dd585da))) (q (q (w 0x15fa6ecc4030f29 0x217445187910dfe 0x23cc5718dd70682 0x23ec597866d0aba) (w 0x36ea451c5d70ee2 0x10626edc8fd104e 0x21cc3f880811a82 0x14c2bf88a9101a)) (q (w 0x177c6ed880d80ae 0x20b41b684f70f2a 0x23cc5718dcf11fa 0x35062ae86210ee2) (w 0x26541fc82171ac5 0x29a451e892714ea 0x1d1a6a0cd41137e 0x1f5453286fd0e42)))) (q (q (q (w 0x28f453a86a70d1e 0x23cc46a84bb0972 0x361a25dc8f111b6 0x2b8c6e78d410c4e) (w 0x15e425d855d11e6 0x1dc447d8b2f0cda 0x1bfc3c846a78bae 0xc4c18686a691b7)) (q (w 0xcbc451830b05a2 0x2b8c6e888db1bae 0xc2e2eb877111e6 0xd04263889710b9) (w 0x411d82cf0d26 0x2b8c46d8dd70616 0x175c3b888f311aa 0x373c5768850859f))) (q (q (w 0x2cbc33688db0aba 0x23cc5718dd911f6 0x15fa185c5d70ee2 0x1a4c263831398e6) (w 0xcc418580010476 0x236c2ae8dd7059e 0x23ec5978dd10cda 0x1dc447988d515c6)) (q (w 0x206407940018bae 0xb3e1068d6281e7 0x45c353c6211865 0x29d465c8a249033) (w 0x1d6c6de800090bb 0x23f441386211ba2 0x62eb8771163a 0x372c4c9865314a5))))))))) (q (q (q (q (q (q (q (q (w 0x8140ef8d691b9a 0x91c6c6489783da 0x2bb63b088969147 0x2cbc00086670eb6) (w 0xcbc2eb877111f6 0x2c766d98a388003 0x294a591cd231645 0x2c8c52889931b22)) (q (w 0x235c47c4c73963a 0x2e9c63883929a83 0x10b46c44d69875e 0x27844f289b91b13) (w 0x36da6d9c23913ae 0x3343fe4db780ae 0xa6c127816302c2 0x36fe6df8a509b7b))) (q (q (w 0x3736216842b1309 0x2b3a6e8c42d1b5d 0x23f26eec9e31b8a 0x194c3df4ddf904e) (w 0x294c511877f0902 0x258a6f0ca511326 0x261a6f1c9a91a8e 0x378c23a8acf1a8e)) (q (w 0x294a6f1cdcd0962 0x378c5288c1f16d6 0x26a25b5c1f903be 0x14d42634de38ca6) (w 0x378e6f18ace9bcb 0x24e44d582171719 0x2c4a10bc9e71592 0x2c4e5448abd0d9e)))) (q (q (q (w 0x23825c6c7210e91 0x6140e54de78fe6 0x367e1278d9e830b 0x23943f68dbd1b31) (w 0x10941c84d9991ba 0x35a452889bb149a 0x10b46954d6986be 0x3002695ca71147a)) (q (w 0x2b3a6dec3af085a 0x2726f4cdbd1972 0xb2c22e81cd0abe 0x21fc409885b0682) (w 0xd04165845c9027 0x20443fc88571102 0x7240e3855f013a 0x15c40987f3019e))) (q (q (w 0x276693816102be 0x72628b85130afd 0x294c394847f185d 0x144e6b48de914a2) (w 0x2c008801511d1 0x362c2f085530c9e 0x28d42168b031672 0x1fe651c8a231476)) (q (w 0x29345298b6d1671 0xea41d7838514a2 0xe1611f835f075a 0xf9416b888108b9) (w 0x12b222ec1cd038e 0x1f84511481388de 0x15046cb485b9472 0xb2e29f86910596))))) (q (q (q (q (w 0x14f629e85410d29 0x22fc29fc0e50bf9 0x215644f88550fe6 0x21fe53887e11479) (w 0x20a42cc2f110b1 0x1c3c2334083833a 0x119e2a08d9a833b 0x369445fc85311c9)) (q (w 0x20c05c4b038de2 0x21644728561101e 0x17742a08da51b36 0x292c5888ac68107) (w 0x1f845294b6d9586 0x37a46df4d698f8e 0x18843b0875d163a 0xa6c0b08117048e))) (q (q (w 0x198c3b888fd104e 0x367c5e34d8b8bae 0x119e06685dd08ce 0x20c42c801d0171) (w 0x15846d6869505e2 0x5840b180cd08ce 0x34bc3fe401d8a7a 0x177427b851d10aa)) (q (w 0x35a46ee8a508107 0x1a4205ccc73163a 0x2db400e805910b2 0x205c41386610be2) (w 0x14f447e86631b1e 0x1dc447988d51b16 0x1d8405c401d8bae 0x15c041862f0eba)))) (q (q (q (w 0x14f400e830d0542 0x2db41978d8b1b1e 0x209c33186210be2 0x23cc46a88fd108e) (w 0x36ca00ec5d70ee2 0x34aa041c9e11ad2 0x2354041801d10fe 0x175c310877111e6)) (q (w 0x29443ea8ace803b 0x7b45b540839ad2 0x2e63ad8083065e 0x20c3fc8b231bc1) (w 0x1e941c38cc088cf 0x26ec5268a530efe 0x1fe42898de914a2 0xc440e644f78106))) (q (q (w 0x377c3b84513861e 0x198608b81610ac3 0x17c42eb876109ee 0x1f02331c29b048e) (w 0x2aec6f188558e42 0x37346d7487f959e 0x2c8e2f885f51aee 0x16404b82790541)) (q (w 0x237422e88591072 0x119c1788da50a26 0x211429e875d0d22 0x207441188d5105e) (w 0x25e2f88b6d103e 0x11766f08dd11b25 0x39444a88bd0bf9 0x2d9a233cdad098e)))))) (q (q (q (q (q (w 0x20be0af851381c6 0x25e2f885d7012e 0x349c3498db71b55 0x33446a845d0a7a) (w 0xa840b1884101c6 0x11846b3445d8bae 0x12d241cc35f1bc2 0xe2442cccb91a5a)) (q (w 0x17d45918d771b9a 0xebc42c48958be2 0x14742fc8d771b9a 0x15c02c87fd112a) (w 0x4642f88b6d08ba 0x175c08b88391a4e 0x36dc6f38da488bb 0x210446a86930d22))) (q (q (w 0x22562cc80c290b3 0x24e245ec9251482 0x22f465c8a89112a 0x2164150804f00b2) (w 0x11742ac850f188e 0x9c419785d71a4e 0x7042f884f7070a 0x1fe408b88390232)) (q (w 0x23846d2445d8106 0xa8402b87f30d22 0x208c46a88450a7a 0x46422e811f103e) (w 0x328c1c282711072 0x1fe404b811709ee 0x198c04185f1052a 0x1d6c05c8761003a)))) (q (q (q (w 0x2c444dc401d8002 0x29d204bc9e113ca 0x745388a3d1622 0x1d6c00085f1012e) (w 0x1b3c2cc8744803b 0x24dc55d8a870e42 0x13943584097959e 0xe1639086cf0173)) (q (w 0x117607185f116cd 0x2b3c43f84811351 0x15662cf85b489ef 0x2c74331c6531321) (w 0xf8c0e548399476 0x1fcc426844b092a 0x117400041cb9a4e 0x23f4413829b02c6))) (q (q (w 0x175c00e82050ee2 0xb2e2ee82ca87c7 0x22742638da50d29 0x21662bf88a91126) (w 0x23ec59782cb0cd6 0x15c47988d50a7a 0x1dc447e882702c2 0x229429f487f8bae)) (q (w 0x1a546d288e31b32 0xa6443f851708ce 0x209c0b0815f00ae 0x14f447e8d8f108e) (w 0x175c3b888f311aa 0x119e29e88588533 0x20ec29fc75d04f1 0xa840b180cd0fe2))))) (q (q (q (q (w 0xb2c233866a8fe3 0x119e2cc85068597 0x2af449c86cf09ca 0x10040d1483b9512) (w 0x203c45280810bfa 0x369458188e511c6 0x13143e3883a8347 0x68e29e81a30d2a)) (q (w 0x25c42cc6fd0d21 0x2c4a04bc32f0346 0x1e843a6877f1b4e 0xff424a41a38f52) (w 0x1dfc68787a5088e 0x1bf434a84c51076 0x2c7404b84f70346 0x18bc09780d10eba))) (q (q (w 0x20b444685f10c42 0x1dc447988d511fa 0x72c097487f8a2e 0x30bc6e183ac9127) (w 0x1e941fe8495088e 0x1a54262883b0efe 0x25c27b81a30dfa 0x464068883906be)) (q (w 0x19ac2af875d1126 0xb2c28b851910fe 0x17c43f8804f02b2 0x211c413888d066e) (w 0x23ec597882d1066 0x23cc46a88fd1b1e 0xa6408b85d70ee2 0x25e102833d0662)))) (q (q (q (w 0x25c0accdb70d25 0x8143ad800107c6 0x23cc46a88fd104e 0x1d842eb801d0ee2) (w 0x1dfc37e87a0803b 0x27946b680978f8e 0x25c34741a393c2 0x7425c8a7114ea)) (q (w 0x1dc447988d50346 0x42f885d70eb6 0x131c3808694803b 0x25e42b88910682) (w 0x1e4a0d1c6f10d21 0x351214cc70105da 0xbb64b882cb8b3e 0xd062cf81111a0d))) (q (q (w 0xf8e11d89650d26 0x13de3ad832f15d9 0x359a28bc6631475 0x30cc28b851986be) (w 0x47c2f88d7708c2 0x45c06680f3024a 0xdb427b816102c6 0xf8c3ad88fd104e)) (q (w 0x1dc417688f311aa 0xa6c2eb85f10bf6 0xa242114461849e 0x81422e816289ef) (w 0x23f4413829b08c2 0x3ca230c5d70ee2 0x157c3354663819a 0x4bc28e862f0396))))))) (q (q (q (q (q (q (w 0x12f2097c2050ffa 0x1e3c34a41cb8066 0x224423184c7092a 0x68c42487f710fa) (w 0x1fc61658962898f 0x1fac2bc8c6b0759 0x194c335835f157a 0x197c61986210a2e)) (q (w 0x1254223848f0f1a 0x1bf43ae87f10806 0x46426384030f26 0x22342f985f7025e) (w 0x2cbc5718833104e 0x17ec1f188fb05da 0x23cc46a81a30be2 0x1dc447e82051b1e))) (q (q (w 0x209c0ac81170bae 0x23f410288f311aa 0x1252097c5d70ee2 0x71a263c4030896) (w 0x4bc41745178abe 0x23f410285f1104e 0xcdc3b085d70ee2 0x11843ad832f0662)) (q (w 0x25b2097c001003a 0x1fc46918d6b1b96 0xc3c18881848abf 0x147404b862f05a2) (w 0xc3fe87ed1052 0xcbc6bb855f0232 0x6160ac81a307c6 0x58c066815901e5)))) (q (q (q (w 0xf8c1b6818500b2 0x18bc04e866a82b3 0x15c0d180971096 0x71204bc16100b2) (w 0x33c04b830f0622 0x1646bb80f30abe 0x5640b0815f00ae 0xcbc1b688971b1e)) (q (w 0x1d841f18833104e 0xbb43ad8461025e 0x23cc47d88d5165e 0x17cc2fd877111fa) (w 0x42f8801d0bee 0xb2c4bd40018bae 0x762f880010bf6 0x16c427380ff1181))) (q (q (w 0x25e2cf85cb15f6 0x209c417811714fa 0x17c42eb877111fa 0x4be0298c2a813b) (w 0x1f843d4819d1a31 0x291c4cf8931086e 0x8140f6820312f6 0x2ac404e81df03f2)) (q (w 0x2ab44e885f1003a 0x2bec53e401d8002 0x167c0a781471182 0x28ba0accc33013b) (w 0x199c31081590ec2 0x8143b888fb165e 0x18c455941598bae 0x2cbc04e86671972))))) (q (q (q (q (w 0x267c2eb877111f6 0x1d845238a2f17be 0x35fc53e415982b2 0x25ec4cf811101f6) (w 0x740ac81f903da 0xbc46ea40018002 0x1fdc4488d3e803b 0x211c68d88f311aa)) (q (w 0x223424c849707c2 0x5662eb877111fa 0x30ca0c2c7210f85 0x4446c6419d8ca6) (w 0x91c3f8819d130e 0x115c22a8315053e 0xa540ab811702b2 0x12641fe8847091e))) (q (q (w 0x1dc447e888d092e 0x1044413882f0bae 0x1dc447e888d0932 0xd0434741598bae) (w 0x17ec3c7815912fe 0x23cc46a85f10bee 0x1dc447e888d0932 0x363c29f41598bae)) (q (w 0x212441e824b053e 0x211c68d887d1102 0x6743ad8462833b 0x223424b849907c2) (w 0x6762eb877111fa 0x35ec13c883f1131 0x15c15241c58eba 0x3946974279849e)))) (q (q (q (w 0x214443887fb0836 0x14f40e240e58fee 0x39412582f5053e 0x2354413819d1a4e) (w 0x125c1f08d1b11e6 0x211c13c888d0932 0x3962eb877111fa 0x1a3c2cf84c50b5d)) (q (w 0x724335419d8de2 0x18d433541c58bba 0x7142fe850f0a6e 0x21e444788a1114a) (w 0x71620d887110ee 0x2d92168cde31b91 0x2cd217ac77f0f8e 0x2af454483118b3e))) (q (q (w 0xb4641c82d105ea 0xb4217ac6531b69 0x1d740cf819917fa 0xa8c02c81c50342) (w 0xb2422b8455062a 0x20b4423882706da 0x125c1f088fb165e 0x1dc447e888d0932)) (q (w 0x22fc38241998bae 0x1444176868f081e 0x6740cc80e50972 0x23542f8836d02b2) (w 0xf844238d1b11e6 0x23f44468499092e 0x43b085d70ee2 0x58c01b866281cb)))))) (q (q (q (q (q (w 0xde68d82a302c2 0xe3a0acc2cb12d9 0x57c14f80e3048e 0x14641d2811704e2) (w 0x261a0ccc3af06be 0x11bc3ad819d8596 0x211c6bb81590332 0x17ec3b888fd104e)) (q (w 0x172a0ccc5f10bae 0x2bec2d885af1a7a 0x67e4dd8a410b3e 0x23a438787810129) (w 0x3fc6aa87a90f4a 0x16642cf842d0226 0x28e45148b6706b6 0x146451a885b1246))) (q (q (w 0x15840af4095833e 0x45c5b380e30343 0x175c0278059012a 0x51c6a48b66812b) (w 0x67e511819f029e 0xa8c42288f90ee1 0x19841af83ad04e2 0x1d6c3fc41c58bae)) (q (w 0x211c64a42c990b6 0xb463b888fd104e 0xbb62eb8d771b9a 0x91c0b18c210549) (w 0xd066d78c0101c6 0xbb44b68d471471 0x67e2f8819e85db 0xf8e21689e318e1)))) (q (q (q (w 0x175c04a846b05a2 0x11ac1f18340812b 0x67c1d78095038a 0xb240cc85f10bae) (w 0x40cc82ed032a 0x1ada04ac0e50be2 0x1d8404a40e58e42 0xa9407188a2812b)) (q (w 0x7e46bb419982c6 0x3fc69b419f840a 0x2bec2d885af018e 0x24642cc835b0b3e) (w 0x716165897512ce 0x167c2d880ff002d 0x25d448c806b00be 0x7163f881c50596))) (q (q (w 0xb262cf81110b69 0x77c2f881c5033d 0x25410181ed03f2 0x67e11f81ca812b) (w 0x71624c8b950ee1 0x57a0e5c14d0759 0x18845b380e31b72 0x23ec4138b2f0cce)) (q (w 0xb462eb877111fa 0x55c41388470331 0x29346ae4199852a 0xb4604a82d085db) (w 0x1dc21a0c76102b1 0x105c69243e38bae 0x15fc02c87950546 0x4bc08d87f31156))))) (q (q (q (q (w 0x157447e8847104e 0x23ec597866d0cce 0x1dc44798ae3080e 0x348c1a0411b8bae) (w 0x8140fc8d770fe2 0x24e2151c2d103da 0x38c6c642d186b6 0x91c619811702be)) (q (w 0x10444248315053e 0x71424b8dd907fa 0x209c446829502ae 0x188447e88471a36) (w 0x373c47d8b2f0cce 0x175c3b888f315c6 0x4441fe8d3a8683 0x264c4b787950416))) (q (q (w 0xd044dd8a41124a 0x15fc45485790002 0x15744798ae311b6 0x23ec597866d0cce) (w 0xd062eb80950ee2 0x203221bc4130389 0x1e5442784170bbe 0xd042038437147a)) (q (w 0x211c68d882d06da 0x22a46e7800111fa 0x2b8c46d80590afe 0x19b4333855d11e6) (w 0x2543b888fb165e 0x115424b43418bae 0x1c0451e830b08c3 0xd043138da11096)))) (q (q (q (w 0x223402c857f114e 0x447e88471a36 0x236c6e786670aba 0x2b8c47d8b2f0cda) (w 0x175c3b888f311aa 0xff40cc4341812a 0x23cc57188fd0f2a 0xd04287c5d70ee2)) (q (w 0xc4a1a0c0950002 0x352a189cde50a6a 0xa7c0d18695062a 0x211c68d88f311aa) (w 0x34d229ac3e111fa 0x15fc31a851508ae 0x21dc44788a10392 0x14d4125841b10e2))) (q (q (w 0x157447e88471a36 0x203c458441b87c2 0x145629d80810afe 0x228400185110afd) (w 0x3442ef81871052 0x38c0af8515034a 0x103c34982471b1a 0x14c02c83130836)) (q (w 0x125c1fe83e10332 0xa541b68157038a 0x23544168827111a 0x211c13c8d1b11e6) (w 0x19b4333855d11fa 0x175c3b888fb165e 0x5140a585268007 0xbb457d84df0b9a)))))))) (q (q (q (q (q (q (q (w 0x29442cf86170c0a 0xc4dd8a411326 0x23ec59786670c42 0x1a4a001c5d70ee2) (w 0x38c1898d8d048e 0x70c0cc815f00b2 0x55c0e2849707fa 0x23cc46a888d052a)) (q (w 0x209c2ae884704f2 0x3462eb877111fa 0x18c406887611b7d 0x19b415180010006) (w 0x23ec59786670c42 0xd0404a85d70ee2 0x34646a86928007 0x25b41a3881b1b95))) (q (q (w 0x213c40c8625072e 0x6963b08a24830f 0x10641ef83e1030e 0xdb4068824b052e) (w 0x373c24788fd10da 0x175c3b888f315c6 0x18d20c3c87300b2 0x346c08d845b0a36)) (q (w 0x199c2ae88fd108e 0x373c47d8b2f0cda 0x175c3b888f315c6 0x2894694884e8683) (w 0x101c424834108be 0x373c47e88471a36 0x19b42ae8795082e 0x2b8c47d8b2f0cce)))) (q (q (q (w 0xd062eb877111e6 0x34a442587671449 0x1d741a083190e3a 0x105c42480d1052e) (w 0xff464a8187080e 0x223c44d809b0f2a 0x22a4453887b1022 0x14c02c83130afe)) (q (w 0x9e468d88271726 0x199c2ae88fd108e 0x19b446d8dcf091e 0x23cc57188fb165e) (w 0x209c6dd85d70ee2 0x2cbc333862111fa 0x26e2eb877111f6 0x1f5414b8d850975))) (q (q (w 0x249c53a869306b6 0x368445486fd109e 0x235402c83130afe 0x61e247857911e6) (w 0x464090885d178d 0x189c0c38161022e 0x373c46d809b0c62 0x346c4798ae3104e)) (q (w 0x157447e884704f2 0x23ec597866d0cce 0x1fe204dc5d70ee2 0x213c31280830ec2) (w 0x36a42ae857f1152 0x16418988d5052f 0xc6642382790aba 0xa5a1a0c6f10d1d))))) (q (q (q (q (w 0x1641898341091e 0x23cc46a82790aba 0x23f44138847192a 0x1c1214bc5d70ee2) (w 0x15fc12588a9113a 0x92e288868f0d26 0xa5c2168dc90631 0x16418983410496)) (q (w 0x211c13c88f311aa 0x18842eb877111fa 0x1dc2125c48f0aba 0x18842eb824b1bb6) (w 0x2cbc33686670136 0xc2eb877111f6 0xbb2001c0950002 0x153430f40959aa6))) (q (q (w 0x1c3c59c409b8b66 0x25214bc4350497 0x29042cf86070c32 0x1d6c1028c1f14a6) (w 0xe4204ac0030546 0x357c1a886511a72 0x3ec6b285990b66 0x279c56482d11272)) (q (w 0x18643ea8a891356 0x167c21581110c0e 0xc4c3ea89868627 0x22c6a98d6e8627) (w 0x266423984690b32 0x358c25889a51316 0x12f218cc59f06b6 0x3ec57d85b3167a)))) (q (q (q (w 0x167c48f892b1236 0xc6621583190222 0x29c02f814b0099 0x16cc6af84bd0116) (w 0x24e407d82171aca 0x26ac4f38ac905a2 0x181c30c83191512 0x1362cf842b0222)) (q (w 0x2bec59e8145097d 0x261c32985c90b8e 0x1344b3896312ea 0x7e40ef859f0626) (w 0x23f4423820303da 0xc15185d70ee2 0x312001c001012a 0xa026c0a70b12))) (q (q (w 0x45c04b40038eb6 0x1f1c5844095905e 0x23f44138094842f 0xa8e2eb82050ee2) (w 0x44168c015097d 0x186457d8d530b8e 0x10dc4bd859f0c0e 0x199c3108aad13a2)) (q (w 0x2cbc10282a30be2 0xc4e2eb877111f6 0x18841898dc11561 0x29f415185f10cce) (w 0x125c22388fb165e 0x175c3b888fd111a 0xc5238001040a 0xa7c17982548547)))))) (q (q (q (q (q (w 0x6641d6805704e2 0x28bc4cf835f029a 0x2acc229845908ae 0x125c22383e10546) (w 0xff447e888d108e 0x291c10281c50ee2 0x2aac00085d706da 0x12c2000c003139e)) (q (w 0x11d41068ce906a6 0x27465c41998faa 0x1bca04ec761145e 0x1d6c559425591d6) (w 0x32dc460409d813a 0x2151c5991ac2 0x142a000c003013a 0x188401d866b0af2))) (q (q (w 0x171c06984bd119a 0x16bc4108afb0b62 0x27442cf8095012e 0x1f0c43085ce8007) (w 0x1aec2eb8002812b 0x28343608aa909ca 0x582001c0010d86 0x188408b866715a6)) (q (w 0x25e2cf85c70b96 0x16428585991261 0xc2f88097009e 0x2aa427286bb0bae) (w 0x450686c30d82 0x3ec1ad82a28007 0x25ec523899f1262 0x7e410281ed0406)))) (q (q (q (w 0x2834361800303be 0xe53c80018002 0x25e3a98cff0b69 0x28aa04ec29b0d21) (w 0x91c0928d8d09ee 0x58c1508d9f0cc6 0x1acc138809d02c2 0x1c843a286fd012e)) (q (w 0xa541b681570d9e 0x29644e389c91526 0x166419789770222 0x276521833d125a) (w 0x274092c75d151d 0x235447e8847104e 0x276361877111e6 0x1b3c14dc7210d65))) (q (q (w 0x1d7414f8a8f04e2 0x1e3c6c68097048e 0x44404e81c507fa 0xa540ab85fb12ee) (w 0x23cc46a88fd108e 0x175c3618a430ee2 0x12542238c2e812f 0x1f1c21283fd0e52)) (q (w 0x2a4c04b8a97042e 0x1dc447e888d1392 0x25e2eb86c31486 0x1f1c5e087290849) (w 0xcdc185409d842e 0x2cbc333833d0662 0x175c361877111f6 0xc544018d8c8547))))) (q (q (q (q (w 0x1644bb830b0222 0x143c21b83fd0822 0xa8e15181c5092e 0x199c310809d152e) (w 0x2a4c14a8157012e 0x211c44689c71392 0x1dc447d8b2f11fa 0x25e2eb86c31486)) (q (w 0x276198833710a1 0xc2e39282890d65 0x25c189c75b1531 0xe0018001151a) (w 0x271c14a81570545 0x199c47e8847111a 0x290c3b888fb165e 0x28aa04bc5d70d86))) (q (q (w 0x343c5c782a38ec2 0xa5c3e389c91526 0x188404b8a970f8e 0x2cbc00185f10cce) (w 0x2a34361877111f6 0xa5a001c5d70002 0xc18940978f8e 0x36bc15140038002)) (q (w 0x17ec4bb842b0222 0xc662f88b11152e 0x4840b08057030d 0x36bc4cd8a2b0c4e) (w 0x2a442158111059e 0x157447e88270f56 0x2cbc33688db0cce 0x1dc44798ae311f6)))) (q (q (q (w 0xd1e36183190bae 0x61c2ef880d0f29 0x20b4247805700b2 0x2b8c46d855d11fa) (w 0x7220c3c6c311e6 0x1fcc458884d0666 0x2f1c515812f1a3e 0x45c06680eb1972)) (q (w 0x101c0c3816102c6 0x271c1b6834712ee 0x209c3d58a9114b2 0x236c333855d11fa) (w 0xcbc47d8b2f0cda 0x23cc57183191bae 0x2a342eb86c30ee2 0x1641ad892c819b))) (q (q (w 0xdb44bb8037068e 0x23f44238279104e 0x296436185d70ee2 0x37141a98ce8806f) (w 0xda075c7d508de 0x2a4452c89c70236 0x9e44798ae311b6 0x3ac51588fd108e)) (q (w 0x23ec59786670c42 0xc642eb86c30ee2 0xde54680cd1392 0x54005801111cd) (w 0x11a467440cd9526 0x27243ea8d888237 0x1c9c3de412f9526 0x154c09785e1019a))))))) (q (q (q (q (q (w 0x1dfc14b8cd108d2 0xdc54b842d1622 0xc4c4e48a930faa 0x12b2001c0010006) (w 0x12b201bc3af08d6 0xa8a097c3af08da 0x24b4215835b1a12 0x81410189771486)) (q (w 0x6000800303f2 0x118a001c20b1b01 0x1d4c35841879102 0x1b3c27287210b9e) (w 0xa5e3678a8484f3 0x218418cc74d0f85 0x1c8407282790d62 0x1d9c566427989ca))) (q (q (w 0xd4663385c8868f 0xd8c07f8c131999 0x53c2e543df95f6 0x137c6a7440789ce) (w 0x31942d885b30bda 0x29bc0a380ff01c2 0x2bec1af8351080e 0x132428244178b3e)) (q (w 0x192401d8a5f0b1a 0x167c6a985c70b96 0x29bc1a3841b89ce 0x105c51b83db07be) (w 0x55c542859f15f6 0x454a89df052a 0xf6e0008a84868f 0x454a8417146d)))) (q (q (q (w 0x173220bc76707b6 0x28da21acd831ab2 0x1f5408d44378ece 0xd242348cca8237) (w 0x36ba22dc7d506a6 0x9e222fc42b0222 0x1dac55c42798d9e 0x295a25dc27908c7)) (q (w 0x13342c68505004a 0x193c2e28c6914be 0x3ac65c8c9f0c92 0x13de4ef835f075e) (w 0x2fc225dc2950975 0x1c8422d86cf0e42 0x297c231850f8faa 0x28dc25d86490c9e))) (q (q (w 0x277c14a8acd09ee 0xd1c0008a951582 0x167c6d1400187b6 0x620b8000868f) (w 0xf6e36784e50a15 0x105e2c1858d14bd 0xed4231c6cd0ef5 0x1e2c1f78ba28977)) (q (w 0x53c0a38665097e 0x1f342e485c70eb2 0xd7c3bc859f0fb2 0x271425d868b076a) (w 0xfbc60844bb9506 0x1a2c3ac85eb0f16 0x1dec3ec87cd0d9a 0xed425d87790b3e))))) (q (q (q (q (w 0x12ee541829506be 0x16c42d9854d09b5 0x144600380ff09ef 0x1e8a28dc45315a1) (w 0x1dac53f45358f06 0x1dd229fc6cd0a7b 0x12ec514853f1766 0x440cf44bb8002)) (q (w 0x157e00584da8a7f 0x177e2d885b30a9a 0x1c843dd874d0d65 0x1ac22fec6cd0f9a) (w 0x1c8406e87bb0e9a 0x17f63e686cd0bfa 0x2b42312c48319d1 0x1252313c5fb0826))) (q (q (w 0x1e3c333463597ea 0x1c8c5d586b68cc3 0x1bce60786928d2b 0x357a382c23b1ba6) (w 0x266238ecac9002a 0x2aca3f8ca890ca6 0x1f343ba47f98ece 0x20360a68b289007)) (q (w 0x199a407c57d0cd9 0xd2417348118bf6 0x8fc1c5481986a6 0x1d441c7481b8486) (w 0x58c569866a9043 0x173c3a986b49053 0x20e627785ca905f 0x20ee0888113002d)))) (q (q (q (w 0x44441d814b12c5 0x137c27382d0907b 0xe44180871885a3 0x2f60d980bd0e8a) (w 0x20fe3e687671355 0x2642424c4530c4d 0x6e241fc3b5107e 0x3120dcc3911946)) (q (w 0x6e421181b70696 0x2f61b180db017a 0x15c42b9805f11be 0xb442e385cb0a16) (w 0x16cc2a686070e3a 0x167c57d8111033a 0x166456489e7130e 0x1dcc25d82951272))) (w 0x36e00087cd0fb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,74961813346609485027024921),(1,5030552625516973389041000359534712),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(14,1711436584051941421),(27,77378373745326066475860143),(33,113260906021007),(38,7637744768021773295756),(65,141295700901952),(73,108313439240333),(74,5172633490890096238072543470485671),(75,140204712566957),(77,76170591772482038396059796),(78,122105418783587037975224354),(81,1153061708313116883),(92,8781695141208057897161),(94,849336239288562540427353577049752166627147661744506636221518797979785),(102,981902380337037398),(104,1878058225996693540),(109,2865956131256572050234687002676739954610216976),(110,1121523314164293729),(114,1148545463832068262),(117,9408839382824302059682),(121,163423802475829895813851561988),(125,968373436358566035),(141,9408893441963420123298),(146,126458199482454),(151,77378373745326066475860127),(170,7896021713497137275014),(172,8117535766419792642076),(194,1148555359436914878),(195,120897230824728158263427102),(197,66497856896837421320347796),(204,77077212224099429976891549),(206,9371936899572121452572),(207,108312969494662),(208,36573843362444225194147860),(209,1603340298196131876),(210,12214804547),(222,1035937873579024425),(226,36573843362462369485029408),(228,184724061036560),(229,7932955736241568268447),(235,57429880105953286979477646),(266,9445881507353287975065),(267,140204712886460),(293,1153061709319471277),(296,10773132750418941878276),(297,10773348923201055662084),(298,1837529677708247086),(307,810742502202318980),(308,1026919682631073957),(309,1026915284316102788),(310,1026919682362613892),(311,1026919682631049348),(316,9408879931166014644392),(326,819750800968704134),(327,1035923583082487942),(328,1035927981128999046),(329,1035927981531652230),(331,136355080102008),(332,1711436584655921197),(333,1148545463832297638),(337,117659958976598),(356,990910128676315293),(357,120960708944029),(359,9408708775685859303581),(360,579421832775745762476176982148),(363,14794766160564486242338),(374,981897982156210240),(378,140202162446495),(382,623979815286658158755778363540),(389,1044962122311065775),(392,127008023060630),(393,139652339015766),(396,1148548762098712766),(416,1603340298196131908),(419,127008492937417),(424,74961592138865116760277112),(437,837769598330101906),(440,160950945671151468505186172948),(445,9372067487468573065240),(446,217897094172621145327458762760),(450,1148544913740849353),(460,1157563659410915452),(493,1040449725382860936),(495,63476021949647511425925267),(497,1693419987324903449),(499,1860020734991491098),(502,9298023808193998979227),(504,3121461),(507,124258908332187),(508,8633945525140149616802),(515,968389382095954055),(523,1117012568382709880),(525,9408956488510449180792),(527,8633945525139679756445),(529,8633927506343123763357),(530,9335106447525834768546),(531,9335106447525364908189),(537,7084401004151520624668),(538,74961333834901890245099640),(539,136351656697976),(543,1135012671898681500),(545,1135011022027219100),(546,1157564758922084448),(557,9408911462958999412898),(558,14429167637),(559,106115154485405),(560,11806208967541325561887),(561,16711999672),(563,8560194582591139094664),(564,9408893426020367302818),(579,5152281742740121736583994464714894),(603,80273342496835),(605,564565645056450526020601454617),(606,887298196832829572),(607,896305396087570564),(608,950348591616016516),(609,124804368744580),(611,11806479192865621934111),(621,1026932878649892996),(632,963883583378350214),(633,1035941177416278150),(634,1035945575865442438),(635,1026936177184374916),(647,77077655117103333312569506),(648,1026936177184645267),(649,14765711381),(650,2988723844902211919876),(651,708130115216726802933680914454),(652,869299193969549462),(653,38388006873149807557795872),(654,15053020595190753755202),(656,923326993851793540),(659,932334193106534532),(662,986377388634980484),(664,119860593524899),(666,1153060608666992827),(670,15436677175),(671,70730204155725630730969234),(684,120960709066900),(687,70730573144651400432124101),(688,154489504727128),(737,235299515310100),(751,70730573144653599589597332),(766,1148554809681100897),(786,77380661294709195140251807),(787,4612122903329531756573),(794,4612172442925433061408),(816,871547570610597779606182797344),(817,163423802475829896913564516356),(818,1130523917422968966),(837,128658297356515),(842,1044962121035858006),(844,17047289943),(851,14429634655),(852,5192928283521324121560996096958642),(854,7674552683927042113669),(889,1337626270712234020),(897,1639370194458083372),(898,3837377668280098250760),(905,9335097462319832735940),(907,5829855727766254919704),(908,1135037413527748780),(910,1144034165945630846),(911,869295344739147911),(920,1144045712428351662),(965,1144052860663316666),(973,9482765988851342524564),(983,1157563659545469103),(1014,14351864145614343290884),(1015,1873533183140954144),(1016,1004420927826411550),(1017,14647012050793696116740),(1018,633901471222454571343560442028),(1019,14352044302795457003554),(1020,139653278367799),(1021,14942159955973048942596),(1022,15089733908562725355524),(1023,7748447747163028619411),(1024,229252201357332),(1025,17114800360),(1026,3514653),(1027,3547445),(1028,209460992057364),(1030,9408807852679108116639),(1031,106389051208817216424509457),(1032,106390084249006641569333277),(1033,77380661164111953577566384),(1034,9408852905719019782279),(1035,3547409),(1036,1053948428160475298),(1037,103366442524835),(1040,1130504673687797908),(1042,3514649),(1043,3547417),(1044,240188780625111979652970348552),(1045,2150158270771006118241827568320546),(1046,3547421),(1047,70126220933327874010955926),(1049,3547423),(1050,123709756727494),(1051,3252517),(1052,1040449725516660871),(1053,815233455969320988),(1054,64986441205766468145496092),(1055,9482747951910898352158),(1057,3449129),(1058,3481897),(1059,3547433),(1060,38388006895667805358915613),(1062,14610298719827390726178),(1063,14499618272979467206722),(1064,14905446625006743552034),(1065,15089914065743839068194),(1066,1153061707843354814),(1068,1603411766451937316),(1071,563003283292266516),(1072,105014636109975),(1073,136904768413877),(1076,1121496924677243028),(1077,563003283292266521),(1079,14942340130748496445506),(1089,80273342496803),(1094,3547457),(1103,14610298737421724516418),(1110,80273342496875),(1111,756685010740740136),(1113,2892119),(1120,1026900988382969956),(1121,109960961769604),(1122,7416419872882147139732),(1123,864771401797632064),(1127,136904768413849),(1128,1134987379439861884),(1130,3416421),(1131,3481957),(1135,1143994578694602878),(1139,963850593599782998),(1140,819735405523927094),(1142,828750302635278469),(1143,1035908187637710950),(1146,3121529),(1147,2629913),(1151,684627416702812184),(1152,1008886589873487968),(1153,3121473),(1154,229256563753020),(1155,2531609),(1158,11806208974137992675345),(1160,3383679),(1161,810728206269186100),(1168,16980582632),(1172,657604719426961424),(1188,1157562005646721078),(1190,1153060607593504968),(1209,1387164214124421140),(1227,711649014467035166),(1246,9445881522747591639188),(1248,1040455222470844551),(1261,1387164214594281513),(1272,1134992872366907445),(1286,1026930674324283433),(1293,1157564758922084416),(1299,125908041670792),(1311,125909182521480),(1323,68915560935102388437680265),(1325,1878056573977665577),(1327,1117012568181407864),(1329,7268841412844082880644),(1331,9150409303414520447096),(1333,8560329705973257527465),(1335,1116972980930379896),(1337,9445804950009323200717),(1339,9445872513899875238061),(1384,4612100385331395133472),(1386,855785096552554646),(1387,7416419867934143488133),(1388,12618009843414641926169),(1389,7121289988699581522068),(1390,1148536116574019782),(1391,3383639),(1392,3383607),(1393,3416445),(1394,14056855883913974382624),(1395,37782658542160897846648864),(1396,1071984270166614182),(1397,631425591623309979134427627668),(1399,16846127252),(1400,8449437547607555735699),(1401,1153061709319864540),(1402,1148536116573626521),(1403,1013428127551529110),(1404,115462211010693),(1405,115462211281029),(1406,138002199650437),(1407,833231906056503320),(1408,1148557009912430812),(1410,120960373399705),(1411,2398355985748044578848),(1413,139654688743550),(1414,9445854489600122683432),(1415,136904768397465),(1418,136904701452472),(1419,106389936675054051826204704),(1420,75564874335441879479607453),(1421,1148536116573626518),(1423,1153061709118496958),(1424,9445881522747994546359),(1426,9408668240539762811030),(1427,1153058407294894249),(1428,9408668240540568117398),(1429,1139538264443338948),(1430,8707894651363880632489),(1431,3514721),(1432,2892097),(1433,2629941),(1434,1040449725517078678),(1435,120960373596361),(1436,1153061709319864508),(1437,999917328266420359),(1438,1148536115969646727),(1439,1148557008301686972),(1440,8412724170455587283040),(1441,1121498015665127448),(1442,140754200109240),(1443,621503028255454755554388623508),(1444,84122639171612),(1445,70729281728435107755532450),(1446,120960038019220),(1447,1153045214430568608),(1448,819739254820618292),(1449,136902688047273),(1450,1153060608197492924),(1451,828761847507370120),(1452,1148549309102653602),(1453,6789226075724801294471),(1454,103366442524819),(1455,9408965508355497320607),(1456,9445602264933595545769),(1457,7933005284632488460420),(1459,14765711508),(1460,869294244422164616),(1463,139654620708951),(1464,1441256888481480736),(1465,139102315061396),(1466,169882935853116),(1467,846777897297813652),(1468,1044947826982305928),(1469,1053947328648847525),(1470,3416373),(1471,1153060607593390268),(1472,1153060606586618013),(1473,154485410668564),(1474,968389382095683719),(1475,112713432014995),(1476,4685734330490177342700902465847428),(1477,8781695141206178586793),(1478,9445881511203122577584),(1479,9408893424920318804130),(1480,2398346974700163596320),(1481,3449209),(1483,8301741982433502462088),(1484,950360688727212182),(1485,1144045712428294318),(1486,563000534983155748),(1487,9224371956933029240979),(1488,1121523314164293758),(1490,703187724824897537175839735820),(1491,101166009729078),(1492,7416460413525734768776),(1494,4612100382582011887636),(1495,17047289911),(1496,37782658519624205663019028),(1498,1711436584387575837),(1499,563003283292323869),(1500,1017935026519163058),(1501,1017933926738911410),(1502,240188780625143531241661005846),(1503,112713432014996),(1504,1153061709319880926),(1505,84628054238689389224984581),(1506,7416311777694326096017),(1508,7416419867933875028113),(1509,208922041360444),(1510,125908175454341),(1511,1044947826982289544),(1512,37782510954696409776357408),(1513,1044961022799585444),(1514,127557107785864),(1515,37782510945687010961489952),(1516,14430011540),(1517,5152311453301138413230828601655444),(1518,1126024165750956215),(1520,89464348029142593159110694),(1521,8633900483645847994530),(1522,1139534965237235890),(1523,2398355985748044546068),(1524,77380034150470326601253037),(1525,1153052362061512877),(1526,633901471222454571343560704204),(1527,833265998501306502),(1528,1153052362061488304),(1529,1148555905367113890),(1531,4612172442924828983328),(1532,67102393593621030745907350),(1533,84628054184646193696653329),(1535,1071986469256953937),(1536,846777897297813668),(1537,70730683680981960566825122),(1538,13423263871),(1539,37782510954694208404054045),(1540,141303955308668),(1541,348491185390200596284495711616602834526342),(1542,9408830389920510238877),(1544,8412562077158187901096),(1545,828761849185280148),(1546,71333560125763489279221905),(1547,118210788769939),(1548,10367507069172064059424),(1549,240188176162202172338382995464),(1550,1121500773102297238),(1551,864776896871931929),(1553,106389051217826615440678937),(1554,12618253041644019048518),(1555,1148548761561579679),(1556,12987512183940916641824),(1558,10330847766002486419478),(1559,1153061709319880894),(1560,14093623317),(1561,14899929238),(1562,136904768299161),(1563,15772074111),(1564,117660630114368),(1565,141304224751742),(1566,66497856775239681491239059),(1567,17047290038),(1568,1044961022799282309),(1569,117659959025718),(1570,11806479192864883712025),(1571,113260906135695),(1572,62870636662092569238446216),(1573,139652339056695),(1574,125908846542981),(1575,8301940165559205372040),(1576,26598581879519061104312340),(1577,137454121574547),(1578,63475173286816934754680979),(1579,7748434239113395355795),(1580,1157562005512503348),(1581,1013420430366113928),(1582,1144019871287582878),(1583,1121523316177813670),(1584,963857191877664901),(1585,1013428127752904902),(1586,118210789040275),(1587,9150553435095270719608),(1590,9408965501208202059959),(1591,900799093062967305),(1594,569517405582540486678446145689),(1595,1121524412534521910),(1596,896317493198864519),(1597,1071984270167023782),(1598,631420148985217471730276384918),(1599,6789154008234084974727),(1600,6789217068524942598277),(1601,9445602264933327036576),(1602,5192876272810673208979631618916509),(1603,9445746396615486808224),(1604,16712032489),(1605,1153045214564835488),(1606,9445746393866908729503),(1607,968375087236669593),(1608,1153045214095073440),(1609,576949881706115761722038304921),(1611,136904701681848),(1612,136904701649080),(1613,633896029395852146904256495776),(1614,8523251547150365376687),(1615,9408708773487305965734),(1616,846777897163235461),(1617,125355601207437),(1618,1153060609606852796),(1619,8560329705971109666951),(1620,115461875736729),(1621,77380661366797577248817318),(1622,118210654806169),(1623,9445804948359787126960),(1624,127008962560166),(1625,633896029395834131955856982176),(1626,9445602261634590810272),(1628,1148524020133961878),(1629,42540468498593689517227840538143899782),(1630,9298023808193663434908),(1631,8449437547608159715461),(1633,828762948898250902),(1634,1148541614467727510),(1635,963870386419851397),(1636,631420148985217473379543826582),(1639,1697892797807820832),(1641,828761849185206425),(1642,101167217795225),(1643,139103322128532),(1644,1044961022799618249),(1645,9335106449725394895010),(1646,1153061708312854707),(1647,1071984270167023814),(1648,115458654150789),(1649,17047683159),(1650,1697892797807722528),(1651,9297978754048064987190),(1652,9445881505702812680354),(1653,1148518522441425049),(1654,633902377769191254640641196191),(1655,136904298799288),(1656,756688860038086696),(1657,9445881513402145570985),(1658,1144014365272825887),(1659,6789217068525546537093),(1660,810733703222796349),(1661,1153061707440685263),(1662,1148544910586355878),(1664,8781695141208057634985),(1665,9408884439714182389929),(1666,77378373727311667630825632),(1669,6936804533563976491141),(1670,1878060425221546020),(1671,1153061709319749822),(1672,633901773084911518939671339176),(1673,10921224683490514436137),(1674,119988322814686348131360772),(1675,106389051208818866430148639),(1677,1333122667527872547),(1678,7932901679850289528979),(1680,7932969247590541836447),(1688,869298094457921700),(1689,77078171589914098054824056),(1690,2515281252579394438835855339831324),(1696,3088741),(1697,7084274891259944075280),(1698,120960373399709),(1702,7674777890300112208007),(1704,9445872513899875115196),(1705,1148536116574019785),(1706,139102315454665),(1707,120960373399685),(1708,9150589481488032718968),(1709,76473708644070288323240056),(1712,62871559003799854209179781),(1718,1603406818918072355),(1720,968383331761438748),(1721,76774722469722402436710526),(1722,208924121587772),(1724,968389382095757447),(1726,968387732626989206),(1729,9150553421901131186296),(1731,32039854998555396720312336),(1736,9445881522747390484639),(1738,968389381894627487),(1742,262462633281657466569179283472),(1745,1040453574143393993),(1751,869298094457921684),(1752,140204713033950),(1754,122060220588191),(1758,1139516820879220900),(1760,140204712902846),(1763,9298127387684947132540),(1767,208915598762076),(1768,1139516820879220884),(1769,1333122667058061320),(1772,1711436584052072507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc02f80bd11d1 0x172c285865b0ae2 0x181c30c82d10b8e 0x28d40ac89b70222) (w 0x16642cf8afb12da 0x2f614a865f0ece 0x36c05e87671245 0x1dcc1da87d90f9a)) (q (w 0x12f205ec0010976 0x18642d980150022 0x5644db81110c0e 0x36e2cf896d146a) (w 0x28ec60484510c4d 0x189a0dbc7cd14a6 0x6e65118a3919ea 0x1f643e681b70ece))) (q (q (w 0xd1c3d986b6836f 0x3fc25f484b89ca 0x20fc1da81b690b7 0x2bea05ec001017a) (w 0x133428641b78b3e 0x21763e68000907f 0x171a436c9030931 0xb42438c4df0ca2)) (q (w 0x30cc2e585ed0992 0x3fc0a280e10b66 0x21ce0db859f06c6 0x6dc4398d7911d1) (w 0x21de4db8a350b3e 0x142a1b0c3610721 0x21dc25d487980be 0x21ee05e8001076a)))) (q (q (q (w 0x16cc26485310979 0x172c3258145107a 0x21c40db81c10b8e 0x3fc41d41c18b3e) (w 0x12fc30385309077 0x2604439483d802e 0x20f243ec01301f6 0x20ec2d98b670992)) (q (w 0x167c43881b70382 0x1d9c46f41c190fa 0x234243ec5cb028a 0x212646388df1092) (w 0x30cc2f685250c3d 0x514070887316ce 0x2124009836301fe 0x7040ca81b70cbe))) (q (q (w 0x14c20e0c59f1af2 0x130c25f824317ca 0x21cc37c879a90ff 0x21fc009836301fe) (w 0x35e443e81c11aaa 0x7062cf81b710e2 0x1e6e2cc806b0a15 0x1ad435883250519)) (q (w 0x10cc1b082e690e7 0x143405283550066 0x43404280c10192 0x25bc6a1859900d6) (w 0x4360048a4d124a 0xd8602f85990a15 0x2f442e81c110f5 0xec03c40bd8976))))) (q (q (q (q (w 0x137c2c185cb0a16 0x167c14a815701b6 0x1f640dc40db836e 0x12ec4c8885d01b6) (w 0x2c40008773076a 0x160c32d40db817a 0x6e62e3850b0bc2 0x25f455b86070029)) (q (w 0x139426f883d0ed6 0x16cc5b384c90372 0x197c0ab883b00f2 0x6dc2cf80b1052a) (w 0x6e43b3819c8867 0x10cc27385cb0076 0x1d620cec59f0cbe 0x14bc33284338d16))) (q (q (w 0x13240dc861f09ca 0xd8c07f85b316ce 0x197c03c88490026 0x19960ca81b70b3e) (w 0xdfc29785eb0865 0x1ce45b3865b0d6e 0x11c28581b90b06 0x139c2e385cb0076)) (q (w 0x55c3ec819d0cca 0x167c05882950cbe 0x1a2a058c7730f9a 0xa4281419d8df2) (w 0x1d9c52941b98a16 0x12ec05880da86ff 0x702058c0bd0002 0xed405888770f9a)))) (q (q (q (w 0x16ca058c0010976 0x1b943bd40bd81fe 0x12ec00080b101b7 0x706685838c8163) (w 0x139c27c80bd097d 0x1dd2219c1b70b3e 0xec28246658dca 0x12ec05886648d17)) (q (w 0x17943c540b18002 0x139c0a785cc9093 0x21de2d384c090bb 0xf1c43dc7e50ef1) (w 0x2c600080b110fb 0x24943cd8361118d 0x43425f479b81f6 0x3ec4dd879b09ce))) (q (q (w 0x7e460f89930dca 0x21f410181ed040a 0x2c600084bb0162 0x1ef207dc72717d9) (w 0x185c579410d8e52 0x29406244bb8e1a 0x108c1c640a58696 0x2c453c479b8222)) (q (w 0x44318a2a90fb 0x443e86e50162 0x2206401800090ff 0x220454c876710fd) (w 0x21f400086e50162 0x2c619a84608003 0x1262230c5d71509 0xa0c072487d8676)))))) (q (q (q (q (q (w 0x171a43fc6e909ca 0x1b3c35848818c92 0x1b44681488f8e42 0x1ac45d086b29123) (w 0x10343c948938f56 0x34c00584be912b 0x16bc2d9860b0bfe 0x171427848978092)) (q (w 0x1e2a44cc0490ad6 0x23ea3d8c7b107ea 0x133c135489b965e 0x1b943f2877c913b) (w 0x76419380ac9143 0xb8424640ad83b6 0x1f3c3bc43278912 0x15cc02080ae8913))) (q (q (w 0x15ce2b584f4891b 0x602451c4e518c9 0x1e82452c06f020e 0x1c1c3d048ab8fbe) (w 0x336c40c8d049163 0x5ea45ecc9b0842 0x1c8422d48bf8282 0x233601e8ca688b7)) (q (w 0x1de246dc7090e95 0xf40be48e38fa2 0x5042e448e58752 0x17ec20a8bd091d7) (w 0x240e3188c0691f3 0x12c19286af051d 0x24963e58c2e923f 0x1de245ec7e11179)))) (q (q (q (w 0x2e642e549278fb2 0x18c26049318282 0x260636f877a92cf 0x17244c9c56b09e5) (w 0x27462d389a58b96 0x2ab665a8469095d 0x2b4e0bd803b0301 0xcc0c084a90725)) (q (w 0x134444e4aed8052 0x2b965728798913b 0x322581cc1304d5 0x98c34e408b8116) (w 0x3743594b098e16 0x18b43354b118d62 0x1a2434e4b1383e6 0x1b1c344869a963b))) (q (q (w 0x2d962cf85ca9647 0x22ba5b5c89d0b6d 0x327a5b6c11301fe 0x2e56144872f19ba) (w 0xeaa5ccc047051d 0x1a245884ba184e2 0xbec2564ba38d8e 0x2eae272850285f7)) (q (w 0x16ba5d9c59f0b5d 0x2dac1c74bc7899e 0x2f7e18d828e96d7 0x1d2a5f2c60d0f51) (w 0x53c5b24bed8b2a 0x104400e849897eb 0x2ff62ca8684803b 0x16c2607c6890eb1))))) (q (q (q (q (w 0x19b2610c5af0062 0xd8c0cf4c2b83f2 0x57a634c393071a 0x8140af4c6b81da) (w 0x31ce39487c098e3 0x16da64ac5950cf9 0x295264dc10f09a2 0x2952653ca61099e)) (q (w 0x13843584cb789a2 0x1a4a665c72d1983 0x1c843dd4ccd8d86 0x33fe2cf8af499a3) (w 0x1f02681c07714a9 0x341e3938d058c86 0x342600a800b096d 0x333625c824d1999))) (q (q (w 0x5ea685c30104cd 0x1dc0be4d198426 0x97c1e183929a3f 0x349626785b29a47) (w 0x1422693c75d14c9 0x10c43d14d2989ca 0x34b63af8a589a57 0x2d4a697c76714e9)) (q (w 0x201c46c4d3787aa 0x17242b585ca9a73 0x34f61088bc49a77 0xe3269fc6e51005) (w 0x1b4c3ba43c7878e 0x16c42a685b29a87 0x26e04d85b09a8f 0x17226a4c4eb15b9)))) (q (q (q (w 0xcf424b4d4b8c9e 0x13943698b789a9f 0x357e36687749abb 0x16da6b1c6c70ee9) (w 0x8643424d658c16 0x171c02485c88433 0x13b627685cc9acf 0x426b4c59f1acd)) (q (w 0x172c2e685670b4a 0xf4023850b16f2 0x35be0a585ce9ad7 0x34ba6bbc7e30ee9) (w 0x1c1c34e4d2f9006 0x35fe02385ca9af7 0x3606383870d09b5 0x361603083cf0589))) (q (q (w 0x16dc3ab879d0719 0xdd26c4c10b1952 0x167c6aa4d8b8816 0x363e0828b729b1b) (w 0x160c2864d938b3e 0x36660318a549b2f 0x199a6cdc7270f81 0x13a42844d9f83da)) (q (w 0x2cee3208b3a9b43 0x16da6d2c1eb0929 0x3826d3c10b099e 0x4d407b83630b4e) (w 0x36a62d185b081ef 0x14d2684c0111a11 0x29a468445358e0e 0x36ae18e87469a13))))))) (q (q (q (q (q (q (w 0x34926d6c13f09d9 0x191433f4db38b46 0x36e63218d089b6f 0x36ee31b863d1a11) (w 0x15242d7874f0f41 0x139435b4dbf8a8a 0x8626e2c6d71b87 0x16946b342198c8e)) (q (w 0x372e07c84b69b93 0xdca6e6c6d50ef5 0x169c59a4dd5881a 0x21cc6b586b49baf) (w 0x372a6b5c6d309ca 0x1a246b54dcb8212 0x1b946978a249ad7 0x34be3ec8664944b))) (q (q (w 0x3226edc10516cd 0x2952046c593011a 0x160c3a44a25944a 0x28940d28a6c9bbb) (w 0x1b6c2678502834b 0x1bb2512c4df0b06 0x7fc24a46ed852a 0x378639387489bbf)) (q (w 0x199a5e6c1091799 0x13cc2e34de38c5a 0x187c29485e11bcb 0x42c5b34de79a8e) (w 0x37ae2678bb29bd3 0x36ec6f6c5a50b91 0x1d4c34d4dbb9a12 0x37c639080a29bdf)))) (q (q (q (w 0x342e34f8d0b0d35 0x16542864df38ea6 0x37de2c0850c9beb 0x37e61e0875f14d9) (w 0x3e40848d99096d 0x36ce07c8db29b33 0x1e82472c13d11c9 0x37ee3bf87070f8e)) (q (w 0x349a6fec7c50ef1 0x36c52a4d278506 0x38063ec87769bff 0x1d7c701cdff14d9) (w 0x29926fcc1a51bf2 0x29b43ae8a550622 0x38160d281410782 0x6942038dcb0b65))) (q (q (w 0x29546fc8a590b3e 0x381e23783aa9bf3 0x1b0c532828313dd 0x16ba704c1a50d7a) (w 0xa0c1d44e0b8c1a 0xa4018817c9c1b 0xf401f89309c1f 0x38463ad8a749263)) (q (w 0x133425b85a7198a 0x6940a08af71b76 0x36ee52a8d2d1bf2 0x69409e88151c21) (w 0x205652a8dbb1a5a 0x13ec6e58e0502f9 0x5042cf85cb080e 0x29742e88a5914aa))))) (q (q (q (q (w 0x20566fc81a5102a 0x37fa6ddc5230cb5 0x69440a8a6d0782 0x296c4798770902b) (w 0x1034702c6c31bff 0x28f45058a6d13de 0xee41d983c1077a 0x1dc2709c815034a)) (q (w 0x1b0c6668d419a82 0x384c40a8e03199b 0x3856373877a9c07 0x69270bc6e914a9) (w 0xcbc2494d279a4e 0x349c1d582bf088e 0x223446a8693048e 0x12e43b888fd11e6))) (q (q (w 0x1d541d44d27834a 0x29942688b8914d6 0x349c70486bd14aa 0x27bc70a8a6d1c2e) (w 0x37e40d289bf1c06 0x2f6a535ce13102a 0xd7c0858c131992 0x26fc51e8a6b1416)) (q (w 0x29ae70981a514d2 0x5ec0bf80611b95 0x301c4ca4cc98456 0x414505871f12e2) (w 0x20540d2810b1b96 0x1c7c681817c8e3f 0x29642cf85c90c42 0x29b46648a5d0ebe)))) (q (q (q (w 0x296238fce131c2a 0x20543af8bd10d4e 0x87c4b885fb03be 0x301e535822b14ba) (w 0x301c0bd8d9902fd 0x29ac709887b14da 0x13ec113807a94d7 0x383c0be817b1262)) (q (w 0x42c6668a0a80f7 0x37e438f89ef00f6 0x167c0d285cb102a 0x2d245bb407b9c26) (w 0x69420684131416 0x1ec52c471f87fa 0x28f443d8a6d0ebe 0x329c7098a6b0e3e))) (q (q (w 0x18e46dc407b9bf2 0x1f2457987bf0a9e 0xc145c7860d0efe 0x29d43e48b3f15e6) (w 0x29a44df860d0eb6 0x1ec5388df9034a 0x34243248d2c8e3f 0x1ef43d085710a9e)) (q (w 0x1f1c3bf8df91a1e 0x2982505c07b14e2 0x1e9c37e87150d1e 0x26540f9849507fa) (w 0x282c2238b8f0902 0x69425c8a69137e 0x23cc46a88fd111a 0x20543b8871f14ba)))))) (q (q (q (q (q (w 0x12e603d8a710efe 0x199c31085c91a59 0x16ac30d897103fe 0x2cbc6fc84b90be2) (w 0x1dc438f8a5d11f6 0x384440a807b14e2 0x16ae0858dd08973 0x336c17382fb1671)) (q (w 0xe9c1d58365064a 0x29d423789250f96 0x12e451e83b90eb6 0x29c40d28a69137e) (w 0xf0449342fb80f6 0x29c40d282fb14da 0x2e2435a407b80f6 0xea453289ef0eaa))) (q (q (w 0x298470486bd0d86 0x29b452a84cf09a2 0x37e40d289bf0ef6 0x329a17dc07b0d76) (w 0xef453689ef0d86 0x69403d82fb0782 0x32dc531407b9bf2 0x37e40d289bf00f6)) (q (w 0xbee3668e0080f7 0x38225cc6df119d 0xeb20c7c5a9031e 0x103424a468f8902) (w 0x205603585048e3f 0x1f4c28f858701f5 0x25c623d8b1881f7 0xd2c1738bf30846)))) (q (q (q (w 0x13bc43b49bf86aa 0x233a43bc5cd0b92 0xd0c5a54a0b8db2 0x15b401f84f4947b) (w 0x99a52ec5030a1a 0x81438b4a618066 0x4400a88fe8e2f 0x42532c95b0016)) (q (w 0x30ba534c5810b16 0xfa41734a6b971e 0x2c663d287a1060a 0x31aa59fc5d10ccd) (w 0x4e405541e183c2 0x10c1dc83ab0082 0x10e2d288808083 0x2cda440c4151769))) (q (q (w 0xb8421e4b498c16 0x1f344f2443d85b2 0x2dde11d8dd49697 0x2f425c4c3b501b5) (w 0x270a603c5fb0826 0x1b944e14b899712 0x329e0a085ca98d7 0x2772649cc9318e9)) (q (w 0x44c67b4cb78eb6 0x2d6e0a78b5a9993 0x220a219c43318c9 0x167c4e18433080e) (w 0x277411c875f138e 0x1d7c4ee44339712 0x6dc4e38ccd9712 0x274a219c9c30866))))) (q (q (q (q (w 0x34263678d038eba 0x220a693c75b13c9 0xa0407f8d2d9992 0x36661d8835f0752) (w 0x36e612e80250585 0xb0c12b8b8f1a4d 0xe8c6dc88830076 0x2e244ee89d70472)) (q (w 0x36e606983b10866 0x36e41d280471a59 0xec41af8d9901a6 0x220c12e82be9b33) (w 0x330c1d28147063a 0xec45ad843304f6 0x51c6964db986be 0x271c1af83b116b6))) (q (q (w 0xd7c6644d2d999a 0x304c1734dcb8762 0x220c2d380e107e6 0x36e46968ad51b96) (w 0x8e466689c716b6 0x36641d8835f13ae 0x2d6e0f2849487e7 0x34b60a0875f138d)) (q (w 0x53c0a381b71105 0x27742ea89c3138e 0xa2463d4d999712 0xe9423f8d2698f7) (w 0x2e244ee835f0512 0x349e5c489dd1a06 0x31ec3a28859139d 0x270c48e87250b32)))) (q (q (q (w 0x235468d832f067a 0x8ec47e88f3108e 0x346e3928c7a90b3 0x270c4e784e51961) (w 0x13944e14cb18d86 0x271c14484330d6e 0xeb46cc87709b73 0x32c442c8db90652)) (q (w 0x2e244ee835f0512 0x26e41f989ad0866 0x349c1d9893f075e 0x1d744ee4859938e) (w 0x333442c89d31712 0x27941c289c690b3 0x273c344875b0ebe 0x270c36089d30d86))) (q (q (w 0x2e244ee83f3135a 0x349e0a083109963 0x211c150804f16ad 0x2e244ee877111fa) (w 0x26b4658823b047a 0x277469683b307e6 0x1a241c24d2d9712 0x372e31b82d09b73)) (q (w 0x27742cc83db1a05 0x165c2864df99712 0x33346fc89c69c03 0x24fc02c89c3123a) (w 0x211c150804f1a5a 0x8ec11e877111fa 0xfcc4d68b8913ba 0x13946814ccd9962)))))))) (q (q (q (q (q (q (q (w 0x2d5a6fcc50b1a5b 0x24fc5abc3b30282 0x165c4e585d71c07 0x10cc5c489dd1bf2) (w 0x220c6968c648b2f 0x27742cb805f00d6 0x101c03c45979712 0x34b61f981b70b3e)) (q (w 0xea444188a3051d 0xecc0a0806f00c6 0x21641f9835f1a5a 0x30cc6e5850890b3) (w 0x272c262858b036e 0x175c6cc80590e0a 0x21646fc8b57127e 0x8e44e78597123a))) (q (q (w 0x10cc5c489dd13ae 0x165e65883f3135a 0x133c5e3866f0a19 0x36644e5859f1866) (w 0x10cc5c489dd0bae 0x2f22cbce030b2e 0x220c2d38c6509f6 0x165c42c805f00d6)) (q (w 0x37dc00545979386 0x168c472888300de 0x22742ff860b1952 0x42c6698c1316d6) (w 0x24fc4e589c30766 0x165c4e385d50ba2 0x2e244ee835f13ae 0xfce66683f30866)))) (q (q (q (w 0x5fa219c05902c5 0x1d5c1c745979262 0x4400a88828cdf 0x1d844da47058016) (w 0x228e2cf8d2490b3 0x27725abc721185d 0x1a2405c4b6b8ec2 0x26d43b38b4a9713)) (q (w 0xf343bc4b4b87e6 0x274c5a58d5e9963 0x2d2e1f989b50ed6 0x1c12666c7cd0eed) (w 0x34b64eb864b0ca2 0x2316115810b1189 0x320a1efc5a307bd 0x2ab465a83f908d2))) (q (q (w 0x26d45a58b6a955b 0x15b427843f387e6 0x2ddc4d84b4b8d66 0x1c9c6ee4b6b87e6) (w 0x224e39088929907 0x1dea65ac3650749 0x2c844f24d99877e 0x372e3a785b49643)) (q (w 0x1a1a6eec72919b5 0x1b344014df78ace 0x27943b489d31bf3 0x380e3af89dd0eca) (w 0x270a449c6cd1125 0x308407e8883080e 0x25943ca85f116ce 0x201c5db89b5121e))))) (q (q (q (q (w 0x27942068b770ece 0x1f8c3e689e11396 0x271c2cf823b0fb2 0x220e1f989b11c06) (w 0x220c5bbcc6b0ee9 0x26e43f28b769107 0x275c38248839106 0x2dde09a8dd68e0b)) (q (w 0x13c03b82a11359 0x216211ec23b047a 0x277470189c70282 0x159c3824c6b9106) (w 0x31ac59a85cd0b4a 0x211c11e850b16f2 0x8f670189c709ca 0x2de64418d0313b9))) (q (q (w 0x27745bc875b1641 0x220c4ee88591106 0x2de66c989649643 0x271c11d83730816) (w 0x375e1f989b11c06 0x363c4b2840b1bbd 0x271c1f989b10b3e 0x166c6464e099c06)) (q (w 0x7ec0f2891d1312 0x26c4205849503be 0x2de470189c707e6 0x2df44438e091396) (w 0x26e470189c71bae 0x185c3d0491d9642 0x193c32487050e1a 0x1c1670189c70efe)))) (q (q (q (w 0x2df419781ff0fdd 0x18741b9874b12ca 0x1e8c3d083fd0a8e 0x1c341f989b10476) (w 0x1ea417c835c8c3b 0x2fc42a385930636 0xef4025891f1816 0x1d442e583a7075a)) (q (w 0x1c3430e874d0e9e 0x26d43208d2d1396 0x279422c84531312 0x380c4e389d70e0a) (w 0x2c844dc891d088e 0x31ac70189c71866 0x1c3c3908a6a8c3b 0x186c3d089d70472))) (q (q (w 0x1d744e98761136a 0x27743ad89e50efe 0x21fc4d647059106 0x380c4e386c31386) (w 0x1ea23f7c88313ba 0x220c65b491d8e1e 0x1c3c5f689c2923f 0x102c0fb8371065e)) (q (w 0x26d46368b8f1372 0x18fc68784470ec2 0x259407689d70472 0x277430e893f0e0a) (w 0x8ec1f989b11106 0x27943bf8e03138e 0xf8c4ee4239923e 0x1fbc4da43e39106)))))) (q (q (q (q (q (w 0x271c6dc89cf0ec2 0x270c48f89e51c06 0x8e44e583e31313 0x3b41bb8b7d11e6) (w 0x220c4ee870512ca 0x24fc11d83f31362 0x220c4ee8d030c3a 0x8a42cd86848473)) (q (w 0x18762cf8cd687c7 0x1d744e986cf1385 0x278411c888313ba 0x270c63583108473) (w 0x380c4e385d7127e 0x270a382c88313ba 0x274c3f789cf1b72 0x1dc43b0875d136a))) (q (q (w 0x220c4ee8e03138e 0x1fbc3828d028fdf 0x2df4479891f13ca 0x8e444189dd16d6) (w 0x18fc5e5867c8fdf 0x26c42068e03138e 0x2dac403890f07e6 0x1fbc4e585950472)) (q (w 0x8e648f89e51386 0x27943de87211a05 0x1fbe44189dd123e 0x220c4ee846f10b1) (w 0x274c1c289c2939f 0x277470189c70eba 0x273c3f7874d1106 0x8e44dc891f13ca)))) (q (q (q (w 0x1b4442589c28473 0x247c4f282390506 0x27746818e03138e 0x220c4ee88591106) (w 0x1d6c3e989e48fdf 0x8e644189dd0472 0x27743ae898913a5 0x1c143b8484b9106)) (q (w 0x8e44e58b7d11e6 0x220c4ee875d13a6 0x349c4e147059096 0x380c4e385d7127e) (w 0x1d844da82391396 0x220c4ee875d13a6 0x274c684823c90b3 0x21643b888fd0eba))) (q (q (w 0x8f644189dd1096 0x35b4310866113c1 0x167c692834716e6 0x24fc0ad80ed12ca) (w 0x272c70189c7047a 0xdcc3ae89d30472 0x8ec382837701c6 0x23ec59788f311aa)) (q (w 0x1dc447e88471ba6 0x220c4ee884b10b2 0x1fbc4d683f31362 0x1ec4a542399386) (w 0x7560ea848c80f7 0x33ea11dc7c716ad 0x167c6a5423d8fa6 0x12362a38dbe87e7))))) (q (q (q (q (w 0x2baa330c6051299 0x4c1ef47058efe 0x1fbe00689d087bf 0x3ea058c1ef0161) (w 0xebc65940fb8a56 0x21663e989bc9097 0x2bb2313c1ff0c4d 0x1f5455648838062)) (q (w 0x14462d18510923f 0x220a287c5250a1d 0x11fc5ca4883878a 0x1b043618aa8927f) (w 0x280403a89349297 0x28040328a6e929b 0x26260698c1692cb 0x1a4a4d6c2571b79))) (q (q (w 0x5429f49b1849a 0x26d60de89f28a7f 0xa824dccc6f129d 0x2f0213bc27700a6) (w 0xd543a547c98f92 0x153c3d449bd8e1e 0x271e1da87789387 0xddc349cd390d25)) (q (w 0x295c03084c09397 0x273e11f8757004e 0x27463af87691571 0x1a1a4e9c77f0eb1) (w 0x1fa42ca860f044a 0x4fc09a88de844b 0x27763618a0493af 0x16c442dc11310b5)))) (q (q (q (w 0x27962d285ce93c3 0x2ab60858b0319a5 0x379a575c22b0301 0x331c15e83f904fe) (w 0x26c10984a50a5e 0x240c08c2102fa 0x10b41af806d000a 0x42c12e83930856)) (q (w 0xf14664875715f6 0x2bb63ad8ac884ff 0x14b425e861f0b69 0x18b454c4b038a42) (w 0x18ac4d54b218c62 0x2a22590cb211336 0x1d8451d4b578eb6 0x273c5814b6b8eb6))) (q (q (w 0xa8a4e7c23f0216 0x1db454a42a38ebe 0x16fa5bcc2a3146e 0x9f415e48b39166) (w 0xf14254877884fb 0x5f40238ba8972b 0x16cc26d84bd00ee 0x206c3ab83631a8e)) (q (w 0xf140858d23071a 0x2e543748a849753 0xf1408582b90302 0x273a5cac27f1752) (w 0x9fc1e282c51b0a 0x273e12f842b085a 0x2fb625282b30301 0xb144e780770a21))))))) (q (q (q (q (q (q (w 0x42c1e28bed04be 0xb9c19287f4939f 0x12a45868ac11817 0x2fb44e782ab0302) (w 0x42c11f825f172a 0x10a414a83c5091e 0x9fc5d4841d085a 0x28f413e82e6961b)) (q (w 0x26c581852f00c2 0x9f6121875706c6 0x10742158b0d071e 0x42c5d48429085a) (w 0x9f251ec27f078a 0x10a4216841d0856 0xf140858393071e 0x1304581427d84fe))) (q (q (w 0x26c2978c0a9607 0x10742548b030b46 0x97c11f827f085a 0x2da415682a704ae) (w 0xaac0be80470302 0xa9e1e2810b04fa 0xe346348cad02a9 0x5f41098047054e)) (q (w 0xf1408582ab0302 0x4fc5bc415584fa 0x12f4030817d054f 0x36bc3ab83630b66) (w 0x9fc1e2810b071a 0x9f411f8a3d0ede 0x1dbc09e82a6855b 0x273c15c817d147a)))) (q (q (q (w 0x42c13e8155055a 0x4cc15142a7878a 0x5f41538b03026a 0x10b421589cf0572) (w 0x9f411f8155055a 0xf14085827f147a 0x246c0fe896282ab 0x79c0f8891884fb)) (q (w 0x174453c427d84fa 0xa9e6fb868084ff 0x21f2156c4110f29 0x2bc428842b98402) (w 0x139441a451181fe 0x2056268881490fb 0x58248cc7530b69 0x199a4e7c12303d6))) (q (q (w 0x1fb229bc66b0a6e 0x8e43fe47ed8472 0x1fce11c87f28ffb 0x21423fdc2390ff5) (w 0x8e442948518472 0x213611c884c90a7 0xb5a3fbc2390fed 0x8e441542d78472)) (q (w 0x27611c809c9057 0x34d251ec2391b39 0x8e40794af18472 0x198e11c866281e7) (w 0x1d2a11cc2391a29 0x3692581c32f0af2 0x357c5004b0d88b2 0x1f643b189fb0eb6))))) (q (q (q (q (w 0x22ba5cac75b1402 0x2e545014ba981fa 0x2e564438b0d081a 0x186c501840d0f29) (w 0x3b42d889690be2 0x167c5ca8ae301c6 0x249a5f6c5d313ea 0x3f4457840707ae)) (q (w 0x25a430d8b731842 0x123c206840b1406 0x167c4f9815706da 0x174c4fa85d71402) (w 0x2e545be8bed06ea 0x2fb63708d98972b 0x20ac454833b0afd 0x1344284433b909e))) (q (q (w 0x213e2f0865a8aff 0x3662454c6c91711 0xefc6e64b898dd6 0x2a3412689f51817) (w 0x2d9c5158a8f1746 0x222c59786670be2 0x7cc58380e3092a 0x18c422c87ad0e36)) (q (w 0x305e3b387630eca 0x2a12635cb671529 0x17c46354c6d9152 0x12544458b2f0cce) (w 0x11640f980e3182e 0x305e3ad87650c62 0x2f9a635cae90751 0x305e22c81f3182e)))) (q (q (q (w 0x31be500824d160d 0x2abc3a986b90506 0x50427288a9166a 0x2ae451b8a85152a) (w 0x25746e284609967 0x2abc63782831966 0x2a5455c8a3718da 0x17c45688a3898db)) (q (w 0x3b44b685b116e6 0xf545f3894701c6 0x2c443a98d990ef6 0x2d4c53f4c6f8daa) (w 0x31b46378a31077e 0x1d8c3ad8767182e 0x18c43d6871b0eca 0x29fa5a9c45903e6))) (q (q (w 0x2a3c1268aa91146 0xe8435b4c6f93f6 0x27d2659c31109ca 0x2c5265bca8d049a) (w 0x250a659c6d31966 0x93453e4b95972a 0x5047074b95972a 0x32cc26d8b950782)) (q (w 0x2e8c2cf85b31a8e 0x27ac1268a2e972b 0x31bc5d18cb7172a 0x2d4c5f38b0701c6) (w 0x1d6c3b38c1718da 0x1eb438d87650ec6 0x1c6e0f9863108b2 0x1c6c48a888d0929)))))) (q (q (q (q (q (w 0x1d1238dc1f308b2 0x240248ac30105ee 0x2a8400a800b0022 0x1264224809c96a7) (w 0x7fc4084b95892a 0x2e8e11184b09023 0x305e2d381470b91 0x24924e1c54d1385)) (q (w 0x151c28249259bba 0x351c610802518db 0x1d443d04c6f8992 0x7a40fa8962998f) (w 0x1d6c3ae8abc9993 0x300e1208c0299af 0xe9a661c3b31985 0x33ee3ab81410772))) (q (q (w 0x10ea681c1411865 0x1ad2684c2d905c2 0x227a68ac28509de 0x2f8a691c6290c46) (w 0xefc1d583a704f6 0x41c1d98cbe97c7 0x349e5c787c2997f 0x34b626881090b6d)) (q (w 0x13442db80250a09 0x1d343aa83fa9a6b 0x127c24e87789a97 0x1bdc2ca8740893b) (w 0x11bc5644d6d8dea 0xd1c5414d85946a 0x14ac237846d0cb6 0x1d8451a4d9d8a5e)))) (q (q (q (w 0x1d7c0668d9d1b4b 0x1494295849d1582 0x1b3c6b6449d8a5e 0x127624f849d1506) (w 0x2a4a24fc6c50d65 0x13bc6b745258ebe 0x14be0a083a88a57 0x35b60bf80d30301)) (q (w 0x36126b7c75d156d 0x127455b876b0ec6 0x7a60f48160893b 0x1ef26c2c60d15e5) (w 0x1d745604d9d8fa2 0x1bdc24e8d9d1b5f 0x1d8c564449d8df6 0x2e641d3449d893a))) (q (q (w 0x2e641d24d9d874a 0x6025ccc35f0a32 0x23140aa4db98212 0x12746a18ab6918b) (w 0x1b4c5888aa10fce 0x2adc37c86f71506 0x2e42924dbf893a 0x36fc56086f90173)) (q (w 0x2a0c37b849d156e 0x371636b8a829b7f 0x2adc6e9c6cf1505 0x2a0a24ecdbf093a) (w 0x298434d40b98172 0x11c1464a618d3a 0x31fe0238c7e9b7f 0x5f245fc3b9117d))))) (q (q (q (q (w 0x1d026ebc13501f2 0x2c4455087e30b36 0x377637c86f50dee 0x2bb26f3c14102fd) (w 0x1bdc05c4df78fa6 0xd746ee8ac10df2 0x2e624e82e305ba 0xc601880d5097d)) (q (w 0x2ab26eec75f1581 0x2e2556c35f0766 0x33943b840b99ba6 0x1bd437d87a099cb) (w 0x1be437b8d008df7 0x2c445608da51a03 0x1be437b8aa11ba6 0xabc64c4e038172))) (q (q (w 0x1d8456086d50d66 0x380c05c86f90dee 0x32662cf8e0a855f 0x1834701c59f1841) (w 0x28d46e28d009c13 0x35bc05cc0b9055e 0xabc4018ac0855f 0xffc2048852946b)) (q (w 0x124e59984929a03 0x30da599c7e31541 0x2b0451a8ac91b32 0x1d8c55b4a35855e) (w 0x2a0a6e2c0b9186f 0x20aa705c7410b32 0x1f347054e0f8822 0x371456482af1582)))) (q (q (q (w 0x1bdc16e8a3506ba 0xabe24e86f505c6 0x36ba16ec205092d 0xabc05c8ab71912) (w 0xabe0a083aa8173 0x35fa171c6e91505 0x12c279449d8096 0x1bd437b8742946b)) (q (w 0x2c4461b4d7f8172 0x1bdc4018ac90df2 0x2cce6448d7f1666 0x187a61bc4db0b5d) (w 0x32262d785b3020a 0x1d0a6bfc04509e5 0x1bd437b87d51ba6 0xb8c3a14dc58172))) (q (q (w 0x36be5998dae85c7 0x37166e28dd3956e 0x382e55085951505 0x2ccc5608dc515d9) (w 0xebc5cc4a4d949a 0x183c320867e9733 0x38463fd809c9b8b 0x36bc55b83850a49)) (q (w 0x123c37c865f0fd6 0x2a0c5998ac10f1a 0xd9c0a18c568a4b 0x37dc55046f98b46) (w 0x2ccc5608a4d0a4a 0x2a842cd89328a4b 0x374a3f5c2050402 0x1bdc3a18a830d9e))))))))) (q (q (q (q (q (q (q (q (w 0x382a55bc0b90dea 0x315e5998ac10bae 0x2bb2292c525156d 0x14945628ab78f8e) (w 0x2bc2576cb331582 0xbcc22b836f0336 0x58c15280bb07c2 0x211c40b8499092e)) (q (w 0x1dc447e888d104e 0xcf45998ac10dde 0x2ec6c28ac88177 0x16542cd89331372) (w 0x1aec4ff8525158a 0x29343f585790e86 0x1bdc576874718ae 0x2ee4ad80b90dea))) (q (q (w 0x2cbc33685f10df5 0x2ec550877111f6 0x1aec2bc87eb18ae 0x1bdc57687430e8e) (w 0x256c52680b90dea 0x14945628b331582 0x2ccc55b8ac08177 0x149405d82e3158a)) (q (w 0x2e605c86f50dee 0x2ee42682750fe5 0x66e08e81270ff9 0x308a13ac2050e3d) (w 0x113442842e38bf6 0x43c62642f388ae 0x13fc27d86a286df 0x13fe5998ddc87c3)))) (q (q (q (w 0x1dc2292c5f7101d 0x4240be46ef999e 0x2a0c1888d6e8deb 0x13fc54980b90282) (w 0x2b046d28b331582 0x15ec41540b99666 0xd9c62a40b18162 0x1bde1038d4e89ff)) (q (w 0x1e4a37dc04503b1 0x102c1bc471f8e02 0x10bc67447eb849a 0x104438f41998332) (w 0x203e2ca85028e3f 0x1b3c28148178d9e 0x256e03188d09267 0x381a4ffc3b30751))) (q (q (w 0x11bc1d34a4d8772 0xa2c35a4a838772 0x11ac12082e69527 0x2e41d383a908ca) (w 0x257c1d98a389543 0x27fe1af89fe956f 0x2132560c6cf01c9 0x1e4456143338666)) (q (w 0x1c8466f47918de2 0x8845a74ac58d8a 0x5ee1dc817a9593 0x1a8a199c3390665) (w 0xdca19cc7070db6 0x11544264405880a 0xf141c94aed8896 0x90c12083a495e3))))) (q (q (q (q (w 0x1a24390849e9667 0x308e23787be893f 0x2342626c3b9193d 0x1b1434d4c55827a) (w 0x1c5638a826698af 0x11a262bc68918ad 0x2e417344698172 0x1fd605c87f485cf)) (q (w 0x108a213c0b9084d 0x2e41fc44238172 0x107e05c841e87f3 0x212a642c0b91909) (w 0x2e45bd484b8172 0x2e3e05c8b8e96f7 0x1092667c0b919b5 0x2e467644258172))) (q (q (w 0x2f6e05c8bda99b7 0x2a63ec0b918f9 0x2e4008400b8172 0x5605c80148023) (w 0x46a2efc0b90bbd 0x2e42af411b8172 0x1e6e05c879a8abf 0x225a40cc0b91031)) (q (w 0x2e448f48978172 0x116e05c845a923f 0xb4245ec0b91179 0x2e458c42d18172) (w 0x29ae05c8a6a9633 0x26fa676c0b91ad5 0x2e453449bf8172 0x14fe05c853e94d3)))) (q (q (q (w 0x349a5f1c0b917c5 0x2e46014d278172 0x2e605c89249807 0x244a425c7e91095) (w 0x313447449258016 0x2c00a88e8989b 0x35be00a88d09ad7 0x2c00a801111dd)) (q (w 0x369636b85029b0b 0x249600a80111249 0x96c6d7c70b0d39 0x9046264dd38dba) (w 0x4c1218009001e 0x2c00a88ae989b 0x37de1ab84b49bbb 0x1e62241c48318e5))) (q (q (w 0x446b74e07881a 0x10244284d6f8016 0x104c4b44e0b87fe 0x90c11f838e9c27) (w 0xd141a782e69c2f 0xb9a70cc6e90582 0x1eea23bc47d08ee 0x13d42b58e1b8ada)) (q (w 0x2dc61978b709c3b 0x387e2ca86e90e91 0x1d0a62acc551471 0x38863688721069e) (w 0x35aa6eec0111bb9 0x11941734d6b8022 0x38361af8e0c88cb 0xd5c3748a5d1c3d)))))) (q (q (q (q (q (w 0x119623584649c3f 0x37dc6428343083d 0x5240a18a6e990b 0x2d2e5a586b49bef) (w 0x2e3a711c47f1631 0x38961d282bd05f2 0x389e2c584cd0a09 0xd7c6098aa117b5)) (q (w 0x38ae39286b29c53 0x25c61738bf312e1 0x190c31c861314bd 0x38b62cd86868c27) (w 0x1d1a717c64514bd 0x193452f4e318e56 0x1c1c36e869c9c67 0x4c609888e89c6b))) (q (q (w 0x234271bc7e30ef9 0xe4a71cc06d00c2 0x1bea081c1030846 0x189466d46fb8092) (w 0x1f2639687c88c4b 0x336e38484cb0d45 0x38ee31c864314bd 0x38aa719c6551c65)) (q (w 0x13d2601c2e71806 0x38f6284850d0aca 0x1b8c13084d30d45 0x2f8e23b8be29c7f) (w 0x1262098c1370261 0x57a09bc66d1662 0x31e425f4b31920e 0x390e2b785049c83)))) (q (q (q (w 0xeb223dc47b17f1 0x1644343447d88fa 0x39162c6874a97f3 0x6ea723c1eb02bd) (w 0x38ac1734e49831a 0x11dc1d6875506ca 0x392e1df87789c57 0x343a723c1231c8d)) (q (w 0x39363bf87bd0ae2 0x10ca5fdc20317f5 0x1c8c35b4e4f8406 0x394e38784689ca3) (w 0x1c5634d87150d3d 0x1c8411d8e530e85 0x18c5374e5388b6 0x134c132869e9cab))) (q (q (w 0x395e02386b489a7 0x132c29f85830e95 0x1a7434d87811032 0x27dc3618a9a9cb3) (w 0x14d43a68e589cb7 0x2aca72cc707194a 0x1b0c4f449dd93ba 0x1b3c72949e9942a)) (q (w 0x397623283a49ca7 0x396272fc02f04d9 0x26b42324e598db6 0x2c00888c2935b) (w 0x241c1bc4e61802a 0x14d629a88189cc7 0x3882728c4e11ca1 0x132c3894e218e1e))))) (q (q (q (q (w 0x1c84391871c8e27 0x399e38782e69ccb 0x1d0a14bc6cd052d 0x3122734c70f05f2) (w 0x1bc72a4c498696 0x33063918cc09cab 0x109c21c872914d5 0x39ae35f86908873)) (q (w 0x3642395c72b0e81 0x18243d34e339c66 0x1dac55e4e6d8f02 0x2c72738ca3b1cdf) (w 0xf043bc4e738d8a 0xf0409c817e9ceb 0x193432a8e609cef 0x39ee02981609cf3))) (q (q (w 0x31ea73ec28908f9 0x19244f24e7f8e5e 0x32fe1af8cbe93cb 0x4c2706c3b11c19) (w 0x1b6c66d41318272 0x39463678e5099b7 0x23124d8c6bf1361 0x83c6e248c5878a)) (q (w 0x33063678cc09b8b 0x32124b8c42312e1 0x1f1c21c4c85876e 0x2f6e70b8bda8873) (w 0x6663ea84750331 0x1e943d487831ccd 0x97c71a4427884e 0xf541df89469c6b)))) (q (q (q (w 0x37de0428df69ccf 0x38ba740c7510759 0x120c2134e2f8c76 0x2cae36d8b2a8907) (w 0x2a741c0630a15 0x2ce2742c58b0b02 0x7dc0af4d519aa2 0x19e03381789d0f)) (q (w 0x27ca744c7d91abd 0x2e3c11d4e8b941a 0x39a43d14097812e 0x8ec3908b8f0e1e) (w 0x36da3d1c77f0f8e 0x38845c74db78b02 0x2242710c7c70476 0x285a448ce21048a))) (q (q (w 0x2a7250aca150d7a 0x52446f4b419682 0x255435e89569c43 0x3a3635e897a9cd3) (w 0x29f4747c6bd14fd 0x91414d89e69d23 0x2c261429b8482 0x1dd2749c011002a)) (q (w 0x277a74acacd1812 0x3a5274bc6cf1242 0x1b3c74b87a30eca 0x1e8c34c4e958f1a) (w 0x3a5e5be89728d33 0x271474a82970d31 0xf5c17d46999d2a 0xbee2478699146e))))))) (q (q (q (q (q (q (w 0x1a6608e8b3106ed 0x3a5630286171bb9 0x3a6607e85a316e5 0x28a274dc6d31241) (w 0x29043ee87770776 0x1f762378e4c8eef 0xbec74d86cd0eed 0x2a147298ce28eef)) (q (w 0xbc2db4e5393be 0x3a7626c8c411d37 0xbec52787e11ca5 0x15840b142fb8eee) (w 0x1dfc53b8af28ac3 0xffe1ff809c8eef 0x29de12182410751 0x6fa17dc75f05f5))) (q (q (w 0x2f4a579c085021e 0x61a729c6890d92 0x2244671418785ae 0x297a16bc2fb1816) (w 0xb9a74fc6050c2e 0x1b543ba4ea1863a 0xbec16b8a370fb2 0x1e046aa8a5e85af)) (q (w 0x11645f342fb8e9e 0x16ec0ae46d583d6 0x1a241308c408b77 0x100420788509d47) (w 0x35543a788aa90a3 0x1d7c16b4ea58e1a 0x3a9e07e891285af 0x30f216bc76d05ad)))) (q (q (q (w 0x3f45374c3d81fa 0xde417584989d53 0x201c4b942eb8812 0x4400a84bc8813) (w 0x3aae26c84d50a62 0x39ea756c2050ddd 0x7b44c74eaf824e 0x168429884be9d63)) (q (w 0x13a426884c90b46 0x142c28685b109c2 0x9042604eb38da6 0x1d4c2d186b5119a) (w 0x16c42db802909f6 0x272759c6d31d66 0x3ad624c8495089a 0x2e0275bc75f1545))) (q (q (w 0x1db451b4eb98872 0x147c29186589d77 0x181430b89248cb3 0x3afe3af895c9d7b) (w 0x3b0607c81091201 0x42761c09f0181 0x3982762c5450ad2 0x1a1c15386610b22)) (q (w 0xa9e3ef860d169e 0x952763c24d0d21 0xd9c1d6425590a6 0x124e24989da9d93) (w 0x133c36d8def1a49 0x16842d74def8e0e 0x1d744ea4ecb8c0a 0x3b3e3ab83a49d9b))))) (q (q (q (q (w 0x12b274bce97103d 0x2e2768c3570786 0x274a05cc43108d2 0x1da44774ed386ca) (w 0x1c3c17c87469dab 0x288c205896c9daf 0x3b6e2b38ed69db3 0x3b7616c82db0909)) (q (w 0x1d642da80d706d5 0x16d60768c5086d7 0x3b40fc8b3112e5 0xc361868a3c9663) (w 0x31c251ece6302c5 0x31c620580ed1706 0xde2731c6d91005 0x15c43a34d399a72))) (q (q (w 0x333c40c8e309dbf 0x3b6c5e044218842 0x3342535c72714d6 0x42c56d4e318c72) (w 0x3b6e0948c5095b7 0x3b86302861716a5 0x90c21683c30715 0x34c08a4ee3847e)) (q (w 0x3b9e2c5867c9dcb 0x1302774c3bb0ef1 0xedc4094eeb8a62 0x1f2632187c89027) (w 0x2e5204ec86f0139 0xcc424b485190a2 0x2146428844f092f 0x378a5cac6fd1cd5)))) (q (q (q (w 0x115c24b4de383e6 0x125e2678a8888af 0x2a9a735c34b05cd 0x38c1bc4eed8eca) (w 0x3bc6039850c9ddf 0x66a40dc81b1365 0x15c5e1419b80ae 0x103c19b84989787)) (q (w 0x188c2fa8b3e9de7 0x2b1c11d8ab48beb 0x226e44d8770967f 0x1ff277ac10911bd) (w 0x120a3fec0ef01ce 0x133c28344838f8e 0x1f847684ef78dc6 0x2f4a4d6c42d135a))) (q (q (w 0x50c7104ef98dc6 0x19b458184988287 0x37ec65285f107fa 0x22343e3877f0e0e) (w 0x2c0e47d8b2f11fa 0x1302710c7651475 0x91477c4efb8016 0x18347524ef9847e)) (q (w 0x3bf60848df29d4b 0x140a606c5a11819 0xeb277fc50d007e 0x102c5ad41498292) (w 0x3c0608988fe96b7 0x3c0e2c1858d0015 0x1432782c0ef0ff5 0xa2c0a44f07856a)))))) (q (q (q (q (q (w 0x1f643f08a4e8293 0x3c2e3af8a849e13 0x3c2a786c76914fd 0x2a42785cf0d1d12) (w 0x2b1c55a8a8110fe 0x1d6c36189fd1466 0x3c363b0875f0eba 0xb9a787c1411669)) (q (w 0x1e1c18586b117d2 0x116c3de874d0f0a 0x2fa623787d50e42 0x1062788c9d90d76) (w 0x35d46e7824d0bf6 0x23cc46a8ae30d22 0x2aac4fe8a9f0ee2 0x1f0436286d10c7e))) (q (q (w 0x2cfc3908be91586 0x123c2378f110faa 0xb3416a89d90de2 0x2ad45638a331522) (w 0x2864165897e85ab 0x1e4444a84130be2 0x1bc459f8ac31aea 0x300220cca4b1522)) (q (w 0x2b0c44a8a1904c6 0x1b1424f8b03073a 0xff44ec8b8f0de2 0x12044d181f3092a) (w 0xe7622388fd111a 0x189c1d9810312fd 0x25c0008ac312b2 0xb344ec8a1904a2)))) (q (q (q (w 0x22444fe4103848e 0x40c44a824d1586 0x2aac1a086910046 0x1064223847f073a) (w 0x235455a8ac70de2 0x8e525877111e6 0x40e39088a91501 0x9460818f0d1555)) (q (w 0x8e3b888f50045 0x33443a683851501 0x2b1c31f8ab50fa6 0x2a440118a9f059b) (w 0x24fc1fc84ac8683 0x11bc1d787d508b6 0x28cc5638ab513b2 0x2b0a1a0ca330682))) (q (q (w 0x23cc57188951c12 0x292c0118a9f0ee2 0x51c0a788ad0de2 0x107c25640239522) (w 0xa241d0897f070b 0x27f454f8cab1662 0x1b4431f85c51556 0x116c5f487c10d8a)) (q (w 0x8c23787d50e42 0x9444ec83411432 0x256408b8ac7156a 0x8e5488a330282) (w 0x2b0c1a0c61b16cd 0x78444a80e312fe 0x23cc4138ae302be 0x7ac378877111fa))))) (q (q (q (q (w 0xec4712839283c3 0x22461af828304ba 0x22444fe81030001 0x57c0b080e3009e) (w 0x2a7c3b888fd104e 0x7ac0f08a19059a 0x20dc43a82d51496 0x268c4ac88ad0046)) (q (w 0x5340a08147029e 0x2ad412889d9022e 0x8e5198a91158e 0x42f88de912b1) (w 0x106404b839d0f22 0x2a7c3b888f315c6 0x383452589fd059a 0x2b1c55a89d91972))) (q (q (w 0x3b1c55540979522 0x23545718419073a 0xb3454f877111e6 0x2b1c55a86f11496) (w 0x35040d141039522 0x2fa43628aab049a 0x2b1c55a89d90206 0x33f41d641039466)) (q (w 0x78651989fd0506 0x1b5c41787b90d6d 0xa0c0f08a8109ca 0x25c50c810313fa) (w 0x2a4451982510046 0x2b1a011cab5158e 0x8c55f8ab51bf2 0x4400a883c8047)))) (q (q (q (w 0x351c32485cb0016 0x30cc1f9859f0b62 0x238a04bc0e301da 0x18fc1a341038776) (w 0x7862eb8a9f1502 0x7844ac8f0f1501 0x1ecc6a141e18b3e 0x2afc54083471966)) (q (w 0x28cc55a802303c2 0x2252011cac71522 0x9340d188d71216 0x1ed442e41e18de2) (w 0x27fc6618c1d051e 0x40c52581e11432 0x2e244fe86bf0ef2 0x50435284b91556))) (q (q (w 0x40e1e08dfd1586 0x2a02128ca350755 0x1bc37a41038206 0xb563ae8abe859b) (w 0x1de21cec75d0045 0xe7455f8ac70f9a 0x2c00a88ac873b 0x25c20444198022)) (q (w 0x274c0d1839b11b2 0x27f4555819d049a 0x25e1da8a19077e 0x2b0a0d1c6df1501) (w 0x68c555809703c2 0x1f342cf87750d76 0xeec4fe8a191496 0xe7416a83bf076a)))))))) (q (q (q (q (q (q (q (w 0x28cc5488ac70d4a 0x171a04bc9590046 0x40c55f41a38b3e 0x2b1c01180970eba) (w 0x2afa011ca911466 0x137c0d140978eb6 0x337a081ca911502 0x17fc2af42d58e46)) (q (w 0x308426884d709b2 0x68c6b48897115a 0xe6e4ec859f1866 0xe6a1cec7e71dd1) (w 0x40c5198a91182e 0x10646c68a808207 0x292c0f08aaa8737 0x3aac35d8a1913fa))) (q (q (w 0x1dd44e38e4b1dd2 0xe6c561859f0b5e 0x78620c87e30c16 0x25a1cdc1b90979) (w 0x40c31e863703c2 0x25e5198a910046 0x40e0a3814f1159 0x30820f0c75b0045)) (q (w 0x5340818571109e 0x167c1a383111966 0x2afc5408763156a 0x8c3d5809703c2) (w 0xe12011ca331522 0x13d204bc27b06ae 0x14a42f0852d182e 0x143430f803f004a)))) (q (q (q (w 0x1cf469285af0a06 0x336c35182450ea6 0x40e2678e5317a6 0x168434d87090c3d) (w 0x133c69285b70ea6 0x1634398891483c3 0x2b21c2c2d90a3e 0x1cc448a8599046e)) (q (w 0xe1430f85290bc2 0x2c8c14783ad18ba 0x3542d782d90e16 0x99c006836701a6) (w 0x40c01781151be6 0x133c3e6877b07ae 0x303c27a40ad83c2 0x14a42f085e51866))) (q (q (w 0x34c06b85af0c3e 0x1c401f84bf0b46 0x1cf438485030a1a 0x3be43f181e1099e) (w 0x13d42f085c881ab 0x14342b2858d002a 0xad400680d30a12 0x1dec69b85af022a)) (q (w 0x1a6c351875304be 0x133c06a8e3f1646 0x3b6206ac7e303c2 0x40e1bc89f106fe) (w 0xdea11bc7671685 0x19a446988070206 0x2a9a081cb2104fa 0xeee516837b8ece))))) (q (q (q (q (w 0x16642f084870206 0x187c27380450af2 0xe1426185090a1a 0x5cc0ba816905b2) (w 0x99c0ab83c101f2 0x16bc1c485f1015a 0x1d4c123802f0ef6 0x1f34591869b0d46)) (q (w 0x78407184cf0fca 0x1c6a022c0d50fc6 0x294460489a913e2 0x17ec28d8c58815b) (w 0x28245a1841303fe 0x3561e6815707a6 0x287c06a87e31425 0x2ea06ac3cd12d6))) (q (q (w 0x4ac1cb40bb84e6 0xf9c46e80bb0fda 0x1e542a081970e06 0x2b8407480f1112a) (w 0x9241268b5b110a 0x2f9c6ba81e5160e 0x2d6c4438ae303ca 0x40e3f18aa48177)) (q (w 0x4ae3f187cd06f5 0x65e2db8efd0b5d 0xf0409587e31459 0x264438d89488257) (w 0x114405d41e193e2 0x17ec28d89ab140a 0x1c6c4c340bb83fe 0x1f3405680bb12c6)))) (q (q (q (w 0xf4c0ab807b03c2 0x3544f883c107aa 0x150c04040ad8256 0x2ee1af83a88103) (w 0x17242e5865109e5 0x78620e881881ab 0x180433e85950cc1 0x90c122875883cb)) (q (w 0x9ce02583ac8493 0x1ea20f2c63703c9 0x308a1bdc70f0862 0x1d7c4e443978c72) (w 0x102626f85c687cf 0x102220cc56d0e8d 0x6e426044098c7a 0x137c204885d182e))) (q (q (w 0x7a2218c63d0b02 0xb4440b41e980b2 0x540058d85097a 0x140a844878022) (w 0x172c2f4865a8a87 0x181c606455f8b9a 0x133c37186a28c03 0x1cb427586b08de3)) (q (w 0x53c0a384bc8deb 0x58400d815e8f23 0x16cc2f1861e8037 0x12c24f47e78b6e) (w 0x1d5c6a347ed958a 0x7f60fe88f8905f 0x38219ac3351b0d 0x20f62d38367028e)))))) (q (q (q (q (q (w 0x23a242ec4cf1185 0x102c38d48758ec2 0x2fcc1f586a8910b 0x12cc25782f905ce) (w 0x1c6a1f5c46f127e 0x1b9c6cc46a9881a 0x225e3f28ee89123 0xdd2454c2011219)) (q (w 0x91435a48dd881a 0x238e4e484e50482 0x23d632786491249 0x2ddc281849d0735) (w 0x1d7c508439b89ca 0x25263f18d5e927f 0x122a4acc6d91a15 0xf045998a770262))) (q (q (w 0x3c004801311d2 0x279c3b382e505be 0xb7e33288c28263 0x2400781310f9a) (w 0x4c64a089df0026 0x914120800f1695 0x2400988c292ff 0x1d7c47149a3801e)) (q (w 0x1d744d189d50d9e 0x264c2e541318262 0x264e2cf81411a06 0x268e3bf87c71949) (w 0x91411f86db17a5 0xfc61f88880848b 0x68a440c6e51185 0x13cc2e749d389e6)))) (q (q (q (w 0x1efc3e0874f0e4e 0x27fe2b284f293b3 0x2282519c60b190d 0x250409889c507a6) (w 0x31343ad89e69143 0x228453789410262 0x1dac00780130012 0x26cc1e28cd49143)) (q (w 0x26cc216881a9497 0x23a40e5898a9037 0x90c009845308b2 0x111c120800f0012) (w 0x262e1dc8c8e8397 0x2a7e4d9883b0721 0x30ca555c60f0b6d 0x86c6464ab58c7e))) (q (q (w 0x270c0d7868695c3 0x10342098a9e9387 0x8fc007824307fa 0x18dc2ff86808487) (w 0x14a431b89d28d03 0x2a7e0a6868e93a7 0x14c2219c2010865 0x16ba581c60b0bfe)) (q (w 0x18f46b34b318c1e 0x2d2e31b8d66967f 0xfa416c84730881 0x307608485b2981b) (w 0x359c09a8bcd0985 0x327a5e6c7530b92 0xd7c1d78cb9008e 0x4cc09e88e6989b))))) (q (q (q (q (w 0x321e085838c98bb 0x1e5e4438ae30f2d 0x1dea486c2071219 0x323e1e68c8d9616) (w 0x2882652c6d90ef5 0xf2c70a4c8f991e 0x2c9e5938a889957 0x2f8e4f3814317c5)) (q (w 0x32ae5668cab1441 0xb52437c62910dd 0x228c54442d589d6 0x25843b68a990002) (w 0x28ec1c48a05191e 0x28ea647ca21076a 0x30246a14cc38eda 0x323c6464cd58f1a))) (q (q (w 0x35da647cacd1956 0x323c5538cab9616 0x1a5c1364c8f959a 0x133c13646978066) (w 0x3ba46a18e7099bf 0x20267eca530fca 0x114405826d0032 0x1bf419883e50fee)) (q (w 0x126477984950f1a 0x1dcc6048e071152 0xdb456380db0cca 0x243c5be8887140a) (w 0x20140d581a7100e 0x102c123837910ce 0x3b46558aa7040a 0x50a00cc961130e)))) (q (q (q (w 0x82c05381dd1ac2 0x378c33389ab0c42 0x9b2022c2050ba6 0x2a6426f8a25102a) (w 0x16643bd83d7008a 0x12642238939065e 0x221c46582751152 0x1c7420686e5120a)) (q (w 0x186c3038619159e 0x33f424782050032 0x2a9c4b08a0506da 0x2b3454485f11956) (w 0x16bc6108cde8033 0x1b7c72f85b6808b 0xcc74d40818d2e 0x7762678df28287))) (q (q (w 0x50c13680450102 0x2b341b680191512 0xdcc48381608033 0x1c2434d40458252) (w 0x7760ee8d248103 0x2c1a34bc64b1bd9 0x125c591480b881a 0x99c180876b157a)) (q (w 0xf0451d836d04da 0x3c0c2864497991a 0x16843b98a89120f 0x1dd23b9c1090b66) (w 0x9c01987731616 0x2b3400c8c8d092e 0x125e67a880a8033 0x2b343b9c6e71869))))))) (q (q (q (q (q (q (w 0x1b9c3ba4b0b8032 0x2c9e1e88b269957 0x2b3400c8a1b1955 0x337e10284449437) (w 0x1a5a222c4451955 0x302c51d4cfd828a 0x2a643b48abd0eda 0x5140a588de9817)) (q (w 0x52c59a8a888297 0xbc2d94d0b8b3e 0x19aa6a0c59f0066 0x172c3108b9b17fe) (w 0x342c16c83011866 0x167c6a0826f0296 0xcbc373836d1816 0x30cc325871c97ff))) (q (q (w 0x9bc0a58d0b070a 0x2a242cf8d4110e2 0x12645ff85d31532 0x221c60486e7081a) (w 0xdb44338b7d165e 0x11144b08cab19be 0x323c00c8b0b1436 0x37545674445959a)) (q (w 0x32ac22282471876 0x2b3464780191436 0x286e0a58c4a888b 0x351c2f086510e39) (w 0x2ffe2cf8b671866 0x4542868b230fdd 0x16bc30c85470aa6 0x1944325871d1d56)))) (q (q (q (w 0x1dec6198bff056a 0x286c3b68a990b3e 0x28ec3708b0b06da 0x1114130825b17c6) (w 0x11165668c8f0032 0x30ec3bc82b70ee9 0x2c9a15bc019159a 0x224424b46e18fca)) (q (w 0x26ac4b081eb048e 0xadc56786e114a6 0x11145858019159a 0xd941734019991e) (w 0x1d7c54c42b79542 0x125e6188378888b 0x237a370cb3519ad 0x335c203831101a6))) (q (q (w 0x167c451802f16d6 0x286e41c8cd68fdf 0x1fbe00c87ef1511 0x35ca550c607130d) (w 0x395c4394b0b828e 0x1864303800a90e7 0x2c9e2728a889647 0x199c49c81df017d)) (q (w 0x23ec4138b2f17f6 0x7542f8877111fa 0x167c2e381430c42 0x2c9c01385d7022e) (w 0x9b413482d905ee 0x328c50285b90002 0x5045b540bf93ba 0x318a05fc0bf12c2))))) (q (q (q (q (w 0x17fc005426989d6 0x2a2217bc1430c16 0x2c9e2cf89dd9692 0x1c7443e85ff186d) (w 0x2a9c13482f7164e 0x2fe66b859f017e 0x44b08aad16d5 0x1fbc50285b904da)) (q (w 0x1722593cd410032 0x2f8e2cf82f70c7a 0x1c7446f863d09d9 0x16cc30585ff01fe) (w 0x167c5f1826d0b5e 0x17342738a8889db 0x18dc4ee853e97c7 0x3fc46f8be30c7a))) (q (q (w 0x13b4019826d0b3e 0x6405f8b27154e 0x2bdc29f426d8fde 0x16c46a384f70bfe) (w 0x2a9c276803304da 0x167c00c80bf164e 0xf2468f40bf8fde 0x2a242cf86e084db)) (q (w 0x13b43c88b6a89db 0x13b600c803313ce 0x245229fcc6516d5 0x9ba370c2d91736) (w 0x139427e86e1017a 0x9c03288df0a7e 0x335a29fc6e90b3e 0x1ba429f850909ca)))) (q (q (q (w 0x643f780bf09da 0x13b63058bf8817f 0xde205fc0bf1511 0x2f229fc0ed082a) (w 0x2fc22240bd8b46 0xfb40df40198032 0x7ec24c40bf8376 0xee42cb41fb8826)) (q (w 0x165e12689ca87db 0x19f2370c6371bd9 0x3aaa3f7c5870fc6 0x134460e49cb8c96) (w 0x31d41b388df13bb 0x2c9e2cf84071e1e 0x1dc68f8dd71de9 0x167c2038141164e))) (q (q (w 0x25845448a9916d6 0x323456685d70ba2 0x143439e8774964f 0x3b942eb8025159a) (w 0x171c5e6885b12c2 0x178430385c91ace 0x336c4f38a250e3a 0x1d4c2d786a30b66)) (q (w 0x133c00c86db17a6 0x5d439e850c9737 0x174c56689610eea 0x1a8c5cd8a990ba2) (w 0x2f4c26787530b66 0x2e6e00c8b270db6 0x16c25f1c105130d 0x233c6614bf98c0e)))))) (q (q (q (q (q (w 0x25842e88acd0dca 0x5bc2bf4bff8ba6 0x13943678b3513ae 0x1d84566457f8b3e) (w 0x2a642bf8e6e93af 0x1dd2605cb2717fe 0xf641eb86e50fca 0xdb459383951816)) (q (w 0x2f2c2d743d9852a 0x235c48789b1098a 0x2f2e2068865100e 0x134438e87911a75) (w 0x16cc5b38d470c0e 0xde429f80e3130e 0x2c2a605c59f13ce 0x2cd449c8739102a))) (q (q (w 0x2af445484e51966 0x302c5be8bcb110e 0x1dd45678a53081a 0x2b343728921112e) (w 0x2ffc54c859f0bae 0x28ec5cd8ab3049a 0x363c5674bcb87b2 0x335c5664c0b930e)) (q (w 0x2f2c4b083c10afe 0x2a6459383d91476 0x102c60543d997fe 0xef47384bcb881a) (w 0x2ffc54c8b270afe 0x39ba605c3d9140a 0x142c2b882b10d6e 0x1c7416885830b8e)))) (q (q (q (w 0x351c4c384d10c0e 0x38c07685b316ce 0x28ec374859f13ce 0x3c0c0dc4c1d9122) (w 0x172c2e3814b0c96 0x30c42728e6e9863 0x30745f384511356 0x28ec529840d040a)) (q (w 0x248444883d1159e 0x302c4b085d7159a 0x2c9c1ec8a050dd2 0xf665ff8a990b3e) (w 0xf2456685d712c1 0xecc7384c0b8796 0x281400089610afe 0x2a641ec8a211816))) (q (q (w 0x2a245938b9b17fe 0x15fe0828aaa87b3 0x16c2555c60f0cfd 0x12fa593c5a301fe) (w 0x353a5cdc02f01ae 0x1f4c5c641ef83de 0x302e3888e4497ff 0x307628f85290c3d)) (q (w 0xb4616884df0015 0x17842b385471249 0x318e26a8d649863 0x284211bc157046d) (w 0xcac0574c758eca 0x323622c8ad08657 0x244a647c2291c59 0x1d945104cab826a))))) (q (q (w 0x32ae09f8caa9987 0x1ab266fc4d1141d 0x161603785851c86 0x287a356c4f518d9) (w 0x281a685ca0f1a5e 0x1408a4d4f8ece 0x35ce77284f69acb 0x35d62c385911249)) (w 0x244e0a781471225 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(1,5030552625516973389041000359534712),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,17047003262),(13,10330573015638421454853),(14,114859759342597481028755488),(17,7181353014),(24,7342691439533838475398),(27,77378373745326066475860143),(32,62266801009150399167463567),(33,140202431144134),(34,1785067464824099328253309839679496),(38,7637744768021773295756),(51,5903647236803349586053),(61,548888),(64,1044961022799618244),(65,141295700901952),(69,62870636653085369849487496),(70,7563957791726800871560),(73,108313439240333),(74,5172633490890096238072543470485671),(75,5192774760820757443082270054563997),(77,9298167939327006572692),(78,2150158270771006118245676664365097),(81,1153061708313116883),(82,7674633752569565028492),(86,636377351706632984446465417281),(88,3568263527607189246879915393821370851401130001),(92,1148557006153949346),(93,828762948898177174),(94,13154820243),(95,5111711971772587458231506138464396),(102,981902380337037398),(104,1878058225996693540),(106,69521167673658756234920070),(109,16711753912),(110,1121523314164293729),(114,1148545463832068262),(117,9408839382824302059682),(121,19949194611137382822494212),(123,968373436022988947),(125,9408974512256620175567),(129,1157563659410440288),(134,1153061709118161071),(141,1148539963723579554),(146,126458199482454),(149,1157562005848268896),(151,77378373745326066475860127),(152,12886237208),(155,240188176162202190482673893408),(161,14765301893),(164,8523251546600273862791),(165,9371914350785645805694),(170,1008912431551160473),(172,8117535766419792642076),(189,7121267459154894831764),(194,1148555359436914878),(195,311992928758686608703401328670),(197,66497856896837421320347796),(199,8080475631340185878675),(203,70126147137333933349601433),(204,9408839382822892593309),(205,123615875086324775648419849),(206,15436906723),(207,108312969494662),(208,36573843362444225194147860),(209,14899929286),(210,1491011),(219,118210990350469),(220,1044949476249747589),(222,1035937873579024425),(224,846777897163571333),(226,36573843362462369485029408),(228,184724061036560),(229,968363538605678655),(234,122607224676495),(235,57429880105953286979477646),(238,70126147051756743531069572),(240,869298644079485090),(242,1153060607929049303),(244,84628054184645643940839441),(247,11806208975237504294929),(253,11806479192864883712017),(254,37782510954694208404037649),(266,9445881507353287975065),(267,140204712886460),(268,9445881507353287975057),(274,123708548587677),(283,1121498022309519412),(284,14647012062339038109700),(285,140204712976574),(286,140202833838287),(289,89618586804285),(290,15369576611),(292,16778936483),(293,1153061709319471277),(296,569514685130579030131716055190),(297,10773348923201055662084),(298,33551602663459632861003820),(307,810742502202318980),(308,1040455223410835663),(309,1026915284316102788),(310,7416406362082795241620),(311,1026919682631049348),(313,7342659925882862485639),(314,96718677692073663508422681),(315,89464348038143194538647559),(316,9408879931166014644392),(318,711654512695975969),(319,963880279541031001),(326,819750800968704134),(327,1035923583082487942),(328,1035927981128999046),(329,1035927981531652230),(331,15638257784),(332,1711436584655921197),(333,127558852305022),(337,14362787961),(339,16980385952),(342,1711436584052072493),(343,7932955736791659626649),(347,58337460022479383659036822),(348,11806208974138261053457),(356,990910128676315293),(357,120960708944029),(358,905324690440110213),(359,9408708775685859303581),(360,8043748802220925706402),(362,1044962122512654543),(363,1139537711398584407),(366,11806353092076257017881),(367,1153058403603497092),(369,106390084249006641569308697),(371,102266259734690),(373,96725429056282854917668884),(374,981897982156210240),(377,14905541226988472623148),(378,140202162446495),(379,123708883902597),(381,9335183041156771029112),(382,623979815286658158755778363540),(389,1044962122311065775),(390,32038895664264827327799312),(392,127008023060630),(393,139652339015766),(396,1148548762098712766),(403,1144019871287656606),(405,1076473571243581574),(409,14610298719827592028177),(410,2150158271677774314969489882882095),(412,1139536613296603300),(413,17614096561584327188230061121174118446),(416,139102650605716),(419,127008492937417),(424,74961592138865116760277112),(432,1044945627757289607),(437,619038332069011620116506788020),(439,125908846616709),(440,160950945671151468505186172948),(445,1153060607593291949),(446,217897094172621145327458762760),(447,139650862153783),(450,76775349870719781553152165),(459,77380661420837475651690679),(460,1157563659410915452),(461,4706091021332848757699276466045081),(462,136904298733751),(477,139653010604128),(483,9187347846801680384148),(492,139646433239129),(493,1040449725382860936),(495,905324692319305875),(496,8707894637619850805385),(497,1153045214564393105),(499,14362632313),(501,5192928278383315430080793556566176),(502,64986884071745473035288711),(504,1391681010844213277),(505,140202162643094),(507,124258908332187),(508,869298644079460514),(511,122105418783588687511167017),(514,1387177408666705956),(515,968389382095954055),(516,1013428127752904905),(523,1117012568382709880),(524,9445795929614452318384),(525,9408956488510449180792),(527,869298643609600157),(528,633901773380005391369460228258),(529,851279847053607069),(530,1139514621721690274),(531,9445872497402972487837),(536,70125999540869394259697826),(537,84628054292737532555853841),(538,74961333834901890245099640),(539,136351656697976),(540,9408978992213727133853),(542,1135012671898681519),(543,1135012671898681500),(545,1135011022027219100),(546,139652339056761),(555,11806488200064071442464),(557,1148544911525945506),(558,14429167637),(559,106115154485405),(560,1117002665260949529),(561,16711999672),(562,869299743725289634),(563,8560194582591139094664),(564,1148524020670759074),(571,860288145685758111),(573,77077212197062438848536726),(574,6752310067929776644246),(577,77078356052853981348880541),(579,557138912068617926376649146470),(580,140204444491960),(582,140754468610253),(585,30527775301255134706008105),(587,11364140156458149257252),(590,118211594215559),(591,140203236565158),(603,80273342496835),(604,1121522214787014809),(605,140754603188429),(606,887298196832829572),(607,896305396087570564),(608,950348591616016516),(609,124804368744580),(611,11806479192865621934111),(617,8560320698774204096645),(621,1026932878649892996),(630,140752589529248),(632,963883583378350214),(633,1035941177416278150),(634,1035945575865442438),(635,1026936177184374916),(639,63475357754257671850197139),(647,9408879921819226218658),(648,900821092691943571),(649,14765711381),(650,2988723844902211919876),(651,708130115216726802933680914454),(652,869299193969549462),(653,38388006873149807557795872),(654,15053020595190753755202),(656,923326993851793540),(658,106390084249003342296252433),(659,932334193106534532),(661,8523395679382683246727),(662,986377388634980484),(663,7932928714643804045465),(664,119860593524899),(666,77380587539267994372153506),(667,12986944728738331992096),(670,15436677175),(671,11363757328497979400217),(673,6715326495144419672197),(684,120960709066900),(687,76775054655261157344133270),(688,36573843362444225194131464),(697,1035950524204638342),(703,123708212748441),(706,62569327638966539927036037),(715,3837377668280903606292),(725,1139516820879220889),(730,26598581879519061372772374),(733,693275137271941077268154187784),(737,235299515310100),(751,8412697197792869286036),(762,106389936675052402558369821),(766,1148554809681100897),(768,140202430685341),(777,77078171598925696362324088),(782,139103322169492),(786,9445881505701604638879),(787,563003284097843229),(794,4612172442925433061408),(812,1008928926440464542),(816,140754468692168),(817,19949194611138482535448580),(818,17181909193),(823,950360688592978068),(832,1153045214363574432),(837,7674750867053080666247),(839,9408663734191356371094),(841,1391669466240679972),(842,1044962121035858006),(843,120410952949910),(844,217903743006320565560457461779),(851,14429634655),(852,4686035998006323879967),(854,4665501443022380666878840074731654),(874,38385793119739175319576596),(880,123709756727446),(886,9150634525732254580777),(887,36573843362462369619345440),(888,1062975419631083684),(889,1337626270712234020),(890,9408884439714182652111),(891,11806353092076256960529),(892,100615985537171),(893,8191250673024489439367),(897,1639370194458083372),(898,77078282130749907755303060),(905,9335097462319832735945),(906,626467786025566774630070681732),(907,711652310518341665),(908,1135037413527748780),(909,4685909879624235917343),(910,1144034165945630846),(911,1711436584656052269),(917,9445795942808659026095),(920,1144045712428351662),(953,16711491737),(955,1153061709319733421),(965,1144052860663316666),(968,7932987261437885997188),(971,1445724207111176252),(973,6789217068525882196125),(977,9408979015856448528546),(983,1157563659545469103),(984,1157563659545428159),(996,1148557008704381135),(1006,9445881522746383933623),(1011,9298167931629485654164),(1013,93091014645392451370721300),(1014,140203236565127),(1015,1121520017173348559),(1016,1004420927826411550),(1017,1787965337157812228),(1018,77380550686333686760472748),(1019,1751958533056086060),(1020,139653278367799),(1021,1823994134176776196),(1022,15089733919008555704326),(1023,7748447747163028619411),(1024,229252201357332),(1025,17114800360),(1026,3514653),(1027,3547445),(1028,209460992057364),(1029,4611978786491584512032),(1030,9408807852679108116639),(1031,1044958822098583748),(1032,106390084249006641569603613),(1033,77380661164111953510400169),(1034,936859236700397701),(1035,1040455222471213252),(1036,106115355779234),(1037,1139516820946182196),(1040,1130504673687797908),(1042,3514649),(1043,3547417),(1044,240188780625111979652970348552),(1045,262470492037476332793191841836),(1046,3547421),(1047,13758783636),(1049,3547423),(1050,123709756727494),(1051,3252517),(1052,1040449725516660871),(1053,99515802632220),(1054,968374535534575763),(1055,8560226111637156855941),(1057,3449129),(1058,3481897),(1059,3547433),(1060,1144052860663341242),(1061,8301904128514842706080),(1062,1783483730447679532),(1063,9371954918371362455710),(1064,1000352269719158940293994381341),(1065,1842030525603495980),(1066,1153061707843354814),(1068,1148557008301211796),(1069,896315842521899142),(1070,1031432626362171524),(1071,563003283292266516),(1072,105014636109975),(1073,136904768413877),(1076,1121496924677243028),(1077,563003283292266521),(1078,1715907196182986784),(1079,1002763471934474052089535889474),(1080,968389382498754719),(1081,70126220951332925597876375),(1082,819735405523927161),(1083,8523395679379461947524),(1084,8560226109437932347527),(1085,16711688376),(1086,1040455223679312073),(1087,9408879927316784275625),(1088,1121524410118881412),(1089,9482513769128321556613),(1090,4685909879623765975069),(1094,3547457),(1095,1148544913740734662),(1096,16711606441),(1097,140204444541154),(1098,1711436585125814325),(1099,16711688375),(1100,122608969900183),(1101,194071923327064),(1102,905331838540906661),(1103,14610298737421724516418),(1104,10939588632),(1105,125908511432852),(1106,7416419879479216906373),(1108,11806208974137992618001),(1109,1139548160517742812),(1110,80273342496875),(1111,756685010740740136),(1112,1153060609606852828),(1113,13023824702788266934294),(1118,9334921797192467628192),(1119,7932969247039242313876),(1120,1026900988382969956),(1121,109960961769604),(1122,905329640121639065),(1123,864771401797632064),(1126,1044962122310688903),(1127,136904768413849),(1128,1134987379439861884),(1130,3416421),(1131,3481957),(1133,9445777926760882086064),(1134,1387177409069359124),(1135,1143994578694602878),(1137,1044962120633180246),(1138,6789226075723727536263),(1139,963850593599782998),(1140,819735405523927094),(1141,999917328870596761),(1142,828750302635278469),(1143,1035908187637710950),(1146,9408843898519966613556),(1147,2629913),(1148,37782510954694208404062237),(1151,684627416702812184),(1152,1008886589873487968),(1153,38388006895680449608409117),(1154,229256563753020),(1155,8560271145434071761029),(1158,11806353092076122742801),(1160,3383679),(1161,7932924209393097015348),(1162,1071984268623061157),(1164,124809335308436),(1166,1153060607593250989),(1167,9408708773487171616928),(1168,16980582632),(1170,981897982156111924),(1171,16980582584),(1172,657604719426961424),(1176,7932928714642126086279),(1177,1040445876622377156),(1183,117659824758836),(1188,16711999713),(1189,1035953266741813289),(1190,9150490359409638965264),(1196,75264081897717705106325636),(1197,76169742915970285777748092),(1202,74960817064825511073480744),(1203,63778253305456582278062212),(1208,77075699505508196780597405),(1209,1387164214124421140),(1215,1044962121505898659),(1216,136904567234744),(1220,118210788761747),(1221,968380035038994585),(1225,8486470657789723353222),(1227,711649014467035166),(1233,140204712960188),(1234,8486470663288422318214),(1238,9334921796642577653922),(1240,13134545706772720951337),(1242,1035937876733272169),(1244,900803498021822473),(1246,9445872504002324045969),(1247,77075699519013497903227025),(1248,1040455222470844551),(1249,5192923324204900888526354222653589),(1251,140754199961781),(1253,8449613206687204286623),(1255,84628054391829918900232200),(1256,16644882519),(1257,8486515704233505390726),(1259,139654620758071),(1260,5192928277476289123064483268444294),(1261,1387164214594281513),(1262,115462211051653),(1264,8117513257767505510534),(1266,1148538315932745878),(1268,8412526037911579992116),(1272,1134992872366907445),(1279,1035942826683719814),(1285,136904567087257),(1286,1026930674324283433),(1290,8486529193585601749044),(1293,9371914378823125229689),(1298,125908511482057),(1299,125908041670792),(1305,1153045213423935648),(1306,1035941177416278183),(1310,217895582757038166813528195080),(1311,125909182521480),(1317,106113812078644),(1318,9408708772936409096342),(1323,68915560935102388437680265),(1325,1878056573977665577),(1326,72241878047169870420320452),(1327,1117012568181407864),(1328,71335183677961894102401192),(1329,7268841412844082880644),(1330,981897982155882520),(1331,9150409303414520447096),(1332,1013429776953188487),(1333,77380661434338376915804322),(1335,1116972980930379896),(1337,9445804950009323200717),(1339,101167352012950),(1345,9408708772937214402710),(1353,8560329705973257527431),(1359,9408807852129016660127),(1360,1144035816084848668),(1365,1013431975908999325),(1366,8412539555860442194052),(1370,140202833797270),(1371,9297992278594801811480),(1376,1148544912062988454),(1378,140203236565190),(1380,9445746396615218012313),(1384,4612100385331395133472),(1385,828750302635262087),(1386,855785096552554646),(1387,7416419867934143488133),(1388,12618009843414641926169),(1389,869298094323679385),(1390,1148536116574019782),(1391,3383639),(1392,9445746393866908999839),(1393,3416445),(1394,309517654397557393561750044704),(1395,37782658542160897846648864),(1396,1071984270166614182),(1397,8301904129062719357064),(1398,14610298723676822274079),(1399,16846127252),(1400,7121289988698641997972),(1401,8117414157133615865989),(1402,1148536116573626521),(1403,1013428127551529110),(1404,115462211010693),(1405,115462211281029),(1406,138002199650437),(1407,833231906056503320),(1408,1148557009912430812),(1409,123709890871459),(1410,120960373399705),(1411,2398355985748044578848),(1412,1044961022799421613),(1413,9371914363979785339006),(1414,11806488200064943775769),(1415,136904768397465),(1416,9187550532977523703905),(1417,106389051190802268360810527),(1418,136904701452472),(1419,106389936675054051826204704),(1420,77380587633858430155210914),(1421,1148536116573626518),(1422,1062977070912282788),(1423,1153061709118496958),(1424,1144031963700273247),(1425,121509860581509),(1426,9408668240539762811030),(1427,14765432979),(1428,9408668240540568117398),(1429,1139536614974365892),(1430,8707894651363880632489),(1431,3514721),(1432,123709152592029),(1433,104465954168995),(1434,1040449725517078678),(1435,120960373596361),(1436,1153061709319864508),(1437,1013428127148531847),(1438,1148536115969646727),(1439,1013428127752904839),(1440,8486529217774857560160),(1441,1121498015665127448),(1442,140754200109240),(1443,621503028255454755554388623508),(1444,123709152665801),(1445,1013430327111729287),(1446,120960038019220),(1447,1153045214430568608),(1448,819739254820618292),(1449,1008926177124515936),(1450,1153060608197492924),(1451,17047289977),(1452,1148549309102653602),(1453,11806208975238309601309),(1454,103366442524819),(1455,9408965508355497320607),(1456,9445602264933595545769),(1457,7933005284632488460420),(1458,14430027926),(1459,14765711508),(1460,869294244422164616),(1461,17047142521),(1462,815243901531111464),(1463,139654620708951),(1464,1441256895997812768),(1465,139102315061396),(1466,169882935853116),(1467,1040449724912705683),(1468,16644751542),(1469,105015844151461),(1470,3416373),(1471,1153060607593390268),(1472,1153060606586618013),(1473,154485410668564),(1474,968389382095683719),(1475,112713432014995),(1476,136902688039081),(1477,8781695141206178586793),(1478,9445881511203122577584),(1479,1148522920622260386),(1480,2398346974700163596320),(1481,3449209),(1482,13135149190224514719780),(1483,8301741982433502462088),(1484,69520355926838176094994600),(1485,7342610376390283010182),(1486,563000534983155748),(1487,9224371956933029240979),(1488,855785096552300583),(1489,77378373754336014173970577),(1490,703187724824897537175839735820),(1491,101166009729078),(1492,6198813155830516449320),(1493,8560329699926614810820),(1494,4612100382582011887636),(1495,17047289911),(1496,37782658519624205663019028),(1497,14765711556),(1498,1711436584387575837),(1499,563003283292323869),(1500,1017935026519163058),(1501,1017933926738911410),(1502,240188780625143531241661005846),(1503,112713432014996),(1504,1153061709319880926),(1505,84628054238694337497210885),(1506,7416311777694326096017),(1507,125908847050953),(1508,7416419867933875028113),(1509,76774537867159927188332597),(1510,1031449124137525401),(1511,1044947826982289544),(1512,37782510954696409776357408),(1513,1044961022799585444),(1514,127557107785864),(1515,37782510945687010961489952),(1516,14430011540),(1517,76773873924016205959708820),(1518,1126024165750956215),(1519,1035925232349929606),(1520,89464348029142593159110694),(1521,1143998427991883804),(1522,1153060608667295932),(1523,2398355985748044546068),(1524,9408884439711967797410),(1525,1153052362061512877),(1526,136904567087273),(1527,833265998501306502),(1528,1153052362061488304),(1529,1148555905367113890),(1530,118210789040263),(1531,4612172442924828983328),(1532,120410617389204),(1533,84628386437713650757320721),(1534,1153045214564786336),(1535,9408884439714115485872),(1536,846777897297813668),(1537,70126220951326327857029282),(1538,13423263871),(1539,37782510954694209209368605),(1540,141303955308668),(1541,9445777913566272553133),(1542,9408974489714014150812),(1543,1126026915805282482),(1544,8412562077158187901096),(1545,828761849185280148),(1546,71333560125763489279221905),(1547,122060220588179),(1548,10367507069172064059424),(1549,240188176162202172338382995464),(1550,1135030266232430748),(1551,864776896871931929),(1552,14765670533),(1553,9445881521098123124919),(1554,12618253041644019048518),(1555,1148548761561579679),(1556,12987512183940916641824),(1557,106389051208817216625811481),(1558,10330847766002486419478),(1559,1153061709319880894),(1560,1004424226965717044),(1561,14899929238),(1562,136904768299161),(1563,8412706204991989809284),(1564,117660630114368),(1565,141304224751742),(1566,8117414157133750182035),(1567,17047290038),(1568,1044961022799282309),(1569,117659959025718),(1570,11806479192864883712025),(1571,113260906135695),(1572,7674633752569565028488),(1573,139652339056695),(1574,1148524020133961863),(1575,8301940165559205372040),(1576,26598581879519061104312340),(1577,137454121574547),(1578,76167972019532010070442038),(1579,129757876101316),(1580,1157562005512503348),(1581,1013420430366113928),(1582,7896030706402270937174),(1583,1121523316177813670),(1584,963857191877664901),(1585,125909182554260),(1586,118210789040275),(1587,9150553435095270719608),(1588,7268863942938726662278),(1589,71939646596753318401589398),(1590,8154384229017440518280),(1591,945868635180155013),(1592,29319698045374845151289366),(1593,1153061707239112879),(1594,117659824807988),(1595,1121524412534521910),(1596,896317493198864519),(1597,8781695141208258961583),(1598,77075810226508334890238102),(1599,828754151395762311),(1600,6789217068524942598277),(1601,9445881511201511907504),(1602,77378373722800370482413725),(1603,846777897163571353),(1604,76170591758966841065111705),(1605,1153045214564835488),(1606,38388006873149807557607455),(1607,1153045214430175377),(1608,1153045214095073440),(1609,576945045818252768327840891033),(1610,1153045214564942025),(1611,136904701681848),(1612,139103322169540),(1613,120959769223301),(1614,8523251547150365376687),(1615,9408708773487305965734),(1616,846777897163235461),(1617,125355601207437),(1618,16711983288),(1619,968389381894627481),(1620,115461875736729),(1621,7932910683750807928884),(1622,118210654806169),(1623,9445804948359787126960),(1624,140754199945369),(1625,9187550532426693943479),(1626,855786745887121574),(1627,8412679160296561352741),(1628,1148524020133961878),(1629,42540468498593689517227840538143899782),(1630,9298023808193663434908),(1631,1031424932129742981),(1632,127008761307337),(1633,139650057035828),(1634,1148541614467727510),(1635,1153060608667254963),(1636,711654505246302225),(1637,9408884439714182586569),(1638,140204444549304),(1639,1139516821281816738),(1640,1153061709118496990),(1641,828761849185206425),(1642,1139547610426187902),(1643,17047535737),(1644,1044961022799618249),(1645,125907840344228),(1646,1153061708312854707),(1647,108313976021044),(1648,115458654150789),(1649,17047683159),(1650,36573843362462369619247136),(1651,9297978754048064987190),(1652,9445881505702812680354),(1653,1148518522441425049),(1654,75264155698215245596508328),(1655,136904298799288),(1656,756688860038086696),(1657,9445881513402145570985),(1658,1144014365272825887),(1659,6789217068525546537093),(1660,810733703222796349),(1661,7933050317332106633369),(1662,120410952949907),(1663,140202162249881),(1664,15089914069593136472110),(1665,122060220588185),(1666,9445881514501254799550),(1667,1153061707440578750),(1668,864795044384989340),(1669,136901278269492),(1670,1878060425221546020),(1671,1153061709319749822),(1672,633901773084911518939671339176),(1673,10921224683490514436137),(1674,8560329705974398263431),(1675,106389051208818866430148639),(1676,7121271962204766388372),(1677,1044962122512392367),(1678,7932901679850289528979),(1679,7416419872881677353108),(1680,7932969247590541836447),(1681,119687567288493311217205314),(1682,125908175888532),(1683,77078245444448234050519202),(1684,8560329699926145007752),(1685,9445872513899807908013),(1686,120959769190533),(1687,16980582601),(1688,869298094457921700),(1689,77078171589914098054824056),(1690,990906280721301637),(1691,136902687924377),(1692,1607818055877165076),(1693,118211594543254),(1694,7416307274094698725521),(1695,17114800329),(1696,14429757573),(1697,140754200355017),(1698,120960373399709),(1699,14094540948),(1700,1148544913002610895),(1701,1022421581635739802),(1702,7674777890300112208007),(1703,100067638763572),(1704,9445881522749269713084),(1705,1148536116574019785),(1706,139102315454665),(1707,120960373399685),(1708,9150589481488032718968),(1709,76473708644070288323240056),(1710,9187518998432538239112),(1711,17181909223),(1712,62871559003799854209179781),(1713,140754200355045),(1714,6641530511650192507015),(1715,122060220809351),(1716,14899929223),(1717,981897982156128310),(1718,828750302635253896),(1719,1135026966690889852),(1720,968383331761438748),(1721,564564133899171536574528807044),(1722,1013429776953016372),(1723,16712007905),(1724,968389382095757447),(1725,1139538264443338916),(1726,968387732626989206),(1727,1035941177416278159),(1728,1139541011276013700),(1729,9150553421901131186296),(1730,1035947774888738918),(1731,32039854998555396720312336),(1732,9482765972356923302041),(1733,1387144422915022868),(1734,139102650998985),(1735,139102315061401),(1736,9445881522747390484639),(1737,139102650605721),(1738,968389381894627487),(1739,1044948926493917320),(1740,136904768413865),(1741,1153061707239252158),(1742,69520245219352135872135336),(1743,106389051217826615440695321),(1744,8560329692229227577479),(1745,1040453574143393993),(1746,8523332621290513662121),(1747,1031445274437263513),(1748,14765162643),(1749,9445804952206936891567),(1750,999917328669024391),(1751,1044961022799356068),(1752,140204713033950),(1753,125907571515539),(1754,122060220588191),(1755,8302025738900263403679),(1756,828750302635163781),(1757,9371954918370355814558),(1758,1139516820879220900),(1759,819750800968704151),(1760,140204712902846),(1761,8781695141207319584934),(1762,1013428127618293917),(1763,9298127387684947132540),(1764,122060489285767),(1765,138003474841748),(1766,136904701313193),(1767,208915598762076),(1768,1139516820879220884),(1769,125909249401001),(1771,968375085223272584),(1772,1711436584052072507),(1773,120960708747417),(1774,981897982156013608),(1775,11806353092076257116189),(1776,9445881511201579065520),(1777,106389051208817217095868447),(1778,69521425950599287018160262),(1779,7932928714642595979400),(1780,120960708944025),(1781,125908847091913),(1782,122060489285782),(1783,139103590490260),(1784,1153061707843354835),(1785,70126147096801536703266948),(1786,1044958822098567304),(1787,614073573708567749238702841976),(1788,17114800359),(1789,140204712960220),(1791,36573843421021809024606249),(1792,8560302670631463428232),(1793,14765711493),(1794,4464566977782614499369),(1795,14020088505352482988085),(1796,139103322169477),(1797,14905446628856040955950),(1799,20771337592410081520240230993746149422),(1800,2150098845719447346883892655210500),(1801,6198808639032118452264),(1803,101167217795220),(1804,60755385385630143480086664),(1805,9445881521098123239623),(1806,77380661420840224095264902),(1807,5192866378962872400102625258250409),(1808,139650191253558),(1809,633902378470293655521213210786),(1811,8301958181607116439685),(1812,76773578771606326192816276),(1813,574474000446782233771974582422),(1815,9150598493085333971064),(1816,9445881521098727366875),(1817,633902378470284639525328380024),(1818,1139536614974202025),(1819,136904768757944),(1820,9297920205609078169724),(1821,9408956494009484279928),(1822,70126184003803232857030790),(1824,60150848751903525773131908),(1827,84628054391829918900232212),(1828,66499000473372251483439244),(1830,1153061709319626942),(1831,84628386437713650757304337),(1832,127007486189734),(1833,127008962584740),(1834,9150490368207477612664),(1836,77380587539272392754299042),(1837,8412724196295184293984),(1838,58337460022481582682325154),(1840,119860593524936),(1841,17114800357),(1842,1076487319165960318),(1843,1121498023382663192),(1844,8486529178192438960152),(1845,837766849014022289),(1846,1139540462795194525),(1847,139653412798519),(1848,139653413257342),(1849,129757876101284),(1850,140754199961753),(1851,9187302795410767290504),(1852,1148540514217820319),(1853,84628054184646193696653319),(1854,8523220018653901873302),(1855,9408884439714383716527),(1856,1130507972356915350),(1857,8560226109437932413063),(1858,1013429776953188485),(1859,84628054292730935486103572),(1860,16980582631),(1861,1026930677478531177),(1862,8412417925680926089244),(1863,1035937873579024485),(1864,1035953272043544681),(1865,124809201172684),(1866,1139532215585407016),(1867,1265567024185417748),(1868,16979828883),(1870,1044961022799741061),(1871,1139547059999326328),(1872,860289795288826018),(1873,1044962122512277637),(1874,139103322087625),(1875,6641535013599545688116),(1876,9150292207624044707960),(1877,125908712800453),(1878,299612925157436709689281183769),(1879,84628054391816724827807751),(1880,6641539488606366998553),(1881,9187519001181518635156),(1882,1000352270494106844473351020576),(1883,136354475016279),(1884,77380661434337277001351325),(1885,136351656640599),(1886,1139532215585505332),(1887,136349643104280),(1888,1008890439170834528),(1889,62870046294216368882516103),(1890,1076480171736342663),(1892,855784545655636115),(1893,16980336836),(1894,15436374137),(1895,950363987329343654),(1896,9445602264933595521193),(1897,9408979012556504391863),(1898,1035908187637710935),(1899,9445872507300859060397),(1901,217903743264660562530653118484),(1902,864796144030818462),(1903,9445795937860856701104),(1904,1139533865859792992),(1905,1139516820744904867),(1906,6641530511650326749316),(1907,9445746397716005101769),(1909,65894242622850078675615876),(1910,139653009899607),(1911,1387190602873348132),(1912,8560226109437798195345),(1915,8449545644995675234440),(1917,65894242622850079749456006),(1919,1044949476249731207),(1920,6678405983749633261592),(1921,119860794826885),(1922,122406174444903459155230726),(1923,70125372288514444963946661),(1924,141304223694912),(1925,16980181079),(1927,8523364151435908800665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd26eac763142d 0x5345034dfd89de 0x38563328a0e9c1b 0x389650e8d3f141d) (w 0x1f9470a4e2d9986 0xd1c5074e15943a 0x10bc39287f49c7f 0x163446d4e43883e)) (q (w 0xd24667853491b7 0x39162f587588a6b 0x392e06980d70b92 0x3aac72bc70918ad) (w 0x139461885029cbf 0x1d7450b4e9b868e 0x133c6f58e9b1d8f 0x3ba63b08a069db3))) (q (q (w 0x3b6635d8ed9141d 0x23d4779c75b1441 0xd1c6d284c91deb 0x163477a4da589ca) (w 0x28544f483471b4a 0x17224f4ced9141e 0x37242794a1591ea 0x15d41954da58086)) (q (w 0x15d62ca8a0e8657 0x283a76cc89b0cd9 0x1fb42784ef58b06 0x27a449f4ef9958a) (w 0x3ba64758ee89dfb 0x2512786c7d519a1 0x181c4b581f91dd2 0x15940d14ee98b3e)))) (q (q (q (w 0x3b62789cc311e23 0x15e478989251dd2 0x3bf42a38c310be2 0x3ba649f85751426) (w 0x3ba42e88e3f1421 0x3ba661885751426 0x3b1a77ec0a315b9 0x17fc5094ee99dd2)) (q (w 0x3bf26baca131aea 0x1dd22b4c5690aca 0x3ba450e87bb0e6e 0x95239bc5e51862) (w 0x158c18b8dd9055a 0x24440e687ad0ec6 0x232c464883315c6 0x18c422c866911a6))) (q (q (w 0x146c3038cf8839b 0x7344c7814d140e 0x15e450c8ded022e 0x1cdc5108c310be2) (w 0x35d41028a1d1a16 0x31d47748e151412 0x353a12ac7371442 0x25143b28a1111d6)) (q (w 0xc5e09d8dec855b 0x1cdc51082550559 0x249212acc310bc6 0x9562a382551dea) (w 0x952156c70b18ad 0x200c66145638e7e 0x158e7748a1d0ac6 0x73428d8e0d131d))))) (q (q (q (q (w 0x25ac67c811703fe 0x17c450c86071866 0x9542bc8c591a16 0x28442a38f11124a) (w 0x38545048d750ac6 0x7366188ee9143a 0x9563d387330f49 0x34f229ac7e10a69)) (q (w 0xb442e645638276 0x1cde03789668bc7 0x3b1a39fc51f1b75 0x342c50e893f09ca) (w 0x3af458c47a78f1a 0x36c46e083291366 0x1eb651087c70efe 0x28843d68d8d11e9))) (q (q (w 0x1e346858a1d127e 0x1e346858a1d0eb6 0x23261ad8ba28f5b 0x24fa488c7611439) (w 0x1e346858a1d0b8e 0x193c77947a78f4e 0x28743d6893f0f4e 0x36c23d3c78d1a16)) (q (w 0x1e9a3d6c7270c9e 0x342c50e893f0b3e 0x1b1416a47a78f1a 0x259e02d8ec285ab) (w 0x263e50f87a7141d 0x28661b381470751 0x2e8e03284e31ded 0x353a5c2c59f1709)))) (q (q (q (w 0x30c62cf8a0f080e 0x132428281cd0b5d 0x359c6188a2111ea 0x283c2738b850076) (w 0x42467041cd8b3e 0x42466f8bd89863 0x13945074c599956 0x167c2e5875d142e)) (q (w 0x4145cb4a1798b2 0x3e40e684be972f 0x288450a8d470212 0x167c62c85cb1366) (w 0x8dc2318dd4942b 0x8de50b8a1d142a 0x12fa50ac10f1d4d 0x68c6b48c3301a6))) (q (q (w 0x3b941888a0e942f 0x167c61081cd142a 0x283a62ccdd5046e 0x1b3462c85ad1d36) (w 0xe846a74c599baa 0x34ec2b587230d6e 0x16c471f85e1124a 0x1b343bd8c591a8e)) (q (w 0x34722b5c59f1baa 0x18c46cf41918322 0x24963ad8a1c8c63 0x346b2456b8ad6) (w 0x16bc01885ee98b3 0x31d63038e488063 0x263e4b585fb131d 0x18fc3eb85750cf9)))))) (q (q (q (q (q (w 0x16c22bac56b1442 0x1f5e2cf81cd142a 0x2152655c4d90ab1 0x28542db48558faa) (w 0x73650781cd0992 0x15d450987d7131d 0x17ec50f45758be2 0x283c0e687a712d6)) (q (w 0x18fc50988f50be2 0x383a0e6c56b1442 0x131c16e849908aa 0x1f1c25d42dd840a) (w 0x2c641948bc08977 0x2d9a3d3c77f0f7e 0x1f5e2cf8c21142e 0x349a4b5c7c70f4d))) (q (q (w 0xd1c763498f96b2 0x7343eb4a15941e 0xc420e6c9b30be2 0x3a824d9c4d10f22) (w 0xeb217cc3e905f2 0xa0c57486b71132 0x338c18943e98da2 0x254407689768627)) (q (w 0x287e0ff8c069133 0x2c6626b80890aad 0x2d6608c811f0fe5 0x112e22a844b0fed) (w 0x2ee25e0c4e91525 0xe843ff45a98b52 0xeb21c6c35f071a 0xca61448c7b0652)))) (q (q (q (w 0x51c00a8cd909e1 0x1ad435983ad0ada 0x1d641fa8789001a 0x1ffe344835f0b46) (w 0xfbc3ff80ff0719 0x1a242d1875907ee 0x3fc1c8438d86be 0x98c34e830507df)) (q (w 0xd7c344828905ce 0x36ba144c38d0026 0xca41d482e70712 0xe34009835f01a6) (w 0xe421fbc6890512 0x98e131869d060a 0x1ffe38987810029 0x1d643ff884913c1))) (q (q (w 0xca40a380df09e2 0xfdc13182e71cfe 0xa2435a86b30ada 0x1a240068013071a) (w 0x9144bf40df86be 0x3aac040801084c7 0xeb41fa87590b42 0xd7c35784f10092)) (q (w 0x1a241858b0905ce 0x12f2040c72304c6 0x230a144c69f1882 0xa2c194c28904ca) (w 0x1a2406f80810d6a 0x994144408184c6 0x1acc358828b097e 0x98e13180df0d12))))) (q (q (q (q (w 0x64144c76511cd 0x1c845e084d31ca6 0x37c34482630102 0x53440b865a8103) (w 0xd1c2968527158a 0x139426788e30622 0x37c3448bc109a6 0xca2131c0810b72)) (q (w 0x2714131868901be 0x13bc54940df84c6 0x1a2404080df04c7 0xcc40c340818d8a) (w 0xca63af8a7881bf 0xd7c6098c7d17b5 0xe36755869a8663 0x20bc2d7861918b1))) (q (q (w 0x181c62c43f58eae 0xfde2d085b30b5e 0x2dea278c75f13e9 0x1d4c2d946b586ca) (w 0x1ce403c80251622 0x1b3c28185090b32 0x25fe5a18b148fff 0x7ea549c0ff1e01)) (q (w 0x133c15641fb867a 0x12f43678508855b 0x14e44154ac5897e 0x126424a8799061e) (w 0x195a29cc01d1bb2 0xa6a3ccc51f0a46 0x1d844db4b098d9e 0x3b325bdc46f08d2)))) (q (q (q (w 0x2c264e287ab1612 0x297a5dcc4f30b95 0xc4a5edc5ff0c16 0x1f2c3ee43138ede) (w 0x301e3068ee08fbb 0x3172365c6cb1d45 0x19046da4c5d8282 0x2e6e11f8b9a98f7)) (q (w 0x64218bc64b062d 0x42c549419186d2 0x330e3058ee69527 0x92a4d6cee31359) (w 0x1e141cb424b8f8e 0x2d2e2d28b4a872f 0x15a246dc6db11b5 0x1f8472c45698c9e))) (q (q (w 0x29ae3e38a6a99b3 0xc4a1f6c13d07d9 0x385c7144a1b9436 0x10863f0842099bf) (w 0xe6a243c531090d 0x1afc2cb439b8482 0xcc670b833099c3 0x25a34cc0e70d31)) (q (w 0xb4c19a4097876e 0x373c29c42d38676 0x30418f80ae866b 0x1af455840c98192) (w 0x16545ff433b9576 0x33e604980be8a73 0x38c2685c4cb1cad 0x63a68ec7d30f0a))))))) (q (q (q (q (q (q (w 0x2e3c674418f86ce 0x32d65c78cb499d3 0x280a15cc4110571 0x2ffa69ecab10d86) (w 0xc6c3594d4f88b6 0x32f218dc74d17e6 0x1f4c10a4cbd85b2 0x35963af8aca842b)) (q (w 0x12fc2608ca711d1 0x35d62ee8794994f 0x24604887110aad 0x24026cfc3af1cb9) (w 0x32c26d7c135027e 0x359a6d8ca0f0fc6 0x182c7304db58c7e 0x1f7c5f24dbb8bfe))) (q (q (w 0x36a607e8da897cb 0x37326e0c6d91aed 0x34bc7854dcd8796 0x2a3c3af8ab91b9f) (w 0x361424689c29bab 0x32643eb8b670c7a 0x37540f2861513aa 0xff45c046158fbe)) (q (w 0x2e060a783ac9387 0x35da6eac76d152d 0x15a43424e0d8dca 0x385e3b68a389c1f) (w 0x2a1c32f81030cc9 0xd7c1d88cf68207 0x63430185ee99ef 0x16842ff8bc6831b)))) (q (q (q (w 0x1dc2888e388bdf 0x2a5c0db8a868a23 0x1bc4ad46038ba2 0x1e1432687be92b7) (w 0x31560998c548f7f 0x359267bca3919ee 0x1f9465847738ee6 0x1b3c27a4d659596)) (q (w 0x35963af8d649c53 0x38c661887571901 0x234262acc551471 0x2a1c1ef88a515a6) (w 0x2e363ea8b8c95a7 0xd943c485a1181d 0xc2c66082e71ade 0x342c156868913c6))) (q (q (w 0x1b0455d8e17055b 0x1aec69e8a871406 0xc4415688729c2f 0x385c54b84e50d12) (w 0x34f454386c11576 0x2342156ca030d76 0x2c12360c13f026a 0x2a1a439c5a10bfe)) (q (w 0x182c08585b70992 0x385e3af8a969a7b 0x2a940818acb1bd2 0x38fe3b08aca9c73) (w 0x55c55b8e498206 0x42c5694e57954a 0x28e272cce5715a7 0x1d7c54b8d031c92))))) (q (q (q (q (w 0x40c5658e590ce2 0x2b72724ce39154a 0x2d1c3ad8acf1c36 0x278c115867b197a) (w 0x2a5c31e81031596 0x14440c04add8ee6 0x36b46348add0a23 0x2a5c656859f0c7a)) (q (w 0x183c72b8e490ee6 0x21cc69e8d6f1c72 0x144256ec10b154a 0xf26569810b0792) (w 0xf2455b83cd1c7d 0x1dac51c43c982ae 0x9b455685119576 0x9b608588a30622))) (q (q (w 0x5f468f83df12b5 0x6dc136495b8216 0x256c55b876d152e 0x712136ca8702ae) (w 0x118c56582ad0c06 0x2bc2a380c3065e 0x32f43f38a511b3a 0x30746b2823505fa)) (q (w 0xff465181430366 0x70454b8cd3033e 0xd7c099813d197e 0x28e467b8c550282) (w 0x77c56e865f0216 0xf24136816b02da 0x1b042688a868c07 0x9b4360cdd5195a)))) (q (q (q (w 0x1b0451c426d8c06 0x19ba301c26d0272 0x1b060858c31004e 0x180c4adc95b150d) (w 0x17742fc886e955b 0x23ec5978ed9162e 0x20aa2eec5d10ee2 0x17742be857b0bea)) (q (w 0x2cbc37b8851089e 0x100447e88fb111a 0x17440e28771081e 0x2ab41e68acb055a) (w 0x77c56e8a711586 0x1dcc501833d130a 0x24dc1098a510412 0xab61e4826d0422))) (q (q (w 0x55c1568ab712b5 0x1a5c04d42ad8c06 0x180c1568a970b3e 0x42c1e4826d0412) (w 0x3312136cadd0cbe 0xb22156c1350b4e 0x1a9c33343c98c36 0x23ec59781cd079b)) (q (w 0x175c10289e90ee2 0x66c0b141cd943a 0x1e5c24c419b82be 0x100619b84110e02) (w 0x1c6210ac5950429 0x2842183c3070aaa 0x175c2e88945046e 0x113e44d8e14881f)))))) (q (q (q (q (q (w 0x18843298eb10ccd 0x25142ba840f142a 0x38542b58a21046e 0x38544f4840f089e) (w 0x394c68986b2881f 0x3252227c6c90d12 0x89c5e445558fa6 0x174627488788aeb)) (q (w 0x38b22eec6d31755 0x135c2db45f58ede 0x17e61aa8e6a89af 0x3822b5c56b1441) (w 0x38942b541838306 0x9c5e9456b8ede 0x1c7a301c7531be6 0x1046208833710da))) (q (q (w 0x15ae2b585f51421 0x7fc20985fb026d 0x18b44598de2826f 0x28842b589248beb) (w 0x1fa410d8b4e8d4f 0x15ac49f8a1c8437 0x287443f893e8e03 0x1c7e50786a70ad6)) (q (w 0x30aa3b9c6c517d1 0x2fcc5ee47978bf6 0x16340dc482b85ce 0x9e436784e511ea) (w 0x1abc3e14851941e 0x214435346af8b9e 0x282238fc7010e3e 0x2514509840f039a)))) (q (q (q (w 0x1c7c4898237156a 0x736353856b0e02 0x3b1a033c10100cd 0x4062b58a1d039a) (w 0x104c0e6c3350cd9 0x70c0c342378bf6 0x7424c8495061e 0x33ec475401d9bb2)) (q (w 0x48c2df41c388de 0x15ac4888a06881f 0x7fc11b41018202 0xd5c3688b8c846f) (w 0x16fe52e8a728ad7 0x1a243c48dd31805 0x191c1078aaa8d4f 0x15be2b78d7e8e03))) (q (q (w 0x12ca38fc53105a1 0x7863f284af03c2 0x10b429a8c111031 0x2d5468844af86ae) (w 0x1e263218c8a8a6b 0x29e2428c3c5123d 0xbe43a3486d8d9e 0x402437c70d0f52)) (q (w 0xfe4080485190a2 0x16543678d4e90f3 0x226e2ca8e1e90ff 0x33433a867110dd) (w 0x347439087c919a2 0x19c63bf89c90476 0x33233ac42d0201 0x2aea3e4c6390c86))))) (q (q (q (q (w 0x2cfc008486f8eba 0xecc19848b39696 0x11c6238841e91eb 0x1422488c64f1a65) (w 0x20e2489c4e51366 0x1c140804925827e 0x24de0b58e308e0b 0x24fe1af83b319a5)) (q (w 0x2b5243dc3d310f5 0x128425483c702ca 0xf1e1e989c706be 0xf4e21684af0969) (w 0x28a24a2c10f15f1 0x1f9444b8d5f0a7a 0x256e3b183d88a7b 0x14f63f286650a79))) (q (q (w 0x6321f8c3f10a7d 0x2e7c5b1418d8c76 0x37b231dc7850c92 0x182c5a649e98c92) (w 0x140a504c10b140f 0x31a45ec44e389c6 0x2dec5f983fa941f 0xebc08043fb85ce)) (q (w 0x12c01e85049423 0x284e2a987188097 0x285636784e50371 0x287626f863d0345) (w 0x28562ca8a1519ad 0x18fc1cb8cc30015 0x28563f48a1d142a 0x389a092c75f0249)))) (q (q (q (w 0x140378df51c52 0x13d2510c4cd0a3e 0x86c69a865d0a1e 0x147c2918cc30c16) (w 0x1400485950fd2 0x341c0054a5d942a 0x29c63f4846f072e 0xc4a40bc4e1102d)) (q (w 0x285650a8a5d14e2 0x297601e803b0755 0xc4a538c2d90e31 0x341a556c7e9072e) (w 0x2ab4066831308de 0x140a556c7e90ebe 0x53c0a38791097e 0x5425e8502956f))) (q (q (w 0x2adc37082d10022 0x1b8416844318862 0x4255bc14718ca 0x2b0e0a78b4b15ee) (w 0x1b3c569c75d11dd 0x2b0c2ca8431156e 0x2b0e31b8c948863 0x167c20485311606)) (q (w 0x28543f48aad0862 0x14c636788e28863 0x1482556c59f1691 0x31340a94ad5828e) (w 0x8ac0698ee50cba 0x182c5198a070436 0x147c3f482251986 0x3ac08041538a46)))))))) (q (q (q (q (q (q (q (w 0x4542d18b4895bb 0x86c115865d1972 0x330c3058a33140e 0x148c5568153044a) (w 0x1fa450a84310a3e 0x2d5a10dc32902a7 0x29fa112ce61072e 0x89413483978eba)) (q (w 0x2d5a112c7e90b3e 0x1644305867d0c7e 0x54c3f4821b044a 0x86e3ea8b5682a7) (w 0x86c5ab83eb17d1 0x9fa112c3b9138a 0x7f43a787511926 0x2a1c31083e90f7a))) (q (q (w 0x1f5442a872117d2 0x1d6c544846f0476 0x87c4ba83b9138a 0x32721f4c2271256) (w 0xd7c56d83f90936 0xfa408043eb8772 0x29ec4e2822507d6 0x2d5a112c39702a6)) (q (w 0x8ec1cb43e988de 0xfae1f4875b1512 0xebc4d6842d0a69 0x2d6419944318fc2) (w 0x201c5fd82a5080a 0x1dc447e8827108e 0x27cc74589b9049a 0x253c2eb8a8114aa)))) (q (q (q (w 0x2d82199ca7d1256 0x1dcc53f449b876e 0x27143ad875d1512 0x2664199c3330a47) (w 0x17ec4ba820d0446 0xd4c04985b68a6b 0x14d425881bf06b6 0x25d42f880e301de)) (q (w 0x126c1f58a870bf6 0x24e53d894f07d2 0x12c62b085231d15 0x26e44a785d703da) (w 0x80c258453593e6 0x24c464892b1372 0xfa42eb849b13e6 0x2a1c2fd8975129e))) (q (q (w 0x3a2a049ca7b07d6 0x126e35d89b51a36 0x12c614a89b90ac2 0x6bc32ececf0b61) (w 0x27cc1db8c85012e 0x17c41f485d70962 0x17ec4ba89c5083e 0x24ac10183eb150e)) (q (w 0x1972258c94f14f6 0x37fa04bc3b7012e 0x148c4f98a7d1d16 0x25c4a785d70cbb) (w 0x17c41f484b101c6 0x25d44e2809307fa 0x29ec1f58a870bf6 0xa1c050832c812f))))) (q (q (q (q (w 0x88c642865c8143 0x271404983fd012e 0x17ec4ba894f0bae 0x29ec11283eb150e) (w 0x3982049c21b02a6 0x29463a804d0b26 0x27145798085083e 0xb3c5ab404d86b6)) (q (w 0x2d5a04bc999010b 0xa1c054832d0e52 0xfa44e28097083e 0x107c0c540979332) (w 0x29610683491032 0x2a60df802d0b6d 0x62e54486210235 0xff4217875b17a2))) (q (q (w 0x13449582030152 0x175c37c80971186 0xfac5438a7b129e 0x27144cc80a5041a) (w 0x13405088c2812f 0x393c544892b0e52 0x170c412875b0df2 0xfa42eb83fd083e)) (q (w 0x2714052820d13e6 0x54c04b404d810a 0x199a042c093044a 0x23ec59786310316) (w 0x271416c849b0ee2 0xcca04bc1ed0bae 0x2861f487d51192 0x25c3ad841f1512)))) (q (q (q (w 0xfac54389c5010a 0x8944a7815314f6 0x1f5446440858126 0x1d6c29a841f1512) (w 0x253c1f489c5012e 0x2664052804c8153 0x271404280ef0152 0x8944a7815314f6)) (q (w 0x1fc4194404d8126 0x26644e28a890332 0x29ec07180a90eb6 0x216049822502a6) (w 0x2a240cc86191cf1 0x1344e289990eb6 0x3bc050404d810a 0x1d6c054841f1512))) (q (q (w 0x2a1c4e2804d012e 0x253c0a98a7b07d6 0x390a026c093044a 0x29fc3ea88130da2) (w 0x1d6c3ae85231512 0x25d40268357138a 0xfac543894f10d6 0x1360a98a7b044a)) (q (w 0xd6c25683fd17a1 0x32e431081d10462 0xebc3ea891f01d6 0x25d40fc85fb16ae) (w 0x2a1c026810108be 0x253c2eb83e907d6 0x54c4e28a7b044a 0x216136895e809b)))))) (q (q (q (q (q (w 0x12b4768845b17bd 0x25e0b2809a8127 0x30c32c806b15a9 0x1d1c36d83070e32) (w 0x25c11885990e92 0x32ec0e8874f0bd6 0x1f5448f80eb1972 0x1194215835f075e)) (q (w 0x9ec20e88190852 0xfe41928323050e 0x119464e8cd70482 0xd7c1d7824107f2) (w 0x279c6cf40978852 0xebc2148097193e 0x64698409786be 0x2860a9804d012e))) (q (q (w 0x313464f8b330125 0x25c050846f0faa 0xebc02681530eb6 0x1cc2049c10106be) (w 0x1414367805f0a4e 0x39042cc8747137a 0x1c3c2d58b5d0462 0x6c42d6826b08de)) (q (w 0x33642568037025e 0xf4c25784310382 0x26b42168dbd1ba2 0xd7c049881b0fc2) (w 0x1340a98101075e 0x1363af8a8e806f 0x2a32049c75f1515 0x1a246e940978ebe)))) (q (q (q (w 0x23a42778c428143 0x168462f875906d2 0xe3436582a90d4e 0x2c4439987230d3a) (w 0x1f8c6018a3b145a 0x1b1c34480a10f9a 0x28664b8d63136e 0x28ac6b187cd1c41)) (q (w 0x2946768a28814b 0x382c75a40a18142 0x10345ce40a588ae 0x3ae2678a788153) (w 0x1724097c5eb0f15 0x67c1b385a7181e 0x1d9407582630f22 0x8fc01982db0032))) (q (q (w 0x1ccc34d869d14c2 0x2044498bed1ac6 0x3a2436386891622 0x169c60740eb8142) (w 0x1a24131819f06ce 0xe842e5418b8d8e 0x6c63ed81e48333 0x21da081c1031549)) (q (w 0xcc0c58791025e 0xb6c385869b0d3a 0x4be34488930d8e 0x1c241b28bbb16a5) (w 0xb540978a6105ce 0x1a24363830b0102 0x4be4a489cd1d12 0x2a9c09787651515))))) (q (q (q (q (w 0x2844a486891126 0x2860508bed01d6 0x3272075c24d1a19 0x103452d412f88d6) (w 0x17c42bc8eb28317 0x4020dfc6670cd6 0x22144ba41e58002 0x32cc39c85dc8437)) (q (w 0x1b343ba8a7b1366 0x3bb2111ca2d139a 0x88c54586cd1006 0x251a111c6cd1aee) (w 0x35aa112cb0f0002 0xf5a11fc5830b1a 0x394415889eb044a 0xf6c264816f1ad6))) (q (q (w 0x88c050823f0bba 0xc44366877b0a7a 0x402112ca2b1452 0x33d4354862702b2) (w 0x8942f0864b1322 0x14f45118223068e 0x28a45158df91476 0x13842648d6a82b3)) (q (w 0xf5a112c50d0a16 0x5d601f885b02ea 0xa1428587390d6d 0x41427483d700ca) (w 0x36a42d8852d0222 0x14f44db8607128a 0x28a433286cd0ef6 0x17f471042418b42)))) (q (q (q (w 0x27aa154c1590446 0x399c4bf88070fd6 0x287c3ca85d3121e 0x25b467380e30bf6) (w 0x17842f482410b62 0x288c0508a2f0f1a 0x18840ac82230a7a 0x28a4366877b0552)) (q (w 0xa3453887448483 0x89401e82b117de 0x195c11f87231ca2 0x19943e687990482) (w 0x197c36680a10ef6 0x16e4514878d0446 0x28e20acc2a902b2 0x6620acc1591d12))) (q (q (w 0x6660ac822301ba 0x89654382d714f1 0x27ca11fc66514f1 0x13342ee42418cca) (w 0x33041768739118e 0x1d4c2d28b1104c6 0x357c3f282230d9a 0xaa60ac84e518ca)) (q (w 0x1ce43bd81990d6d 0xaa420388c70372 0x56436684e518ca 0x2c8a154cd5f0fca) (w 0x251464d87531982 0x29041548c38859f 0x2c62154cd5f0fca 0x24ac2f888c30e72))))))) (q (q (q (q (q (q (w 0x22a43ca836715d2 0x111c443890f075a 0xde45f38b7d100e 0x39842ef871101c6) (w 0x26640a68e2b0d2e 0x1a54354840d049a 0x6646fe810113e6 0x167c3bd83b5077e)) (q (w 0x29f453c89c5040a 0x88c36680a1129e 0x6661548d5f02b2 0x664176c3c108c5) (w 0x357c3ec8a8702b2 0xed458a41998eca 0x2542185c19902b2 0x26cc3ff4323919e))) (q (q (w 0x16e42728dfd0a62 0xefc4678d5f0446 0xcce0ac86cd0ef6 0xd84496833d0925) (w 0x1d540a4844709d2 0x1be416788e71782 0x10344cd83f112ee 0xc8c4fa8cb70d52)) (q (w 0x88c0508a97151a 0x4041548d5f0fb2 0x1b343bd83bf0616 0x1d940cc833302b2) (w 0x5241998a888293 0x3b220cccd5f0f9a 0x237c223811701ba 0x174413a815f0a16)))) (q (q (q (w 0x24e4443881f0b32 0x28f402780590316 0x1034544824d07b2 0x28143f28a53040a) (w 0xed40808c091b32 0x88c0ac86cd0ef6 0x357c3e680a11566 0x13fc46f40dd8292)) (q (w 0x6fc14583a11642 0x296c38e88cb1ca2 0xf642d88d470c0e 0x28140508ab30446) (w 0xed4080840d1b32 0x30240ac86cd0ef6 0x1f943e6814914a6 0x2f0446f418b9abe))) (q (q (w 0x261c0c587530b46 0x2a2406e80e301da 0x1b343bd83b50202 0x1f94529820502b2) (w 0x1f340a481990446 0x7433340dd9abe 0x207c465890f02be 0x14fc52d8807110e)) (q (w 0x81420685fb01da 0xb3c544401d849a 0x3664502801d130e 0x2acc11183d901ba) (w 0x218c0808ac70142 0x294c60486cd02b2 0x357c3f287cd0292 0x741768960803b))))) (q (q (q (q (w 0x357c3e6814902b2 0x34546a58e18803b 0x2f9c56283fd050a 0x11445b380e31312) (w 0x26ac38b85e10bda 0x52c38e8aa7064e 0x142c26885670ce6 0x279c1ca8d291aba)) (q (w 0xf445298c351a86 0x40400e86d30ef6 0xc441a380191b9a 0x178438e40a189ca) (w 0x26242b885b11a8e 0x1c415888df0d6e 0x167c27280a100ca 0x312c369877b068e))) (q (q (w 0x14f41eb40a1803a 0xe5459385b101f2 0x2ddc62540dd8b46 0xdf20a4c39507ae) (w 0x1c620a5c059067a 0x52c49c4159860a 0x42e985990252 0x294c33b8aa7040a)) (q (w 0x142c2728c4a8317 0x25841c883fd0316 0x524587836301fe 0x28450280dd0a7a) (w 0x1b4c3bd80191ca6 0x1ada0a4c01d1a86 0x8da0c5cbef0e76 0x222c46982e30c52)))) (q (q (q (w 0x207c412882715c6 0x176c0948161130e 0x81400085d30846 0x1d1455387251cca) (w 0x13ec0ac818b1292 0x2f44b08d470a02 0xe540d28b0f01fe 0x13c2d1800d13ce)) (q (w 0x2b3c2518a530292 0x28450280dd0f3a 0x350c00e86d30ef6 0x1c72000c0191ca6) (w 0xa3430386191ca2 0x1e74000843d087e 0x37400683950946 0x350c369877b0142))) (q (q (w 0xd8c1f74001803a 0x5664a48aa681bb 0x24e45be8887121a 0xf5c5e5807313b6) (w 0x1b4c3bd839514a6 0x2845028e531566 0x37408081490b46 0x14f400e80190002)) (q (w 0x1ac02f88de8003 0x1b4c274836081bb 0x13442cc850c8293 0x1b4c4f38149158a) (w 0x44c1eb41498002 0x4da0c5cd2d0b6e 0x4de2bc8aa707b2 0x1c747658acf0cee)))))) (q (q (q (q (q (w 0x62c5918547130e 0x142427484e1158a 0x24e419e89e70a1a 0x2a820ccca53140a) (w 0x2b3c2c1871d026e 0x69661d867714a6 0x294c5028939067a 0x2b14274850b0992)) (q (w 0x14f40a4819909a2 0xe546a1877b0142 0x1b4c4f38001003a 0x41408883d6837f) (w 0x4dc2d089870b62 0x335456785830e3a 0x294c5028939067a 0x2b14274850b0992))) (q (q (w 0x14f40a4819909a2 0xe546a1877b0142 0x1b4c4f38001003a 0x130209bc949037e) (w 0x16bc0c58753119a 0x1b4c3bd801d072a 0x5242a381a48293 0xcf46a189e70a02)) (q (w 0x409b80dd1272 0x14f452980a1140a 0x2a9c2e9814a8317 0x8041c8860b07fa) (w 0x25841eb871d0252 0x16cc03787570b42 0x13a4270817511be 0x5242ee85031532)))) (q (q (q (w 0x644f3801d072a 0x28450286d30ef6 0x37449c853d14a6 0x5260c58001026e) (w 0xff40a585d302b1 0x281400c85ad0722 0x1dec050839507ae 0x80436988cd0eaa)) (q (w 0x14f452980dd1272 0xec1888a990252 0x134446f806312c2 0x7409b80010292) (w 0x222c6228c088297 0x4440ae8987104a 0x4a40a58eb301c6 0xf5c18882011532))) (q (q (w 0x237c031803b12c2 0xcf40c5814909a2 0x4dc02780dd1272 0x2814000853d14a6) (w 0x1b4c6a1877b0142 0x1302000c01d072a 0x16e0bc806700b6 0x2a22033c8830201)) (q (w 0x2cbc2e140018002 0x2c59184d68143 0x1adc762850a81bb 0x1d9c00041378a12) (w 0x3412000c01d1bf2 0x283c080401d8e5a 0x52e09d8d7c8293 0x259a0acc5a117f1))))) (q (q (q (q (w 0x93440541758422 0x66658781008317 0x6e20d2c7c50f4d 0x29a477d41bf9d0a) (w 0x3baa100c58b0b02 0x384c50142238016 0xec0238136846f 0x44c0a1866e826f)) (q (w 0x8dc4f642a99aae 0x88e0088222846f 0x1e4a158c53d1481 0xb3e07684151012) (w 0x2a32176c3cb0201 0x251a185c99f0c82 0x36a2191c94f1712 0x5142e443278c1e))) (q (q (w 0x114c5f343338b4e 0x132c7838cda86c3 0x140ee43698b1a 0x16cc39b8b0f1c7a) (w 0x36cc26786df0002 0xdf62688e3c86f3 0x16c21d0c61b1935 0xc63c086050062)) (q (w 0x4021d7ce950f49 0x162421043cb8856 0xfa637d84f487a7 0x2eca1f5ccb10201) (w 0x351c3f343ef9d56 0x1d8450043f996da 0x1e1404d44218a7a 0x4ec68c44238e9e)))) (q (q (q (w 0x10b66a989f28857 0x2efa217cbbf13e5 0x10f64f98431820a 0x167c6a98b231a59) (w 0x26bc05c83ae887f 0xebe3ee877f0f96 0x31945c389e905a1 0x101c64d88af028e)) (q (w 0x27ac22fc9af0b3e 0x181c6a98ddc88c7 0x118c235c59f0c32 0x33c4417446393e6) (w 0x5045268a83093a 0x355c45744938b3e 0x40428c8c4d028e 0x167c249894310d6))) (q (q (w 0x25a41d78a0308de 0x40462683f88937 0x167c249894310d6 0x280c32f849b0a9a) (w 0x27ca1fcc969075e 0x51c62688af036e 0x25a443581010a32 0xebe1d78a0308de)) (q (w 0x70c324864f1bb9 0x118c1fc83af1286 0x70408041c393d6 0x70e0e184f08383) (w 0x70a1d7c74f0b65 0x281429e8a010842 0xfe63ae89fa8387 0x70c4fb89f310fe))))))))) (q (q (q (q (q (q (q (q (w 0x14f450089af140a 0x14f4500875b0387 0x52e26f814a8843 0x3a2a231c6cf1b85) (w 0xcd216ac9b505aa 0x43c5d444939aea 0x65e26781968937 0x22ba251c6cf0a71)) (q (w 0x167c6a38c6f1312 0x16bc01d8c6c895f 0x37745b284c9095e 0x12be021859f1aa6) (w 0x1fba088c1110201 0x36ac3de44b18c7a 0x194c31244cd8e52 0x9063e6824089af))) (q (q (w 0x2814000876313f5 0x10345c142418482 0x14a43248da489df 0xd8e1b1810089f7) (w 0x2b9227fc5f317a1 0x1efa280c6ff0afa 0x1f841bd45198902 0xf161e2810086f7)) (q (w 0x682291c13f0621 0x95c0804535983e 0xe2e1c5810084af 0x4021c7c38f0201) (w 0x107408043b5876a 0x10a62148100883b 0x402085c10b0201 0xe4c08043918722)))) (q (q (q (w 0x4561b681148727 0x40207fc0ff0201 0xe1c0804107820e 0x44e0898100870f) (w 0x4021c4c3890201 0x97408043c38786 0xec61d8810084bb 0x4021d9c3b30201)) (q (w 0xdb421d435f86be 0xe061c081008877 0x4021c1c3830201 0x994080425f84be) (w 0x14e657e810084cb 0xf5a1eec36d07b9 0xdb413343d786da 0x9be1b6826e84cf))) (q (q (w 0x4022b3cb050201 0x3004080457196d2 0x160643481008afb 0x4022c5ccb90201) (w 0x33ac08045a79942 0x174665481008b57 0x4022edccad0201 0xbf408045dd9826)) (q (w 0x1096212810085fb 0x110a2f4cc810201 0x295c080444386da 0xb2616481008bd7) (w 0x4021efc3df0201 0x1e6c08045fd95f6 0x18c641d81008c4b 0x40232bc8a50201))))) (q (q (q (q (w 0xb2c0804659923e 0x19766d381008597 0x402339cd890201 0x3dc080467798d2) (w 0x1a9e1b68df281ef 0x4020dbc1b70201 0x26fc08046c79bd2 0x1b364f081008d97)) (q (w 0x4020aac1550201 0x231408046d390b6 0x1bee5cc81008dbf 0x40238ec36d1a11) (w 0x25c4080472399be 0x1cce42581008e4b 0x40238ac36d0e29 0x38d408044d389a6))) (q (q (w 0xb5e1b682d68e73 0x4021b5c36d06d5 0xdb44ac473b938e 0x1e2e1b68ee48ee7) (w 0x4023c9caf10201 0xdb405f4799990e 0x2f605e8100817f 0x35ca3cdcb5d0201)) (q (w 0x313408047a786da 0xfd61b683f48f8b 0x33e2198c3310201 0xdb41fb47cb86da) (w 0x1f76549810087ef 0x4023ffc36d18b1 0x21cc08040818102 0x202e6cf81009013)))) (q (q (q (w 0x40205dc0bb0201 0x2084080426d84da 0xf261e481009027 0x402301c36d0c05) (w 0x1b04080466f8cde 0x206e49f81008d83 0x4021e3c3c70201 0x7840804085810a)) (q (w 0x208647a810083c3 0x77241dc9370201 0x282408041dd86da 0x8961b682249097) (w 0x402154c2a90201 0xdb40cb41019a8a 0x1d2c2a286a2832f 0x54c545436d8e12))) (q (q (w 0x15141ce8a948a8b 0x25435b439d9516 0x1cb45c5874d0ea6 0x256275864f0dea) (w 0xcb22a2c5e70325 0xb842208c0d094a 0x110664d8ea885c3 0x1552252c59f1aa5)) (q (w 0x3f4290485b8c7e 0x167c59b48639936 0x21ce3b18ab890d3 0x21de0098869156d) (w 0x237c706875b14dd 0x167c2038e0310b6 0x27543eb485b90ee 0x28c243bc87d0c6e)))))) (q (q (q (q (q (w 0x21dc243487f8ec2 0x21de2cf8b37143a 0x12fa345c68b16c9 0x55c69680f91142) (w 0x224e3ad88de9107 0x1e2a452c4371599 0x1c7c2e548c59842 0x102445981510dc2)) (q (w 0x21a442d859f02a3 0x2bdc37080148813 0x23a238fc86901a6 0x216c0db88c98ed6) (w 0x452466cb3b10ee 0x1c7c20488cd1842 0x59c62d44098b3e 0x22cc44184bd16ca))) (q (q (w 0x3e469688690b3e 0x59e43b81571142 0x3f40a885951b89 0x216c2cf81670812) (w 0x1d84537415190d2 0x167c0a885b082cf 0x2f6c3ae848682a3 0x17fc3058e0d143a)) (q (w 0x1f4c10c415182a2 0x16543f48ae08433 0x1eec25087c28813 0x1e1432487ba890f) (w 0xf861f085c68943 0x2f947048d811931 0x2040f2471f82a2 0x216e0a88a408103)))) (q (q (q (w 0x21a627286d71715 0x1a6a43bc63f1c1d 0x220e26587090db6 0x2a62459cad718b9) (w 0x45478d3f0ec6 0x22542a08702919b 0x2a522a0c40d0f2a 0x2a3c00087038626)) (q (w 0x12b247ac7ab0ec6 0x241a1a4c7d50692 0x14f452149078db6 0x43b58a8e923f) (w 0x39d4515492b952a 0x24ae54a87cd1256 0x24ae49588f51531 0x2fa249bc7cd07d5))) (q (q (w 0x290c09289c910da 0x14f454a486d8546 0x3492436ca4310da 0x1cdc513493f820a) (w 0x187a4a4c2451b66 0x1b6c0cb49598a8e 0x16844a4820112b2 0x105a100c2451b66)) (q (w 0x259e4a485a11a6e 0x8040828379082d 0x167c2d082451292 0x1594005420192ce) (w 0x151c2c1822286f3 0x25246d985a112cf 0x25fe20a880092e3 0x25c40cb86c90249))))) (q (q (q (q (w 0x88a0cbc2010b3e 0x2cb428485490aca 0x16843a984cf0dc6 0x25246d982450e6e) (w 0x1a9c38983788403 0x65c36d87530a12 0x9144a48737099e 0x65e1008db30b42)) (q (w 0x25240cb89670cb9 0x36820cbcdb30b42 0x18c25f42018d92 0x1dca1bcc50d0a06) (w 0x29bc261850900ee 0x17446d98245097e 0x1b6c0cb89dd099e 0x1b263b38a228cbb))) (q (q (w 0x1a8c1f48019015a 0x1dd43bd873d02e6 0x24fc29e8d3f0972 0x179c2f082011a4a) (w 0x160c2a380110c0a 0x9146d989dd06f2 0x14242738197178e 0xfa626786db00c6)) (q (w 0x139c1f489d11255 0x197403182010a12 0x4921f4c4cf0db6 0x18c100850909ce) (w 0x80626783e90db6 0x142430f80770e29 0x80425f852d0986 0x1b6c1bc85470b2a)))) (q (q (q (w 0x174449f8bc713ba 0x133c1228db3032e 0x3a4c383838c832f 0x21ac4a842018c3e) (w 0x7f21bcc977152e 0x2b2c4c189350c56 0x1cf43dd8665159a 0x1120fec5990e6a)) (q (w 0x260c51b81f9082a 0x26041d4895d1596 0x1bc412382b50556 0x7f6027819703fa) (w 0x34fc191876707b1 0x65c0fe85d312ba 0xc8e4668a9483fb 0x2914553851b1459))) (q (q (w 0x34fc5c4841503ea 0x25e449789530a7a 0xc8c0fe8aa3154a 0x4942cc8595032e) (w 0x35c2e687590d12 0x9408a80790f16 0x178430285e51a4a 0x16642c182010b42)) (q (w 0x142428185470b2a 0x17c436d8197099e 0x34945cd8c0e81af 0x187c0fac5a10bca) (w 0x307427a8e531a16 0xfa63ae897c83fb 0x21ac25cc75d12ad 0x802371c1970cbb))))))) (q (q (q (q (q (q (w 0x1b6c2678d8d1d96 0x1b8c43786f1944a 0xfa632f84e507d2 0xde43838c570249) (w 0x65c267875f07d2 0x1834049437981ae 0xfa40fe80d687d3 0x1fa444d41fd86f2)) (q (w 0x33440b81248dc7 0x1e2389c5ef099e 0x180c1168d25004a 0x133c2b986e30d0a) (w 0x28fc2ca86db032e 0x1d7c389422d8fd2 0x34920fec1fd0c16 0x133c03880250c06))) (q (q (w 0x1a163af89508c07 0x2a72371c2b304cd 0x1c5627287138eba 0x35c1bc81fd02a2) (w 0x2b2c167898283fb 0x1bf439e877512ba 0x94017850d0d46 0x228c36d8197099e)) (q (w 0xb3e4518245142e 0x187c66d824707e1 0xde60a886f10bc2 0x1dec1c2836904cd) (w 0xda666d86db1a7e 0x2b2c4c183791545 0x1434013836912ba 0x178430f895919b6)))) (q (q (q (w 0x54427286f1059e 0x35c36d8197099e 0x342c27a42cf83fa 0x1bf470343698a3e) (w 0xacc4038745121e 0x245452782670a7e 0x180c60e856d045a 0x133c71e84f509fa)) (q (w 0xb3c06b85f10db6 0x91c4c1819712ba 0x802159c1fd1596 0xacc2708bdb03ea) (w 0x7f406b83690db6 0x1b8c3a241f5859e 0xbc2b68e3d122a 0x1c1c74f82d7082e))) (q (q (w 0x133c0fa8ecb1bde 0x2a540cb80d70db6 0x2fda0fac2cf03fa 0x2dba159c6fd065e) (w 0xacc3a443698fa6 0x8b452781f706d2 0x2b2c27e8c1d0ada 0xce43518e3d09ea)) (q (w 0x260c54a81f51ca6 0x1b6c0cb84cf12ba 0x7d616781fd01ae 0x307438387d90e81) (w 0x13d427e856d1c1a 0xb3c0fa80011c7a 0x35e36d84cf01ae 0x1944418a3f0c3d))))) (q (q (q (q (w 0x34946f781dd0ea6 0x35c00287ff07ee 0x35e36d8197099e 0x1d4c2d18e9d0229) (w 0x133c06b85af0b6e 0x4206bc6db032e 0x130444180651b2e 0x36a43a985a10d4e)) (q (w 0x133c12285af06de 0x2e8a0eec0d70db6 0x88c35384c10b06 0x1b6c26782450b46) (w 0x442c184e283eb 0x8b65698a6e83fb 0xad41558b450d6e 0x166439a873d00f2))) (q (q (w 0x14242818bd30d36 0x349407e84bf0986 0x7f40cb824503ea 0x35c0ee86190c0e) (w 0x241a0fac4cf0db6 0x77430381f50c06 0x35e36d84cf01ae 0x88c0fe84d30a4d)) (q (w 0x2efc69281590ea6 0x2f436d82450222 0x8020acc4cf01ae 0x130428185af0b2a) (w 0x91425f85210a4e 0x133c06b80bd0db6 0x163477f41dd82b2 0x1d4c2fe41f583fa)))) (q (q (q (w 0x7d40ee41fd89a6 0x1b6c06b81fd099e 0xe247208b7883bb 0x1d5469281f58d46) (w 0x1b6c0fe852d1ace 0x16bc2f080bd048a 0x7742d084cf01ae 0x4945b783228403)) (q (w 0x179410087350f76 0x14b46b386891dfe 0x2f412286db03fa 0x133c06b85af0bc2) (w 0x7d2100c1dd0b42 0x3bfc69282010e7a 0x7f42968d670eaa 0x178405e82450db6))) (q (q (w 0x168426780d70b5e 0xe2435141f583ba 0x8063ba877b0e7a 0x7f42968eff03ea) (w 0x168469280bd048a 0x133c36d80d703ba 0x332413e892e83eb 0x393a0ecc1df03b2)) (q (w 0x24d42e981d91832 0xc8c4b2895d1546 0x142401d8039024a 0x1a246b3820103ea) (w 0x38c2f78159032e 0x179c2f085f11a4a 0x16642bc85a10b5e 0x7f40ee852d1dfe)))))) (q (q (q (q (q (w 0x1b6c06b80bd048a 0xe0c3ac4159899e 0x16bc2f2815917a6 0x35c0ee85a11a4a) (w 0x88a06bc6db099e 0x9ca0acc5a30b42 0x1d6c55340498092 0x7763b58a9c83b3)) (q (w 0x28aa0fac6550631 0x1c9c18c41fd8ebe 0x88e3ea810c8403 0x202a139cb8f0f79) (w 0xaae1af86fb050e 0x1092159c9d11529 0x28da167c79d0e56 0x3abc3fe43238ed6))) (q (q (w 0x1ed4711419b8336 0x397c6ee43398efe 0xb564da8e8b05aa 0x341a1b4c15113e5) (w 0xda4278436f8fa6 0xde62bd833e86d3 0x10341b48bb513ed 0x37721c1c1c313da)) (q (w 0x340c3278649087a 0x27ca1fbc75f13ea 0x27ac3ca85f108be 0x27dc0f9849508a2) (w 0x28143af89f506d2 0x25a40e189ed081a 0x27aa267c8870706 0x133c4c6876105ea)))) (q (q (q (w 0x133e502875f13ea 0x1a3437e8b1d13f1 0xdcc44a89fb048e 0x10343b8875d0d76) (w 0x133c5be81c313da 0xfdc3b089ea86e7 0x27dc1b985d71286 0xe0c4b48a0506d2)) (q (w 0x2e7c6e4852c86e7 0x377430386490f0a 0x250c4f9843d087e 0x27dc4d785d7085a) (w 0x1d7c4fa859f06d2 0x19242178ddc87ef 0x11444f588eb0c9e 0x4144c681f3092a))) (q (q (w 0x167c1b489f719fe 0x2252216c75f13ea 0xbc6206849905e2 0x27ac329814d0b91) (w 0x27b42638449131a 0x27d41a383f8885f 0xde416943f98ebe 0x188427f866b0a6e)) (q (w 0x1fdc42b89f307f2 0x126418782f1085e 0x10b44a1820504ea 0x23ec4468b2f07ee) (w 0xe0c4b4837311fa 0x28140e189ed081a 0xda44fb89ef13fa 0x1d6c3af89f50b3e))))) (q (q (q (q (w 0x1d7c16a89f486e7 0x27cc23582ca85ab 0x1d7c4fa875b140a 0x8dc5da437386e6) (w 0x27dc210837312d2 0xb5211bc78d06d2 0x18840c283470f0a 0x189c50f89fb088e)) (q (w 0x28140e1875d13da 0xda44fb875b0ee2 0x24245c9875f13ea 0x3c3c4fd4185846e) (w 0x27cc3b0875d13d6 0x27dc0c285d71286 0x1d7c4fa859f06d2 0x2c8c63288ae830b))) (q (q (w 0x167c22f840709ca 0x126c65588ae8387 0x181c3c28649173e 0x70c74582d50fda) (w 0xfdc3b886bb012a 0x1d7450289eb13f6 0x6144b4875b0ec2 0x27d411b89091726)) (q (w 0x1d6c50241858ebe 0xb4432480308387 0x35544d784af09ce 0x167c4f981851406) (w 0x6160e1875f13ea 0x6160c282411401 0x70e41a8b4b09e5 0x70a11bc2d305b9)))) (q (q (q (w 0x124a0e1c0010a52 0x1262120c55d081a 0x2dfa05ac0b5016e 0x123c43640b78c22) (w 0x1e003854285a7 0x2b3416ac7651529 0xda61e7818485bb 0xdce52f80011b09)) (q (w 0x50c2db8a631041 0x2920a1c81b0216 0x2582052cbc30ff6 0xa1c23e43798eb6) (w 0x945ec4287829e 0x1b3c2cc89148707 0x29942c68bea879f 0x25443089e50f6a))) (q (q (w 0x21a423184e504f2 0x1c844a08b8f0d9e 0x25843af8951129e 0x8fa13cc4b90eb6) (w 0x35c53c43f78fb2 0x1f7c338831287f3 0xa9e153892b024a 0x2b8c47e888d0399)) (q (w 0x73647d8b2f11e6 0x1d6c210c86d1531 0x10be495848f085b 0x54425e8daf1709) (w 0xf1436f83df0bfa 0xf7e2cf85db1496 0x13dc6188aeb14f5 0xf7c2cf810b078a)))))))) (q (q (q (q (q (q (q (w 0x151407b43df885e 0x19dc25e83cb083a 0x10ac2ed86c71496 0x2d92215c10b078a) (w 0x4fc0be803f807e 0xf7a21ec10b078a 0x176c21e842b09b2 0x3c0c28243df885e)) (q (w 0x11263e883ea887f 0x612163c2c70309 0x1b04215425f84be 0x22844ea445f878a) (w 0x11f601b8a2888d7 0x11f4031806f0855 0x5f223ec42f0ec2 0x6dc653449396a2))) (q (q (w 0x26dc2498135027e 0x14c45624493878a 0xdc3b084928937 0x162a249c47d085e) (w 0x340c51444af8282 0x167c2b8809b0bc2 0x1d843c6865f0d8e 0x10bc23e84930216)) (q (w 0x10f40a4447d87be 0x19d40a4c3c50216 0x9b6217847d04da 0x10aa23ec0d71509) (w 0x50421b442b887a 0xf14542806f02fa 0x10f6136842f020e 0x277c5428b630b95)))) (q (q (q (w 0x29ba249ca6f027e 0x10aa09ac135027e 0x9b42178acd087a 0xfac03385da887b) (w 0x19e217843d0856 0x11244ef84290235 0x31fc01c832c887b 0x129c25487b302fe)) (q (w 0x1bc3378bb88073 0x41c002817d004e 0x129e0b58850865b 0xb82086c8130219) (w 0xa440ce87590f6e 0x43412e82650702 0x60411384a90156 0x41c19685c1094e))) (q (q (w 0x194c327842b000a 0x21e425783c5087a 0x10a423483cb0cea 0x1ef2055c44913be) (w 0xf140c084a90846 0xf2c21484690cbe 0x21e4055872f0cea 0x117c083844913be)) (q (w 0x1d3c3de4107800a 0x4d429088390072 0x24440c980f7020e 0xf2c1e286530c92) (w 0x1cbc2148469083a 0x11244ef88790156 0x11244ef84290236 0x9b4217806707be))))) (q (q (q (q (w 0x1c9201cc42f0292 0x19e62486cb0116 0x2de2045c3c50f31 0xd7c055c0390b72) (w 0x28b2045c4490116 0x1d9400c40f783ba 0x22e01c87930116 0x16dc2d8889d0cdd)) (q (w 0x25e40f1892e820f 0x28b2086c27d133a 0x14f405541498ec2 0xf141e381e08157) (w 0x77601b80aa8327 0x10a452584650325 0x1ab20c9c0ab0116 0x1f9c2f582ab183a))) (q (q (w 0x2a140cb8107113a 0xf2c33a80390b72 0x10a4232881b02aa 0x22c5258879025e) (w 0x774055835f078a 0x292c39940398326 0x42c01c80ab0456 0x18603081848073)) (q (w 0x28a2045c4970f29 0x12745b28a4d16c6 0x55c2358ca7027e 0x21ec50d84928157) (w 0x11ac653813f0156 0x329a055cdd702ae 0x2aa083c8e91316 0x2ae6eb8107124a)))) (q (q (q (w 0x612097cf090cc1 0x21ec54241558586 0x42055c0ab0ec2 0x2d920c9c6170c0a) (w 0x4fc05581dd96c6 0x126a055cdd7001e 0x3c320f0c5b916ee 0x89e32786f50e9a)) (q (w 0x15ac368854916a6 0x12844e6845b19e6 0x1ae2132c7210faa 0x11bc3a685cf1b7e) (w 0x215478680a308e6 0x1f54390864f09d6 0x2d4c2878a7a84db 0x1c8413284a104da))) (q (q (w 0x3ada132c9cd0faa 0x9961328a8b0002 0x52600081491545 0x29ea136c46314f5) (w 0x24c0a4872110d2 0x2a2a0a4c0011546 0x1884329868f184a 0x103c1368a8a8523)) (q (w 0x23c456f8291133a 0x1adc26e86210eaa 0x52472d87710e42 0x9b60008aa30d12) (w 0xa463de8b7117e1 0x91c1fe81110721 0xa7c24c8be112f2 0x8ca14fc1eb188a)))))) (q (q (q (q (q (w 0x31448c824d0222 0xc1c2a785530d22 0x24bc2c987450dfa 0x2a9414f832f067a) (w 0x211c46a82910f8e 0x1dc447e88f3111a 0x26746238b5303d6 0x1c8404a86530c92)) (q (w 0x1d341328a45030a 0x2a6c0a48e5b0eaa 0x9c40008aa30d12 0x2a8c049895304da) (w 0xf3c53d40c58002 0x7bc49781110722 0x104c47e8979111a 0x1dc455283fd081a))) (q (q (w 0x111c3e381eb0dde 0x349c18c8cd1133a 0x1a2472d80c516be 0x1c844e6874d0eaa) (w 0x45518149030a 0x3164a98265148a 0x2d4a0a4c3b9055d 0xb420f7c6510c96)) (q (w 0x139c2cf8d8d0062 0x113419b88528063 0x115c68084950932 0x3a7c17d87a48467) (w 0x9b63878d2a84cb 0x6740ac8ed305cd 0xa4611d870d0e52 0x3362f086170199)))) (q (q (q (w 0x1dac5bc8001151d 0xed4244429f872a 0x26740f589528557 0x1a144ae42af8e2e) (w 0x260c0fb895c8587 0x2a9c0a88a8885c3 0x2da196c5d705f7 0x1dfc6a840b78fbe)) (q (w 0xf160a888c28703 0x230a1e3c4c91185 0xf141444245848a 0x34fc5848a6e8513) (w 0xa2446f43cf897a 0x9141e384db079e 0x14c44614245897a 0xf1e56984bd0513))) (q (q (w 0x16c410280e306c1 0x237c42489bb081a 0x1dec40187e505da 0x224437388e90eea) (w 0x924122890105ca 0x9263c684bd0b3e 0x242c4dd82430115 0x236446b8897100e)) (q (w 0x1dac4d8824d136e 0x1314124818503ca 0x23bc46082451202 0xf1c4ef859f0002) (w 0x230a045c4bd11ce 0x277c04589e31a5e 0x11aa045c4bd078e 0x22e25e808b0512))))) (q (q (q (q (w 0x22a121c75f14dd 0x476a42458ebe 0x914144c9df0493 0x22e42e808b097a) (w 0x16e42988d2f0459 0xa22116c8d11186 0x8b611688e707ce 0x268c59c829110e9)) (q (w 0x14f453780b9185e 0x149c3bf826d08d2 0x91646887e1045a 0x224a136c1e50309) (w 0x14f452f4245848a 0x14842968527048a 0x5a42e54245845a 0x2f640b387d90ef2))) (q (q (w 0x130425f808b194e 0x297a0b3c8d1045a 0x59c473875f1b9e 0x8b4290852d0a4e) (w 0x1da41b9416791a2 0x1484293852d0ebe 0x186c08a4169845a 0xa462d982898b5e)) (q (w 0x1dd436c86e704da 0x2cac730426d8fb2 0x30a42e642e583ca 0x14d447d8117165e) (w 0x20a21b9c5d70ee2 0x140c02786210af2 0x36147308ac5068e 0x23041b986bb0d7a)))) (q (q (q (w 0x17c417281850e72 0x130c5ec85af01c6 0x14842968527097e 0x9b453785d7040a) (w 0x8b4260816711fe 0x9144638c991202 0x239c468808b0792 0xa245ec424582d2)) (q (w 0x59c0b488e7048a 0x8b426088d10116 0x5a6374818482cf 0x8b2122c76d053d) (w 0x18fc3e4422d8026 0x7be32081ee84db 0x20ea06ec10f01b9 0x147c72f416f82de))) (q (q (w 0xa7e23983488513 0x274a111c4730445 0xd7c40542e582a2 0xade53b82b68693) (w 0x50a06cc0d91c95 0x87402d41438072 0xb3e3cf82ce80b7 0x6121b9c3d50309)) (q (w 0xd340c243c78dce 0xd3e1a78184869b 0x61212cc2590309 0xd0c0c2425784ae) (w 0xd5e1ab81848687 0x6121e4c6eb0309 0x1b440c243cf8dba 0xf7e36b818487ab))))))) (q (q (q (q (w 0x6121dfc3bf0309 0xedc0c243d187a2 0xf0e1e18184876f 0x6121acc3590309) (w 0x1d40c24345868a 0x1de03b818480eb 0x612036c06d0309 0x1740c2406980d2)) (q (w 0x196032818480bb 0x61212ec25d0309 0xec40c243bd877a 0xaee15d81848763) (w 0x61213dc27b0309 0xa0c0c24285850a 0x96e12d81848507 0x612130c2610309))) (q (q (w 0xad40c2407180e2 0xa061408184856b 0x612176c2ed0309 0xaf40c242bf857e) (w 0xb161628184857b 0xa320c2c2c10309 0xa54147428d852a 0x9ae14a826a851f)) (q (w 0xd72133c29504cd 0xa5403c42c1852a 0xd7614a83dc80f3 0x345a14ac29507ad) (w 0x35c46143d78be6 0x1a7c180826687bb 0xd5c16243e78d36 0x107603b8508881f)))) (q (q (q (w 0x2f642f880e31835 0x175c260808b0b5e 0x5a403a84668847 0x13c2bc84228857) (w 0x24a410185090a06 0x2d4c20e88ff0856 0x22c4618169101e 0x149c2968521097e)) (q (w 0x10ae1ee88c08847 0x239a217ccdd0749 0x10f63af8761194e 0x41e4738761020d) (w 0x10f2224c6c30855 0x1d7c0ab81070262 0x4c6190828c820f 0x10f61af83b30f31))) (q (q (w 0x11361b983c71c6d 0x447783c11191 0x322222bc10714de 0x22c22b877d0fc6) (w 0x148426081670f1a 0x29bc000846b0a5a 0x29bc4408157020e 0x1b641f34107820e)) (w 0xa6c25f86b087cf 0xa6e46f84c30e42 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,5030552625516973389041000359534712),(3,819742003801809029),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,17047003262),(13,10330573015638421454853),(14,9445881510652964102334),(17,7181353014),(24,9335052418625299865762),(27,106115153993780),(28,12953264180),(31,118207567437959),(32,62266801009150399167463567),(33,140202431144134),(34,1785067464824099328253309839679496),(36,896320791733747847),(37,936859236566360199),(38,126458199482470),(45,522459663867091640850098307217),(46,79723788034088),(48,84121834545192),(50,110510113611816),(51,5172529480954918044955637892317236),(52,79723788017704),(54,84121834528808),(56,110510113595432),(58,110510650499112),(59,110511187370024),(60,5608458792079585214505),(61,548888),(64,69822218027972258880102425),(65,141295700901952),(66,138546787024920),(69,108311694327940),(70,7563957791726800871560),(72,8117504253867792375965),(73,123159664599136),(74,9408884439713444389047),(75,125358687854692),(77,9298167939327006572692),(78,2150158270771006118245676664365097),(80,194067829268500),(81,1153061708313116883),(82,29233155023826909103109874083126882960977139220486),(84,563000535318700068),(85,532377692619515245143386022020),(86,636377351706632984446465417281),(88,3568263527607189246879915393821370851401130001),(90,11806281034482084618249),(91,139103322087612),(92,1148557006153949346),(93,828762947891413044),(94,13154541620),(95,5111711971772292256281481385705525),(98,5172588922933246288015333293555800),(100,515045321926098099812703469702),(102,9335056925524334592086),(104,1878058225996693540),(106,69521167673658756234920070),(107,1876169),(108,1017933926738600083),(109,16711753912),(110,119860593139845),(111,20937491029981659904123799625613516830),(114,1148545463832068262),(117,15385071003414905135145),(121,19949194611137382822494212),(123,126458871070816),(125,9408974512256620175567),(127,10000425012),(128,120960373202996),(129,138555176222816),(131,84122438516868),(133,10268876852),(134,1008893188419747873),(136,10537312308),(137,10000310324),(138,5756068780064155664437),(141,1148539963723579554),(146,15436791929),(149,1157562005848268896),(151,1139531115670732864),(152,860287595594170409),(154,9150553418602596302968),(155,70126220915305778919956615),(161,990892534208340020),(164,7932969250889076621465),(165,968387732828315801),(168,15101255881),(169,123708011634809),(170,8560118003803140194344),(172,14161658060),(179,80273342496892),(180,15638011944),(183,689133765310586932),(186,7674561691126296838279),(189,7121267459154894831764),(193,7748434234164989026331),(194,8560081975006121230376),(195,311992928758686608703401328670),(197,37782658398028115235643424),(198,9224385467181551575197),(199,8080498149338322731155),(200,968376734893375635),(201,139103053660295),(203,15369576601),(204,136904768167988),(205,8296198800915111078605751807377433),(206,15436906723),(207,108312969494662),(208,36573843362444225194147860),(209,14899929286),(210,9408979025201693687970),(216,1139547610023682263),(219,118210989957172),(220,1044949476249747589),(222,1035937873579024425),(223,8560302679977648242821),(224,846777896961876020),(225,1121520016971981000),(226,36573843362462369485029408),(228,184724061036560),(229,968363538605678655),(230,513166580471830881938801490689076650016800),(234,122607224676495),(235,57429880105953286979477646),(236,139653010104416),(238,7933005264290718040196),(240,69823399088004176815374468),(242,8412152194057900466201),(244,84628054184645643940839441),(247,1004420928095117408),(250,9408911459111648346271),(253,11806479192864413949969),(254,117659958976566),(256,1148542714449092798),(266,1148541613527785625),(267,140204712886460),(268,1148541613997547665),(269,60452046936892939467923487),(273,140204511338671),(274,8523359642335434473525),(275,9408884439713444389057),(278,89619191332988),(281,1012731670886960647221872500768),(283,29231426687488808817564277442019747744960854876185),(284,14647012062339038109700),(285,140204712976574),(286,140202833838287),(287,140754200215638),(288,63144820480370397701593152072028954656),(289,1116972980930379863),(290,1753143),(292,1121476580557750359),(293,140204712624301),(296,569514685130579030131716055190),(297,10773348923201055662084),(298,1139548160719028412),(299,95118829191208),(300,95118829854760),(301,125905692565544),(302,90718635196456),(303,125905154768936),(304,125905155432488),(305,8560329705974398378119),(306,77380587624843534990278776),(307,774709854475821097),(308,1040455223410835663),(309,1026915284114505769),(310,1148541615004549206),(311,1026915284114505781),(313,77380661420844620061180066),(314,96718677692073663508422681),(315,89464348038143194538647559),(316,860288144343244824),(317,100617059360808),(318,711654512695975969),(319,963880279541031001),(320,100616522227752),(321,127005875298344),(322,127004801294376),(323,7932924208295196221575),(324,127008962724045),(326,819750800901324841),(327,1035923583015108649),(328,76472306605925352959148085),(329,1035927981531652230),(330,7084382990301290471465),(331,15638257784),(332,1711436584655921197),(333,8560329661988497031294),(335,1148524020469530799),(337,14362787961),(339,1139534415145410646),(340,120958628175924),(341,1148554809278128180),(342,1148541614467260563),(343,1008893188150665249),(344,16711745600),(345,136354878636152),(346,101715899654184),(347,7121271975400315388054),(348,11806479192864682352657),(349,128105520898088),(350,6789194543930004275240),(351,8560118009300832780328),(352,7084346957107567919145),(353,136353804386328),(354,8560118009300832550952),(355,8560118009300698333224),(356,990910128676118580),(357,120960708747316),(358,905324690440110213),(359,626467785730337810705343070260),(360,8043748802220925706402),(361,140202095419478),(362,136353804181624),(363,1139537709519003701),(366,139654621479032),(367,1153058403603497092),(368,9150287705672744706081),(369,106390084249006641569308697),(370,1035951624051941510),(371,102266259734690),(373,96725429056282854917668884),(374,136901613223976),(376,114859759342582636816474144),(377,14905541226988472623148),(378,140202162446495),(379,123708883902597),(380,105016045478050),(381,139652406165600),(382,623979815286658157105034461236),(387,138554371768461),(389,8412728730129971986462),(390,32038895664264827327799312),(392,127008023060630),(393,17047404665),(395,120410952949913),(396,1148548762098712766),(397,631425288912419899384035377314),(401,136351656640615),(403,15100780691),(404,14362935417),(405,131402243891334),(406,9371914332641690329113),(408,7084378487251285475380),(409,122060220391571),(410,517282369375186869726752533728843304239136),(412,77078356057357582922604706),(413,9298194966416557285481),(416,139102650605716),(417,106114751782952),(418,11879702568),(419,127008492937417),(420,7121267465752837111860),(422,106114751766568),(423,11879686184),(424,74961592138865116760277112),(427,12953460776),(428,11879456808),(430,9150449853403419287593),(431,12282388532),(432,38385793119740276307656724),(433,12013690932),(436,106115288473640),(437,619038332069011620116506787893),(438,9445777926760680521892),(439,140202833731774),(440,160950945671151468505186172948),(441,136901614051368),(444,139648178266136),(445,139102986444973),(446,70126184003803228830482565),(447,139650862153783),(448,1153061709319610556),(449,118210654445701),(450,76775349870719781553152165),(451,103916265185332),(452,101715899752500),(453,846777896962129972),(454,8707908163813708087502),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(459,15436677241),(460,1157563659410915452),(461,574474001627545014367587459225),(462,963876435411075158),(464,139101711081605),(471,16845930644),(472,101717106917416),(473,101717107744820),(474,136901614297140),(475,106115288719400),(477,139653010604128),(478,101717107744808),(479,136901614297128),(481,106115287646248),(482,1013428123457339524),(483,16712015912),(484,136904835670056),(485,106115556941876),(486,106393404901632339075596320),(487,15638241320),(488,136902151184424),(489,76473265886179324631203985),(490,15638257704),(491,106390084249004992301891615),(492,139646433239129),(493,1040449725382860936),(494,125903880372356),(495,128108608430120),(496,584376917737195185381775278217),(497,1153045214564393105),(499,75264081897717701884157993),(500,1139532216121892960),(501,140754199715892),(502,7932969247039242313863),(503,1031445275578392782),(504,4612122896730717134873),(505,140202162643094),(506,7564047874164373119029),(507,139104932773974),(508,15369683030),(509,5172492350612421461391375986802809),(511,122105418783588687511167017),(512,37782658519626953905217568),(514,1387177408666705956),(515,968389382095954055),(516,1013428127148810399),(519,8560158546095525396520),(520,4612140917726900461600),(523,1117012568382709880),(524,9445795929614452318384),(525,9408956488510449180792),(526,8560194582591139160104),(527,869298643609600157),(528,117656200593472),(529,64985740206965421769695272),(530,1139514621251829812),(531,9445872497402972487837),(532,106115557072948),(533,80273342496868),(534,117655865049152),(535,77380661366775036320866470),(536,112713432015001),(537,84628054292737532555853841),(538,74961333834901890245099640),(539,136351656697976),(540,9408978992213727133853),(541,7084401006900166230069),(542,103366375186484),(543,8043685748527271575685),(544,74961518288809287799062648),(545,1135011021691519029),(546,139652339056761),(548,5387052824449145184297),(549,14352044306644888551455),(550,136904298405928),(551,732932442866639390052555554857),(557,1148544911525945506),(558,14429167637),(560,1117002665260949529),(562,869299743725289634),(564,1148524020670759074),(568,7121303503895436451997),(571,860288145685758111),(573,77077212197062438848536726),(574,16644874360),(577,77078356052853981348880541),(579,9408965508355497402529),(582,140754468610253),(590,118211594215559),(591,140203236565158),(592,1153061708313092311),(593,1148544913673625776),(594,140202162643145),(600,1121520017039089871),(603,80273342496835),(604,126454038732824),(605,17114833101),(607,896305396087570564),(609,124804368744580),(611,11806479192865621934111),(614,9445881521099062771887),(619,9445881501853313941663),(621,1026932878649892996),(630,140752589529248),(631,1265580219130355732),(633,1035941177416278150),(634,1035945575865442438),(635,1026936177184374916),(637,1148544363515273416),(639,37782510954695860020543520),(640,2535551293664240172732358511034385),(647,9408879921819226218658),(648,138553901629564),(649,14765711381),(650,2988723844902211919876),(651,708130115216726802933680914454),(652,1153061707037728927),(653,38388006873149807557795872),(654,15053020595190753755202),(657,1040449724912705671),(658,106390084249003342296252433),(661,8523395679382683246727),(663,7932928714643804045465),(667,12986944728738331992096),(668,138002199257140),(670,2040001),(671,11363757328497979400217),(672,114861382656080365515874348),(674,995397782834741403),(682,1148541614937571529),(684,120960709066900),(687,76775054655261157344133270),(688,36573843362444225194131464),(689,7933005262641651941521),(691,120960373170228),(692,1153061706769506511),(695,126457260597391),(697,1035950524204638342),(698,7416460413524660895889),(702,846777897297674292),(703,123708212748441),(704,1121496923536261172),(706,62569327638966539927036037),(709,1148524020133707828),(715,3837377668280903606292),(723,846777894210412596),(724,1017935026518900883),(725,1148518520964980788),(730,26598581879519061372772374),(733,693275137271941077268154187784),(735,42540001953666992496906763517642219716),(737,235299515310100),(744,115461875507252),(750,828760199582089268),(751,8412697197792869286036),(753,67103426737414140121596054),(756,6789203547829985910836),(762,240188176162233718429179961366),(764,102266460979345),(766,115462210887732),(768,140202430685341),(777,77078171598925696362324088),(778,1139537164662710374),(782,139103322169492),(786,6789203555527171481652),(787,563003284097843229),(792,81922609283100),(794,4612172442925433061408),(797,5172559208745083154613084496306308),(811,7416419867933874888756),(812,9408708773485896532020),(814,69518843001056065634082845),(816,140754468692168),(817,19949194611138482535448580),(818,17181909193),(825,9482765972356923072564),(826,139101174472756),(832,1153045214363574432),(837,7933036810931808010375),(839,9408663734191356371094),(841,1391669466240679972),(842,1044962121035858006),(843,120410952949910),(844,26599578003701240913141779),(852,4686035998006323879967),(855,5172633488774476053746941877870742),(858,860288146155643045),(868,105565331120192),(870,8117513257766230212660),(873,896305396288897076),(874,38385793119739175319576596),(880,123709756727446),(886,9150634525732254580777),(887,36573843362462369619345440),(889,1337626270712234020),(890,9408884439714182652111),(891,11806353092076256960529),(892,100615985537171),(896,1148541613997547677),(897,139654621478998),(898,77078282130749906077515828),(905,126458870571104),(906,8265109729456038027360),(908,1135037413527748780),(909,4685909879624235917343),(910,864795044049289269),(911,139103322169532),(913,9371774752391269875764),(914,77075441242078467832651828),(920,1144045712428351662),(923,7785431311701242953865),(925,140754199961652),(927,1144037465621373086),(955,1153061709319733421),(964,1153061707440578720),(965,5756068781163868618805),(968,7932987261437885997188),(971,106390084249003342497554457),(973,103366442246196),(977,9408979015856448528546),(979,564564133899063447984381394997),(982,140204712845519),(983,1157563659545469103),(984,1157563659545428159),(991,1153061707037786271),(994,1148524020133584948),(997,41875144485144063628145144922815725621),(1003,122060556394658),(1006,81922609283096),(1013,93091014645392451370721300),(1014,140203236565127),(1015,1121520017173348559),(1016,1004420927826411550),(1017,1787965337157812228),(1018,77380550686333686760472748),(1019,1751958533056086060),(1020,139653278367799),(1021,1823994134176776196),(1022,15089733919008555704326),(1023,702645114753835061),(1024,229252201357332),(1025,17114800360),(1026,3514653),(1027,3547445),(1028,123709756219444),(1030,9408807852679108116639),(1032,106390084249006641569603613),(1034,936859236700397701),(1036,106115355779234),(1037,100616321048628),(1042,3514649),(1043,3547417),(1045,77077359874610465344946338),(1046,3547421),(1047,13758783636),(1049,3547423),(1051,3252517),(1054,968374535534575763),(1055,8560226111637156855941),(1057,3449129),(1058,3481897),(1059,3547433),(1061,1013422629590343732),(1062,1783483730447679532),(1063,9371954918371362455710),(1066,1148544913472233662),(1068,1148557008301211796),(1069,123709488103488),(1071,563003283292266516),(1073,66498484149187421605634182),(1077,563003283292266521),(1078,140202094542912),(1079,138553901154425),(1080,968389382498754719),(1081,136354877923448),(1082,819735405523927161),(1083,9445881507353758130336),(1084,869298643609600052),(1085,16711688345),(1086,1040455223679312073),(1087,126456051998822),(1088,1121524410118881412),(1090,4685909879623765975069),(1094,3547457),(1095,1148544913740734662),(1099,16711688375),(1100,7895909108658213396501),(1103,14610298737421724516418),(1106,139654621216888),(1108,11806208974137992618001),(1109,1139548160517742812),(1110,80273342496875),(1112,1153060609606852828),(1113,497707513132654136691491266646),(1118,9334921797192467628192),(1119,7932969247039242313876),(1120,1026900988382969956),(1121,109960961769604),(1122,66498668413960677508685877),(1123,864771401797632064),(1127,136904768413849),(1131,3481957),(1133,1153047412447191216),(1134,1387177409069359124),(1135,1143994578694602878),(1137,1044962120633180246),(1138,6789226075723727536263),(1139,963850593599782998),(1140,819735405523927094),(1141,999917328870596761),(1142,828750302635278469),(1143,1035908187637710950),(1146,14362337366),(1147,2629913),(1148,37782510954694208404062237),(1151,684627416702812184),(1152,1008886589873487968),(1153,38388006895680449608409117),(1154,229256563753020),(1158,11806353092076122742801),(1160,9408956492909435781240),(1161,70126220901794979031302280),(1166,1153060607593250989),(1167,136903559659584),(1168,16980582632),(1170,1040449725516685447),(1171,16980582584),(1172,657604719426961424),(1173,117658012811350),(1176,7932928714642126086279),(1177,1040445876622377156),(1179,140204443902004),(1186,115462211084421),(1189,1035953266741813289),(1190,9150490359409638965264),(1196,9298167940976811319452),(1197,139644889735257),(1202,74960817064825511073480744),(1205,1148557008100360354),(1209,1387164214124421140),(1215,1878069767647240212),(1223,77078245372370848803291298),(1225,8486470657789723353222),(1227,711649014467035166),(1234,8486470663288422318214),(1240,13134545706772720951337),(1241,8523364146487838040226),(1248,1040455222470844551),(1249,1153060606586363965),(1253,8449613206687204286623),(1255,84628054391829918900232200),(1256,16644882519),(1259,139654620758071),(1260,5192928277476289123064483268444294),(1261,1387164214594281513),(1268,140202431144086),(1272,1134992872366907445),(1279,1035942826683719814),(1283,123708817088660),(1285,136904567087257),(1286,1026930674324283433),(1288,106115288719412),(1289,1135037413527888044),(1292,968375087236694163),(1293,1144029764140458105),(1295,4612122919274195460125),(1296,8301998716202987495557),(1305,1153045213423935648),(1306,1035941177416278183),(1325,1878056573977665577),(1326,855785096552194183),(1327,1117012568181407864),(1331,9150409303414520447096),(1333,9408979002109734609058),(1335,1116972980930379896),(1337,9445804950009323200717),(1345,9408708772937214402710),(1359,9408807852129016660127),(1365,1013431975908999325),(1370,140202833797270),(1376,1148544912062988454),(1377,9445746396616426447049),(1380,9445746396615218012313),(1384,4612100385331395133472),(1385,1035908187637710969),(1387,7416419867934143488133),(1388,12618009843414641926169),(1390,9408839382824301903924),(1391,3383639),(1393,3416445),(1395,37782658542160897846648864),(1396,1071984270166614182),(1398,14610298723676822274079),(1399,16846127252),(1402,1148536116573626521),(1407,833231906056503320),(1408,1148557009912430812),(1411,2398355985748044578848),(1413,9371914363979785339006),(1414,11806488200064943775769),(1417,106389051190802268360810527),(1421,1148536116573626518),(1423,1153061709118496958),(1425,121509860581509),(1426,9408668240539762811030),(1428,9408668240540568117398),(1431,3514721),(1432,123709152592029),(1434,1040449725517078678),(1438,1148536115969646727),(1440,8486529217774857560160),(1441,1121498015665127448),(1444,123709152665801),(1449,1008926177124515936),(1451,17047289977),(1452,14647012049144898576388),(1453,11806208975238309601309),(1455,9408965508355497320607),(1457,7933005284632488460420),(1458,14430027926),(1459,14765711508),(1461,17047142521),(1465,139102315061396),(1466,169882935853116),(1467,1040449724912705683),(1468,16644751542),(1469,1148524020670759033),(1470,3416373),(1472,7932955736241568268423),(1475,112713432014995),(1479,1148522920622260386),(1480,2398346974700163596320),(1482,13135149190224514719780),(1483,1013396238090027144),(1487,9224371956933029240979),(1488,855785096552300583),(1490,703187724824897537175839735820),(1491,101166009729078),(1494,4612100382582011887636),(1495,17047289911),(1496,37782658519624205663019028),(1497,14765711556),(1499,563003283292323869),(1502,240188780625143531241661005846),(1503,112713432014996),(1505,84628054238694337497210885),(1506,7416311777694326096017),(1510,1031449124137525401),(1511,1044947826982289544),(1512,37782510954696409776357408),(1514,127557107785864),(1515,37782510945687010961489952),(1516,14430011540),(1517,1117016417478754424),(1518,1126024165750956215),(1520,89464348029142593159110694),(1521,1143998427991883804),(1523,2398355985748044546068),(1524,9408884439711967797410),(1525,1153052362061512877),(1528,1153052362061488304),(1529,1148555905367113890),(1530,118210789040263),(1533,84628386437713650757320721),(1534,1153045214564786336),(1535,9408884439714115485872),(1538,13423263871),(1539,139103053660256),(1540,141303955308668),(1541,9445777913566272553133),(1542,9408974489714014150812),(1546,71333560125763489279221905),(1547,122060220588179),(1550,1135030266232430748),(1552,14765670533),(1553,9445881521098123124919),(1555,1148548761561579679),(1558,10330847766002486419478),(1559,1153061709319880894),(1561,14899929238),(1563,8412706204991989809284),(1566,8117414157133750182035),(1567,17047290038),(1568,1044961022799282309),(1570,11806479192864883712025),(1571,113260906135695),(1575,8301940165559205372040),(1576,26598581879519061104312340),(1577,137454121574547),(1579,129757876101316),(1582,824242854582845526),(1584,963857191877664901),(1585,125909182554260),(1586,118210789040275),(1587,9150553435095270719608),(1589,71939646596753318401589398),(1592,29319698045374845151289366),(1593,1153061707239112879),(1595,1121524412534521910),(1596,896317493198864519),(1597,123709488029855),(1598,77075810226508334890238102),(1601,9445881511201511907504),(1606,38388006873149807557607455),(1607,1153045214430175377),(1608,1153045214095073440),(1610,1153045214564942025),(1613,120959769223301),(1618,16711983288),(1621,1031445275376517253),(1623,9445804948359787126960),(1626,77075920911479125554020514),(1630,1135012671898640540),(1632,127008761307337),(1633,1153045214564819145),(1635,1153060608667254963),(1637,9408884439714182586569),(1638,140204444549304),(1639,1139516821281816738),(1640,1153061709118496990),(1643,17047535737),(1645,125907840344228),(1648,3800484180133484503060),(1649,17047683159),(1650,36573843362462369619247136),(1652,9445881505702342918306),(1655,136904298799288),(1661,7933050317332106633369),(1662,120410952949907),(1663,140202162249881),(1665,122060220588185),(1671,1153061709319749822),(1678,140203236532443),(1680,7932969247590541836447),(1681,119687567288493311217205314),(1683,77078245444448234050519202),(1686,120959769190533),(1687,16980582601),(1692,1607818055877165076),(1693,118211594543254),(1695,17114800329),(1696,14429757573),(1699,14094540948),(1700,1148544913002610895),(1702,7674777890300112208007),(1705,1148536116574019785),(1708,9150589481488032718968),(1709,76473708644070288323240056),(1712,62871559003799854209179781),(1715,122060220809351),(1716,14899929223),(1718,828750302635253896),(1719,1135026966690889852),(1720,968383331761438748),(1722,1711436584253612092),(1723,16712007905),(1724,968389382095757447),(1725,1139538264443338916),(1729,9150553421901131186296),(1731,32039854998555396720312336),(1733,1387144422915022868),(1734,139102650998985),(1735,139102315061401),(1736,9445881522747390484639),(1737,139102650605721),(1738,968389381894627487),(1741,1153061707239252158),(1745,1040453574143393993),(1748,14765236371),(1751,8265109703064537825376),(1752,1121520015696404532),(1754,1148541614467727495),(1755,8302025738900263403679),(1756,828750302635163781),(1757,123709890871496),(1760,16711983329),(1763,9298127387684947132540),(1765,138003474841748),(1773,120960708747417),(1775,11806353092076257116189),(1776,9445881511201579065520),(1778,69521425950599287018160262),(1779,7932928714642595979400),(1781,125908847091913),(1784,1153061707843354835),(1786,1044958822098567304),(1787,614073573708567749238702841976),(1789,140204712960220),(1792,8560302670631463428232),(1794,4464566977782614499369),(1798,16711950537),(1800,2150098845719447346883892655210500),(1803,138552827412601),(1806,77380661420840224095264902),(1812,8597146621932096512134),(1815,9150598493085333971064),(1817,633902378470284639525328380024),(1821,9408956494009484279928),(1824,60150848751903525773131908),(1826,1017936126030790834),(1827,84628054391829918900232212),(1830,1153061709319626942),(1831,84628386437713650757304337),(1832,127007486189734),(1834,9150490368207477612664),(1841,17114800357),(1844,8486529178192438960152),(1846,1139540462795194525),(1847,139653412798519),(1848,139653413257342),(1849,129757876101284),(1850,140754199961753),(1851,9187302795410767290504),(1853,84628054184646193696653319),(1854,8523220018653901873302),(1855,9408884439714383716527),(1856,1130507972356915350),(1857,8560226109437932413063),(1859,84628054292730935486103572),(1862,8412417925680926089244),(1863,1035937873579024485),(1864,1035953272043544681),(1867,1265567024185417748),(1868,16979828883),(1871,1139547059999326328),(1874,139103322087625),(1877,125908712800453),(1878,299612925157436709689281183769),(1879,84628054391816724827807751),(1883,136354475016279),(1884,77380661434337277001351325),(1885,136351656640599),(1887,136349643104280),(1888,1008890439170834528),(1893,16980336836),(1897,9408979012556504391863),(1899,9445872507300859060397),(1900,36573843403009611417649184),(1901,217903743264660562530653118484),(1902,864796144030818462),(1903,9445795937860856701104),(1911,1387190602873348132),(1912,8560226109437798195345),(1916,9408879935014238273736),(1919,1044949476249731207),(1921,119860794826885),(1922,122406174444903459155230726),(1924,141304223694912),(1927,8523364151435908800665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c47484bf1b29 0x2b44646851b0396 0x103446f81cb82ce 0x231c3e685f1040a) (w 0x230c29e86651766 0xf1448085d714de 0x59c08388ff0116 0x10340e544578b3e)) (q (w 0x237c3f288c7040a 0x17c40b388030eea 0x45459889011766 0x23fc2cf808b17b2) (w 0x2b4a22fc881020e 0x1e3c3338621068e 0x35c4608a5b01d6 0x23cc47d8b2f1186))) (q (q (w 0x59c22b84490ee2 0x2b4a231c45f14de 0x230c211816911c6 0x118c22f8a6f0b72) (w 0xa8414c830c8847 0x56c4b94299854a 0x201c57184050532 0x1dc447e88f3108e)) (q (w 0x115c4568449049a 0x80c22f8a6f02ce 0x10ac08388ff0846 0x12ac13d841e82b7) (w 0x5342368ba70756 0xd6c43a8395076e 0x7b44cb82031252 0x108c435801703be)))) (q (q (q (w 0x29bc0b388c702b6 0x5e08388ff08be 0x2b4c0adc3d50535 0x5c10284630eb6) (w 0x41c47f845f14de 0x5c1e28900802f 0xa663f182de802f 0x5c473875f14de)) (q (w 0xa861db84b28537 0x5c152c75f11cd 0xb7c29e8a6e85bf 0x200c46f42df918e) (w 0x5c47383c70eca 0x207c75780a4861b 0x34fc52d88df110e 0x230412686991186))) (q (q (w 0x22b425b830d07ce 0x239c2e984c30116 0x41c47f8205002e 0xa6c48082df081a) (w 0x5c473824302ce 0x22e3f18778802f 0x1dea052c24914dd 0x29bc00b83c705da)) (q (w 0x79414c890082cf 0x29bc052816707ba 0x29600b810711fe 0x23cc5718d750399) (w 0x23ec597866d0aba 0x23bc040815a82cf 0x1d843ad88e90eba 0x23fc00b80a50b72))))) (q (q (q (q (w 0x56e1e28901020e 0x7120e6c0a5054a 0x5a41634243840a 0x28640ad424986ae) (w 0x9e01382b502b7 0x56e1de806d02b5 0x2a1a14cc3b7081d 0xd6411a429b81ae)) (q (w 0x37d40c08b230272 0xef469682cd058a 0x371a0c0c29909a2 0x26cc188850900e2) (w 0x2a1c4f18e1709ca 0xa6c55886c30676 0xe9412c8464854b 0x14ba15ac3b702aa))) (q (q (w 0xa040e642df877a 0x1dc435d82a4861b 0x3b46c58b7d11e6 0x29446978a4086b7) (w 0xf0c25643c58a7a 0x255c43d8a4887bb 0xd1417343e78002 0x178c5424345869e)) (q (w 0x103e294851f13be 0x11021bec00506f9 0x167c30d8b73080e 0x10ae3e38eb88847) (w 0x112638484d50d45 0x155c17f802b04cd 0x4f40e6402b8d42 0x7320bfcd6d02fe)))) (q (q (q (w 0x73217fc17f14ba 0x22fc47683ed01ea 0x3d60a083b9043e 0xfb608780fd0399) (w 0x2aa231c2590579 0x53c1d5446780c2 0x34ec128446b8502 0x732128c59f16ca)) (q (w 0x39c1bb447381f2 0x178406985b68913 0x1940388b531202 0x140c284858d0b06) (w 0x12940218b5281a7 0x28b43b38493954e 0x34c26884c90f22 0x2d041888da309ca))) (q (q (w 0x167c4e686bb0d86 0x35c54d85d51516 0x124a24ac5d714f6 0x124e27284c90eb6) (w 0x2d4c01285e10b6d 0x160c2cc803b00f2 0x140c28480d30b1a 0xc446d184e50926)) (q (w 0x2a2c389859f0d9e 0x175c53d81570baa 0x34e23782a080f3 0xa860db80bd1201) (w 0x6741b38e4505a1 0x26cc2e4890116ca 0x273426884c90f22 0x326a249c59f080e)))))) (q (q (q (q (q (w 0x181c31d44979646 0x126e25284970086 0x273424d84a516a5 0x254c0828bbf0126) (w 0x1c5402144a780f2 0x129e2538a7a8953 0x1de2255c45117cd 0x172c51a83ab0f6a)) (q (w 0x40a088eb0782 0x34fc53d44af9a76 0x129e2538aa30967 0x12de30c84d50b6d) (w 0x4ae3ba812b0ef5 0x28b40a089e90135 0x12f64928ec10ec2 0x36345a944bf8b3e))) (q (q (w 0x2a8c25284a9097e 0x455180930002 0x4ac3ae8aa28953 0x129c53d84a9153a) (w 0x129c25e87128953 0x3b042d844a78b3e 0x167c6a48925180e 0x3aac27386ec897b)) (q (w 0x3b046d789e916ca 0x301c2d885af1842 0x167c25384bd0f5a 0x129e049876f0952) (w 0x39d2128c14104a1 0x1dac5518a2d0f9a 0x129c5518001153a 0x32f414783a4894f)))) (q (q (q (w 0xd7c21e88e505fa 0xbf608580390766 0x29ea0c2c32f0309 0x1ada254c12b0792) (w 0x1072142c4e9050a 0xc442728daf09a2 0x24e049871307be 0x24c55183c90255)) (q (w 0x164c061409394f6 0x24e25380928257 0x13ca253c3df1225 0x12f628f8d470ffe) (w 0x2a8c049807912a5 0x1d8c55340938966 0x124c15044b38126 0x2a8c04981d88543))) (q (q (w 0x24e2598a9d0002 0x2aa0ecc7671459 0x167c1dc80051262 0x167c1b484668157) (w 0xe141334467800a 0xb9c1b282b4870b 0x5541a6834304de 0x9be1ef8283058a)) (q (w 0xb7c16283650689 0x1b6c5e742b5877a 0x36e40bf42df8996 0x39045fa80a482ff) (w 0x44c6a085808687 0xf261e4877a869b 0x167c20380d70541 0x124e1df83c88543))))) (q (q (q (q (w 0x24844938295078d 0x109c66382868967 0x15342a787ff0cb6 0xa4427b8d3b09b6) (w 0x34002814f1ad2 0x198449086d90b3e 0x43c05242878fb2 0x2692087c3411d32)) (q (w 0xfc06a42918b3e 0xe0a06ac0010b3e 0xec01f40298052 0x56e141815a807f) (w 0xa3a1a0c3b30e45 0x51c50c83a70642 0x1ad4162432186ce 0xb9a1c1c3ab0752))) (q (q (w 0x2e3c1b283ab04f6 0xd3c16344bf98fa 0x36c1e081d88983 0x76469f8aa683b3) (w 0xb120ecceb714f6 0x2a0a261c28307aa 0x552267c13306ce 0xa0403284d38706)) (q (w 0x138e1e38ccc89ab 0x13a61d282f9057d 0x27c05384970149 0x2d0406b8a7a89d7) (w 0x10662b2841889e3 0x10642c48edf0b9d 0xadc023828e89e7 0xd5c40c8353196a)))) (q (q (q (w 0x11e23784ad053e 0x10a443c827b0691 0x10942a384cc856f 0x1dfc38683810f42) (w 0x24007822c8693 0xd4e1db8046845b 0xe0623783b708d5 0x1940b482810531)) (q (w 0x5a439082848533 0x109614d8ab0850b 0x1c8428784a11add 0x1294437822d845a) (w 0x1c8414744cd950e 0x2a0c3a882230f7a 0x52623781490282 0x13de39385690e91))) (q (q (w 0xe2a27ec257057d 0x46c3a8842904ae 0x1964393864f090e 0x9ec217438b8786) (w 0xa6c19d442f8e52 0xa7e221829e8537 0x1c44184854b0e8d 0x3b5c16087468613)) (q (w 0x2474674433b8e62 0x99e01982668887 0xf3c385834f0e95 0xf3c12f86a2890f) (w 0x18fc6da8de48a43 0x136450984188a4f 0x3b742428bd9063a 0xab46818165039a))))))) (q (q (q (q (q (q (w 0x73c11e859f1b6a 0x1e1c43b8ab506de 0x18fc0d1856d0f76 0x3aac3848520855b) (w 0xb0618f82c0863b 0xc6a18fc6c514e5 0x1c845ff831b97d6 0x1f042b68526890b)) (q (w 0x148631f859f0346 0xda61b4822b0969 0x12d62ff86390d05 0x54008800b0399) (w 0x1d1a00ac5870017 0x20ba296c5910e22 0x2a297c367022a 0x14c6648868109da))) (q (q (w 0x2ff432186390015 0x1b400b45359466 0x964186406180c2 0x9741c7406d8706) (w 0xa040a780ba861b 0x76454540bb8762 0x94c41b88e083b3 0xe0e1de8de684a7)) (q (w 0xd6e4af835b1309 0x15022a1c70d0015 0x29c005425384a6 0x2c2c38de0814f) (w 0x1f4c1e7825f06da 0x12fc03682c684bf 0xd4c217841e80db 0x27a4005435388de)))) (q (q (q (w 0x110a1b6c14b0276 0x10e400586490c12 0x10ae3e387ad0856 0x1302217c857067d) (w 0xbe415e444384ae 0x1d7443f42f98746 0x1c2c1f082c68983 0x19242d2811b04b6)) (q (w 0xd5c64188db0016 0x2a1f0c7d502d2 0x11d426b87bf1816 0x1b223ac7d51906) (w 0xedc03b84cf0282 0x30c183874a80db 0x2bc118859900ea 0xd5c641847507c2))) (q (q (w 0x8c2183c7d502d2 0x32bc00585990c9a 0x31cc3fa8bf10e92 0x196443c8c0d0e52) (w 0x19d401c87d51906 0x130a1e5c4290796 0x4cc23c8061068a 0x2ba41de8c6b074a)) (q (w 0x18639083d50506 0x1bd4099c5910015 0x18fc668874d090a 0x14b21f0cd1d0fa6) (w 0x1eec139826d069e 0x1c8414186b30e9a 0x2a139c7d307aa 0x1c843ea84a1044e))))) (q (q (q (q (w 0xd24250800a844f 0x89a1a4c7ad0f8e 0x1f5439083d517e2 0xd1427e422786ae) (w 0xa0c1d28479171e 0x10a61ea835f0762 0xffe67283ff0ddd 0x1f0c1d68325051d)) (q (w 0x1aba192c7570092 0xffa23acb250eae 0x1fcc3fd82eb15da 0x47c02b888d100e) (w 0x6842b088fd0232 0x11d202bc1ed0ee2 0x466406814d0ea2 0x50447583250b99))) (q (q (w 0xbae47682fe823f 0x2c7c25186cf0635 0xbfe2ca87d30e42 0x4c624f87ed0261) (w 0xc6e558842b12f5 0x2a192c05f0399 0x1c843e98d1d063e 0x52467d8406863f)) (q (w 0xcc20a4c7d508de 0x1d746b843ff8c62 0x11d6302800a8857 0x121625d87ad12d6) (w 0x104c40885fb02cd 0x7320b3c8fb165e 0x260098009001e 0x253a007cd030971)))) (q (q (q (w 0x7fc0b340138bae 0x127e3b08a2882cf 0x126c5b18b8705a1 0x128600484a5092e) (w 0x127a267c7611471 0x2a1a26bc4c1068e 0x16a404d44fd890a 0x25d420f8c148a83)) (q (w 0x2f342ce894f10d6 0x1d0c34e84490e4e 0x3a44385825b090e 0x13c4242829b0d76) (w 0x46c16c87d506ae 0x3a344be441f8012 0x39a4224c4a110d6 0xa6c2cf80d70b8e))) (q (q (w 0x24ea2a4c009090a 0x17ec41385b7185a 0x1dc476c88fd0be2 0x152c2eb800e8a97) (w 0x34a007c5791a06 0x3c38940d38faa 0x14342cc810d10de 0x5c25084d100e2)) (q (w 0x359c2e38c17022e 0xe5c0b48c3305ea 0x2426b84850b3e 0x223413a8a40801f) (w 0x1e43b880c511fa 0xc642238a8704f2 0x89c1a382830d66 0x1214007872107aa)))))) (q (q (q (q (q (w 0x3e00484d71a06 0x1c9c1b28a350759 0x4360048d27131e 0x434740827b17e5) (w 0x1c9c51a410d8012 0x1a743aa8319075a 0x173c086870b04b6 0x31041008b22821b)) (q (w 0x38c00b82611956 0x45c0a7814718a2 0x94a086c59f021a 0xba4443801f15c6) (w 0x2e3c13a8b0717ce 0x8144ba810d088e 0x4c520886b081a 0x3a3c748841f129e))) (q (q (w 0x121414d84f10a92 0x3c35d84d71a06 0x1a34129410d8012 0x2c1c5f38635003e) (w 0xba413a888715c6 0x349c22382af018a 0xc6454f840d092a 0xa94520894f0e9a)) (q (w 0xd1c14186b315d2 0x1aec0868721044e 0x135c6818485001e 0x38c186400f8012) (w 0x45c0a381a1039a 0x7e05d83b106be 0x167c19886d30b9d 0x44c18640c58012)))) (q (q (q (w 0x2ec0628147039a 0x3c56e835f0762 0x1e9a007c00909ae 0xc1476e8369000e) (w 0x13dc20c83cf1426 0x1eec3078787068a 0x1484393823d039e 0x544242859f0a4e)) (q (w 0x1f4c29881a3156a 0xf541f040078012 0x1a406140c58012 0x8bc3d38087021b) (w 0x11bc6818345090e 0x1c23c8b8f0902 0x1f4c2908531156a 0x68c6da89ff0ade))) (q (q (w 0x314293823d0c1e 0x1e00481510b3e 0xaec26d802d0185 0x2f64117825f09ee) (w 0x1b4c15683450e0a 0x1c1c581cf0f0e 0x1c9c11e87bb0c1e 0x14842b789ff0a3e)) (q (w 0x14c4062852705ca 0x54455a8db50346 0x167c242800f0fa6 0x2427e40078012) (w 0x2d6473d87f2801f 0x2bb407780e7104e 0x3ab402b88fd066e 0xb610287710486))))) (q (q (q (q (w 0x67c3c28607173d 0x1c2c62b8e73071a 0x39fc34487ed1056 0x167c35d8a0d012a) (w 0x266202bc009000e 0x3ab401684470232 0x10344ba839700ae 0xd744a78a4110d6)) (q (w 0x16e41ca80230ede 0x135c681801314aa 0xe5a009c00f000e 0x135c009846f10aa) (w 0x15e32e842a8027 0xd1c2e384a110de 0x167c26b8d030026 0x1c4a009c009090a))) (q (q (w 0x4e0098a7b068e 0x35c01881e50109 0x167c2dc800f0b8e 0x3e0048013000e) (w 0x1b341b1819d0a81 0x2d8c06b84a10da6 0xd1c0db8d670b8e 0xe5a043c0090b3e)) (q (w 0x16e4681894f0102 0x1e34043849f000e 0x1212003c013001e 0x21c53d400f8012) (w 0x1e0038013001e 0x167c1348dbb1841 0x51c0e6839702a2 0x135c2cf8db5156a)))) (q (q (q (w 0x41a003c00702a2 0x3aac2ac400f8212 0x3a44384838c8027 0x193c324800b04c6) (w 0x2fc2040c6bb000e 0x1ee43da8479068a 0x1aec04087551702 0x1c32786490016)) (q (w 0x351a040c0090502 0x1332043c59f0216 0x2c25d8a510106 0x1eac003864f0c92) (w 0x2560828d468107 0x102c5528d9312f1 0x112c2174107881a 0x2c40e286ef08aa))) (q (q (w 0x223420684c705e2 0xf5c4798ae311fa 0x2c63b888fb165e 0x4fc2e584e7072d) (w 0x3e40848457124a 0x1dc5ea41098b3e 0x18424f411982d2 0x19240058119072e)) (q (w 0x46600480070c9e 0x163428184e50971 0x4644a781690992 0x1c32786490016) (w 0x51e25d8a868233 0x36342678f0f10dd 0x1924005859f028e 0x276a0a7c0070c9e)))))))) (q (q (q (q (q (q (q (w 0x13140cfc24d0d26 0x41425b85b714fa 0x2eda0d1c40d0c32 0x4246a341cf849a) (w 0x68c084c97511f2 0x192400586210b3e 0x28320d1c0070c9e 0x68c0dec1bd0512)) (q (w 0x193c324800b1482 0x2aa20d1c14f000e 0x172c21581cf0eba 0x65c2cf84c10282) (w 0x192400581a30862 0x53e0a780070c9e 0x53c0e7c4e51265 0x2c0d184c90b1a))) (q (q (w 0x53e003864f0c92 0x13242c681cf0971 0x193c324800b129e 0x53e08c814f000e) (w 0x2a1c28781490a21 0x2c0a784bb0232 0x24003864f0c92 0x167c04a81088347)) (q (w 0x193c324800b0c42 0x5242604109800e 0x4640d181090a1e 0x193c324800b029e) (w 0xa6a084c009000e 0x1c3278a87045a 0x143c25c41198faa 0x2c084894f029e)))) (q (q (q (w 0x24003864f0c92 0x79c04a89748213 0x2c2cf87ab0fe2 0x256003864f0c92) (w 0x5e404480f9002d 0x141427385c50192 0x10c413e80730b1e 0x2c32980950992)) (q (w 0x77c003864f0c92 0x141401d8016812b 0x12845c380dd16ca 0x132448b893b0b1e) (w 0x24f44a781f103ce 0x2c3298109012a 0x5e003864f0c92 0x1f745b189590d15))) (q (q (w 0x351c05e85af0222 0x253c0db8d8d0992 0x18fc2cf8017010e 0x1c32786490016) (w 0x2c40a340178012 0x1dc447d8b2f0cd6 0x192400585330c42 0x5c31f80790c9e)) (q (w 0x295400387ab0fe2 0xa0c07240879502 0x3746d481cc812b 0x21ac04089750c32) (w 0x21c25d8a87093e 0x193c324800b1482 0x1432040c017000e 0x38c2b0804f02d2))))) (q (q (q (q (w 0x19ac2f885790b6e 0x1dc447d8b2f0cce 0x18fc00b80790c42 0x192400580878992) (w 0x1e2a058c0070c9e 0x1c42a385b110c6 0xc442848503026e 0x24264859f09ca)) (q (w 0xa6c22485028193 0x1aec064858d01ae 0x2046c684c90162 0x1c32786490016) (w 0x51a040c01702ae 0x2a0452a802d081a 0x1eac3f88a41037a 0x1e432786490016))) (q (q (w 0xb6003863f002e 0x15c528835b099d 0x45c18885cb0942 0x17c42db80e30342) (w 0x1dc447d8b2f0cce 0x1e40ab86210b3e 0x13246c680170c7e 0x19240058081005a)) (q (w 0x252a02bc0070c9e 0x15c2c680d7039e 0x2c040802d0992 0xb6003864f0c92) (w 0x15e0168227072d 0x193c324800b010e 0x3a346b84081800e 0x35c43585030942)))) (q (q (q (w 0x20435d81190b1a 0x2c02b8d8d0992 0x5c003864f0c92 0x88c1fd4057805a) (w 0x1d343aa81b5035a 0x4c048802b0aae 0x19240058eab0e12 0x4e00480070c9e)) (q (w 0x1c446e58b7b0f79 0x1c8422d87470a9e 0xddc3ae80e314fe 0x25d40098a7d049a) (w 0x15e43ea808310d6 0x2cbc333866b0be2 0x1dc447e88fb100e 0x193c324800b0c42))) (q (q (w 0x5c003863f00f2 0x2402b802d091e 0x193c324800b037a 0x10aa009c057000e) (w 0x172c250808310d6 0x16dc07181a1022e 0x23ec59786670be2 0x1e4310859f0ee2)) (q (w 0xb424780170c7e 0x192400580130992 0x252a015c0070c9e 0x4c015850f01ae) (w 0x1924005802d00ae 0x4e00480070c9e 0x2efc431858f0d15 0x246c26486190942)))))) (q (q (q (q (q (w 0x80c0f687f112c6 0x2c32987ab03f2 0xae004864f0c92 0x2ec00f816707fd) (w 0x290424f87710762 0x2a1c52a863f00f2 0x12ec00b802b0026 0x1c32786490016)) (q (w 0x7c01b849e803f 0x1c00b802b0026 0x127c2148e90803f 0x193c324800b063a) (w 0x1c00b802b0026 0x51a00fc009003e 0x17c4164897505c6 0x1dc447d8b2f0cce))) (q (q (w 0x18fc03c800b0c42 0x16e400f81e51d56 0x192400b802b0026 0x7c0de80070c9e) (w 0x1c32786490016 0x2d8c34581cc803f 0x16bc05e811112b2 0x6dc6c684c91a8e)) (q (w 0x5c0158013003e 0x1924005863f0b3e 0x4e00480070c9e 0x13242c681cf0e25) (w 0x2c31f801314f6 0x1e003864f0c92 0x31a009c46d08d5 0x5e105808d014e)))) (q (q (q (w 0x9ec667401f86b2 0xb60038a888057 0x105c4a6801f1269 0x25ac25d8910803f) (w 0x1cf413240378012 0xff420b85831cda 0x2d8c51b83610a16 0x108c6d480e312ca)) (q (w 0x2b345b383a102d2 0x2a1402bc009006e 0x364c4ae82050be2 0x20e1e387748103) (w 0x20604080878fb2 0x30846ac80310869 0x269c542808d9b1a 0x260c01b8acd110a))) (q (q (w 0x12aa053c0090b3e 0x292058c0ed0816 0x2f62cf80f9124a 0x20604085f1014d) (w 0x2c040d286490a85 0x362053c0090f5a 0x37ac06cc00b033a 0x4541488d3b1b1a)) (q (w 0x3962cf878b0ffe 0x297a040c0870101 0x354c24d8441177e 0x21e004859f0836) (w 0x17c45668109950a 0x20456585fb1306 0x101c37c80a48233 0x2a1464d8767146e))))) (q (q (q (q (w 0x17c408c86a9134e 0x2b2c2cf85fb1306 0x12ac51b41198102 0x2d945df8c6701c6) (w 0x354c250849b14be 0x167c38d81f3159a 0x61424c41378012 0x117c443803f093a)) (q (w 0x237407e820516fa 0xdcc4c3801912c2 0x30843bd880301c6 0x10341e3859f16ce) (w 0xfe08c85f10bf6 0x38c10283611451 0x51e1e3877b077e 0xdcc0a38767128d))) (q (q (w 0xf1c5b3877b077e 0x4642f8803f081a 0x3f46bc845e828f 0x1d9c2cf896d1322) (w 0x167c5b38c210926 0x17ec0a3803f0d52 0xe9a01fc1190be2 0x2423b82e706ca)) (q (w 0x1dd42498398828f 0xfc5438149878e 0x77201fc0810232 0x2ae43b58a370df2) (w 0x4dc4d38d830622 0x10344c18a851936 0x34e44d840818012 0x3aac53e8119849a)))) (q (q (q (w 0x29fc54484fb0c9e 0x1314000840d0d52 0x2ecc5b380e31332 0x2a2209bc0090fae) (w 0x1f5c3298a7f0ec6 0x20409b80090002 0x4de2f8803f0bf6 0x28ec07e84070399)) (q (w 0x103435484ab130e 0x26820a7c0e30b3e 0x2a0c2c9ab0ec6 0x53c0c288710c96) (w 0x2d9c61084c91a7e 0x42cf87d71766 0x20410281370012 0x255a09bc5f10bf6))) (q (q (w 0x25ea0a7c97d020a 0x25820c2c955020a 0x19444e541a197c6 0x24f408289628347) (w 0x398c0d086a90346 0x38c0a78119030a 0x1f5c5d98b67098a 0x4dc0048001081a)) (q (w 0xfc2f885fb0102 0x2a1421184368103 0x2b2c2f88037159a 0x165a09bc9830102) (w 0xc420a7c6bf098a 0x55c5428b67118a 0x4620c2c1950b3e 0x35c55785af098a))))))) (q (q (q (q (q (q (w 0x3b40c28ab9150a 0x17c42cf81370816 0x11f45574137807e 0x260c20584c50232) (w 0x2f455c8acb1b26 0x16c461085af01c6 0x20401f85f10b3e 0x29fa09bc13712ba)) (q (w 0x40408abb1a5e 0xc6c5594185826e 0x41436c829519c2 0x1dd43bc84c501c6) (w 0x6546048bb316ce 0x99c34d41a18012 0x696458874d1af6 0x61422e814f1765))) (q (q (w 0x43a0a7c5f1007e 0x43e0048d2f050e 0x1eac32f84250966 0x20409b81850342) (w 0x53c2f8848f007e 0x3920a7c5f11bb6 0x42cf8b671842 0x1ffc3c582908343)) (q (w 0x167c5b38c2101ae 0x6b600081a11562 0x39d436c87f918ed 0x6d605387d91242) (w 0x2b63bd80ad0ee9 0x1f5c5d986d90346 0x240d681b51562 0x13140718596835b)))) (q (q (q (w 0x6d635f8bb316ce 0xfc2f8814f035a 0xfe0c281370102 0x1f6436c87070349) (w 0x14c40d7871e8103 0x46209bca9b0c3a 0x131426d80e31386 0x167c5d98b671842)) (q (w 0x109c16c80811a5e 0x20409b80090fb2 0x243ec842705b2 0x4de30a8a9c8103) (w 0x4dc3ec80810105 0x20601f85f10002 0x2a6c36a81a31339 0x2552041c40d12a6))) (q (q (w 0x20c6e0830b0daa 0x2a6a041c40d0b72 0x2aca09bcaa71cc6 0x20c09b8dc10c7e) (w 0x2a747068a7e8107 0x131407180830232 0x43eb8bb316ce 0x70a041c009081a)) (q (w 0x4cc09bc7e31586 0x35dc1df83ba8267 0xf1c3bd8803029f 0x2aca041cddb0106) (w 0x20c08141858232 0x20601f85f10102 0x20e21988f71151 0x36000800d0641))))) (q (q (q (q (w 0x34ec6f584c901b1 0x1ffc3c581150522 0x167c5d98b671842 0x17e429640d98002) (w 0xcec3c182e70e62 0x164405b88ab0e3a 0x4258800b0e1a 0x240d887db014e)) (q (w 0x19f43f78132814f 0x36205bc7cf0c7e 0x2b2099c0810be2 0x2a6c0d186d91242) (w 0x41c0008a9d0232 0x2d9c07184a9098a 0x2b600487d71766 0x2642053c48f014d))) (q (q (w 0x41e22984591cea 0x77c083851317cd 0x164433e86870c82 0x12c43f181370016) (w 0x29e05680a713e2 0x13140718eab0309 0x2ecc5b3863d0c6e 0x261c55e840b0fae)) (q (w 0x2b405b8001014e 0x4cc056844d0012 0x20601f85f10102 0x1c7c3ef81af0a61) (w 0x54454240a78c3a 0x20401f8aa3015b 0x225c2038a40807f 0x308406c8da908be)))) (q (q (q (w 0x1b22040c59f0be2 0x20601f80810a7a 0x193c00584c91481 0x294c3eb8bb30c92) (w 0xfc29e80090be2 0x108c54240818102 0x30844d980e4816f 0x2a1406ccb670b5e)) (q (w 0x2042cf85f1016e 0x2de04084370012 0x366004859f01b1 0x232009c3b70025) (w 0x2b32046c0090b3e 0x2042f880b7006e 0x28640388964816f 0x396004828304de))) (q (q (w 0x62461e847103b5 0x41e004820d028a 0x21ca08ccc9b1509 0x167c08c81cd0a56) (w 0x4ce2f885fb1306 0x376325865101b9 0x3740e68d791509 0x17ec4c1859f0266)) (q (w 0x20455180b71596 0x35642a8836a81bb 0x41c0dd87510eaa 0x1be40c4819101c2) (w 0x83406e80fd028a 0x260c01f8a4f0be2 0x2dc565859f0bf6 0x46206ec0811546)))))) (q (q (q (q (q (w 0x2b2c2fd89830be2 0x41c6338c32820f 0x2dc5518767146e 0x63c16841078102) (w 0x101c2208b630267 0x4646338a850b96 0x1d9c51b81070e7e 0x17ec4c185f101ba)) (q (w 0x2dc56587ab0b3e 0x37600480811546 0x2b2c2fd81091305 0x2b342f88aa3016e) (w 0xfba040c08101ba 0x20205bc6370c7a 0x20442d853d015a 0x119c2394081807e))) (q (q (w 0x17c42cf85b11842 0x3aac09a8d3a81bb 0x1d3c3c08c210b5e 0x41e78485f11162) (w 0x2f42628ce11571 0x16c461085af01c6 0x2f604085f10b3e 0x34ec2e485ed14bd)) (q (w 0x41c05e8aae8213 0x293c0408acb01ba 0x4d418840bd807e 0x1dac55c8a851a5a) (w 0x17ec4c180f5146e 0x2042f88aa3017a 0x2f6056803f149e 0x21ec1b983c91481)))) (q (q (q (w 0x37601f8081017a 0x6d4523812f1d55 0x4fc5b28d3b09ce 0x2d9c61080f908be) (w 0x17ec528859f1766 0x55c1f385f112de 0x2f443d803f148a 0x17c46ed80dd0102)) (q (w 0x39d451140dd8102 0x55c1f387e30ed6 0x20405e80dd10f6 0x1c4163403f807e) (w 0x356432580c88103 0x10d205ec34707be 0x181401884170372 0x246c6808d1ab2))) (q (q (w 0xeac01584ac8063 0xedc0a6846d0057 0xedc015408d8012 0x13cc74f402b8012) (w 0xac232837b0e1e 0x167c2478f0906ae 0x1e7c1e9402b8012 0xbc01985591d3e)) (q (w 0xd5c667827b057a 0xac6338069076e 0xe8c231402f8012 0x1a401784ad08ca) (w 0xedc1ab802b18ce 0x8c4004848f1e12 0xd5c2478f09011a 0xae00483b7117a))))) (q (q (q (q (w 0x96454281690101 0xd9413d80a505ce 0x11b469083ab06ce 0xedc1ab814d0026) (w 0x2bc08640138012 0x244432780a50b26 0x12fc4ec83670606 0x30a017c009074e)) (q (w 0x24440ea85930112 0xcac0958a5e8103 0x1f043c283030e4e 0x1a40408c230236) (w 0xc1c118802f18ce 0x11c1c0846f053e 0x240c56687d501a6 0xedc1ab8013134e))) (q (q (w 0x1dac51b802b1596 0x244c18aa31572 0x34c14f83068027 0x118414c8763159a) (w 0x28dc1db802b0026 0x2a8c1ab8ab90ed6 0x2a12009c00912ba 0x9a015c013017a)) (q (w 0x22f415f823100ba 0xd5c1db82830986 0xac21b800907aa 0x4e0098227159a) (w 0x3b4009885f1595 0x4e551895d1306 0x9e30c86070015 0x129424d86190015)))) (q (q (q (w 0x2a14015c009010e 0x4c3b38acd005f 0x1f541138352808f 0x21ca02ec009076e) (w 0x2a1406b83b701ca 0xd4202ec05d159a 0x167c28f873f092e 0x14a426f843e80d3)) (q (w 0x20624b807109a2 0x4c023805d146d 0x1eb474f80368027 0x199c3108484806f) (w 0x209c4bf88d31596 0x11e004803f103e 0x234c33382410cd9 0x20944138ae31116))) (q (q (w 0x2c6c566405d903e 0x167c6388361022e 0x2c44d380ed0816 0x23e2043ca4f040a) (w 0x356c6198acb0c42 0x22644289a7029a 0x13c6198bd51221 0x11c7438163022e)) (q (w 0x293c1028089159a 0x5a40438a3701da 0x3f45c38132808f 0x101c63381cd0b96) (w 0x2b340408767146e 0x11c4c1859f0056 0x2a8c4ae8a850012 0x21ac56540478026))))))))) (q (q (q (q (q (q (q (q (w 0x2b3444289a70062 0x2a8c023846102d2 0xc64ae8013149e 0x57411c8b59030d) (w 0x215c19f80b300fe 0xf94177884d0fee 0x31140d381ab061e 0x170c443881f100a)) (q (w 0xdc565862712fe 0x102c07680310f56 0x8145368abf007e 0x25745518013149e) (w 0x15e30d80568063 0x269c20386f90395 0x103428d8c8d146e 0xac56680571596))) (q (q (w 0xfc01889830102 0x167c0098a4f040a 0x2574551804708c2 0x35641a388728027) (w 0x3a5c55740319b1a 0x34ec74f404781ae 0x45c0908a3701b2 0x319a02bc59f12ba)) (q (w 0x3a7c1688d3b102a 0x1dac51b80d90c0a 0x24d42cc83db1572 0x11c0ae804f00b2) (w 0x4c01889a700ae 0x3b455181f90b3e 0x260c5428d8d12ba 0xc60048037159a)))) (q (q (q (w 0x2b2c20a8b750a7d 0x35c557824d0062 0x257401f8983150a 0x125c0e640138026) (w 0x167c37c840710e2 0x21c424b8d828063 0x167c3b18ab90622 0x110441e80a4808f)) (q (w 0x34ec084884f092e 0x167c20380691866 0x160c0e7887280af 0x15c633849709a2) (w 0x2b340238767146e 0x4e0098a850056 0x11a2023c64f1b35 0x2417340578012))) (q (q (w 0x1fe0048b8e80d3 0x2b72040c00910b1 0x2431240878012 0x2960048658811b) (w 0x1c92057c00905a1 0x2421c40b38012 0x2e600480b8817b 0x2fa2061c00914d5)) (q (w 0x2439b40c98012 0x366004896a81a7 0x26ca06ec00919d1 0x242fc40e58012) (w 0x16e004805a81eb 0xb3a07ec0090671 0x245b141078012 0x43600484828213))))) (q (q (q (q (w 0x50a033c00900cd 0x2403641198012 0x186004806080db 0xd0a08dc0090f45) (w 0x241e541218012 0x4ce00482b4825f 0xa1a09ac00905f1 0x2425341378012)) (q (w 0x50e00482b6827f 0x9ca0a2c00909d1 0x2425f41858012 0x63e00483488313) (w 0xbfa0c8c0090851 0x2b400940098012 0x2b6327840e8027 0x120457a874f023d))) (q (q (w 0x23c095411f8ca6 0xe0c0c48235069e 0x2b32047c141077a 0x92c02b412b90e6) (w 0x2e63ea80b9095a 0x2e414f841b0525 0x1dc162812b00da 0x55c57f816906ae)) (q (w 0x1b65278013150a 0x29ba05cc3231571 0x50405582cd0642 0x4c54280b90772) (w 0x1d12036c06d149e 0x51c3988711069e 0x1dc1de813304f6 0x2ae0a5813b02d2)))) (q (q (q (w 0x296c45d88870465 0x35c0448aaf0bb2 0x4c0ab8abf0b72 0x260c20581ff150a) (w 0x336c03783848113 0x2aa037c6db05be 0x1a5c20b8a5f0112 0x4ec0a5876b146e)) (q (w 0x2a14566871b134e 0x260c2058ab90026 0x163441f8a6e8113 0x194c59e836d0666) (w 0x297a055c07702d2 0x2b44f48c47011e 0x1dac51b81410266 0x2a140b480770156))) (q (q (w 0x2242478ab90026 0x22e2047caa300da 0x221c2ec8b5b0896 0x2b2c482840117a2) (w 0x340c01b8aaf0c42 0x2afc01f85b901ae 0x102c542801302ae 0x47c4d3898303fe)) (q (w 0x224047876b146e 0x2a8c0098ab900da 0x105c06983da80db 0x2ddc09d8697166a) (w 0x157c3a98cc08113 0x23e27281411e1e 0x1b4044c089114a 0xe6a055c013150a)))))) (q (q (q (q (q (w 0x2b040218753082e 0x139405580ad911e 0x4c542806d0d9e 0x4aa036ca8502a2) (w 0xae542806d0056 0x1b60098a850112 0x22636784e50159 0x21f44e081bf14dd)) (q (w 0x1394367808900da 0x4c0158a8516ee 0x232c08b83cc8027 0x12f2015c80102be) (w 0x2662036cbb30c32 0x182c00540ab8436 0x2de31e80b7015b 0x2e62cf8141095d))) (q (q (w 0x380205bc0b71a05 0x16a4057407580ea 0xdcc1e440af86ce 0x47e2068bac81a7) (w 0xdfa095c2b10025 0x12ec005413387a2 0xe7c1f941898f5a 0x11e3e68779008e)) (q (w 0x69655e87671461 0x69e3bd83bf187d 0xfd400541ad8db2 0x1a5c69d81a30092) (w 0x111c6198b650522 0x10344cc8ad1029a 0x8145448a870d52 0xa54490859f0002)))) (q (q (q (w 0x123c0d686d90ef6 0x7bc0d1806c835f 0x26740a68c3316ca 0x1e54487888d161a) (w 0x6bc5538103081a 0x167c3bd8921052a 0x1b646e0848f0002 0x69a036c94f035a)) (q (w 0x53c3bd41a3878e 0x534055414f878e 0x12cc09b810f0522 0x4c32f848f0002) (w 0x9dc3fd40ab8256 0x3bc07382f31082 0x10345d68ad1120a 0x2a1c12686bf0802))) (q (q (w 0x29545408a7f14fa 0x68c03680010156 0x4ac102803f0026 0x18340d0406d9512) (w 0x103464640a7814e 0x31ec4cc80a70206 0x14c404581df052a 0x68c2478a7b0fc6)) (q (w 0x1b4095803f0026 0x34ec2ef406d9512 0x1b6036894e814f 0x29f4543824d023d) (w 0x62402385df01c6 0x398c27d83c7052a 0x42cf88030ef2 0x4ac03687cd091e))))) (q (q (q (q (w 0x288a023c013007e 0x14f424983c90266 0x2e1c057406d8026 0x25140e68c651b52) (w 0x93420383f112de 0x1dec0ce8a47052a 0x1b9400080d70b3e 0x4c03683c50a7a)) (q (w 0x544522406d808e 0x4c023853d00da 0x2ae697814880db 0x200440f895b0055) (w 0x424981a5040a 0x732057c0ab081a 0x1344013861f19fa 0x38c5ec8b671a8e))) (q (q (w 0x34bc6bc8871015e 0x2642057c59f0cbe 0x2ac3b58a3b0d52 0x424981a5015e) (w 0xa3c1d640ab829e 0x14bc62987b10f5e 0x26c5ea8025022a 0xc461986970016)) (q (w 0x1994697814d10e2 0x101c00080d7033a 0x14f4372877b052a 0x16a432d40258b3e) (w 0x30cc69d8da906ce 0x26144a28dc7039a 0x197c56789a9110a 0x3c12057c59f080e)))) (q (q (q (w 0x201c5d682770912 0x93435f82f3108e 0x26544d08411121e 0x1aa45688795133e) (w 0x3842077c40d040a 0x39c24c84c704ee 0x296c01588871082 0x1745e1824d0d7e)) (q (w 0x29d41ec8ab31356 0x2bc20680ef157a 0xa541ca8023004a 0x16e406b877b033a) (w 0x14f43728d2f0002 0x8e102865f0156 0x2a9c4ce82af1919 0x40c2068151004a))) (q (q (w 0x1b405580231a5e 0x8e0098047007e 0x8c4ab876312c1 0x1b9440180130002) (w 0x942011c013008e 0x961e08e7703a6 0x1439f884f186d 0x167c4c98d031a76)) (q (w 0x2902002c1410002 0xf1c3bd402b90f6 0x30419d404786e6 0x16bc3d485510e3a) (w 0x64c386848d02e6 0x21ec00087d9124e 0x5d2036cd47020a 0x7fc0d5859300fa))))))) (q (q (q (q (q (q (w 0x24345d7896d1246 0x20042e18887100a 0x414036802513e2 0x15bc0088d4701c6) (w 0x2d9414880d51a76 0xac000859f1866 0x4618b813b008e 0x964d0888512f9)) (q (w 0x1dac4c8888512d9 0x363c73a8e71004a 0x962cf80010fb2 0x1d9c4c886a91471) (w 0x165058004808f 0x9400280471ce1 0x44015865f0002 0x5b40b980a6800b))) (q (q (w 0x37043f185310116 0x29ec008c59f0386 0x11e3b58a28804b 0x62a002c0050049) (w 0x2684554845103e6 0xac0238a311576 0x2e44018189078e 0x1427d8e6319fe)) (q (w 0x4407b40258002 0x943e68e750002 0x460698005800a 0x21ec000876b1491) (w 0xae37288ce804b 0xac43d80251445 0x9340544025800a 0x43b38e6e808f)))) (q (q (q (w 0x158c1268eee80db 0x24340378923145e 0xc5c44688070016 0x1e544c8890f0296) (w 0x28ec51c86a9081a 0x44015802500da 0x460028d2f0002 0x443b38151154d)) (q (w 0x1d8c5184011800a 0x401580111476 0x143728803000a 0x1601f80130046) (w 0x269c10785951555 0x4631586331546 0x102c2da40138c42 0x1c02011c2050ba6))) (q (q (w 0x145bc40258b2a 0x1b600282d4807f 0x338a037c0050565 0xa5c0028a950192) (w 0x1be527803f00de 0x2b343e384bb1c65 0x120418c86b280fb 0xf54310803f0506)) (q (w 0x2f410b408b8e42 0x17ec02e8162814f 0x3252055c20501da 0x58a057c60d0fbe) (w 0x4a463840b98b76 0x18b44d38d91146e 0x2bc3e38aa30ba6 0x1bc4ae8005152a))))) (q (q (q (q (w 0x2b344c18621150a 0x14ec6c340c180da 0x221c5d28797016a 0x170c4008805165e) (w 0x174c31186290156 0x1d1a055c0ed0816 0x219419788d7172a 0x9343f583711572)) (q (w 0x32622386cf02d2 0x1c9c1b780fb155e 0x1f4c33e8bdb01ae 0x2b2c0558aa30b2a) (w 0x3b40368acd0182 0x29b44c182e10816 0x1bc0028a95157e 0x1b63108a8512ba))) (q (q (w 0x2b34316810d134d 0x2bc30d80131546 0x4e3108a951596 0x1b431080111529) (w 0x1492008c005150a 0x1543f98d230142 0x11ec07a40558ba6 0x15449a820b0006)) (q (w 0x57c08b8127023a 0x28dc37c84ef0172 0x188455f8a6d1db6 0x105c10285d3081a) (w 0x2574009806f0c02 0x269c0368011159a 0x2a140028a950c5a 0x14742fb850080ab)))) (q (q (q (w 0x2b3404589d08157 0x2a5431689a70022 0x27424c408b800a 0x2df444585f7080a) (w 0x103440f882500ba 0x297c3938b5e80bb 0x147459485330ea2 0x1740b0819b022e)) (q (w 0x22c1ae824d007e 0x18842478abf14da 0x18a431182050ba6 0x269c0088acd0c02) (w 0x35c5578a950c5a 0x14036801300de 0x2aa02eca8512ba 0x2412028c0510ffa))) (q (q (w 0x126428e88870bee 0x5c029832f0ffa 0x13c0288935003e 0x2abc20b805500ba) (w 0x18b44d380d70c02 0x174c10286230c52 0x257454a8abf14da 0x2a140368013081a)) (q (w 0x44566806f000a 0x14630785548027 0x4456680131546 0x46542862100da) (w 0x1db451b876500f9 0x260c0118123134e 0x25740028a9500de 0x2b2c05088108027)))))) (q (q (q (q (q (w 0x1454a85d30026 0x3b4037840b0022 0x269a009c95d1306 0x38ec7178acd0daa) (w 0x102c54280af1d4a 0x25744c180ed00de 0xb72011c0131546 0x5a403a4053800a)) (q (w 0xdbc06480fa80ab 0x1bc20582e10e4e 0x8c2ca898301da 0x2a144ae80d7155e) (w 0x4c55180530fa6 0x313c36785728047 0x20940ae804f0a1a 0x1543ff87eb10ce))) (q (q (w 0x8bc2648a070246 0x32543238e3b134e 0x1f4c29a802317b6 0x165406b8aaf00a6) (w 0xb8407680131546 0x123c0028a951306 0x4e542895d00de 0x2a5456582d713a1)) (q (w 0x13bc0b14023800a 0x2d43354055840a 0x219c5be8b2f110e 0x2a1400f805506ea) (w 0x269c00980530c02 0x8142e98c510246 0x1bc011840d0022 0x7e4ae8005152a)))) (q (q (q (w 0x24d41b280f50005 0x7c1ae80831652 0x1be40298601082e 0x28dc08b8123134e) (w 0x174c1028edb18a2 0x25742478005152a 0x8c2068013150a 0xd741d2401f80de)) (q (w 0x3bfc1fa804b02d2 0x2442208a3700fe 0x38ec2648a070eda 0x1654029860f00a2) (w 0x1454a801f1546 0x4c542806f091e 0x85c05e8eba803f 0x4c0028a950c36))) (q (q (w 0x1d4c6a3402380a6 0xa0c72886b314be 0x2a544e88b790e42 0x2a1400280e302d2) (w 0x14c009801f0c02 0x22a447b8bfa8097 0x13c197801680ab 0x2fa00bc0451722)) (q (w 0xd2c1aa81471bee 0x5c51b86f90006 0x180420b80e30416 0x123c1ae80530026) (w 0x12c1268bd10be2 0x2a1400f80d7155e 0x1454a85d30022 0x8140118acb081a))))) (q (q (q (q (w 0x2e42001c95d00de 0x9340018935067a 0x2a1406b8aaf0096 0x2b2c4ae8205081a) (w 0x16c2001c06f0046 0x1c8414186b30ea6 0x2544e8401782d2 0x5c4e8404589ba)) (q (w 0x5a402285f50be2 0x7c2e9805301c6 0x1db451b8123150a 0x1bc4ae8003134e) (w 0x207a022c005152a 0x296c465404b94b6 0x1b652d88b480bb 0x19ac036855b15b1))) (q (q (w 0x12c0cd851d00ba 0x269c0228bd10bee 0x174c10284ff0006 0x1454a8abf14da) (w 0x257406b8aaf0022 0x8c565840d150a 0x38ec028400380de 0x14c0018aa3140e)) (q (w 0x2a14009801f01c6 0x3e07c800e8007 0x39540bc4011813e 0x82409c86f9020a) (w 0x1eec3938e9e8027 0x7e3e3877f01b2 0x1ddc0ce8bdd00d1 0x3a7c0ac87291bf6)))) (q (q (q (w 0x1dfc11d8e4d185e 0x29a011c4bb0f8e 0x135400740458c36 0x5a41be8a6702fa) (w 0x1403b8061077a 0xc5428053007e 0x92c0618e9e8097 0x7c011807f01fa)) (q (w 0x5e400880c6803f 0x2ec2008c1390422 0x38a477840518816 0x34b42688815183a) (w 0x20b40d4405d8b32 0x26419a8515121e 0x299c0c14061838e 0x7342d1836700c2))) (q (q (w 0x1fcc01a812d00ba 0x14407180e901e2 0x112c33488a70392 0x444d3862d15da) (w 0x24d419780730b32 0x232c0fd8ddf0932 0x100448288871062 0x260c0ff840b0bf6)) (q (w 0x2a5432f8abf14da 0x12c0378003000a 0x2b2c54280d7155e 0x46029803f003e) (w 0x12c06b8a5b155d 0xfc00f8acb081a 0xd6542806f00a6 0x16646b08a6702f1)))))))) (q (q (q (q (q (w 0x24d4197821d00e6 0xd4443890d0932 0x41400989a703e6 0x7c5658011081a) (w 0x1bc02980030096 0xf8a008c03f150a 0x8a43e984ed1c76 0x1040eb82ea8027)) (q (w 0x4e41dc846d02f6 0x21145d08be0806b 0xdc443286bb088e 0x16b412687eb1bea) (w 0x5940b980d7155e 0x293c205804b01c6 0x1f4c33e89830456 0xc542859500a6))) (q (q (w 0x342020c0111546 0x12441d78887098a 0x3ec22387bb0d76 0x19f45ed836f0e4e) (w 0x93455785950fa6 0x78c020847d155e 0xcf401f801f0816 0x269c025822b149e)) (q (w 0x2a140298983042a 0x1060088aa30006 0xea40708df1051d 0x5dc0b5817106ce) (w 0x151402080631caa 0x37433e82d905b6 0x12c01f87d30b2a 0x2a8c0018a85042a)))) (q (q (q (w 0x2d22020c0530022 0xdc422383a70eae 0x93450380e302e6 0x2884533840b03c6) (w 0xfc00280411c76 0x12c1158a4f067a 0x2a140298215134e 0xc4c180111546)) (q (w 0x132c18f85be807f 0x190c01f8aaf0db6 0x165400280411c76 0x2a8c02987d3150a) (w 0x14c3e985350022 0xfe0088aa3150a 0xc01f80131269 0x4e0088aa300a6))) (q (q (w 0x884564861317f9 0x2a1402987d30026 0xe00180111546 0x2a5a008c92b12a1) (w 0x1940e6401387ee 0x1453c403f80e2 0xc002891e8083 0x28ac24980408097)) (q (w 0x10600280030ece 0xf1c02088031531 0x2a32020c003000a 0x31a028c00507f2) (w 0x13ac1058d61064a 0x1264496832f0b32 0x29e452d8887121a 0x9341f889770df2))))) (q (q (q (q (w 0x1aa4515899b00a2 0x81420680410ece 0x12c00280030026 0x2a643e6823e8027) (w 0x4e00280030026 0x4c54587e3047d 0x1d94009c0050006 0x12e2e980928083)) (q (w 0xdbc3938beb00fd 0x2af469f8a7e80a3 0x188c27f40538002 0x1043b4805280c3) (w 0x912009c0130006 0x1da44ab4041800a 0x4c00280110002 0xac51840638006))) (q (q (w 0x42015c00114fe 0xac00280130ed2 0xe001804100c6 0x162818eff09e9) (w 0x28ea009c27b0749 0x2a3a015ca2b000e 0x2a5a020cabd000e 0xa031cacf000e)) (q (w 0x1c4d540698eb6 0x1c521406d9336 0x1c553406f94a6 0x1d8400140759516) (w 0x562c8801480fb 0x22e5488007158d 0x24e52c800714e9 0x4c204ac61708e9)))) (q (q (w 0x1b142c3801d00a2 0x2a32028c7d31df2 0x2a6204ccab3000e 0x1d7c001409d865a) (w 0x332c39681f4813f 0x9c1f680168143 0x5e1418e51050a 0xc053c00719ad)) (q (w 0xc0038b568157 0x4fc0388b0a815f 0x1d6c03140718622 0xa4765843e816b) (w 0x1c18880e51616 0x2a2401584e50006 0xc00380690082 0x14c07d0b72)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,983093),(2,70126184003807081819349188),(3,17114521721),(4,1148544913673625790),(5,14631420108),(6,9187446923794593243177),(7,10268876934),(8,117655797940248),(9,7010591510958326538280),(10,15101280465),(11,9408879919618994708520),(12,17047003262),(13,10330573015638421454853),(14,9445881510652964102334),(15,1148557009844887672),(17,9408979024649790087288),(18,1148541613527785629),(19,14832746653),(20,139102650155061),(21,819724409534857270),(22,118210922791033),(23,1148554258851012728),(24,968384433085472925),(26,62266800977612557794877584),(27,1148557009845149816),(28,12953264180),(31,110510717607976),(32,1035897191648772182),(33,140202431144134),(34,140204712583325),(35,4612140932571649712169),(36,896320791733747847),(37,123151275712537),(38,126458199482470),(40,77077544427642687789269033),(41,16711139430),(42,240186966387742263273823846417),(43,140200686117036),(45,63776629951444050058035345),(46,5111721881942768440343818459463813),(48,37782510941183411803881504),(49,1134976383652405334),(50,110510113611816),(51,631412290081838163164841181236),(52,1040437),(54,711638018477965342),(55,864760405808562240),(56,76775312909675439491891240),(58,1008875593884500054),(59,110511187370024),(60,123153423212569),(61,548888),(62,450613),(63,140200551833772),(64,140204712927380),(65,26598766378489943393730577),(66,138546787024920),(67,1148539963723669556),(68,77078171625942894737825912),(69,69277353599062),(70,828760199649271860),(71,628943363688165653938558976153),(72,8117504253867792375965),(73,69277353427011),(74,16980353230),(75,125358687854692),(76,1026889992394014806),(77,9298167939327006572692),(78,9371513509523927777305),(79,712757),(80,77077581330128137985966239),(81,1153061708313116883),(82,1148524020200898612),(83,15436800121),(84,563000535318700068),(85,15436800053),(86,123709890969806),(87,14430044213),(88,19647073949294206656946201),(89,9408623198495705374772),(90,138546787590230),(91,8449622215536330334361),(93,968374534258720808),(98,1148544913673740328),(102,9335056925524334592086),(107,1876169),(109,16711753912),(110,1153061707239055532),(111,20937491029981659904123799625613516830),(117,15385071003414905135145),(121,19949194611137382822494212),(122,12483698833),(125,9408974512256620175567),(127,10000425012),(128,120960373202996),(131,76473118375285377283366964),(132,968384434159108228),(133,10268876852),(136,10537312308),(137,10000310324),(140,120958561230900),(141,1148557008771539127),(144,64986552030362041398100088),(146,15436791929),(151,631419545149542004966206865460),(154,472950223541218124266982146088),(161,869298644212678696),(162,574461306762619314506298589224),(165,968387732828315801),(168,15101255881),(169,123708011634809),(170,8560118003803140194344),(172,14161658060),(173,69823399006939383589814312),(179,113945870621594773900238877),(180,15638011944),(183,689133765310586932),(189,7121267459154894831764),(191,828762947488784520),(192,38551790551848122832296142263632830504),(194,9408879932813133660200),(195,311992928758686608703401328670),(198,9224385467181551575197),(199,1148557009174061108),(200,1148544910853832744),(203,15369576601),(204,136904768167988),(206,15436906723),(207,3837377668281373466665),(219,118210989957172),(220,1044949476249747589),(224,846777896961876020),(226,36573843362462369485029408),(230,9798992004),(236,123159664861280),(240,69823399088004176815374468),(242,8412152194057900466201),(244,84628054184645643940839441),(253,11806479192864413949969),(254,117659958976566),(266,1148541613527785625),(268,1148541613997547665),(274,8523359642335434473525),(283,29231426687488808817564277442019747744960854876185),(285,140204712976574),(286,140202833838287),(289,299612925157436709689146867737),(290,1753143),(292,7416460413525398978600),(298,1139548160719028412),(299,95118829191208),(302,90718635196456),(309,1026915284114505769),(310,1148541615004549206),(314,96718677692073663508422681),(319,963880279541031001),(320,100616522227752),(321,127005875298344),(326,819750800901324841),(336,8265109729454964080692),(337,14362787961),(339,1139534415145410646),(340,120958628175924),(341,1148554809278128180),(348,11806479192864682352657),(352,7084346956006177234985),(353,136353804386328),(357,120960708747316),(361,140202095419478),(363,1139537709519003701),(374,136901613223976),(376,114859759342582636816474144),(379,123708883902597),(381,139652406165600),(382,76170812962240048384081961),(388,77380034028856642444304548),(393,17047404665),(403,15100780691),(404,14362935417),(408,7084378487251285475380),(416,9371770232298968088628),(422,1121514516997251124),(427,12953460776),(431,12282388532),(433,12013690932),(439,140202833731774),(444,139648178266136),(451,103916265185332),(452,101715899752500),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(462,963876435411075158),(472,101717106917416),(473,101717107744820),(474,136901614297140),(478,101717107744808),(481,106115287646248),(483,16712015912),(484,136902688047144),(490,15638257704),(491,106390084249004992301891615),(494,77378373754336014173110312),(495,128108608430120),(500,1139532216121892960),(501,140754199715892),(514,1387177408666705956),(516,1013428127148810399),(525,9408956488510449180792),(526,8560194582591139160104),(528,117656200593472),(534,117655865049152),(539,136351656697976),(541,7084401006900166230069),(542,103366375186484),(543,8043685748527271575685),(545,8560118007649551155240),(546,139652339056761),(551,732932442866639390052555554857),(574,16644874360),(587,113263187828869),(593,1148544913673625776),(594,140202162643145),(597,19647258425753687946420244),(602,9445881507354026573984),(605,17114833101),(608,15436529785),(611,11806479192865621934111),(617,70124486763717618589302824),(625,140204444155944),(630,140752589529248),(651,708130115216726802933680914454),(652,1153061707037728927),(657,1040449724912705671),(666,1153061707440529568),(667,12986944728738331992096),(668,138002199257140),(670,2040001),(682,1148541614937571529),(691,120960373170228),(698,7416460413524660895889),(702,846777897297674292),(703,123708212748441),(706,62569327638966539927036037),(709,1148524020133707828),(723,846777894210412596),(724,1017935026518900883),(725,1148518520964980788),(744,115461875507252),(750,828760199582089268),(756,6789203547829985910836),(762,240188176162233718429179961366),(766,115462210887732),(768,140202430685341),(782,139103322169492),(811,7416419867933874888756),(817,19949194611138482535448580),(825,9482765972356923072564),(839,9408663734191356371094),(842,1044962121035858006),(843,120410952949910),(880,123709756727446),(887,36573843362462369619345440),(889,1337626270712234020),(891,11806353092076256960529),(892,100615985537171),(897,139654621478998),(898,77078282130749906077515828),(908,1135037413527748780),(925,140754199961652),(955,1153061709319733421),(964,1153061707440578720),(973,103366442246196),(994,1148524020133584948),(997,41875144485144063628145144922815725621),(1027,3547445),(1028,123709756219444),(1037,100616321048628),(1042,3514649),(1043,3547417),(1049,3547423),(1054,968374535534575763),(1057,3449129),(1058,3481897),(1061,1013422629590343732),(1063,9371954918371362455710),(1077,563003283292266521),(1078,140202094542912),(1094,3547457),(1100,7895909108658213396501),(1103,14610298737421724516418),(1113,497707513132654136691491266646),(1139,963850593599782998),(1146,14362337366),(1158,11806353092076122742801),(1170,1040449725516685447),(1173,117658012811350),(1179,140204443902004),(1255,84628054391829918900232200),(1256,16644882519),(1259,139654620758071),(1261,1387164214594281513),(1283,123708817088660),(1288,106115288719412),(1293,1144029764140458105),(1295,4612122919274195460125),(1325,1878056573977665577),(1376,1148544912062988454),(1387,7416419867934143488133),(1388,12618009843414641926169),(1391,3383639),(1393,3416445),(1395,37782658542160897846648864),(1399,16846127252),(1411,2398355985748044578848),(1413,9371914363979785339006),(1417,106389051190802268360810527),(1431,3514721),(1441,1121498015665127448),(1452,14647012049144898576388),(1458,14430027926),(1459,14765711508),(1461,17047142521),(1468,16644751542),(1470,3416373),(1483,1013396238090027144),(1502,240188780625143531241661005846),(1505,84628054238694337497210885),(1506,7416311777694326096017),(1512,37782510954696409776357408),(1515,37782510945687010961489952),(1517,1117016417478754424),(1533,84628386437713650757320721),(1538,13423263871),(1555,1148548761561579679),(1559,1153061709319880894),(1575,8301940165559205372040),(1577,137454121574547),(1582,824242854582845526),(1584,963857191877664901),(1585,125909182554260),(1587,9150553435095270719608),(1596,896317493198864519),(1607,1153045214430175377),(1618,16711983288),(1632,127008761307337),(1633,1153045214564819145),(1655,136904298799288),(1665,122060220588185),(1671,1153061709319749822),(1686,120959769190533),(1687,16980582601),(1693,118211594543254),(1695,17114800329),(1699,14094540948),(1702,7674777890300112208007),(1731,32039854998555396720312336),(1752,1121520015696404532),(1755,8302025738900263403679),(1775,11806353092076257116189),(1789,140204712960220),(1794,4464566977782614499369),(1798,16711950537),(1803,138552827412601),(1806,77380661420840224095264902),(1821,9408956494009484279928),(1827,84628054391829918900232212),(1830,1153061709319626942),(1831,84628386437713650757304337),(1832,127007486189734),(1841,17114800357),(1854,8523220018653901873302),(1857,8560226109437932413063),(1879,84628054391816724827807751),(1885,136351656640599),(1887,136349643104280),(1897,9408979012556504391863),(1902,864796144030818462),(1921,119860794826885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728312 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa400185b90169 0x2d6367811a8053 0xb5c54c807d1456 0xa4026822500d2) (w 0xc0148e170006 0x13600382fa8053 0xa6001875d0051 0x25da016c02d14f1)) (q (w 0x2a6205cc987000e 0x1c0384017802e 0x2e403e802b002e 0xa44358041005a) (w 0x2a00bc0690006 0x5a020c0a10c02 0xc3ae80030ebe 0x5640c6800a802f))) (q (q (w 0x183c5038db715de 0x1a4026842080e3 0xc3af80170006 0x1c61078070817b) (w 0x155205fc4470011 0x183c54c8a0704da 0x1a401680b9009a 0x38c04f80170006)) (q (w 0x1c44cd40c181da 0x1c607181511132 0xc060875b00e9 0x2b2060c09f002e) (w 0x35c2aa80fb0bfe 0x1b432380ad82d2 0x54454c80290f1a 0xc016801700ea)))) (q (q (q (w 0x9b2061c09f00d2 0x2b40c280050992 0x5a42ca80d701f6 0x2c4002c02b02a2) (w 0x1e340a88a990186 0x1a403a802d0052 0x7dc0018017013e 0x12ac00240ad817a)) (q (w 0x2a64012899b03d6 0xc206878d02a2 0xb403a80ad0172 0x2f404f80c100d2) (w 0x160148003002e 0x1204661836f0015 0x5e3e986470a32 0x8644964025813a))) (q (q (w 0x20c2ca81511532 0x1c40164083881a 0x2de2038c00300d2 0xb43b78025009a) (w 0x96001806d0cbe 0x20c03784090841 0xa40368071004a 0xc034802d000a)) (q (w 0x49405f8b06804b 0x10340f58099049a 0x274026886d01ae 0x1be001865f005a) (w 0xc06b8e050131 0x1bc0268421081a 0xb40028029004a 0x9632f800300d2))))) (q (q (q (q (w 0x90c03e82f101bd 0x2234206820504ea 0x201c20288f315c6 0xc361877111fa) (w 0xc45b5404d849a 0x2640268421000e 0x21ac05c808b01ae 0xc016800300da)) (q (w 0x361c5ac8bfa8063 0x199c336862f113e 0x296c075878f0dfe 0x209c5978bc307ae) (w 0x1dc447e88f311f6 0x22c06b80990d86 0x7b4001802d0126 0x9403a80790062))) (q (q (w 0x1a400280290006 0xde2002c0030ebe 0xc012c951000e 0x13440e64005800a) (w 0xc3af80048053 0x59434a8180800b 0x1dc0bf84d318ba 0x2a5a018c283077a)) (q (w 0x2daa026c1d9054e 0x28aa036c003000e 0xc600283df0062 0x148c20e84d103c1) (w 0xc41ef807709ca 0x56c0be4031800a 0x3c51483bd0282 0x1453c859f124a)))) (q (q (q (w 0x1f4001875f0062 0x1be00181250063 0x1ddc21d819d1da5 0x33412a81591bf6) (w 0x111c6878c2f1c9a 0x1144bb840b1bbe 0x1dfc52184bb0f8e 0xc4053806e80e3)) (q (w 0x20f408440318006 0x196c42785ed1a5a 0x2d9469d802d1a06 0x16e400281410b3e) (w 0x3a037c003000e 0xc003859f1436 0x1bc007c0050282 0x34ec6a3800a80df))) (q (q (w 0x1a5c00281410b3e 0x140a0806900de 0x1be036800f00da 0x414037860f16cd) (w 0x2dc04c4077800a 0x7ec4438b7d13b6 0x28ec0a086e10062 0x16e405c840b0ec2)) (q (w 0x1e60028003000e 0xc2dc8bc50059 0x3c00282290282 0x1d8451d80791272) (w 0x187203cc003000e 0x28ec03c8063001e 0x1c2dc80690ec2 0x3e03b806f0006)))))) (q (q (q (q (q (w 0x1c007875b14a5 0x54c001400f8006 0x23c0554063801e 0x1c002806d00c6) (w 0x15d401a40638006 0x84c0a5806d0772 0x3c00280630276 0xc151800f815e)) (q (w 0x3c0268004806b 0x3c05a8124809b 0x8ec03840638006 0x1bbc47e8447111a) (w 0x102c031827f0ee2 0xb4c022897703fe 0xc0348a990842 0x3c0ec8a97006a))) (q (q (w 0x65c04b4045800a 0x11432f804c80c7 0x1c842278a8c808b 0x9fc5be884313b6) (w 0x221c4448313024a 0xcf4103890d038a 0x103400780030062 0x161424b404d808a)) (q (w 0x1cc0bc8c5d09a2 0x24b453c821d020a 0x25dc01a8005009a 0x22cc0bd404d801e) (w 0x29e4082821f0772 0x25dc0028a43006a 0x3c0ec800f009a 0x1914245404d800a)))) (q (q (q (w 0x19fc16c82db075a 0x8f42c387cb007a 0x564473805b172e 0x16c41938c5d0eae) (w 0xe741108c6309b2 0x15fc082800f0cbe 0xc201ec0050c1e 0x2a3202dc40d033e)) (q (w 0x15fc262805b007a 0x290c4bb80450f1a 0xd4026865f073a 0x1dc201ac00f000a) (w 0x140ab807b02ce 0xf601a80450006 0x9fc0cb80471519 0xc400285fb007a))) (q (q (w 0xd4022800f0006 0xc4c0288124807b 0x65c00780310006 0x3c002803d03b2) (w 0x17c4647892c808f 0x221c05487d303f6 0x2a341268a5b0626 0x10540018031008e)) (q (w 0xf40ec8045006a 0xa01ac005001e 0x1d7c01a800f085a 0x12d400540358006) (w 0xf63e9878909da 0xca2022c2290b36 0x1b0c007800500c6 0xe0188003006a))))) (q (q (q (q (w 0xfaa002c1410681 0xc542800f8fb2 0x3e001800e8063 0x35c3af875b0059) (w 0xbb41e4403588fa 0x3fc1c740478006 0x12026c00306c6 0xa82002c0030216)) (q (w 0x3012028c00302a2 0x398c544405b81ae 0x16e02d803501ae 0x18e001860f0201) (w 0xd402d83b51949 0x82c03340358006 0x1ac0e6405b8006 0xc1c7406780be))) (q (q (w 0x1ae0018a1080d3 0xe4a036c0030721 0xc088406f8006 0x1ce00180fe80e3) (w 0x44a03bc003070d 0xc1c440798006 0x1f6001836280f7 0x14e2041c00306bd)) (q (w 0xc2b3408b8006 0x24e001857c811f 0x162a04bc0031685 0xc2d340998006) (w 0x27e00185aa813b 0x1772053c0030ba1 0xc2f440a98006 0x2b600187048157)))) (q (q (q (w 0x3ca043c003010d 0xc33140af8006 0x2d600181e48163 0x195a046c0030119) (w 0xc05240b78006 0x2e600181c0814b 0x19ca05ec0030595 0xc0db40bf8006)) (q (w 0x30e00185fc8183 0x2ca063c0030331 0xc39d40b38006 0x336001879a8193) (w 0xcc2068c0030f89 0xc6d840d38006 0x35e001881a81ab 0x5ba042c0030109))) (q (q (w 0xc42540d98006 0x386001880881bf 0xed2071c0030765 0xc08540e58006) (w 0x3a600182a881cf 0xbb2075c003020d 0xc01c40ed8006 0x3be00183c28073)) (q (w 0xaaa078c00304b9 0xc08c40f38006 0x3e600183b081ef 0x24da07ec00304ad) (w 0xc21e40ff8006 0x40e00183dc8203 0x110a082c003025d 0xc17e41078006))))))) (q (q (q (q (q (q (w 0x2ee00180ba8213 0xd32085c0030285 0xc0c7410d8006 0xe0018190821f) (w 0x3564a780d51509 0x2a088c75b086d 0x2e40e641139982 0x1e40e640b9819a)) (q (w 0x3c4034411580e6 0x1cc069411980f2 0x2ec08c8c67039a 0x144ae80b501f2) (w 0x1eac08880830eb6 0x1ce3d58703006a 0x1cc545805114f5 0x3c403740518222))) (q (q (w 0x2ec08580b880df 0x1ba039c0ef0106 0x1be06681cd00f2 0x28da03cc395086d) (w 0x2a8c05a807900e6 0xe43ad895d152a 0x1dea028c03500a2 0x1ce02883c701da)) (q (w 0xd405a8767012d 0x1e6028807301b6 0x2d44a780051809 0xd403987ab00f2) (w 0x340868120800b 0x1dac516808301ca 0x40028a9d0ede 0x2542000c07300a2)))) (q (q (q (w 0x1443b7892b016a 0xd400080731516 0xb6413540018eca 0x3a0c075828d00da) (w 0x16842648112800b 0x3604785b70ea6 0x160c3aa81b90009 0x25472884e11982)) (q (w 0x3a2002c035001a 0x9aa006cad70366 0x3c4a740518152 0x1ce37280c6801f) (w 0x28a203cc1fd146d 0x544000408f8192 0x23a04ac75b150a 0x2543f187671c1a))) (q (q (w 0x63b288f50002 0x14601a805100d1 0x2b32034c10b00dd 0x460008011006e) (w 0x2b2a047c6a50981 0x23c5668a95006e 0x23c75d40378002 0x9c05e4037806e)) (q (w 0x26c03e85a8812b 0x1f608a81cd0b62 0x167c25280950836 0x2a543c681510182) (w 0x1a940ce8001159a 0x2a1401a808f006e 0xde35289d1011e 0x23e0e680ad18a5))))) (q (q (q (q (w 0x3e4041847f0025 0x23e08a808e8027 0x1fc07e81350125 0xa041d483a50076) (w 0x20c08c808d011e 0x2b34009c01301f2 0x1a940ce80370eba 0xde01a8001091e)) (q (w 0x2dac01dc00716f1 0x2b340178a94811b 0x26a047c001011a 0x139420d8043022a) (w 0x167c5668721021e 0x3140478a850002 0x23455c8acd152a 0x28dc3b68001006e))) (q (q (w 0x4c55e4043811a 0x23601a8001033a 0x3c40aa81450139 0x23e14180f90106) (w 0xf540478b0b0625 0xa0c1d480010006 0xdc04680f90106 0x2ae2046c043091e)) (q (w 0x10c0468acd0006 0x2a2201bc001006e 0x10e0008037008e 0xdc02180ed09c5) (w 0x46778aa6806f 0xfc07782488087 0x294c00c80ef009a 0x45448001006e)))) (q (q (q (w 0x15a01dc03b007f 0x1bc0818065020e 0x1f541ab8169020a 0xec5278a8501de) (w 0x2f6a01dc03f006e 0x1a2023c6791a9a 0xc0ce801301a2 0xd401f803b01f2)) (q (w 0x3b42718a528007 0x4e00080370006 0xe009853d0005 0x35c03989d71475) (w 0x44b08a890032 0x16e400380108027 0x39c36780048023 0x25445478a79000b))) (q (q (w 0x1455c40198006 0x643af8ebf0062 0x4c04280110ed6 0x34bc00740058006) (w 0x1403c400f810a 0x214009800f0022 0x2de4003802e800b 0x3040ce807c801f)) (q (w 0x2a54044859f0836 0x4c3c68761150a 0x944ae4011806a 0x3c3b680110033) (w 0xaa002c013000a 0x40028a370ebe 0x3e07f894e800b 0x1600980051a7e)))))) (q (q (q (q (q (w 0x1aac02e80bf1c39 0x3c0c21f82350a1a 0x34b404585a10366 0x29e41d280c3016e) (w 0x4f40a080d900fe 0x34c02880a90066 0x38c04f810101ae 0xc041803901ce)) (q (w 0x4c3af80118032 0x17411a4019800a 0x2a1401180ab001a 0x2a409e807f0032) (w 0x27c08080d300a2 0x20c01c80e701c6 0x4c00280110b72 0x19c02d400d8006))) (q (q (w 0x3475f40198b32 0x3600980050022 0x3943bd86e5001d 0x160098005001a) (w 0x38411080150079 0x1d1c1608576801b 0x3b74053871909f2 0xdbc39380fb0146)) (q (w 0xe43e98045042a 0x37c00586430b2a 0x3e01a800301c2 0x4c008c0070545) (w 0x42433d801c802b 0xfa417b80ab00fe 0x35c07b80510152 0x1c00a808301c6)))) (q (q (q (w 0x4c32f800d01ce 0x3a003c003000a 0x422007c0e70102 0x20407d800f0d9e) (w 0x1c06a80df0016 0x1407380e1001a 0x1e01a80030026 0x253c0a88d3f0585)) (q (w 0x160028013000e 0xc002876d0169 0x1d7c05a4007806a 0x3e01a8003001b) (w 0x3c56680e501b5 0x2a2400280071476 0x91451d400f8002 0x2a240078aa702a2))) (q (q (w 0x54422240138002 0x10a00ac0011512 0x4c00a8acd01ca 0x4544800f154e) (w 0x28da009c011001f 0x4c0078d3f000e 0x5669f8aa2800f 0x1e0078013000e)) (q (w 0x9c264858d0121 0x39f405080410166 0x4e24080830d9e 0xd4001800d0009) (w 0x343af8074801b 0x7c565400d8002 0xa2c014401d9a7e 0x7e3678ac10a0e))))) (q (q (q (q (w 0x22dc6c388330a2d 0x17d456c8bbd0be6 0x2744573801f09ba 0x13c2cc80cb019e) (w 0x273c00d8935015e 0x81475781e91c8e 0x29b45578abf003a 0x18b4091800f1a7e)) (q (w 0xd40018005016a 0x14dc2ad82368037 0x2b642638b1307ae 0x209c56f888b11a6) (w 0x18b400d881d104a 0x7400280b5040a 0x3c69f8a6d157e 0x1bca00dc0350006))) (q (q (w 0x9c455c829d0d7e 0x1a3c009824f0042 0x2fec72781170162 0x29b455780831d5e) (w 0x6449a8059032a 0xd40018d3f0df2 0x91c18a829c8027 0xff4201806d030e)) (q (w 0x222c37b890d0572 0x4c4118825108a 0x6449a8059067a 0x1c400d89a70df2) (w 0x8140418395032a 0x34fc55f8005016a 0x4001800f003a 0x18b45e84013806a)))) (q (q (q (w 0x2c2998d868033 0x16f461380a100aa 0x2f5c39086cf0c52 0x1842fd89d1143e) (w 0xc10280b50826 0x644d38481006a 0x4c4c185fb0826 0x81469f8abf14da)) (q (w 0x3c00e8005016a 0x2d402580350006 0xc003800d000a 0x304630400b806a) (w 0x29408a81d100a2 0x1ac04c80d1010e 0xc0418d3f149e 0x4c00580148027))) (q (q (w 0x140ab8007001a 0x1d7c0164007801e 0x143b480b48017 0x34542805314f6) (w 0xd40008003000e 0x3c69f8b788007 0x562003c00302a2 0x183c0318a07047a)) (q (w 0x11e407a400d80e2 0x8bc09280090946 0x544002848f02ae 0x5c00687d30a6a) (w 0x260078003000e 0x1d1c180830500d9 0x3745ed83550e4e 0x20c5038e3b0aaa)))))))) (q (q (q (w 0x562ca87d301e6 0x13242d68e3b0aa9 0x1ee407a83088033 0x1fc03b807b1c76) (w 0x12463c855508f2 0x17c00c8c4f008e 0x8bc0048015022a 0x1f4c29a800d002e)) (q (w 0x3cc041800502ae 0x123c001800f000e 0x4c3af84208013 0x55c0a880070012) (w 0x4001800f000a 0x2a143b58052800b 0x14514800f0022 0x2c54240078002))) (q (w 0xc002800701e6 0x1001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h28 h36 h42 h56 h59 h64 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,Z4031,Z794,Z794⟩,Z1503,Z2358⟩,⟨⟨(R Z270 u5 5),Z3610,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z970,(R Z4108 u36 36),Z970,Z970⟩,Z1598,(R Z2484 u108 108)⟩,⟨⟨Z496,Z3868,Z496,Z496⟩,(R u85 Z1109 85),Z1857,Z2771⟩,⟨⟨(R Z617 u108 108),Z3956,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1319,Z2042,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z816,Z4049,Z816,Z816⟩,Z1530,Z2382⟩,⟨⟨Z332,Z3666,Z332,Z332⟩,⟨(R Z1013 u28 28),Z4136,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1642,(R Z2592 u122 122)⟩,⟨⟨Z518,Z3901,Z518,Z518⟩,(R u85 Z1166 85),(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨Z691,Z3974,Z691,Z691⟩,Z1375,(R u121 (R u106 Z2096 106) 121),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4067 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1550,Z2415⟩,⟨⟨Z401,Z3747,Z401,Z401⟩,⟨Z1038,Z4157,Z1038,Z1038⟩,(R u101 (R u65 Z1703 65) 101),Z2656⟩,⟨⟨Z548,Z3921,Z548,Z548⟩,(R Z1206 u56 56),(R u37 Z1913 37),(R u120 Z2906 120)⟩,⟨⟨Z724,Z3992,Z724,Z724⟩,Z1430,Z2209,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z175,Z3564,Z175,Z175⟩,⟨Z925,Z4087,Z925,Z925⟩,Z1578,Z2437⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,(R u85 Z1066 85),Z1797,Z2688⟩,⟨⟨(R Z590 u28 28),Z3939,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u121 Z1268 121),(R u37 Z1973 37),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z778,Z4013,Z778,Z778⟩,(R u21 Z1449 21),(R u101 Z2304 101),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,Z4035,Z804,Z804⟩,Z1511,Z2365⟩,⟨⟨Z286,Z3616,Z286,Z286⟩,⟨Z980,(R Z4113 u36 36),Z980,Z980⟩,Z1602,(R u121 Z2516 121)⟩,⟨⟨(R u106 Z500 106),Z3876,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1128,(R Z1868 u108 108),(R u120 Z2791 120)⟩,⟨⟨Z645,Z3961,Z645,Z645⟩,Z1328,(R u120 Z2047 120),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z821,(R Z4053 u36 36),Z821,Z821⟩,Z1537,Z2387⟩,⟨⟨Z343,Z3690,Z343,Z343⟩,⟨Z1017,Z4141,Z1017,Z1017⟩,Z1648,Z2627⟩,⟨⟨Z522,Z3905,Z522,Z522⟩,(R u85 Z1170 85),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨Z695,Z3979,Z695,Z695⟩,(R Z1391 u123 123),(R u121 Z2109 121),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z894,Z4072,Z894,Z894⟩,Z1554,Z2420⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨(R u21 Z1044 21),Z4161,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u106 Z1749 106),Z2676⟩,⟨⟨Z555,Z3925,Z555,Z555⟩,(R u120 Z1217 120),(R u101 Z1934 101),(R u120 Z2910 120)⟩,⟨⟨Z747,Z3998,Z747,Z747⟩,Z1434,(R (R Z2219 u108 108) u123 123),Z3293⟩⟩,⟨⟨⟨Z179,Z3570,Z179,Z179⟩,⟨Z931,Z4092,Z931,Z931⟩,Z1583,(R Z2459 u64 64)⟩,⟨⟨Z465,Z3823,Z465,Z465⟩,Z1076,Z1801,(R u120 Z2692 120)⟩,⟨⟨Z594,Z3943,Z594,Z594⟩,(R u121 Z1280 121),(R u101 Z1987 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z782,Z4017,Z782,Z782⟩,(R u85 Z1475 85),(R u101 Z2313 101),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,Z4040,Z808,Z808⟩,Z1515,Z2369⟩,⟨⟨Z293,Z3632,Z293,Z293⟩,⟨Z986,Z4127,Z986,Z986⟩,(R Z1627 u28 28),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u106 Z504 106),Z3880,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1132 21),(R u37 Z1874 37),(R u120 Z2795 120)⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,(R Z1339 u122 122),(R u120 Z2051 120),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z825,Z4058,Z825,Z825⟩,Z1541,Z2392⟩,⟨⟨Z353,Z3696,Z353,Z353⟩,⟨Z1023,Z4146,Z1023,Z1023⟩,Z1656,(R Z2641 u123 123)⟩,⟨⟨Z539,Z3910,Z539,Z539⟩,Z1187,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨Z710,Z3983,Z710,Z710⟩,Z1422,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3241⟩⟩,⟨⟨⟨Z146,Z3524,Z146,Z146⟩,⟨Z904,Z4077,Z904,Z904⟩,Z1559,Z2426⟩,⟨⟨(R u1 Z417 1),Z3763,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1050 21),(R u106 Z1753 106),(R u120 Z2680 120)⟩,⟨⟨Z559,Z3930,Z559,Z559⟩,Z1222,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨Z757,Z4002,Z757,Z757⟩,Z1438,Z2229,Z3297⟩⟩,⟨⟨⟨Z183,Z3598,Z183,Z183⟩,⟨Z936,Z4099,Z936,Z936⟩,Z1587,Z2465⟩,⟨⟨Z476,Z3858,Z476,Z476⟩,(R u21 Z1080 21),Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z602,Z3947,Z602,Z602⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z1998 101),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨Z786,Z4021,Z786,Z786⟩,(R u85 Z1484 85),Z2329,Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z812,Z4044,Z812,Z812⟩,Z1521,(R u106 Z2373 106)⟩,⟨⟨Z318,Z3641,Z318,Z318⟩,⟨Z995,Z4132,Z995,Z995⟩,(R (R Z1632 u28 28) u64 64),Z2586⟩,⟨⟨Z513,Z3896,Z513,Z513⟩,Z1154,(R u37 Z1880 37),Z2804⟩,⟨⟨Z681,(R Z3969 u36 36),Z681,Z681⟩,Z1369,(R u120 Z2056 120),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z830,Z4063,Z830,Z830⟩,Z1546,Z2411⟩,⟨⟨Z375,Z3725,Z375,Z375⟩,⟨Z1031,Z4151,Z1031,Z1031⟩,(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123)⟩,⟨⟨Z544,Z3917,Z544,Z544⟩,Z1194,(R u37 Z1908 37),(R u120 Z2893 120)⟩,⟨⟨Z718,Z3987,Z718,Z718⟩,Z1426,Z2170,Z3257⟩⟩,⟨⟨⟨Z158,Z3546,Z158,Z158⟩,⟨Z921,Z4083,Z921,Z921⟩,Z1563,Z2430⟩,⟨⟨(R u65 Z441 65),Z3783,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1060 85),(R u106 Z1758 106),(R u120 Z2684 120)⟩,⟨⟨Z567,Z3934,Z567,Z567⟩,(R u120 Z1227 120),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z772,Z4007,Z772,Z772⟩,Z1444,(R (R Z2247 u36 36) u42 42),(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z188,Z3603,Z188,Z188⟩,⟨Z962,(R Z4104 u36 36),Z962,Z962⟩,Z1592,Z2476⟩,⟨⟨(R u106 Z489 106),Z3862,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1104 85),Z1847,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z613 u108 108),Z3952,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R Z1314 u28 28) u58 58),Z2011,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z790,Z4026,Z790,Z790⟩,(R u85 Z1493 85),Z2344,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4032,Z795,Z795⟩,Z1504,Z2359⟩,⟨⟨(R Z272 u5 5),Z3613,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z971,(R Z4109 u36 36),Z971,Z971⟩,Z1599,Z2485⟩,⟨⟨Z497,Z3873,Z497,Z497⟩,(R u85 Z1110 85),(R Z1865 u108 108),(R Z2776 u56 56)⟩,⟨⟨Z618,Z3958,Z618,Z618⟩,Z1322,(R u120 Z2043 120),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z817,Z4050,Z817,Z817⟩,Z1532,Z2383⟩,⟨⟨Z333,Z3668,Z333,Z333⟩,⟨(R Z1014 u28 28),Z4138,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1645,(R Z2593 u122 122)⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,(R u85 Z1167 85),(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨Z692,Z3975,Z692,Z692⟩,Z1384,(R u121 (R u106 Z2100 106) 121),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4069,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1551,Z2416⟩,⟨⟨Z402,Z3750,Z402,Z402⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,(R u101 (R u65 Z1704 65) 101),Z2662⟩,⟨⟨Z550,Z3922,Z550,Z550⟩,Z1213,(R u37 Z1915 37),(R u120 Z2907 120)⟩,⟨⟨Z743,(R Z3993 u36 36),Z743,Z743⟩,Z1431,Z2211,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z176,Z3566,Z176,Z176⟩,⟨Z927,Z4088,Z927,Z927⟩,Z1579,Z2439⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u85 Z1068 85),Z1798,Z2689⟩,⟨⟨(R Z591 u28 28),Z3940,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u121 Z1271 121),(R u37 Z1974 37),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z779,Z4014,Z779,Z779⟩,(R u21 Z1455 21),(R u101 Z2307 101),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,Z4036,Z805,Z805⟩,Z1512,(R u106 Z2366 106)⟩,⟨⟨Z287,Z3618,Z287,Z287⟩,⟨Z982,Z4124,Z982,Z982⟩,Z1603,Z2537⟩,⟨⟨(R u106 Z501 106),Z3877,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1129,(R Z1869 u108 108),(R u120 Z2792 120)⟩,⟨⟨Z647,Z3962,Z647,Z647⟩,(R Z1336 u122 122),Z2048,Z3155⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z822,Z4055,Z822,Z822⟩,Z1538,Z2388⟩,⟨⟨(R Z348 u69 69),Z3691,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1018,Z4142,Z1018,Z1018⟩,Z1653,Z2630⟩,⟨⟨Z529,(R Z3906 u36 36),Z529,Z529⟩,(R u85 Z1171 85),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨Z697,Z3980,Z697,Z697⟩,(R Z1392 u123 123),(R u106 Z2148 106),Z3211⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z896,Z4073,Z896,Z896⟩,Z1556,Z2421⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨(R u21 Z1046 21),Z4165,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1750,Z2677⟩,⟨⟨Z556,Z3926,Z556,Z556⟩,(R u120 Z1218 120),(R u101 Z1935 101),(R u120 Z2911 120)⟩,⟨⟨Z748,Z3999,Z748,Z748⟩,Z1435,(R (R Z2220 u108 108) u123 123),Z3294⟩⟩,⟨⟨⟨Z180,Z3572,Z180,Z180⟩,⟨Z932,Z4093,Z932,Z932⟩,Z1584,(R Z2460 u64 64)⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,(R u21 Z1077 21),Z1808,Z2693⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1282,(R u101 Z1995 101),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z783,Z4018,Z783,Z783⟩,(R u85 Z1478 85),(R u101 Z2316 101),Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4041,Z809,Z809⟩,Z1516,Z2370⟩,⟨⟨(R Z296 u69 69),Z3633,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z988,Z4128,Z988,Z988⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u106 Z505 106),Z3881,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1133 21),(R u37 Z1875 37),Z2796⟩,⟨⟨(R Z668 u69 69),Z3966,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1340 u122 122),(R u120 Z2053 120),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z826,Z4059,Z826,Z826⟩,Z1543,Z2401⟩,⟨⟨Z365,Z3716,Z365,Z365⟩,⟨Z1027,Z4147,Z1027,Z1027⟩,Z1657,(R Z2642 u123 123)⟩,⟨⟨Z541,Z3913,Z541,Z541⟩,Z1188,Z1905,(R u120 Z2887 120)⟩,⟨⟨Z713,Z3984,Z713,Z713⟩,Z1423,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3245⟩⟩,⟨⟨⟨Z149,Z3525,Z149,Z149⟩,⟨Z906,Z4078,Z906,Z906⟩,Z1560,Z2427⟩,⟨⟨(R u65 Z434 65),Z3764,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1052 21),Z1754,Z2681⟩,⟨⟨Z560,Z3931,Z560,Z560⟩,(R u120 Z1223 120),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨Z760,Z4003,Z760,Z760⟩,Z1439,Z2230,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z185,Z3599,Z185,Z185⟩,⟨Z941,Z4100,Z941,Z941⟩,Z1588,Z2469⟩,⟨⟨(R Z484 u42 42),Z3859,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1081 21),Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z603,Z3948,Z603,Z603⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 Z1999 101),Z3096⟩,⟨⟨Z787,(R Z4022 u36 36),Z787,Z787⟩,(R u85 Z1487 85),Z2332,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z813,Z4045,Z813,Z813⟩,Z1525,(R u106 Z2374 106)⟩,⟨⟨(R Z322 u5 5),Z3661,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1001,Z4133,Z1001,Z1001⟩,Z1635,(R Z2588 u122 122)⟩,⟨⟨Z515,Z3897,Z515,Z515⟩,(R u85 Z1156 85),(R u37 Z1882 37),Z2806⟩,⟨⟨Z688,Z3971,Z688,Z688⟩,Z1370,(R u120 Z2057 120),Z3187⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4064,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1547,Z2412⟩,⟨⟨Z379,Z3732,Z379,Z379⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,(R u37 (R u1 Z1672 1) 37),Z2647⟩,⟨⟨Z545,Z3918,Z545,Z545⟩,Z1196,(R u37 Z1909 37),(R u120 Z2894 120)⟩,⟨⟨Z719,Z3988,Z719,Z719⟩,Z1427,Z2177,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z172,Z3547,Z172,Z172⟩,⟨Z922,Z4084,Z922,Z922⟩,Z1571,Z2432⟩,⟨⟨(R u65 Z443 65),Z3784,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1062 85),Z1761,(R u120 Z2685 120)⟩,⟨⟨Z576,Z3935,Z576,Z576⟩,(R u120 Z1228 120),(R u37 Z1959 37),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z773,Z4008,Z773,Z773⟩,Z1445,Z2276,Z3302⟩⟩,⟨⟨⟨Z190,Z3606,Z190,Z190⟩,⟨Z967,(R Z4105 u36 36),Z967,Z967⟩,Z1595,Z2477⟩,⟨⟨Z491,Z3863,Z491,Z491⟩,(R u85 Z1106 85),Z1848,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z614 u108 108),Z3953,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1315,Z2020,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z791,Z4027,Z791,Z791⟩,Z1496,Z2345,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4033,Z796,Z796⟩,Z1507,(R u106 Z2361 106)⟩,⟨⟨Z284,Z3614,Z284,Z284⟩,⟨Z972,(R Z4111 u36 36),Z972,Z972⟩,Z1600,(R Z2486 u108 108)⟩,⟨⟨(R u106 Z498 106),Z3874,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1111 85),(R Z1866 u108 108),(R Z2777 u56 56)⟩,⟨⟨(R Z643 u5 5),Z3959,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1325,Z2044,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z819,Z4051,Z819,Z819⟩,Z1533,Z2385⟩,⟨⟨Z334,Z3670,Z334,Z334⟩,⟨(R Z1015 u28 28),Z4139,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1646,Z2594⟩,⟨⟨Z520,Z3903,Z520,Z520⟩,(R u85 Z1168 85),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨Z693,Z3976,Z693,Z693⟩,(R Z1389 u123 123),(R u121 Z2102 121),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4070,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1552,Z2417⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,⟨Z1040,Z4159,Z1040,Z1040⟩,Z1712,(R u120 Z2674 120)⟩,⟨⟨Z551,Z3923,Z551,Z551⟩,(R u120 Z1215 120),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨Z745,(R Z3994 u36 36),Z745,Z745⟩,Z1432,Z2214,Z3291⟩⟩,⟨⟨⟨Z177,Z3568,Z177,Z177⟩,⟨Z929,Z4089,Z929,Z929⟩,Z1580,Z2448⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,(R u85 Z1069 85),Z1799,(R u120 Z2690 120)⟩,⟨⟨Z592,Z3941,Z592,Z592⟩,(R u121 Z1274 121),(R u101 Z1985 101),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z780,Z4015,Z780,Z780⟩,(R u21 Z1461 21),(R u101 Z2310 101),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,Z4037,Z806,Z806⟩,Z1513,(R u106 Z2367 106)⟩,⟨⟨Z288,Z3619,Z288,Z288⟩,⟨Z983,Z4125,Z983,Z983⟩,Z1604,Z2554⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,(R u21 Z1130 21),(R Z1870 u108 108),(R u120 Z2793 120)⟩,⟨⟨Z648,Z3963,Z648,Z648⟩,(R Z1337 u122 122),(R u120 Z2049 120),Z3158⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z823,Z4056,Z823,Z823⟩,Z1539,Z2389⟩,⟨⟨(R Z349 u69 69),Z3692,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1019,Z4143,Z1019,Z1019⟩,Z1654,Z2636⟩,⟨⟨Z530,Z3908,Z530,Z530⟩,Z1180,(R u101 Z1898 101),Z2849⟩,⟨⟨Z702,Z3981,Z702,Z702⟩,(R Z1393 u123 123),(R u106 Z2161 106),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨Z898,Z4074,Z898,Z898⟩,Z1557,Z2424⟩,⟨⟨(R u1 Z408 1),Z3760,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1048 21),Z4166,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1751,(R u120 Z2678 120)⟩,⟨⟨Z557,Z3927,Z557,Z557⟩,Z1219,(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z749,Z4000,Z749,Z749⟩,Z1436,(R (R Z2221 u108 108) u123 123),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z181,Z3579,Z181,Z181⟩,⟨Z933,Z4097,Z933,Z933⟩,Z1585,(R Z2461 u64 64)⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,(R u21 Z1078 21),Z1809,Z2697⟩,⟨⟨Z597,Z3945,Z597,Z597⟩,Z1288,(R u101 Z1996 101),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z784,Z4019,Z784,Z784⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4042,Z810,Z810⟩,Z1519,Z2371⟩,⟨⟨(R Z298 u69 69),Z3635,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z989,Z4130,Z989,Z989⟩,(R (R Z1629 u28 28) u64 64),(R Z2567 u58 58)⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,(R u21 Z1140 21),(R u37 Z1876 37),Z2797⟩,⟨⟨Z671,Z3967,Z671,Z671⟩,Z1341,(R u120 Z2054 120),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z827,Z4060,Z827,Z827⟩,Z1544,Z2408⟩,⟨⟨Z371,Z3718,Z371,Z371⟩,⟨Z1029,Z4148,Z1029,Z1029⟩,Z1658,(R Z2644 u123 123)⟩,⟨⟨Z542,Z3915,Z542,Z542⟩,Z1190,(R u37 Z1906 37),(R u120 Z2888 120)⟩,⟨⟨Z714,Z3985,Z714,Z714⟩,Z1424,(R (R u106 Z2168 106) u122 122),Z3247⟩⟩,⟨⟨⟨Z152,Z3539,Z152,Z152⟩,⟨Z908,(R Z4079 u36 36),Z908,Z908⟩,Z1561,Z2428⟩,⟨⟨(R u65 Z437 65),Z3776,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1057 21),(R u106 Z1755 106),Z2682⟩,⟨⟨Z564,Z3932,Z564,Z564⟩,(R u120 Z1224 120),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z768,Z4004,Z768,Z768⟩,Z1440,Z2233,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z186,Z3601,Z186,Z186⟩,⟨Z944,Z4101,Z944,Z944⟩,Z1589,Z2470⟩,⟨⟨Z486,Z3860,Z486,Z486⟩,(R u21 Z1085 21),Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z605,(R Z3949 u36 36),Z605,Z605⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 Z2000 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z788,Z4024,Z788,Z788⟩,(R u85 Z1488 85),Z2333,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z814,Z4047,Z814,Z814⟩,Z1527,Z2375⟩,⟨⟨(R Z323 u5 5),Z3663,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1010 u28 28),Z4134,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1637,(R Z2589 u122 122)⟩,⟨⟨Z516,Z3898,Z516,Z516⟩,(R u85 Z1157 85),(R u37 (R Z1888 u5 5) 37),(R Z2827 u56 56)⟩,⟨⟨Z689,Z3972,Z689,Z689⟩,Z1372,Z2059,Z3200⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4065,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1548,Z2413⟩,⟨⟨Z396,Z3745,Z396,Z396⟩,⟨Z1036,Z4153,Z1036,Z1036⟩,(R u101 (R u65 Z1692 65) 101),Z2649⟩,⟨⟨Z546,Z3919,Z546,Z546⟩,Z1199,(R u37 Z1910 37),(R u120 Z2899 120)⟩,⟨⟨Z720,Z3990,Z720,Z720⟩,Z1428,(R u59 Z2189 59),(R Z3259 u123 123)⟩⟩,⟨⟨⟨Z173,Z3550,Z173,Z173⟩,⟨Z923,Z4085,Z923,Z923⟩,Z1575,Z2434⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1064 85),Z1765,(R u120 Z2686 120)⟩,⟨⟨(R Z586 u28 28),Z3937,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1229,(R u37 Z1960 37),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z775,Z4011,Z775,Z775⟩,Z1446,(R u37 Z2278 37),Z3303⟩⟩,⟨⟨⟨Z247,Z3608,Z247,Z247⟩,⟨Z968,(R Z4106 u36 36),Z968,Z968⟩,Z1596,(R Z2482 u108 108)⟩,⟨⟨(R u106 Z492 106),Z3864,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1107 85),Z1851,Z2753⟩,⟨⟨(R Z615 u108 108),Z3954,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1316,Z2026,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z792,Z4028,Z792,Z792⟩,Z1500,(R Z2354 u42 42),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,Z4034,Z797,Z797⟩,Z1510,(R u106 Z2362 106)⟩,⟨⟨Z285,Z3615,Z285,Z285⟩,⟨Z979,(R Z4112 u36 36),Z979,Z979⟩,Z1601,(R Z2487 u108 108)⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,(R u85 Z1112 85),Z1867,(R u120 Z2790 120)⟩,⟨⟨(R Z644 u5 5),Z3960,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1326,(R u120 Z2045 120),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z820,Z4052,Z820,Z820⟩,Z1536,Z2386⟩,⟨⟨Z335,Z3689,Z335,Z335⟩,⟨Z1016,Z4140,Z1016,Z1016⟩,Z1647,(R Z2617 u49 49)⟩,⟨⟨Z521,Z3904,Z521,Z521⟩,(R u85 Z1169 85),(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨⟨Z694,Z3978,Z694,Z694⟩,(R Z1390 u123 123),(R u121 Z2106 121),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3515,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,Z4071,Z883,Z883⟩,Z1553,Z2418⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,(R (R Z1734 u36 36) u42 42),Z2675⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1216,(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨⟨Z746,Z3997,Z746,Z746⟩,Z1433,(R (R Z2217 u108 108) u123 123),(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z178,Z3569,Z178,Z178⟩,⟨Z930,Z4090,Z930,Z930⟩,Z1582,(R Z2458 u64 64)⟩,⟨⟨Z462,Z3818,Z462,Z462⟩,(R u85 (R Z1075 u69 69) 85),Z1800,(R u120 Z2691 120)⟩,⟨⟨Z593,Z3942,Z593,Z593⟩,(R u121 Z1277 121),(R u101 Z1986 101),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z781,Z4016,Z781,Z781⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2311 101),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,(R Z4038 u36 36),Z807,Z807⟩,Z1514,(R u106 Z2368 106)⟩,⟨⟨Z289,Z3620,Z289,Z289⟩,⟨Z985,Z4126,Z985,Z985⟩,Z1606,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u106 Z503 106),Z3879,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u21 Z1131 21),(R u37 Z1873 37),(R u120 Z2794 120)⟩,⟨⟨Z651,Z3964,Z651,Z651⟩,(R Z1338 u122 122),Z2050,Z3178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z824,Z4057,Z824,Z824⟩,Z1540,Z2391⟩,⟨⟨(R Z352 u69 69),Z3694,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1020,Z4145,Z1020,Z1020⟩,Z1655,Z2639⟩,⟨⟨Z538,Z3909,Z538,Z538⟩,Z1182,(R u101 Z1901 101),Z2850⟩,⟨⟨Z709,Z3982,Z709,Z709⟩,Z1421,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3240⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨Z899,Z4076,Z899,Z899⟩,Z1558,Z2425⟩,⟨⟨(R u1 Z411 1),Z3762,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1049 21),Z4167,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u106 Z1752 106),(R u120 Z2679 120)⟩,⟨⟨Z558,(R Z3928 u36 36),Z558,Z558⟩,(R u120 Z1221 120),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z756,Z4001,Z756,Z756⟩,Z1437,(R Z2222 u123 123),Z3296⟩⟩,⟨⟨⟨Z182,Z3589,Z182,Z182⟩,⟨Z934,Z4098,Z934,Z934⟩,Z1586,Z2463⟩,⟨⟨Z473,Z3854,Z473,Z473⟩,(R u21 Z1079 21),Z1811,Z2700⟩,⟨⟨Z599,Z3946,Z599,Z599⟩,Z1305,(R u101 Z1997 101),Z3052⟩,⟨⟨Z785,Z4020,Z785,Z785⟩,(R u85 Z1482 85),Z2325,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3399,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z4043,Z811,Z811⟩,Z1520,(R u106 Z2372 106)⟩,⟨⟨Z305,Z3639,Z305,Z305⟩,⟨Z992,Z4131,Z992,Z992⟩,(R (R Z1631 u28 28) u64 64),Z2583⟩,⟨⟨Z512,Z3895,Z512,Z512⟩,(R u21 Z1145 21),(R u37 Z1879 37),Z2799⟩,⟨⟨Z678,Z3968,Z678,Z678⟩,(R (R Z1362 u25 25) u28 28),Z2055,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z829,Z4062,Z829,Z829⟩,Z1545,Z2409⟩,⟨⟨Z372,Z3724,Z372,Z372⟩,⟨Z1030,Z4149,Z1030,Z1030⟩,Z1659,(R Z2645 u123 123)⟩,⟨⟨Z543,Z3916,Z543,Z543⟩,Z1193,(R u37 Z1907 37),(R u120 Z2891 120)⟩,⟨⟨Z717,Z3986,Z717,Z717⟩,Z1425,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3251⟩⟩,⟨⟨⟨Z155,Z3545,Z155,Z155⟩,⟨Z920,(R Z4080 u36 36),Z920,Z920⟩,Z1562,Z2429⟩,⟨⟨(R u65 Z440 65),Z3780,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u106 Z1756 106),Z2683⟩,⟨⟨Z565,Z3933,Z565,Z565⟩,(R u120 Z1226 120),Z1957,(R u121 Z2944 121)⟩,⟨⟨Z771,Z4006,Z771,Z771⟩,Z1441,Z2242,Z3300⟩⟩,⟨⟨⟨Z187,Z3602,Z187,Z187⟩,⟨Z946,Z4102,Z946,Z946⟩,Z1591,Z2475⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,(R u85 Z1103 85),Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z608,Z3951,Z608,Z608⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2009,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z789,Z4025,Z789,Z789⟩,(R u85 Z1490 85),Z2343,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z815,Z4048,Z815,Z815⟩,Z1529,Z2379⟩,⟨⟨Z331,Z3665,Z331,Z331⟩,⟨(R Z1011 u28 28),Z4135,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1641,(R Z2591 u122 122)⟩,⟨⟨Z517,Z3899,Z517,Z517⟩,(R u85 Z1158 85),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨Z690,Z3973,Z690,Z690⟩,Z1373,(R u121 (R u106 Z2093 106) 121),Z3204⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4066,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1549,Z2414⟩,⟨⟨Z400,Z3746,Z400,Z400⟩,⟨Z1037,Z4156,Z1037,Z1037⟩,(R u101 (R u65 Z1698 65) 101),Z2651⟩,⟨⟨Z547,Z3920,Z547,Z547⟩,(R Z1205 u56 56),(R u37 Z1911 37),(R u120 Z2902 120)⟩,⟨⟨Z723,Z3991,Z723,Z723⟩,Z1429,(R Z2192 u41 41),(R Z3260 u123 123)⟩⟩,⟨⟨⟨Z174,Z3563,Z174,Z174⟩,⟨Z924,Z4086,Z924,Z924⟩,Z1576,Z2435⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1065 85),Z1796,Z2687⟩,⟨⟨(R Z588 u28 28),Z3938,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u121 Z1265 121),(R u37 Z1962 37),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z777,Z4012,Z777,Z777⟩,Z1447,(R u37 Z2291 37),(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z258,Z3609,Z258,Z258⟩,⟨Z969,(R Z4107 u36 36),Z969,Z969⟩,Z1597,(R Z2483 u108 108)⟩,⟨⟨(R u106 Z495 106),Z3866,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1108 85),Z1854,Z2770⟩,⟨⟨(R Z616 u108 108),Z3955,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1317,(R (R Z2034 u36 36) u56 56),(R u121 Z3132 121)⟩,⟨⟨Z793,Z4029,Z793,Z793⟩,Z1501,(R u106 Z2356 106),Z3328⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
