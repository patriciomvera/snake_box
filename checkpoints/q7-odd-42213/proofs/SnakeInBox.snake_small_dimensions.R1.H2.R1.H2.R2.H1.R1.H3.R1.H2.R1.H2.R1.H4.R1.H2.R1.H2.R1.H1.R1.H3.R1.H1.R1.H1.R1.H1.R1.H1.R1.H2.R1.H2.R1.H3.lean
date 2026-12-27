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
private def s2536816 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 96114251522628260181950494) (lf 3350935) (lf 9518817198302440767492)) (node (lf 29139004497941) (lf 5436465223) (lf 10201563160) (lf 29139004497941)) (node (lf 53328528793625) (lf 123710025195679) (lf 16107503656) (lf 53328528793625)) (node (lf 12819226791) (lf 9445818464107209818288) (lf 15033204832) (lf 12819226791))) (node (node (lf 10134560903) (lf 1441187619047604256) (lf 3342681) (lf 10134560903)) (node (lf 47832447000599) (lf 114912724066449) (lf 10940039198) (lf 47832447000599)) (node (lf 88521357598865) (lf 12986944728738600517664) (lf 12214689846) (lf 88521357598865)) (node (lf 106114751766697) (lf 208915598770236) (lf 16108011622) (lf 106114751766697))) (node (node (lf 110512261111943) (lf 127008023044231) (lf 3539321) (lf 110512261111943)) (node (lf 6715326495144419672198) (lf 122060220711062) (lf 12886237248) (lf 6715326495144419672198)) (node (lf 1351843) (lf 127558852591782) (lf 1638595) (lf 1351843)) (node (lf 101167352037526) (lf 141304291786944) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43432789794823) (lf 1925325) (lf 9664659472) (lf 43432789794823)) (node (lf 102815008792731) (lf 15101305037) (lf 983075) (lf 102815008792731)) (node (lf 8560118009301034123400) (lf 68726792429645) (lf 15436677222) (lf 8560118009301034123400)) (node (lf 68723839311917) (lf 3522845) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 1204359) (lf 106115691372703) (lf 3522881) (lf 1204359)) (node (lf 10537312403) (lf 16040714439) (lf 92369446043676) (lf 10537312403)) (node (lf 35736342732825) (lf 140202833862863) (lf 1638452) (lf 35736342732825)) (node (lf 1450033) (lf 991335) (lf 16107962464) (lf 1450033))) (node (node (lf 11208417415) (lf 1614019) (lf 3490145) (lf 11208417415)) (node (lf 100615985504407) (lf 123709085524113) (lf 13423067166) (lf 100615985504407)) (node (lf 88521223381137) (lf 1153045214564942032) (lf 139650191573046) (lf 88521223381137)) (node (lf 132503030833297) (lf 2089087) (lf 1966187) (lf 132503030833297))) (node (node (lf 110511187370117) (lf 1044949476249747652) (lf 3416479) (lf 110511187370117)) (node (lf 10330573015638421454868) (lf 1549304248486510616) (lf 14362001443) (lf 10330573015638421454868)) (node (lf 94569074278532) (lf 57731273498665) (lf 1597540) (lf 94569074278532)) (node (lf 106115288719513) (lf 3293443) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 44532435656713) (lf 1794243) (lf 10939990040) (lf 44532435656713)) (node (lf 85837127663781805736280076) (lf 1008927827197264028) (lf 17046683683) (lf 85837127663781805736280076)) (node (lf 1433773) (lf 130307833036972) (lf 1638520) (lf 1433773)) (node (lf 106115557073053) (lf 3162411) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 1597587) (lf 140200551866551) (lf 3244363) (lf 1597587)) (node (lf 10537312389) (lf 53331750395921) (lf 117658213859356) (lf 10537312389)) (node (lf 53330676293661) (lf 122610245099679) (lf 1966132) (lf 53330676293661)) (node (lf 35737416605713) (lf 1040471) (lf 15435874404) (lf 35737416605713))) (node (node (lf 13745036271623) (lf 112713432342661) (lf 3457381) (lf 13745036271623)) (node (lf 118209782161559) (lf 1761367) (lf 10604183582) (lf 118209782161559)) (node (lf 123708011454621) (lf 1153045214430625952) (lf 123158187999296) (lf 123708011454621)) (node (lf 1387141674136010772) (lf 140754603065534) (lf 1015915) (lf 1387141674136010772))) (node (node (lf 110512261243017) (lf 1044949476249747592) (lf 83572547584016) (lf 110512261243017)) (node (lf 101715631349909) (lf 122060556427418) (lf 819235) (lf 101715631349909)) (node (lf 127005875314855) (lf 132506789404841) (lf 983107) (lf 127005875314855)) (node (lf 105565532782744) (lf 3514795) (lf 105565532782744) (lf 105565532782744))) (node (node (lf 7674638256168252850312) (lf 7315529805) (lf 13423018008) (lf 7674638256168252850312)) (node (lf 86441664234464075638292494) (lf 53332690001999) (lf 11274838056) (lf 86441664234464075638292494)) (node (lf 3288703013) (lf 140203907735727) (lf 14362116182) (lf 3288703013)) (node (lf 35738356244535) (lf 3326251) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 10000375941) (lf 140200551833759) (lf 3211601) (lf 10000375941)) (node (lf 47830433718291) (lf 114912858284177) (lf 16107405340) (lf 47830433718291)) (node (lf 53330676293649) (lf 140202699579551) (lf 13423263798) (lf 53330676293649)) (node (lf 97318524493969) (lf 712759) (lf 1015908) (lf 97318524493969))) (node (node (lf 22541666230281) (lf 118211393167559) (lf 3408249) (lf 22541666230281)) (node (lf 100615985488007) (lf 14899929286) (lf 426019) (lf 100615985488007)) (node (lf 7084274890716363292816) (lf 1892455) (lf 12885884992) (lf 7084274890716363292816)) (node (lf 1387141674136010772) (lf 141304358904033) (lf 17047617662) (lf 1387141674136010772))) (node (node (lf 112709673787525) (lf 12175328519692063703106) (lf 13087408144) (lf 112709673787525)) (node (lf 828750302635278472) (lf 68725987057693) (lf 1335403) (lf 828750302635278472)) (node (lf 10920940888539839889416) (lf 893035) (lf 17047249022) (lf 10920940888539839889416)) (node (lf 68723570860085) (lf 3424537) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 84672462880915) (lf 15906513101) (lf 126454038577176) (lf 84672462880915)) (node (lf 18144022470673) (lf 69825498701855) (lf 123156577386536) (lf 18144022470673)) (node (lf 3288719399) (lf 141303419314353) (lf 16107880534) (lf 3288719399)) (node (lf 69823350956087) (lf 3473717) (lf 69823350956087) (lf 69823350956087))))) (node (node (node (node (lf 1106053) (lf 106115691405495) (lf 3408193) (lf 1106053)) (node (lf 29138736029701) (lf 6376005711) (lf 139648178307096) (lf 29138736029701)) (node (lf 35736342749201) (lf 123710025162959) (lf 11275272232) (lf 35736342749201)) (node (lf 11745419407) (lf 9445818464106941382832) (lf 126458870415456) (lf 11745419407))) (node (node (lf 11208302727) (lf 1441187618913386528) (lf 3318163) (lf 11208302727)) (node (lf 47830836371463) (lf 132506252353741) (lf 92369580261406) (lf 47830836371463)) (node (lf 123705863954585) (lf 12986944728738600452128) (lf 16107618358) (lf 123705863954585)) (node (lf 97318390276241) (lf 208915598639164) (lf 15436021862) (lf 97318390276241))) (node (node (lf 84122371432581) (lf 8486430125394151096454) (lf 3187075) (lf 84122371432581)) (node (lf 1253401) (lf 53332287348761) (lf 1597603) (lf 1253401)) (node (lf 1368227) (lf 1071984270166769830) (lf 14362001475) (lf 1368227)) (node (lf 855785096552431766) (lf 141303352131776) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 87420906365063) (lf 1695939) (lf 85772107743256) (lf 87420906365063)) (node (lf 120407194837147) (lf 15101304989) (lf 1335416) (lf 120407194837147)) (node (lf 8560118009301034107016) (lf 68726792429613) (lf 1638507) (lf 8560118009301034107016)) (node (lf 68723839311901) (lf 3408159) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1335431) (lf 140200686117047) (lf 3547567) (lf 1335431)) (node (lf 86321931657349) (lf 13893165199) (lf 105563585773596) (lf 86321931657349)) (node (lf 53328528777241) (lf 123710025097375) (lf 14362001460) (lf 53328528777241)) (node (lf 35737416622121) (lf 991319) (lf 15033368672) (lf 35737416622121))) (node (node (lf 13355901063) (lf 1630403) (lf 3514795) (lf 13355901063)) (node (lf 118208171548823) (lf 132505178546321) (lf 117658348077086) (lf 118208171548823)) (node (lf 106113677893785) (lf 1013431976714698912) (lf 13087801408) (lf 106113677893785)) (node (lf 132504104607913) (lf 1720444884026638398) (lf 1966315) (lf 132504104607913))) (node (node (lf 110512261111941) (lf 936859236700815496) (lf 3441021) (lf 110512261111941)) (node (lf 10330573015638421454856) (lf 6376104027) (lf 14362632278) (lf 10330573015638421454856)) (node (lf 1368103) (lf 66527500754985) (lf 15436636262) (lf 1368103)) (node (lf 101717107875993) (lf 3326211) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 44533509398537) (lf 1053962173398220994) (lf 92369177608216) (lf 44533509398537)) (node (lf 85837127663781805736230924) (lf 1826911) (lf 17046986878) (lf 85837127663781805736230924)) (node (lf 1532077) (lf 1957999) (lf 1638524) (lf 1532077)) (node (lf 105565801365676) (lf 3244331) (lf 105565801365676) (lf 105565801365676)))) (node (node (node (lf 873787397950718084) (lf 140200551866527) (lf 3293515) (lf 873787397950718084)) (node (lf 702645114753925252) (lf 1513254010252525584) (lf 123155772080156) (lf 702645114753925252)) (node (lf 35736342700049) (lf 140202699612319) (lf 983092) (lf 35736342700049)) (node (lf 35737416572945) (lf 1040439) (lf 876644) (lf 35737416572945))) (node (node (lf 22541666164743) (lf 13490495621) (lf 3539301) (lf 22541666164743)) (node (lf 100615985488019) (lf 52232775720983) (lf 139648580960286) (lf 100615985488019)) (node (lf 123705863905425) (lf 59930430971941) (lf 126456722931776) (lf 123705863905425)) (node (lf 169328817643556) (lf 140754602934462) (lf 17046683755) (lf 169328817643556))) (node (node (lf 6198790635083801870468) (lf 1044949476249731208) (lf 85771570872336) (lf 6198790635083801870468)) (node (lf 720660063086346376) (lf 1810525) (lf 1335396) (lf 720660063086346376)) (node (lf 8486285992611741450374) (lf 128108608430249) (lf 1597560) (lf 8486285992611741450374)) (node (lf 12685107355) (lf 3547567) (lf 12685107355) (lf 12685107355))) (node (node (lf 7674638256168252833928) (lf 5436448781) (lf 117657945423896) (lf 7674638256168252833928)) (node (lf 88521357615255) (lf 69825498701911) (lf 13087604776) (lf 88521357615255)) (node (lf 4094042157) (lf 140203773452495) (lf 126458199326806) (lf 4094042157)) (node (lf 35738356244511) (lf 3178801) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 13221601413) (lf 1581121) (lf 3342673) (lf 13221601413)) (node (lf 17044108140551) (lf 132506252353743) (lf 10469965852) (lf 17044108140551)) (node (lf 88521357631641) (lf 9371954918371161129118) (lf 117659958689846) (lf 88521357631641)) (node (lf 132503030849705) (lf 206716307046488) (lf 17046683748) (lf 132503030849705))) (node (node (lf 110510650499207) (lf 127008023060679) (lf 3424633) (lf 110510650499207)) (node (lf 118208171532423) (lf 14899929238) (lf 12214255651) (lf 118208171532423)) (node (lf 8265006124671624773776) (lf 128108608413863) (lf 12885917760) (lf 8265006124671624773776)) (node (lf 1499191) (lf 141304358904001) (lf 1015928) (lf 1499191))) (node (node (lf 112710479126669) (lf 1695949) (lf 117657408552976) (lf 112710479126669)) (node (lf 828750302635262088) (lf 15101305051) (lf 1925283) (lf 828750302635262088)) (node (lf 10920940892388331913224) (lf 1941739) (lf 14362935382) (lf 10920940892388331913224)) (node (lf 35738221977645) (lf 3490073) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1220629) (lf 15906480325) (lf 10201423896) (lf 1220629)) (node (lf 35736342749213) (lf 69825364418591) (lf 11275108392) (lf 35736342749213)) (node (lf 4228259887) (lf 9445818464107210014928) (lf 14362280022) (lf 4228259887)) (node (lf 35738356146207) (lf 3506485) (lf 35738356146207) (lf 35738356146207))))) (node (node (node (node (lf 1335429) (lf 140200686117051) (lf 3440961) (lf 1335429)) (node (lf 29139004465157) (lf 16040730831) (lf 86871887822876) (lf 29139004465157)) (node (lf 53328528793617) (lf 140202833862871) (lf 11275305000) (lf 53328528793617)) (node (lf 16040452263) (lf 9445818463007429755056) (lf 15033262176) (lf 16040452263))) (node (node (lf 13355786375) (lf 7121298999747529801888) (lf 3408225) (lf 13355786375)) (node (lf 100615582834835) (lf 132505178579089) (lf 105563719991326) (lf 100615582834835)) (node (lf 123705863954577) (lf 12986944728738332016672) (lf 12214796342) (lf 123705863954577)) (node (lf 132503030833321) (lf 1711436585126035516) (lf 15436054630) (lf 132503030833321))) (node (node (lf 110510650499205) (lf 8486466157489704943750) (lf 3219847) (lf 110510650499205)) (node (lf 18143619751945) (lf 66526426882073) (lf 1638435) (lf 18143619751945)) (node (lf 55528894308389) (lf 1908841) (lf 14362894422) (lf 55528894308389)) (node (lf 104465886920854) (lf 3227907) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 113810124972175) (lf 1794255) (lf 86871619387416) (lf 113810124972175)) (node (lf 120407060603027) (lf 123709890863261) (lf 1015843) (lf 120407060603027)) (node (lf 876591) (lf 132507057627309) (lf 1925320) (lf 876591)) (node (lf 68723570810909) (lf 3408169) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 1597575) (lf 140200686117039) (lf 3162443) (lf 1597575)) (node (lf 10537345173) (lf 1712209) (lf 13087506460) (lf 10537345173)) (node (lf 35736342732817) (lf 140202833862815) (lf 15435874356) (lf 35736342732817)) (node (lf 35737416622097) (lf 991287) (lf 15033401440) (lf 35737416622097))) (node (node (lf 13356032135) (lf 1613893) (lf 3539297) (lf 13356032135)) (node (lf 100615582834823) (lf 132506252353681) (lf 123155906297886) (lf 100615582834823)) (node (lf 123705863938201) (lf 1153045214564941984) (lf 13423345728) (lf 123705863938201)) (node (lf 132503030800529) (lf 141304358887647) (lf 983147) (lf 132503030800529))) (node (node (lf 110511187435657) (lf 8560226109437932765320) (lf 3539325) (lf 110511187435657)) (node (lf 10330573015638421438472) (lf 14967087323) (lf 15033172003) (lf 10330573015638421438472)) (node (lf 100617059377319) (lf 66527500738601) (lf 1597547) (lf 100617059377319)) (node (lf 106115288604825) (lf 3350935) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 7674566190327676371080) (lf 1679437) (lf 105563317338136) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 53332690034775) (lf 100066832859176) (lf 8117288054694580748428)) (node (lf 1532079) (lf 140203907735783) (lf 17047289982) (lf 1532079)) (node (lf 103916332482716) (lf 3260715) (lf 103916332482716) (lf 103916332482716)))) (node (node (node (lf 10000343173) (lf 105015642808479) (lf 3342667) (lf 10000343173)) (node (lf 1237015) (lf 123709085573321) (lf 10469802012) (lf 1237015)) (node (lf 53328528744465) (lf 140202699579599) (lf 17046683700) (lf 53328528744465)) (node (lf 11215841098488869093392) (lf 843863) (lf 1966180) (lf 11215841098488869093392))) (node (node (lf 13745036271621) (lf 13758931077) (lf 3285391) (lf 13745036271621)) (node (lf 118208171532435) (lf 12617996333166656798742) (lf 11274616867) (lf 118208171532435)) (node (lf 123708011454617) (lf 1603340847951945764) (lf 12885778496) (lf 123708011454617)) (node (lf 169328817643540) (lf 1153061708313116862) (lf 1966200) (lf 169328817643540))) (node (node (lf 9887797121270329483268) (lf 745549) (lf 86871082516496) (lf 9887797121270329483268)) (node (lf 828750302635278484) (lf 68725987057755) (lf 15435874339) (lf 828750302635278484)) (node (lf 8486322024707295297670) (lf 132506789159081) (lf 1597564) (lf 8486322024707295297670)) (node (lf 35738222026805) (lf 3326221) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 10134659219) (lf 14027432133) (lf 123155503644696) (lf 10134659219)) (node (lf 8191210140627843104918) (lf 53332690001951) (lf 13423149096) (lf 8191210140627843104918)) (node (lf 7315267629) (lf 8855513644349823500462) (lf 14362173526) (lf 7315267629)) (node (lf 69823350956091) (lf 3391797) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 11074183301) (lf 11806208975238779502624) (lf 3408215) (lf 11074183301)) (node (lf 47830836387863) (lf 123709085556937) (lf 10469998620) (lf 47830836387863)) (node (lf 88521357631633) (lf 9371950412022486253726) (lf 123157516910646) (lf 88521357631633)) (node (lf 132504104607919) (lf 68726792364093) (lf 15435915366) (lf 132504104607919))) (node (node (lf 92919001325703) (lf 118210990497927) (lf 3449251) (lf 92919001325703)) (node (lf 118209782210711) (lf 14430027926) (lf 12215148598) (lf 118209782210711)) (node (lf 303139) (lf 130857454854342) (lf 139650862661696) (lf 303139)) (node (lf 104465954168998) (lf 141304358772929) (lf 17046683768) (lf 104465954168998))) (node (node (lf 112711552868493) (lf 1679555) (lf 123154966773776) (lf 112711552868493)) (node (lf 1269787) (lf 123709890977949) (lf 1966115) (lf 1269787)) (node (lf 6789194545579406164104) (lf 1958123) (lf 15034024032) (lf 6789194545579406164104)) (node (lf 35738221977629) (lf 3522841) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 29138736029715) (lf 13758931085) (lf 16107372568) (lf 29138736029715)) (node (lf 53328528793629) (lf 123710025195735) (lf 126455112319016) (lf 53328528793629)) (node (lf 12819243183) (lf 9445818464107210014896) (lf 14362312790) (lf 12819243183)) (node (lf 69823350956079) (lf 3522869) (lf 69823350956079) (lf 69823350956079))))) (node (node (node (node (lf 1597573) (lf 106115691372719) (lf 3506497) (lf 1597573)) (node (lf 10268876947) (lf 14966972615) (lf 10940022812) (lf 10268876947)) (node (lf 53330676293663) (lf 123710025162911) (lf 139649252048936) (lf 53330676293663)) (node (lf 16040583343) (lf 1040505) (lf 15772418144) (lf 16040583343))) (node (node (lf 11208351879) (lf 9445602264933595545776) (lf 3440993) (lf 11208351879)) (node (lf 118207768879251) (lf 132506252353737) (lf 13087522846) (lf 118207768879251)) (node (lf 123708011454623) (lf 12986944727638820388896) (lf 12214829110) (lf 123708011454623)) (node (lf 132504104607917) (lf 1711436585126035516) (lf 139653412798566) (lf 132504104607917))) (node (node (lf 92919001325701) (lf 114912455598217) (lf 3391869) (lf 92919001325701)) (node (lf 10330320810210796666888) (lf 66526963769369) (lf 1638563) (lf 10330320810210796666888)) (node (lf 95119098552453) (lf 66527500755045) (lf 15033983072) (lf 95119098552453)) (node (lf 106115288719529) (lf 3252619) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 927837191354310790) (lf 1925327) (lf 10200834072) (lf 927837191354310790)) (node (lf 837756402579759250) (lf 14832738461) (lf 1335420) (lf 837756402579759250)) (node (lf 10994736881380318609442) (lf 131957302050988) (lf 1966280) (lf 10994736881380318609442)) (node (lf 106115557187741) (lf 3522857) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1335443) (lf 105015911309471) (lf 3195211) (lf 1335443)) (node (lf 10268876933) (lf 53331750412305) (lf 13423050780) (lf 10268876933)) (node (lf 53328528777233) (lf 140202699612375) (lf 876596) (lf 53328528777233)) (node (lf 35737416605737) (lf 1040487) (lf 139653010145376) (lf 35737416605737))) (node (node (lf 1122313) (lf 13758963909) (lf 3391845) (lf 1122313)) (node (lf 118207768879239) (lf 14765555860) (lf 16107421726) (lf 118207768879239)) (node (lf 106113677893777) (lf 1153045214564843680) (lf 117660629778496) (lf 106113677893777)) (node (lf 132504104607889) (lf 140754603065566) (lf 1925240) (lf 132504104607889))) (node (node (lf 110512261177481) (lf 1044945627757707400) (lf 3539327) (lf 110512261177481)) (node (lf 84122774184073) (lf 14967070875) (lf 15033720928) (lf 84122774184073)) (node (lf 100616656707719) (lf 132506789404873) (lf 1966275) (lf 100616656707719)) (node (lf 105565532897432) (lf 3416479) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 7674638247921714299016) (lf 6241787981) (lf 13087473688) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 53332690034719) (lf 105564391079976) (lf 8117414157133615890572)) (node (lf 1053944579064430754) (lf 140203907735759) (lf 123159664394326) (lf 1053944579064430754)) (node (lf 1564735) (lf 3309867) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221568645) (lf 140200551833775) (lf 3178833) (lf 13221568645)) (node (lf 17044108140563) (lf 132505178595529) (lf 126454307012636) (lf 17044108140563)) (node (lf 53330676293657) (lf 122609976598687) (lf 13087719478) (lf 53330676293657)) (node (lf 11215908654132681342992) (lf 843831) (lf 983140) (lf 11215908654132681342992))) (node (node (lf 22541666164741) (lf 918844288368394372) (lf 3482023) (lf 22541666164741)) (node (lf 118209782145171) (lf 122609976533143) (lf 11275624488) (lf 118209782145171)) (node (lf 123708011454609) (lf 1603338648727093284) (lf 16107700288) (lf 123708011454609)) (node (lf 169328347742228) (lf 140203706269886) (lf 1966204) (lf 169328347742228))) (node (node (lf 86321394720901) (lf 745551) (lf 10939924496) (lf 86321394720901)) (node (lf 828746454143238280) (lf 68725987057741) (lf 15436374118) (lf 828746454143238280)) (node (lf 1384489) (lf 131957033582760) (lf 17046683715) (lf 1384489)) (node (lf 68723839311931) (lf 3408153) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403111059) (lf 14832771277) (lf 10201366552) (lf 10403111059)) (node (lf 1318945) (lf 53332689936415) (lf 117659019165736) (lf 1318945)) (node (lf 15906250925) (lf 9372022478413690945710) (lf 15772336214) (lf 15906250925)) (node (lf 35738356211743) (lf 3424565) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1105927) (lf 1441187619047702560) (lf 3178841) (lf 1105927)) (node (lf 47830433718279) (lf 132505178579145) (lf 139648446742556) (lf 47830433718279)) (node (lf 123705863954589) (lf 1843297) (lf 126456051843126) (lf 123705863954589)) (node (lf 132503030849681) (lf 208915598770268) (lf 15772467302) (lf 132503030849681))) (node (node (lf 110511187370119) (lf 127008023109831) (lf 3506553) (lf 110511187370119)) (node (lf 118209782145159) (lf 122060220711062) (lf 12885426211) (lf 118209782145159)) (node (lf 319523) (lf 130857454854310) (lf 1638467) (lf 319523)) (node (lf 104465954168982) (lf 141303419248833) (lf 17046683772) (lf 104465954168982))) (node (node (lf 112711552966797) (lf 1794253) (lf 16107307024) (lf 112711552966797)) (node (lf 87421711769747) (lf 14832853149) (lf 1966243) (lf 87421711769747)) (node (lf 8560118005452542083208) (lf 1941613) (lf 1638500) (lf 8560118005452542083208)) (node (lf 68723839311925) (lf 3490077) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 29139004465171) (lf 8707854109071898083468) (lf 10201530392) (lf 29139004465171)) (node (lf 35736342749209) (lf 140202833862875) (lf 11275165736) (lf 35736342749209)) (node (lf 11879702671) (lf 8892402629997261095088) (lf 139652339056726) (lf 11879702671)) (node (lf 69823350956063) (lf 3277119) (lf 69823350956063) (lf 69823350956063))))))
set_option maxRecDepth 65536 in
private def p2536816 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109e1ec843d084d 0x816102820d02dd 0xad2217c449085d 0xae215ac2f50586) (w 0x112422345c1862a 0xaea2e2c4250b87 0x8e415f45c78156 0x2040da45c98606)) (q (w 0xad604e82b48b97 0x140a2e6c4490805 0xfda0e6c539039a 0xc6415d43f7887a) (w 0x17461b683b08b9f 0x10a22e9c219037d 0x17341fa44298856 0x6c60d8821d0bab))) (q (q (w 0x11fa10ec23b0579 0x8f415f41cd839a 0xd1c2c045d78632 0x176e11782ae8bb3) (w 0xf7a2eec2a70661 0x108c20943d187a2 0xf7e0b3825907de 0xfc22efc23d0025)) (q (w 0x16f21f8c167079a 0xc642e345e18722 0x93c13a82508b8f 0x179622483f48bc7) (w 0x154e27185530025 0xaf22f3c42b07f5 0x22415745e9847a 0x70a2f5c22f05ce)))) (q (q (q (w 0x8440b745ed829a 0x17c62ea82228bdf 0x10ea2efc22b0bbd 0x17ce202843b887a) (w 0xcba1f7c3ef02cd 0x702091c123061a 0x39416845f582a2 0x128425380128bef)) (q (w 0x3ae16c80ea894f 0x17e60a181c10979 0x6d41fbc3f70895 0x17ee16c81e50746) (w 0xfdc1d145fd8102 0x18060a281b90bff 0x176a301c2d90745 0xb4c1d1460585ce))) (q (q (w 0x17362e684468c0f 0x22c06d4609843e 0xf3c1fa81b28117 0x6ca305c21f0806) (w 0x79416c860d8bfe 0x184608384648c1f 0x111e1e784470745 0xf2a309c5c50745)) (q (w 0x171419343cb879a 0x171630483a2879b 0x17560da85d5043d 0xdea304c6130641) (w 0xdec1b4838302ee 0x17362e683a086f7 0x21eec3d307b9 0x3d21e2c3c7078a))))) (q (q (q (q (w 0xe406540e181c2 0xf1e1e983e681eb 0x59a1e9c3d307f9 0x104412c43e787d6) (w 0xc4c07182d087d7 0xfd422483d687fb 0x112610583b08823 0xf66202843d07b1)) (q (w 0x332202c07b0191 0xfd40da443d8106 0x179c0da43cf879e 0x179e06483f587b6) (w 0x22406fc0df00f1 0x18561fd81b48c27 0x10e02b804300d9 0x88a0e9c1d303d5))) (q (q (w 0x79424541eb8326 0xe0c13c837c8c2f 0x60e0c1806684f3 0xd5a1bec2a90495) (w 0x1866125824f054e 0xae230dc3030571 0x2dc15e461d85fa 0x188605b85528c3f)) (q (w 0x188e10583050765 0x79e0f381e902dd 0xcba0f4c29d0661 0x2c42fc4625860e) (w 0x22e024808a8c4f 0x188a218c4370861 0xf2c00043bd877a 0x10de1a685948797)))) (q (q (q (w 0x17ba311c06300e1 0xc1415d4217842e 0x18a60c9845e8bdf 0x189a204c40b0811) (w 0x5b40f646278376 0xe2c2f041ed82d2 0x18ae2f982208bc3 0xdda013c0270305)) (q (w 0x8ac122418386ba 0xdd61ae8374848b 0x8da121c22b0485 0x50c0aa42378452) (w 0x54e0a1815282ab 0xda21b3c35b06cd 0x5040a4435b86b6 0x52605d85d68283))) (q (q (w 0x2021c1290085 0xfa40b340018792 0x59e1f6816686d3 0x9621bbc40d04b1) (w 0x104c12c43c9881e 0x96620a825887d3 0xf821edc42b07b5 0x110c1b443e18816)) (q (w 0xdde221837686d3 0x59a1e4c4450791 0x108c0004167886a 0xfa621183e88003) (w 0x4a1eac40107a9 0x8a4009426384c6 0xfb62a680128453 0x4a115c22b0025)))))) (q (q (q (q (q (w 0x9a4009425d84ba 0x1006279801284d3 0x4a205c5490025 0x14ac009440d8a82) (w 0x104e2aa8012881f 0x4a20ac5590025 0x151400944238a9e 0x10d628b80128857)) (q (w 0x4a221c54b0025 0x151c009444588de 0x116622c801288df 0x9aa009c48d0025) (w 0x130c13540118022 0x1e003826a891b 0x1232006c00d04d5 0x13641f6426b89b6))) (q (q (w 0x100625b840087db 0x1032205c4d30815 0x1304207440d898e 0x104e2738412881f) (w 0x108a20ac4eb0829 0x132c215442389be 0x10d625e84348857 0x1112221c4d70885)) (q (w 0x133c237444588d2 0x115e22b845888d3 0x6da009c4870025 0x5140d94459828a) (w 0x7740ef849c88df 0x12361a6855e890f 0x154a261c5e508dd 0x16bc003800d0022)))) (q (q (q (w 0x2b40528552898f 0x136610b81be89a7 0x94226dc5f3043d 0x1682279c2a706aa) (w 0x17c40d94517868e 0x150621783348a57 0x131a177c2ef0641 0x8e42e04545861e)) (q (w 0x15c02280728a8f 0xee01d86228a93 0x152e09e833509a1 0x1536247823b092d) (w 0x8da2a7c0bf0829 0x17a200dc27d0036 0xc5c15f427d8176 0x152401d85528aab))) (q (q (w 0x2d405d85528077 0x175e05f86208ab3 0xfca2f4c0bd0579 0x105a0cbc19706d2) (w 0xae21bbc29306ee 0x2f415d45f18476 0x2fc05b84128c43 0xe7e1ac839e8c47)) (q (w 0x4fe09f813d02b1 0xe8a316c173074d 0xc6429e462f83ae 0xf742204631894a) (w 0x18d61b683828c67 0x95612b82550525 0x16dc29d83bb0b7d 0x18ce319839a84af))))) (q (q (q (q (w 0xcf231bc36d0769 0xdb41a786398476 0x936155824c8c77 0x5ce1b181730741) (w 0x75e0eb81f3043d 0xf0a316c1750c59 0x18f61d983b706da 0x16e431fc3190c41)) (q (w 0x190e31980c88c83 0xe6a322c36d0685 0x7122f9c2230be6 0x7ec1104647817a) (w 0xa4c1ea841a8c93 0x8aa02ac27300aa 0xe242b943d58022 0x192e1b6833e8837))) (q (q (w 0x63c1f7464d869e 0xe1c2bf43ef8316 0x19461c6851a8c9f 0x44003800d0855) (w 0x19c03746538aee 0xee08e803a8cab 0x100a100c3ff0401 0xaea1ffc223088e)) (q (w 0x2fc15e46578bae 0x92a32dc23d0cb3 0x84263829f045e 0x151c15c82bd061e) (w 0x52c0ac465d847a 0xe4c292414b838a 0x69c10283b08cbf 0xdb413c46618776)))) (q (q (q (w 0xeec1b68661069e 0xa5c14f84c68cc7 0x199e0fc85c48ccb 0x19a616c81e30b89) (w 0xc822e6c5cd043d 0xc64254466b873a 0x2f42e9466d8ada 0x19c614883268cdf)) (q (w 0x19ce0d3819d02dd 0xaf2213c4270649 0x8f41ea46758482 0x3421143d58472) (w 0xd0a33bc5ab0022 0xeb611d85f1075a 0xae233cc23104a5 0x92233dc239062e))) (q (q (w 0xdd200bc251002e 0x841254187830e 0xdee1b7837a8cfb 0x15a2324c18d0c91) (w 0x544322467f858e 0xae2322c3550476 0xd3c19e4681861e 0x77c1d0468386da)) (q (w 0x1a16214843e8743 0x1982343c2870489 0x2c415d466186da 0xb640f286088d13) (w 0x1a3605882bc8d17 0xe121e6c3cd074d 0x18b4111468f854e 0xa9c197462d83c2))))))) (q (q (q (q (q (q (w 0x1a4e08583268d23 0xca234ac1170191 0x8cc1574697854e 0xdb41d746998122) (w 0xdbc18483b48d37 0x10ce1e98432876b 0xa1e15d82870579 0xcba2e0c23f0b81)) (q (w 0xac15d4125824a 0x2ec160402b8572 0xb0601482bc8177 0x61e1d781870765) (w 0xe0234ec1dd0369 0xc2c195417d82fa 0x1a7e024824a8617 0x6ca092c30d0249))) (q (q (w 0x16c03946a183be 0x44410f405b854a 0x1a9615382528d47 0x1a32353c20b0385) (w 0x97c18d46a9804a 0x130c21c839a8d57 0x39403c46ad869a 0x1abe0ef821e81cb)) (q (w 0xdea022c0450495 0xa6e1dc825b0536 0x19da1bdc1170c21 0xb7c308c5ab000e) (w 0x540ae467785ce 0x4f4350401d803a 0xb640f1860882bb 0x1ac61c384e08d43)))) (q (q (q (w 0x87a359c38909a9 0x2c410e46b581f6 0x1ae615482528d6f 0x12ea35dc0390199) (w 0xee426e46bd871a 0x5760ae84b88d7f 0x58a360c35109b9 0xe2c27046c3828e)) (q (w 0x1b1e053821c8d8b 0x1b1426480b10d79 0x1324364c21d09c2 0x191425a46cb8d8a) (w 0x13241a684dd098a 0xcba366c4e10d8a 0x1312367c133055a 0x132416384670d92))) (q (q (w 0x1342364c4e10d8a 0xe2425d84d50d9a 0x1b36270839b071a 0x13a436686c90d65) (w 0x5742f284390d62 0xca2366c4e509c2 0x1b1426483050c0e 0xf4c22684b903be)) (q (w 0x133415384e502ba 0x1ac427484c50d9a 0x3bc00d82ae82bb 0xec41b686b28037) (w 0x181e27086b109d2 0x181c270820b0d79 0x57425f86b109d2 0xeb4262415d89ba))))) (q (q (q (q (w 0x13a40ae81510d82 0x1acc36284c90d62 0xeb627086bd09c2 0x5741c386bf09d1) (w 0xd34268415d89c2 0x12fe27083ad096a 0x179421c86c90735 0xe2426a815d099a)) (q (w 0x1312268c4bf09c2 0x132416384670d6e 0x12ec0ae84cd0d8a 0x13841c484d5071a) (w 0xe2436584d48977 0x19ac27244dd89c2 0x3142f8854b05d6 0x1b1426484dd08ce))) (q (q (w 0xe2426a815d099a 0x4f426881b70366 0x10fc2148439085e 0xe6c22083c7027e) (w 0x12e427084bf0976 0x4f626283ad096a 0xa6a081c1030c91 0x444334413f84ce)) (q (w 0x6de130866282bb 0x9861a5834d0b21 0x99e281804f08c1 0xa6e28180410aa5) (w 0xcda1a5c0750579 0xe542d143378866 0x4c419843958716 0x4c61df82a705c6)))) (q (q (q (w 0x14a21d6c3870ad9 0x1942217c387071a 0xe642bd44338716 0x1212233c4330a4a) (w 0x114a087c455021e 0x43e08780fd020a 0x112229c23b0c39 0x9bc19040458466)) (q (w 0x4f41e5426f864a 0xf1609e83c48797 0xfc2000c13d0001 0x4f41f343f1827a) (w 0xda609e836887cf 0xf7a0b3c13d02cd 0x4f41f743df827a 0x4f609e819687df))) (q (q (w 0xf7c20c81910525 0xb3418d41918792 0x7fc083860a832f 0xcfc1a885b48527) (w 0x5142cb431b82a2 0x1494149831b0a06 0x7fc1d5836b0b46 0xe4c1c3838f05f2)) (q (w 0x113c204821e8527 0xa4e08381ff0526 0x44003800d08d1 0x2dc15d42f98b0e) (w 0xe1c1c485a68637 0xbc417683ea86d7 0xede10b83b68757 0xf26119808f055d)))))) (q (q (q (q (q (w 0x8cc15780150495 0x113e1a785aa8833 0x2ea25ac38b0aed 0x2c40e040bb8482) (w 0x12e61c485ae8483 0x12d209bc1370661 0x12e42cf85af0c72 0x15921aec56506ba)) (q (w 0xd7425c859f089e 0x29c04380d686bb 0x36605880d8889f 0xfc225ac62b0735) (w 0xb0225cc1d503b6 0xc1c19542c1805a 0x184a25fc2e30977 0x27c1e544c58166))) (q (q (w 0x45c35744c98132 0x134616b8670899b 0x35a26ac4db0735 0xa3c1ef40d7811e) (w 0x7740dc41038206 0xa9c12444db828a 0xd3c12444dd869e 0x139614e861089c3)) (q (w 0x6fa274c1c90d4d 0x5ba2a5c1c90416 0x70410182070286 0x17722b2c35d037e) (w 0x72406a4577825a 0x7660ec81b281ab 0xf9e0f981fb07cd 0x8122c3c20b0765)))) (q (q (q (w 0xd740b7420586ba 0x79e1ae81e682df 0x136210bc35d042d 0xd7400344d986ba) (w 0x361ae800c800f 0x19ca008c35d0021 0xd74330459f86ba 0xf561ae83d48b57)) (q (w 0x104a1aec35d076d 0x3422143b78022 0x10022d7c0070022 0xeda303c0070022) (w 0x13ca1dbc007001a 0x83c0b744f380a2 0xa241d7420f842a 0xa261dc869a842b))) (q (q (w 0xe0e15383550705 0x5ba303c00d0c0d 0x154a309c2070406 0x92a059c0b90166) (w 0x131a05cc29d0462 0xb9618482ff05ca 0x72315c2ad0661 0xc24263401d82aa)) (q (w 0xa2c125463985fe 0x38610980e08517 0xe12109c2a30661 0x6640b74331853e) (w 0x45407a41998346 0x68e01f855281eb 0x10321c2c4370a01 0x19260088007001a))))) (q (q (q (q (w 0xcd20d1c0490345 0xcc06543358692 0x12fe08f84be8693 0x32202bc0570165) (w 0x123427a40b38212 0xc2e14a830a8ca3 0x11e22ecc5d90b05 0x125223bc477068e)) (q (w 0xd1c2b04495868e 0x192c27546618abe 0x145c2ca44eb8286 0x165631980cc8a2f) (w 0x8020eac1d507dd 0x7fc2ea416782ce 0xacc063420181fe 0x18ce04485528567))) (q (q (w 0x76c0dc81710445 0x76e08b84d482e3 0x162a325c09f0691 0x109c06546638716) (w 0x19a61178566884f 0xa1613a82850019 0x14ca335c0870845 0x5e409e45338712)) (q (w 0x2041fa8694827b 0x2842f3417983ba 0x19ce1c485a08ce3 0xca234ac0750125) (w 0x60c1c046a7853a 0xfa61f483ee8d5f 0xcd2110c18b0441 0x7f4110433586be)))) (q (q (q (w 0x67e0cf816e83fb 0x1322110c04d04a5 0xdc21e43ef806e 0x92c01f8422887b) (w 0x1326047866a807f 0xf2a335c6850735 0x16e21e5c08300fa 0x941244685870e)) (q (w 0x77435a402584a6 0xa5c14f80068d63 0x158c32285748d67 0x14842d9859d0b52) (w 0xe241c3834d09fe 0x1742322c38d0716 0x16a435ac20b0776 0x16c61d085b08b53))) (q (q (w 0x16c22c9c6450b25 0x14d41cd84390b86 0x164c28785a906b2 0xd6629085b30b3a) (w 0x16b2287c1df0b99 0xc142f8435986b2 0xb1c2c285630a6b 0x11ec35b85628b0b)) (q (w 0x16741ac85ad0b0a 0xd662d985750a42 0xd6206bc04901ad 0x16b21acc5ad0712) (w 0x8e415c447b870e 0xd6623d83588a43 0x11ee07f81ff0a1d 0x90a287c0b10389)))))))) (q (q (q (q (q (q (q (w 0x71c2f642438056 0x161e17f85868b0b 0x1372290c3030a41 0x18442d7822907aa) (w 0x164e0068011000e 0xcf21fec2df07f9 0x8a21b9c373047e 0x172a2cec0bf016e)) (q (w 0x6341bb45a983ca 0x16be05b8078831b 0xa4a2d8c38d0869 0x44c0f545cb83ba) (w 0x8ec0a183408b9b 0xe2c28543418996 0x14007840c8997 0xd3c26f450b8016))) (q (q (w 0x17b41c583408bdb 0x138c1c4850b09ae 0x7a617081e889af 0x7fc21a86470941) (w 0x2c002800f03f2 0x189a0a1c1ef0286 0xb8c15744a18392 0x17b609386248a17)) (q (w 0x9aa089c1130d75 0xaa312c2e105b6 0xbf401543038606 0xefc15681368c4f) (w 0x294056842a826f 0x100c2e183a4855b 0x46608c81ea874b 0x2840d984110195)))) (q (q (q (w 0x7ae18882ba8143 0xdaa208c1df0c15 0x19d41b54645843a 0x153e05b854e8c8f) (w 0x1aee17382df000d 0xdaa11fc23f0c35 0xb84109461b8476 0x2040f281b88427)) (q (w 0x3b40e980ee8373 0x78c086822281db 0x43617e82ba81df 0x142a0e9c23b09b9) (w 0xb8c19541e3811a 0x142e1dc863489bb 0xba2198c3650661 0x1a31ac25b04ca))) (q (q (w 0x17121eac3d50472 0x4cc31541ff83fe 0xa6414580428c57 0xc04940438092) (w 0xa661c4850c8517 0xabc13a8247046d 0x91e3358326846f 0xafa286c3bb0d35)) (q (w 0x96c35542bf87aa 0x1aae05b81c08cd7 0xa2a35ec3870a25 0xeec31b40098012) (w 0x8cc2ce821c8517 0x193e2f0864e8c6f 0x1afe23980810921 0x9fa350c1110d41))))) (q (q (q (q (w 0xf12360c23500b2 0xda2362c0970136 0x59a0f9c1fb03e6 0xe2c2ad41678316) (w 0x18a631485368317 0x3ba364c38b09ed 0xa7c12940ef8326 0x9c41ef46cb845e)) (q (w 0x88c10f83a702f6 0x12f2138c62d0c5e 0x8161058205071a 0xe9e16d82e1098d) (w 0xab21efc4eb09bd 0xc1c31042ad8162 0x13ae1038584897b 0x193a2c2c2e10d4d))) (q (q (w 0x9ac2c946218c8e 0x6440b2818c8b27 0x6361cf827082cb 0x1cc036817f00cd) (w 0x16941a3859880db 0x5fe10b81bc80e7 0x48a0c8c5ab0a15 0x1a3421a41238772)) (q (w 0xb2c1d142718456 0x17c1b2827e8597 0x5b41ba835c80bf 0x2bc234416b82d6) (w 0x90c15c40a7814e 0xd1e17186988487 0x38e07182dd05a1 0xeca16ec04b0d85)))) (q (q (q (w 0xd3c12243138626 0xdd61c5857c86bb 0xe7e2d283970a4d 0xece06483ef0199) (w 0x7841b183a50445 0xa9c09141e1831e 0xd8e1dc86968247 0x67a11ac235055d)) (q (w 0x12c33c419f8352 0x1e606e8078874b 0x177206ec6bd0a29 0x144a1f7c3bf024e) (w 0xb6434944cb8996 0x144431d85088a17 0x144c14c84cb01ba 0x9d613a82ae81bb))) (q (q (w 0x61a14cc11f09b9 0x9ac1ea44cb84ca 0xa9c1a7819089bb 0x14261c485a48323) (w 0xc0e31383030019 0x93a288c3150a89 0xd4c289c23b0c6e 0xb8411a45158096)) (q (w 0x169605786748a8b 0x108c02484c901b5 0xc3c26540db814a 0x132e2fe84988993) (w 0x15e2071c30101c5 0x17dc2ef43018716 0xe342da45dd861e 0x1b1c11d803e8c5b)))))) (q (q (q (q (q (w 0x18be18782ba807f 0x19ca2edc2e10bb5 0x2742bc8647843a 0x4bc22f80f5012a) (w 0xf741e985a90932 0x159c2db839b0882 0x3742da82c70a02 0x16d41c2858908fa)) (q (w 0x15e40588646825f 0x159c2da812f0716 0x16d2097c62d0a46 0x19ca1c2c5670c8e) (w 0xe1405b84230a2a 0x148c32d85b509be 0xc0409785670c5a 0x19dc34c412f8b6a))) (q (q (w 0x187c32c85470846 0x17f42d084990476 0xe1c2bc83890b72 0x148c2b385b70716) (w 0xe162c485b50c5a 0x36a22fc3870b69 0x16e42a581c9015a 0x159c1c2847d08be)) (q (w 0x374097862d0a46 0x15e41c38640815b 0x148c05684af0b6a 0x2b62da838b0c5a) (w 0x8e01680230495 0x94a016c5ef0c89 0x106400a823b06ae 0x8cc14e82e10a8a)))) (q (q (q (w 0x2fc05b842281b7 0xc041de8684825f 0x18b405685230b6a 0xe9416e835a815b) (w 0x71c0d583550d1e 0x5a16ec2a7077e 0xa9c1b5834f0476 0x161c2c28006802f)) (q (w 0xefc2908017060a 0xc061c5841a802f 0x2e2198c1a70661 0xc02486a506ba) (w 0x912024c23104b6 0xfbc20c831d036e 0x96c12f858505c2 0xc00282a7077e))) (q (q (w 0xed400340b9802e 0x193c1df820b0b0e 0x5e05680170172 0x2e61df85870c9d) (w 0x194c327820b0769 0x2b41df838b0172 0x167411582488173 0x922118c0bf016e)) (q (w 0xf5400680110452 0x8c62908231021a 0x2dc30f810d07a9 0x189c2e4800c848b) (w 0xe24221435b817e 0x8c4122834f070b 0x1a5a118c35b054e 0x1484135862505fa))))) (q (q (q (q (w 0x2b41df80b90462 0x24c15740b9802e 0x128409882e1045e 0xd943574231801e) (w 0x80c30982070b3e 0x2dc12e420384b6 0xb6118802d017e 0x7a42ed81350d29)) (q (w 0x60a05fc3bf0262 0x13ac1c1833109b2 0x71c0d583550bea 0x1122103c25b077e) (w 0x6dc0e28153030a 0x24c004800f040e 0xfbc09a831d0416 0x161417081e90bb6))) (q (q (w 0x97c01680bf0262 0xefc00b80b904b6 0xb60c58017815a 0x24e32485870759) (w 0x8fc05cc3890ac1 0xeb2049c3bf0126 0xa8c1708329060a 0x2b41df802d0126)) (q (w 0xe2c2b74017802e 0x24e1c58570805b 0xe8205fc1df0c19 0x5142a0413187ee) (w 0x62e2148614830b 0x71600386bb0469 0x93c1a1828504a1 0x8c60558554840f)))) (q (q (q (w 0x81a11ac1450821 0x6ca103c0210052 0x90a098c1df0262 0xaea10ac2b9042a) (w 0x7e42ea423f816a 0x90e13b83c883f3 0x13d2128c38d0a05 0x181427a425f8a8e)) (q (w 0xa16046860484d7 0x1aec1e442a389ea 0x1a64097431d8a8e 0x18bc1ea412f8576) (w 0x100405b861f0bd6 0xcc625b865b0d32 0x151c303434389da 0x13d41a182e705be))) (q (q (w 0xd6e058854a8687 0xd6c23585fd01b9 0x13b41a184890a0a 0x141c28182510d92) (w 0xd0e1c484fc84a3 0x13e428084f50322 0x140c25b850704a2 0x8c611c82308323)) (q (w 0xec2128c2cb0319 0xfd20bec37102fa 0xb5430442cb83be 0xd8414883cc86e3) (w 0xc4e10c83128523 0x15ba1c1c0750bdd 0x13921d2c57b002e 0x1a7c01f4295852a))))))) (q (q (q (q (q (q (w 0x1a64319403f8476 0xfbe1828362879b 0xfd634c808904b9 0x14ca1fbc1690ca9) (w 0x14e414e84190476 0xd2c1c1861a8823 0x14e4260841104ba 0x168a1c1c5db0cb6)) (q (w 0x8ec00b8411871e 0x16ea1a5c5db0696 0x5c2de441b802e 0x126a1a5c3bd0696) (w 0x196c00b8553068e 0x5c1de85bc8887 0x106430e8294877b 0xf94101814a8893))) (q (q (w 0xe40a284c3000e 0x140c1a282fd056e 0xb74352832908c2 0x2b415383bf026e) (w 0xef41d485210476 0xf2423f859709c6 0x106c22180dd03ca 0x154c11982af002a)) (q (w 0x112201cc65b002e 0x154c01c8419054e 0x91200bc65b002e 0x5e00b800f0696) (w 0x16f4258820108fd 0x1ec043848706d6 0x8ec2ed83830bd6 0xc6c30f8245060a)))) (q (q (q (w 0x5c25e800f01ba 0x6641fb83668073 0x5ac00a80190d82 0x137c21180db0272) (w 0xfbc09786890656 0x196c25e83050a6a 0xa7401c80170a42 0x186c20c412f8bb6)) (q (w 0xa740978387082a 0x11ea09bc65b0072 0x6423f827f06be 0x16ec25885530792) (w 0x37409781370b7a 0xa7411785db0706 0xe400b865b097a 0xde40b583c0825f))) (q (q (w 0xcac129813900de 0xf0419641378652 0xa9c154816b0272 0x39c0b68067026e) (w 0xbf416880150032 0xf241198007055e 0x196c25e8005068e 0x4bc01c80170a42)) (q (w 0x10541c38552802f 0x5c033c42307de 0x164a00bc0390cb6 0x4bc00b833908a6) (w 0xe342d140178a42 0xe600b84530a3e 0x5c073c38d0a3d 0x148401c8592825f))))) (q (q (q (q (w 0x4be09785a28073 0x1d412580210845 0x74c10e823b0892 0xa7411785db025e) (w 0x19f415e40398072 0x7209bc23d025f 0x49c0b48177039e 0x30413f84bb06ce)) (q (w 0x108c1e4801901b6 0xe419c801700ea 0xa7411781370bb6 0x17bc22f85b88033) (w 0x135c11540198032 0xe200ec3c9010e 0x197c2de40db8712 0xfbc00b80db024f))) (q (q (w 0xb4400340198032 0x148415d869501e6 0xe242da40db8032 0x137415e40f3854e) (w 0x148418180c1021a 0x4de00c80170183 0x1d42e4810d0021 0x3cc195410d8032)) (q (w 0x43409b830701b6 0x33c30c40db8072 0x108c11482bd09e6 0x6419c8303003a) (w 0xe426b80870792 0x108c15384be803b 0x1a6404483030182 0x6400b801d01b6)))) (q (q (q (w 0xabc1198066802f 0x5e00c80170606 0xbf415d807705a1 0x6429080170022) (w 0xe9c1c48592802f 0x5c16d82e10a42 0x661dc8124802f 0x7615383bf0bd9)) (q (w 0xab201cc30f075d 0x67411340678116 0x1ad418040778776 0x15ec219852f0af2) (w 0x30613b82e88117 0x11e2067c1e5079d 0x3ce2fe80db8712 0x163a086c3890b05))) (q (q (w 0xe542bd4125870e 0x52e1cb8524826f 0x5a61d9864b0795 0xed20b5c01709e9) (w 0x5ac364416d8772 0x5de147819482d7 0x77c0b5860309f1 0x181a0ccc19109de)) (q (w 0x1a2418a830f0546 0x13d20cec38b09ee 0x13b41d182d30662 0x13e4083821f03ee) (w 0x141c1c584f702d6 0x12240c884ef03be 0x13b20e7c4030332 0x128c1c681d38c7e)))))) (q (q (q (q (q (w 0x141c1c584f7039e 0xe8419984fa839f 0x13bc0ef839b0366 0x6ce0e785e50322) (w 0x11ac0ce838d09d9 0x5ac27c81b3058e 0x6760cc84890a0e 0xc3c2fb802b04d1)) (q (w 0xa8c18e860705be 0xb1c12f846b09ea 0x13dc0b584f9096e 0x9ac30341b38716) (w 0x13b43448315061e 0x128c083821f03ee 0x5ac27c85c7011a 0xe820e7c38b09ee))) (q (q (w 0x5d60ef822302ea 0x75c0f881d30945 0x17c41a141d389de 0x5920f8c38b09ee) (w 0xdc4192826f02ee 0xfcc27a81f105d6 0x5ec0ba81d306d2 0x11ac08b84cd0446)) (q (w 0x102421481b3039e 0x12240ce8441087e 0x64427781df0332 0x13e427884ff0a0e) (w 0xe1c1c584f702d6 0xbac31e416581ba 0x57435084fd03de 0x141c0c8838909de)))) (q (q (q (w 0x5760b584f9070e 0xe2427686b709f9 0xb1c23584f5071a 0x13dc0b584f902ba) (w 0x187c200415d8716 0xcc432d823b0d76 0xe6c1a283730ca2 0x141c27684fd0366)) (q (w 0x12241c3838d0712 0x594225843b02ba 0x140c282838b09ee 0xa0c0ef825082bb) (w 0x1a4035822282cb 0x1ae1c8857a80d3 0xe1c241416b8b7a 0x5ee045857e82ef))) (q (q (w 0x1acc1254191870e 0x58e0b1815c8333 0x15a40cec5df0579 0x6ce2a980af09c6) (w 0x12b424980f908b9 0xf40ae41cf821e 0x13a42ef8518807b 0x9c405782c1057a)) (q (w 0x18840d941d389ae 0x135c13880af03a6 0x57c0ae41b3889e 0x6cc1c6856882bf) (w 0x113c00580af033a 0x6ce18a850c833b 0x6cc17c81b70ab9 0x133c1dd836d0072))))) (q (q (q (q (w 0x74e331856e8367 0x63c1f841b38366 0x12e410f822303ea 0x3fc23a41f183fa) (w 0x12120fac37b095a 0x11fa0fec111020e 0x15b2084c49b0212 0xb1c100c58f002e)) (q (w 0x87e00b840c8407 0x154a114c4d70451 0xd540ae42458716 0x97e153829484a3) (w 0x712007c00f0825 0xc542f840918122 0x1de1068076838b 0x5720d0c1a102b9))) (q (q (w 0x51c0ae41a5834a 0x6ae0d5815c828f 0x572106c35102b9 0x71c0ae426b86a6) (w 0x6b60d6815c838f 0x5720cdc19b02b9 0x1440ae404f809e 0x11e023815c80a3)) (q (w 0x572020c04102b9 0x5340ae41cb8396 0x5460a8815c829b 0x572025c04b02b9) (w 0x5840ae414f829e 0x54e0ab815282bb 0x14a0b0c15706ad 0x55c0e8405382ae)))) (q (q (q (w 0x74616a82ee82af 0x93a137c25f0491 0x254213427f80a2 0x8ac15c82bd05d6) (w 0x13c1264283858e 0xa34141424d84a2 0x4541278249005e 0x9fc222824d08ae)) (q (w 0x1034128826f05f2 0x97411584230452 0x10aa114c26304d2 0x9361c5838d04e2) (w 0x93212ec34d0815 0xcf2126c55309ae 0x108c1b683df0456 0x8ac2f44263882a))) (q (q (w 0x199c0a184a7086a 0x50e20985c503fe 0x87c23482c70aa5 0xe12115c24d088a) (w 0xe7419082eb0be2 0x103420584c3030a 0xe6c21c843f0852 0x154c209822b04ba)) (q (w 0x9441a0838484d3 0x154c158840d0452 0x4f2114c42304d2 0x4f60ad815902e6) (w 0x76409e80c508b1 0x10e41e383d30b86 0x9740a2839b0882 0x154c209822b07da))))))))) (q (q (q (q (q (q (q (q (w 0x9342228229022a 0x5340f340c58816 0x8242fc81c3044a 0x16c40dd81c7017a) (w 0x108c08a8457035e 0x4c07b8101094e 0x103c06282290bfa 0x93422285530826)) (q (w 0x108c10682628027 0x45c1348387070a 0x93422285530026 0x4c10f84688027) (w 0x4c122842a8027 0x17ca062c0dd0027 0x12c311413d822e 0x8ec31b821d049e))) (q (q (w 0x1cc2b584e706ea 0x184a0acc599069a 0x71c0af81bd028e 0x5ce0e5824082b7) (w 0x5620a7c14f0189 0x179421c839b068a 0xdfa0acc0810d3a 0x66c0b741af854a)) (q (w 0xafc2b4416f834a 0x66e132825b09c6 0x196c15780890189 0xb3403a82ae8387) (w 0x10402582f908d2 0x924127829f052e 0x151c34082f88083 0x8ec11783870b1e)))) (q (q (q (w 0x5416682ae80eb 0xaac010805305f2 0x93c020829f052e 0x17c411d80750492) (w 0x15bc086834f043a 0xb1c2ae80c3058a 0x10635d8698802b 0x1772029c0150b11)) (q (w 0x151c020868105be 0x1d42a382f880eb 0x6cc2984209899e 0x82401641b38b12) (w 0x14c23a808d0c0a 0x7dc2ea40538aba 0x14e029858a83ef 0x6ba104c1e50b19))) (q (q (w 0x88c1af845d0312 0x100c098836d01de 0x16040a284c30b12 0x1474058862f05f2) (w 0x1704104858d071a 0x12b424981b301f6 0x162c016858b0b8e 0x160c1c4858a8263)) (q (w 0x8d2098c0530262 0xcec287858103de 0xe3428e80b1057a 0x163408681b301f6) (w 0x12b409880530926 0x3742c5802d0b8e 0x29c119827e80a7 0x434135821d0476))))) (q (q (q (q (w 0xb62ae858b005a 0xb2037c2a500dd 0x9ac289402d80a6 0xb400a847480a7) (w 0x162c092858b0b12 0xc354819c802b 0x56c0a040038392 0x5440ae815f0342)) (q (w 0x6040a9402d84d6 0x29e05b86ab037e 0x2de0a8820d02b9 0x54a07dc0a50a95) (w 0x69c0bf85650052 0x82c11380770356 0x14005800e8053 0x2e0e38028800b))) (q (q (w 0xdb40db8039076d 0x151c2848005800a 0x5340de400f8ad6 0x1de0f680768053) (w 0x4400680070189 0xcb416d825e800f 0xbfc003400d865e 0x360f4800d0612)) (q (w 0x4601e80470025 0xf60e08147029d 0x1272023c1cb01b1 0x1a06cc48102b2) (w 0xf40b1406580ca 0xa40f3403d89b2 0x1a005c20b0016 0xa611880ab0c5e)))) (q (q (q (w 0x39a092c3f30329 0x2c401e40e78712 0xf60e3805101f6 0x1a040e285e30c21) (w 0x3ee11d826b00a2 0x844008816f016d 0x72c0e081bd014a 0xc1434d401182a2)) (q (w 0x54419f40a58772 0x834098c36d016f 0xe41b980068283 0x83413c836d0776) (w 0xe60d583bb06da 0xf9c25a81d509a9 0xf4c1e2800102e2 0x25c04d80370812))) (q (q (w 0xe6c32185950882 0x40423640018202 0xee42e840378c62 0x151c1e18186812f) (w 0xaf422785de8137 0x72c058805101ae 0xb4c34c81c2828f 0x54e1c4854c829f)) (q (w 0x36404a85fd057a 0xabc03d83f50192 0xf74214832105a6 0x196c1cd8441087e) (w 0x51c0fa8147045e 0xc840a7848a82b3 0x56429d80370bfa 0x145c1cd843f0852)))))) (q (q (q (q (q (w 0x137c0a3847d0752 0x1844117809b05d6 0x151c1e184c901ba 0x162407385670c7e) (w 0x53e34480da806f 0x2b42b380170135 0x5662f885668137 0xb1c238409b8136)) (q (w 0x56163801482b7 0xf520afc38d0a31 0x10403a85df0bd6 0x149a0b1c4d70a8e) (w 0x17c40af416f871a 0x125424b417181ce 0x11dc0bfc1630bfa 0x118a0c0c0730572))) (q (q (w 0xb641ee82af080a 0xe6c123844105a6 0x61c163814e830f 0x1424086828d0d12) (w 0x12c12982ab039e 0x25400981630466 0x18fc01582b90636 0x26c05c82510576)) (q (w 0x5c404d814102e2 0x17640c086608057 0x4c401581710d12 0x5c404d802b068a) (w 0x29410a402b81ba 0x26c01583b9002e 0x26e0ac80e68057 0xae40b184cb08f9)))) (q (q (q (w 0x16dc04d86890ace 0xd241e2409b8b12 0x20c03e83dd0d8a 0x4220818f07ce) (w 0x45c1cd813d03b6 0x1f6246802a8003 0x1f4000866f0951 0x55c238852d03be)) (q (w 0x14fc15881bb06b2 0xac0b8868902b6 0xa2c05c402b8ad6 0x5c404d802b0416) (w 0x1f607981528057 0x17c415c81630a12 0xae0b886890056 0xac2ae85f10219))) (q (q (w 0xa242b3402b81ba 0xac00b80b9002e 0x20e047824c8057 0xea429d8257001d) (w 0x9ec0be81e6801f 0x23409582af0036 0x11b200dc4d70776 0x9d400d409b83ea)) (q (w 0x49200dc2e7011a 0x17cc26a81fb03e6 0x77c0eb81750206 0x10e42e184410812) (w 0xe6c21f842903a2 0xaf411e80b8814b 0x23c11585a5015e 0x19a4157408f810e))))) (q (q (q (q (w 0xac18a830f000e 0x3ec0a380e6815f 0x3ce23e84d70ace 0x3ee12880510d95) (w 0x3ec05c801102bd 0xac18a830f000e 0x8ec06d401189ae 0x944117829f0492)) (q (w 0x1c079801108e2 0x460158315061e 0x15ac0b786b70a11 0x51419b846e81e7) (w 0xabc2af822d01f7 0x40e0ef82e7011a 0x157c092c1450c1d 0x1c0818141891e))) (q (q (w 0x12340158315061e 0xffa081c0f30a5a 0x2bc06082210c52 0x54c16c868b011e) (w 0x58407380b1057a 0x8bc079830505d6 0xc3c0038103050a 0x4a047c02b062a)) (q (w 0x1694363803f0486 0x23c29b403f845e 0xc3c0038103007e 0x185a047c02b062a) (w 0xe242c840af83be 0x2c415e8153024a 0x1c081828501ce 0x3cc0158315061e)))) (q (q (q (w 0x49611d84e08183 0x8bc047829f0182 0x1c0818285015e 0x3cc0158315061e) (w 0xa7c09280da811f 0xc3c0038471045e 0x23c23e802b062a 0xfc284408f8022)) (q (w 0xc5418780070ad6 0xd6c1cf403f8056 0x23c2b5803f036e 0xac18a830f000e) (w 0x6c0a0403f89ae 0xac18a830f000e 0xd6c07340af815a 0xfc05680af036e))) (q (q (w 0xc3c003808f0022 0x4626b802b062a 0xc542b5800500e5 0x23a002c3bb0056) (w 0x6dc06d403f815a 0x44238808f007e 0xac18a830f000e 0x3f4252401189ae)) (q (w 0x14b201fc1fd0916 0x26a047c66d020e 0xfe01f808f050a 0x3f4247801b0159) (w 0xc3c00383a90cda 0x4a00dc02b062a 0x1b40698059010e 0xa84125823d056e))))))) (q (q (q (q (q (q (w 0x8bc142810f009a 0xc3c00383190036 0x6e07b802b062a 0xaf412580210025) (w 0xa840b185eb0122 0x3f4117845108c6 0x6c2328471020a 0xc141d48011007e)) (q (w 0xc5418780070632 0x15aa008c0dd0056 0x10fc2148325014a 0x1c13682eb0736) (w 0xc1400a8315061e 0xac1d4866d0022 0x2e2009c5630a7e 0xd142b3815f0262))) (q (q (w 0xda009c52d0026 0xbc10e825304a2 0x1ec3218595012a 0xc94169828d055e) (w 0xe6c21f84290642 0xc14008801505d6 0xc541878007045e 0xfd434a401b8056)) (q (w 0x81c0258277046e 0x8ec10e824f0492 0x922010c4d7045e 0x145c14f807302fe) (w 0x8bc00d83450042 0xc5418780070026 0x4e00880c30056 0x14fc00081df0ad5)))) (q (q (q (w 0x19b4296848d0ac6 0xc1400880150752 0x3640b740018056 0xaf40b1807d0a76) (w 0x1ec3218095043a 0x10a419082d3055e 0x30c175839b087e 0x8bc0088305002a)) (q (w 0xc3c00380130002 0x98200dc02b062a 0x6c21b829f024a 0x1c0098001045e) (w 0x60158315061e 0xe405c4013815a 0x2b200dc0010026 0x1654017825304a2))) (q (q (w 0xb4c14682af00f6 0x10fc2148321064a 0xc1400a82eb0736 0x6c11780010022) (w 0xac18a830f000e 0x58c24a854c806f 0x1414f85fd0492 0xdc1a280210a2e)) (q (w 0xc3c003801b045e 0x44061802b062a 0x8141d840058002 0xdb42d5838106ca) (w 0x4c1dd83890ac2 0x10fc2148325051a 0xc3c00382eb0736 0xac1828015062a))))) (q (q (q (q (w 0x123426b80010022 0x17f40a94013800a 0x94c0b18161001e 0x254017821d057a) (w 0xabc03d86430b2a 0xc8419282d3051a 0xbac1cd843f0852 0x86c0088305002a)) (q (w 0x4c11780050002 0xac18a830f000e 0x10dc0db8260801f 0x40028013001e) (w 0xac18a830f000e 0xa84097400189ae 0xb9c0b1860507ea 0x19b42428455045e))) (q (q (w 0xea408581150202 0xc5418780070632 0x406e400589ae 0x60158011000a) (w 0x8bc14f81250219 0x1c18280010aba 0x16240158315061e 0x601583050002)) (q (w 0x47402d806500e1 0x15b2007c1ad000b 0x3c23040118002 0x7da007c66504ce) (w 0x131a009c08103ba 0x151c03a83cd0c0a 0x15a400dc4d70cba 0x135c10781be8043)))) (q (q (q (w 0x44c1ec85cc8057 0xfe00b8568806f 0xb4355804b0535 0x15a2016c4d702a2) (w 0x2ec20840598d32 0xb6424d8059018a 0xc5c048405b85a6 0x9f42b440658622)) (q (w 0x126c02d8065018a 0x16e2c585bb05b2 0x16c04480b501bd 0x162c2dd82d90936) (w 0x126c169805880b7 0x149432b85bb05b2 0xf52032c58b0726 0xf342ef806d81ca))) (q (q (w 0x175c2b482bd0cb6 0x1494032866b00b2 0x126c169805b0726 0x162c2dd83a905b2) (w 0x8424d405989ae 0xb4c2c585bb05b2 0xfc02c85bd0b6a 0xaec16784c68043)) (q (w 0x17ec2dd4059850e 0x11fc24d805b8102 0x1a039c58b00cb 0x6c2a3807505ce) (w 0x16f42b4801b89ae 0x1d603985b50726 0x71c1dd80390015 0xb4208400b89ae)))))) (q (q (q (q (q (w 0x2c2de8569038e 0x19ac02086568017 0x8e40cc402d84b6 0x104025823304ca) (w 0x1d400585248073 0x16ea005c5b500e6 0xc9a039c3d7019e 0x101c216832102ca)) (q (w 0xf5c1ed83dd0b86 0x2542e785bc80eb 0x2040ee817903f2 0x14e408b80130962) (w 0x16ec175868a8027 0x172c25880bd0576 0xaec365851080fb 0x2cc0668095005e))) (q (q (w 0x45c03e85bd00e6 0x4c29280810a72 0x17ac036401384a2 0x175c06282bd0112) (w 0xe41c985250cb6 0x4c24d801b0b7a 0x11fc2da856909ae 0x162a009c00b0b16)) (q (w 0x50a02dc47f00b6 0x1494258865b098a 0x16ec0ef866703fe 0x126c01c801b0b7a) (w 0x45c01085b500b6 0x4c33f800b0a72 0x6e2005c47f0b16 0x5142dd81e50bfe)))) (q (q (q (w 0x11fc010849b0b2e 0x104062400b8016 0x4e262865b0cf6 0x87433d80410ab1) (w 0x154a01cc38f0b46 0x65c02083cd0b5e 0xb415d828700b2 0x494208402d8cb6)) (q (w 0x175c0208233052e 0xe41c98525005a 0x2c2b4801b0b7a 0x135c10b400b8b6a) (w 0xe626b819e805b 0x14a01ec4d70079 0x135c26c405389ae 0x2e01f800a80b3))) (q (q (w 0x1ba01fc3150335 0x16409d81a500ba 0x11e05881cb008e 0x55202cc4110b79) (w 0x16401e80770cba 0x9440d5805102ba 0x15a42da80c3039a 0x168a01ec5390016)) (q (w 0x29c2a9405b8296 0x724058800301ae 0x14e4005856900b6 0x6941bf4003807a) (w 0x534015818306ca 0x2ac12881cb02e6 0x100c0f8403d8462 0x165c16484c30842))))) (q (q (q (q (w 0x30c2d682b100fa 0x126c0ee81110016 0x7ac33284c7007a 0x2ac11883970a4a) (w 0x16d42de82930962 0x7742d1800b0ad2 0x19e42a9403d8936 0x524014823f053e)) (q (w 0xa602882510632 0x18bc0138047098d 0x14940588173007e 0x16d40288029072e) (w 0x86c2d1800b0ad2 0x9e2c58003007a 0xb2435881f3083d 0x111c0f086090806))) (q (q (w 0x1a242cb82eb0b76 0x30c2d680210562 0x126c08881dd0016 0xe5c29285c70962) (w 0x168c001803d004e 0x49a001c58b0016 0x15a400180218d6e 0xc11d86830016)) (q (w 0x15a400b85690b6a 0xc00d80588007 0x84001c5b50ad2 0x16d431d800b0ad2) (w 0x1ae2001c0030ad2 0x51405f400b809e 0x8600184668037 0x4da013c00300d5)))) (q (q (q (w 0x1ad42f040298006 0x8401480030af6 0x82014c5b50a72 0x16d41b6820d016e) (w 0xb6403a80cc807b 0x33201fc1170102 0x9cc1bb40478566 0x100c075850b00d2)) (q (w 0x18541e783d10852 0xb0c17682f1007e 0xe0201fc08103ba 0xfe40c48431066a) (w 0x51426d81b10b46 0x13e0f7834f04a2 0xdbc0b6813f0b2e 0xa9c1dc8329074e))) (q (q (w 0x16f42dd803f0b16 0x4240ee8081004e 0x15ec2d685510936 0x11fc01485b50006) (w 0xa62013c2eb0ad2 0xbec2c584b1054e 0x9c175857b05e6 0xfe00185b50ad2)) (q (w 0xf141d5818b09a1 0xe201ac2c3006a 0x118408e803b01c2 0x25404f8099006a) (w 0x131416580470192 0x16b42a886710a4a 0x45c16181df05d6 0x16ec01483fd0cca)))))))) (q (q (q (q (q (q (w 0x9c01f85bd08fe 0xc2bd82f50962 0xa4201ac5b50ad2 0xe5201cc25905ae) (w 0x15ec01f85bd007a 0xfa4111403d8006 0x179420382d703b2 0x77c1eb83db00ea)) (q (w 0x32c04a85d2808f 0x55c0a28021008e 0x86c2d68551007a 0xbc417681170586) (w 0xbd4258803f0b7a 0x16ec01485970af6 0xe201ec47f0006 0x111a018c0310796))) (q (q (w 0x88c12c840305ae 0x1401981890796 0xbc0188461001e 0x165c3328035007a) (w 0xbc417a84b107fa 0x1544161811705da 0x77c23f857b0b5a 0x16d42b480270b76)) (q (w 0xfc2de80290006 0xce17183628063 0xfc2de80310b16 0x15a42da82eb004e) (w 0xc6001816a804f 0x4fa005c2510015 0x4241b7816d009e 0x126c040802903ba)))) (q (q (q (w 0x15a423f8597054e 0x162c2da80310772 0xd3c343403580ca 0x31c017825306fa) (w 0x2426d83fb07b6 0x8bc2ed809d0016 0xc3431c84b10272 0x3401a83a70d2e)) (q (w 0xa9c2cb80310772 0x42404080650b16 0x16d4001857b0936 0x15a423f80290436) (w 0x45c16580cc8013 0x100c03483248017 0x6d41fd85e50852 0x15a42da800f0016))) (q (q (w 0x12c4004803107fa 0x45c16185e7013a 0xa42dd81df004e 0x2e23f80030af6) (w 0xc400581570ba5 0x149404a809d0962 0xb0c08b86710bce 0x11fc10d80030af6)) (q (w 0x2e01485bb03be 0x8c12881570379 0xf34292802d004a 0x8bc2ed839900be) (w 0xc417180330c72 0x15ec005858b054e 0xa410d85b50006 0x1932005c0090ad2))))) (q (q (q (q (w 0xe54233800f82a2 0x16d42b480030af6 0x62400240238062 0x16050852b005e) (w 0x6a4015805701d9 0x1429284c50076 0xff4332807b023a 0x86c0ab80310012)) (q (w 0x8c0a2860905a6 0x16d42b4800b0b2e 0xc2bd82c3004e 0xa408b85bb03be) (w 0x64c295400588fe 0x8c0a2800508c2 0x11fc08b81df0b2e 0xf5a002c0290b76))) (q (q (w 0x130c21240258986 0xb6261841c8057 0xc9401682810569 0x940b482590056) (w 0x12c4011860905ae 0xb0c08b8371000a 0xc2bd85ad0aa2 0x77c23f8597004e)) (q (w 0xca002c0290b76 0x142c585db0c72 0x24005807b0062 0x20a002c5b50ad2) (w 0x34a004c063010e 0x2a4262808d0346 0x24038400b8236 0x26054812101a6)))) (q (q (q (w 0x882012c1dd0c01 0x8cc022863506ba 0x3a2013c2ab0792 0x63402a844d07c2) (w 0x1e2015c0f100c2 0x9c062802b09a6 0x2141e2801f0146 0x954012807b00fe)) (q (w 0xf9c0f98323082e 0xaac00484b105ea 0x88c2308189009a 0xf8c21280ef0d46) (w 0xb640f084470806 0x154424d811103ba 0xc2bd831f0b5a 0x165c0118029000a))) (q (q (w 0x842da85bb0ad2 0x8c26185968013 0x7e01485bb03be 0xaac2a484d301a5) (w 0x11840c48129009a 0x7c20181190446 0x23400584b1020e 0x8c2dd800903be)) (q (w 0x842b48029000a 0x18e436740098b6a 0x2e09983b90426 0xca41d3836f075d) (w 0x16d401882a70772 0x7e004858b0ad2 0x3440d881ef037d 0x3e40a285db00f6)))))) (q (q (q (q (q (w 0x18e402484d303ba 0x64c0108003003e 0x12c401181350a72 0x15a401885b50246) (w 0x1424d80090b16 0x16d41dc800d0b2e 0x242c585690062 0xc00584608007)) (q (w 0x162c01885b5000a 0xb9434840038012 0xee4001812d0aee 0x162c2b480310b6a) (w 0x14a2001c0050012 0x15ca002c51b0002 0x15f2004c5a70002 0xa005c5bf0002))) (q (q (w 0x4259400d870e 0x4297401f8956 0x42c740218a7a 0xe3400140238ade) (w 0x15d400085b2804b 0x150c0008556804f 0x166c00085708053 0xb6101857e8057)) (q (w 0xbe2bc80010b71 0xc6001800106d5 0xce00180010759 0x874029804b0a9d) (w 0xac41c3800a806b 0x2e00183750006 0x156a01cc0010401 0x424840118022)))) (q (q (q (w 0x3c2bc403b893e 0x401a400f8afe 0x440128005001e 0xe2c00680030012) (w 0x1600183890006 0x176c18580e3000d 0x25a004c11f05c6 0x24255400f83de)) (q (w 0x2603d80170d7e 0x8642c2816d000d 0xb41dc830d0626 0x15fc00c845a800f) (w 0x77c01b82a7002e 0x340048010802f 0xe423340098006 0x7c18f8011000e))) (q (q (w 0x740bd40078006 0x2400380170042 0x44002800b003e 0x1e001800d005e) (w 0x514180800f0c15 0x22c0ef80ff0056 0xbc18f802d0072 0x1ab401540098006)) (q (w 0xe40bd81df0006 0x1400580070012 0x1e18f8003001a 0x4f4012817502cd) (w 0x10240ef8117099a 0xf4c0ec84390b86 0xc1a6839b0882 0x4c2174009828a))))) (q (q (q (q (w 0xac004817b0002 0x7c2fe803b004e 0x2600180110006 0xfac1bb86c501e9) (w 0xd84190832705ee 0x7442618185073a 0x10fc1ee8429087a 0xd341cd84410872)) (q (w 0xc01480270056 0x8c00a80090202 0x140058003000e 0x1e001838b001a) (w 0xc239800102ed 0x1e001838b000e 0x60018001085d 0x1c00086b70061))) (q (q (w 0xc21980018066 0x2e000857c8013 0x100c2f2846f0ae1 0x77c00080050232) (w 0x10c020400d8016 0x13406982ad0466 0x116c2ad8129011a 0x12440048007001a)) (q (w 0x19c06a400d8002 0x156c046812b0392 0x1244003852f0012 0x40e98001001a) (w 0x77c07d8004801b 0x2c0f1822d0ae2 0xc7c1d2852f0922 0x40038009001a)))) (q (q (w 0xb6400d85708013 0x240058001000a 0xb4c315845a801b 0x100c05f83b901de) (w 0x15c40a284c30c9e 0x79400180050af2 0x340e9800b0012 0xa003c0070002)) (w 0xe2c00380010322 0x404940078006 0x140018007069a 0x1ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2536816 : (runProg 5 (evenMask 217) (s2536816,get4 s2536816 0) p2536816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h106 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2536816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1579,Z3613,(R (R u1 Z18 1) u5 5)⟩,⟨Z471,(R u37 Z1959 37),(R Z3938 u126 126),Z471⟩,⟨Z784,Z2412,(R Z4030 u56 56),Z784⟩,⟨(R u85 Z1166 85),Z2909,(R Z4133 u114 114),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1631 u28 28) u64 64),Z3732,(R u65 Z116 65)⟩,⟨Z522,Z2050,Z3962,Z522⟩,⟨Z808,(R Z2458 u64 64),Z4059,Z808⟩,⟨Z1219,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4150 u56 56),Z1219⟩⟩,⟨⟨Z177,Z1811,Z3864,Z177⟩,⟨Z559,(R (R Z2222 u105 105) u123 123),Z3988,Z559⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2644 u113 113) u123 123),(R Z4080 u36 36),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z3312 u124 124) u126 126),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z318,(R u101 Z1892 101),(R Z3915 u124 124),Z318⟩,⟨Z647,(R u106 Z2366 106),(R Z4011 u124 124),Z647⟩,⟨Z1040,Z2770,(R Z4107 u36 36),Z1040⟩,⟨Z1515,Z3458,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1585,Z3619,(R u65 Z25 65)⟩,⟨(R u106 Z492 106),(R u101 Z1996 101),Z3943,(R u106 Z492 106)⟩,⟨Z789,Z2416,(R (R Z4038 u36 36) u90 90),Z789⟩,⟨Z1182,(R u59 (R u57 Z3001 57) 59),(R Z4137 u56 56),Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1692 65) 101),Z3762,(R u65 Z128 65)⟩,⟨Z544,Z2055,(R Z3969 u36 36),Z544⟩,⟨Z814,(R Z2482 u108 108),Z4064,Z814⟩,⟨Z1224,Z3211,(R Z4154 u56 56),Z1224⟩⟩,⟨⟨Z182,(R Z1865 u108 108),Z3875,Z182⟩,⟨(R Z588 u28 28),(R (R Z2247 u36 36) u42 42),Z3997,(R Z588 u28 28)⟩,⟨(R (R Z934 u90 90) u114 114),Z2651,(R Z4088 u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨Z1426,Z3325,Z1426,Z1426⟩⟩,⟨⟨Z371,(R u101 Z1898 101),Z3921,Z371⟩,⟨Z695,(R Z2379 u126 126),Z4015,Z695⟩,⟨(R u85 Z1060 85),(R (R Z2804 u114 114) u126 126),(R (R Z4111 u36 36) u124 124),(R u85 Z1060 85)⟩,⟨Z1540,Z3517,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1592,Z3665,(R u65 Z32 65)⟩,⟨(R u106 Z503 106),Z2026,Z3951,(R u106 Z503 106)⟩,⟨Z793,Z2421,(R (R Z4046 u56 56) u90 90),Z793⟩,⟨Z1196,(R u59 (R u57 Z3011 57) 59),(R Z4141 u114 114),Z1196⟩⟩,⟨⟨Z146,Z1751,Z3780,Z146⟩,⟨Z548,Z2170,(R Z3978 u124 124),Z548⟩,⟨Z819,(R Z2487 u108 108),Z4070,Z819⟩,⟨(R (R Z1309 u25 25) u28 28),(R (R Z3259 u123 123) u125 125),(R Z4158 u126 126),(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z187,(R Z1869 u108 108),Z3895,Z187⟩,⟨Z603,(R (R Z2325 u105 105) u125 125),(R Z4001 u114 114),Z603⟩,⟨Z971,Z2680,(R Z4097 u124 124),Z971⟩,⟨(R (R Z1446 u90 90) u124 124),Z3337,(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩,⟨⟨Z404,(R u37 Z1908 37),(R Z3928 u36 36),Z404⟩,⟨Z746,Z2387,Z4020,Z746⟩,⟨(R u21 Z1077 21),Z2841,(R Z4125 u114 114),(R u21 Z1077 21)⟩,⟨Z1554,Z3525,Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1598,Z3690,(R u65 Z66 65)⟩,⟨Z516,Z2044,(R Z3957 u56 56),Z516⟩,⟨Z797,Z2427,(R Z4053 u36 36),Z797⟩,⟨Z1214,(R u59 (R u57 Z3015 57) 59),(R (R Z4146 u114 114) u126 126),Z1214⟩⟩,⟨⟨Z158,Z1796,Z3859,Z158⟩,⟨Z555,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3983 u90 90),Z555⟩,⟨Z824,Z2594,(R Z4076 u124 124),Z824⟩,⟨(R (R Z1314 u28 28) u58 58),Z3298,(R Z4164 u56 56),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z286,(R u37 (R Z1888 u5 5) 37),Z3905,Z286⟩,⟨(R Z616 u108 108),Z2345,Z4007,(R Z616 u108 108)⟩,⟨(R Z1013 u28 28),(R u37 (R u21 Z2710 21) 37),Z4102,(R Z1013 u28 28)⟩,⟨Z1507,Z3434,Z1507,Z1507⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1934 101),Z3933,(R (R Z455 u89 89) u105 105)⟩,⟨Z779,Z2392,Z4025,Z779⟩,⟨(R u21 Z1130 21),Z2903,(R Z4129 u56 56),(R u21 Z1130 21)⟩,⟨Z1560,Z3568,Z1560,Z1560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1580,Z3615,(R u65 Z19 65)⟩,⟨Z473,(R u37 Z1960 37),Z3939,Z473⟩,⟨Z785,Z2413,(R Z4031 u124 124),Z785⟩,⟨(R u85 Z1167 85),Z2910,Z4134,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1632 u28 28) u64 64),Z3756,(R u65 Z117 65)⟩,⟨Z530,Z2051,Z3963,Z530⟩,⟨Z810,(R Z2459 u64 64),(R Z4061 u56 56),Z810⟩,⟨Z1220,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4151 u124 124),Z1220⟩⟩,⟨⟨Z178,Z1814,Z3866,Z178⟩,⟨Z565,Z2230,Z3992,Z565⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2645 u123 123),Z4083,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1392 u123 123),(R (R Z3316 u124 124) u126 126),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z331,(R u101 Z1894 101),Z3918,Z331⟩,⟨Z648,(R u106 Z2368 106),(R Z4012 u124 124),Z648⟩,⟨Z1041,Z2771,(R Z4108 u36 36),Z1041⟩,⟨Z1516,Z3462,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1586,Z3620,(R u65 Z26 65)⟩,⟨Z496,(R u101 Z1997 101),Z3946,Z496⟩,⟨Z790,Z2417,(R Z4040 u90 90),Z790⟩,⟨Z1187,(R u59 (R u57 Z3002 57) 59),(R Z4138 u124 124),Z1187⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1698 65) 101),Z3763,(R u65 Z129 65)⟩,⟨Z545,Z2056,Z3971,Z545⟩,⟨Z815,(R Z2483 u108 108),Z4066,Z815⟩,⟨Z1226,(R (R Z3235 u61 61) u64 64),(R Z4155 u56 56),Z1226⟩⟩,⟨⟨Z183,(R Z1866 u108 108),Z3876,Z183⟩,⟨(R Z590 u28 28),(R u37 Z2278 37),Z3998,(R Z590 u28 28)⟩,⟨Z936,Z2656,Z4090,Z936⟩,⟨Z1428,Z3327,Z1428,Z1428⟩⟩,⟨⟨Z372,(R u101 (R Z1904 u69 69) 101),Z3922,Z372⟩,⟨Z697,Z2382,Z4016,Z697⟩,⟨(R u85 Z1062 85),Z2806,(R (R Z4112 u36 36) u126 126),(R u85 Z1062 85)⟩,⟨(R (R Z1548 u90 90) u126 126),Z3521,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1595,Z3668,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z506 u90 90),(R (R Z2034 u36 36) u56 56),Z3952,(R Z506 u90 90)⟩,⟨Z794,Z2424,(R (R Z4047 u90 90) u124 124),Z794⟩,⟨Z1199,(R u59 (R u57 Z3012 57) 59),(R Z4142 u114 114),Z1199⟩⟩,⟨⟨Z149,(R u106 Z1753 106),Z3783,Z149⟩,⟨Z550,Z2177,Z3980,Z550⟩,⟨Z821,Z2554,Z4072,Z821⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z3260 u123 123) u125 125),Z4160,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z188,(R Z1870 u108 108),Z3896,Z188⟩,⟨(R Z613 u108 108),Z2329,(R Z4002 u114 114),(R Z613 u108 108)⟩,⟨Z985,Z2683,(R Z4098 u124 124),Z985⟩,⟨(R u85 Z1481 85),Z3339,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z405,(R u37 Z1909 37),Z3930,Z405⟩,⟨Z751,Z2388,Z4021,Z751⟩,⟨(R u21 Z1078 21),Z2849,Z4126,(R u21 Z1078 21)⟩,⟨Z1556,Z3545,Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1606,Z3696,(R u65 Z68 65)⟩,⟨Z517,Z2045,(R Z3958 u124 124),Z517⟩,⟨Z804,Z2432,Z4055,Z804⟩,⟨Z1215,(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z4147 u114 114),Z1215⟩⟩,⟨⟨Z174,Z1799,Z3860,Z174⟩,⟨Z556,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3985,Z556⟩,⟨Z827,Z2630,(R Z4077 u126 126),Z827⟩,⟨Z1341,Z3299,(R (R Z4165 u124 124) u126 126),Z1341⟩⟩,⟨⟨Z288,(R u101 Z1889 101),Z3908,Z288⟩,⟨(R Z617 u108 108),(R u106 Z2356 106),Z4008,(R Z617 u108 108)⟩,⟨(R Z1015 u28 28),(R u101 (R u85 Z2736 85) 101),(R Z4104 u36 36),(R Z1015 u28 28)⟩,⟨Z1511,Z3437,Z1511,Z1511⟩⟩,⟨⟨Z459,(R u101 Z1937 101),Z3934,Z459⟩,⟨Z780,Z2401,(R Z4026 u114 114),Z780⟩,⟨(R u21 Z1131 21),Z2906,(R Z4130 u124 124),(R u21 Z1131 21)⟩,⟨Z1561,Z3569,Z1561,Z1561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1583,Z3616,(R u65 Z22 65)⟩,⟨Z476,(R u101 Z1987 101),Z3940,Z476⟩,⟨Z786,Z2414,(R Z4032 u126 126),Z786⟩,⟨(R u85 Z1168 85),Z2911,Z4135,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1653,Z3759,(R u65 Z118 65)⟩,⟨Z541,Z2053,Z3966,Z541⟩,⟨Z812,(R Z2460 u64 64),(R Z4062 u124 124),Z812⟩,⟨Z1221,(R (R Z3182 u61 61) u64 64),(R Z4152 u126 126),Z1221⟩⟩,⟨⟨Z180,Z1817,Z3868,Z180⟩,⟨Z576,Z2233,(R Z3993 u36 36),Z576⟩,⟨Z898,Z2647,Z4084,Z898⟩,⟨(R (R Z1393 u89 89) u123 123),Z3321,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z335,(R u101 Z1895 101),Z3919,Z335⟩,⟨Z651,Z2370,(R Z4013 u126 126),Z651⟩,⟨(R u21 Z1052 21),Z2795,(R Z4109 u36 36),(R u21 Z1052 21)⟩,⟨Z1519,Z3509,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1588,Z3661,(R u65 Z27 65)⟩,⟨(R u106 Z498 106),Z2011,Z3948,(R u106 Z498 106)⟩,⟨Z791,Z2418,(R Z4043 u90 90),Z791⟩,⟨Z1190,(R u59 (R u57 Z3003 57) 59),(R Z4139 u126 126),Z1190⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z3764,(R u65 Z130 65)⟩,⟨Z546,Z2057,Z3972,Z546⟩,⟨Z816,(R Z2484 u108 108),(R Z4067 u36 36),Z816⟩,⟨Z1227,Z3245,(R Z4156 u124 124),Z1227⟩⟩,⟨⟨Z185,Z1867,Z3879,Z185⟩,⟨(R Z591 u28 28),(R u101 Z2304 101),Z3999,(R Z591 u28 28)⟩,⟨Z967,Z2662,Z4093,Z967⟩,⟨Z1437,Z3328,Z1437,Z1437⟩⟩,⟨⟨Z401,Z1905,Z3925,Z401⟩,⟨Z719,Z2383,Z4018,Z719⟩,⟨(R u85 Z1066 85),Z2837,(R Z4113 u36 36),(R u85 Z1066 85)⟩,⟨(R (R Z1551 u90 90) u126 126),Z3522,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1596,Z3670,(R u65 Z63 65)⟩,⟨Z512,Z2042,(R Z3953 u114 114),Z512⟩,⟨Z795,Z2425,(R Z4049 u90 90),Z795⟩,⟨(R Z1205 u56 56),(R u59 (R u57 Z3013 57) 59),(R (R Z4144 u56 56) u114 114),(R Z1205 u56 56)⟩⟩,⟨⟨Z152,(R u106 Z1756 106),Z3823,Z152⟩,⟨Z551,(R Z2192 u41 41),Z3981,Z551⟩,⟨Z822,(R (R Z2563 u49 49) u58 58),Z4073,Z822⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z3262 u123 123),(R (R Z4162 u56 56) u124 124),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1875 37),Z3897,(R Z270 u5 5)⟩,⟨(R Z614 u108 108),Z2332,Z4003,(R Z614 u108 108)⟩,⟨Z988,Z2692,(R Z4100 u126 126),Z988⟩,⟨Z1501,Z3380,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1932 101),Z3931,(R u65 Z434 65)⟩,⟨Z773,Z2389,(R Z4022 u36 36),Z773⟩,⟨(R u21 Z1080 21),Z2855,Z4127,(R u21 Z1080 21)⟩,⟨Z1557,Z3564,Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1627 u28 28),Z3718,(R u65 Z69 65)⟩,⟨Z519,Z2048,(R Z3959 u126 126),Z519⟩,⟨Z805,Z2434,Z4056,Z805⟩,⟨Z1217,Z3178,Z4148,Z1217⟩⟩,⟨⟨Z175,Z1800,Z3861,Z175⟩,⟨Z557,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3986,Z557⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2641 u113 113) u123 123),Z4078,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3300,(R Z4166 u124 124),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z289,(R u101 Z1890 101),Z3909,Z289⟩,⟨Z618,Z2359,(R Z4009 u56 56),Z618⟩,⟨Z1036,(R u101 (R u85 Z2742 85) 101),(R Z4105 u36 36),Z1036⟩,⟨Z1512,Z3439,Z1512,Z1512⟩⟩,⟨⟨Z462,(R u101 Z1938 101),(R Z3936 u56 56),Z462⟩,⟨Z781,Z2409,Z4027,Z781⟩,⟨(R u85 Z1157 85),Z2907,(R Z4131 u126 126),(R u85 Z1157 85)⟩,⟨Z1562,Z3570,Z1562,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1584,Z3618,(R u65 Z23 65)⟩,⟨(R u106 Z489 106),(R u101 Z1995 101),Z3942,(R u106 Z489 106)⟩,⟨Z787,Z2415,Z4033,Z787⟩,⟨(R u85 Z1170 85),(R u59 (R u57 Z3000 57) 59),Z4136,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1654,Z3760,(R u65 Z126 65)⟩,⟨Z542,Z2054,Z3968,Z542⟩,⟨Z813,(R Z2461 u64 64),(R Z4063 u126 126),Z813⟩,⟨Z1223,(R (R Z3184 u58 58) u64 64),Z4153,Z1223⟩⟩,⟨⟨Z181,Z1857,Z3874,Z181⟩,⟨(R Z586 u28 28),Z2242,(R Z3994 u36 36),(R Z586 u28 28)⟩,⟨Z921,Z2649,Z4086,Z921⟩,⟨Z1425,Z3322,Z1425,Z1425⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1896 101),Z3920,(R Z352 u69 69)⟩,⟨(R Z665 u69 69),(R u106 Z2373 106),(R Z4014 u126 126),(R Z665 u69 69)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2801 u114 114) u126 126),(R (R Z4110 u36 36) u56 56),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1529,Z3515,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1591,Z3663,(R u65 Z31 65)⟩,⟨(R u106 Z500 106),Z2020,(R Z3949 u36 36),(R u106 Z500 106)⟩,⟨Z792,Z2420,(R Z4044 u90 90),Z792⟩,⟨Z1193,(R u59 (R u57 Z3010 57) 59),Z4140,Z1193⟩⟩,⟨⟨Z141,(R u106 Z1749 106),Z3776,Z141⟩,⟨Z547,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R Z3977 u56 56),Z547⟩,⟨Z817,(R Z2486 u108 108),Z4069,Z817⟩,⟨Z1228,(R (R Z3258 u123 123) u125 125),(R Z4157 u124 124),Z1228⟩⟩,⟨⟨Z186,(R Z1868 u108 108),Z3886,Z186⟩,⟨Z593,(R u101 Z2317 101),Z4000,Z593⟩,⟨Z970,Z2679,(R Z4096 u56 56),Z970⟩,⟨(R (R Z1443 u90 90) u124 124),Z3331,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩⟩,⟨⟨Z402,(R u37 Z1907 37),Z3927,Z402⟩,⟨Z723,Z2386,Z4019,Z723⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2840,Z4124,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1553,Z3524,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1597,Z3689,(R u65 Z65 65)⟩,⟨Z513,Z2043,Z3954,Z513⟩,⟨Z796,Z2426,Z4052,Z796⟩,⟨(R Z1206 u56 56),(R u59 (R u57 Z3014 57) 59),(R (R Z4145 u114 114) u124 124),(R Z1206 u56 56)⟩⟩,⟨⟨Z155,(R Z1761 u114 114),Z3830,Z155⟩,⟨Z554,Z2214,Z3982,Z554⟩,⟨Z823,(R (R Z2565 u49 49) u58 58),(R Z4075 u56 56),Z823⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z3263 u123 123) u125 125),(R (R Z4163 u56 56) u126 126),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z284,(R u37 Z1879 37),Z3899,Z284⟩,⟨(R Z615 u108 108),Z2343,Z4004,(R Z615 u108 108)⟩,⟨Z989,(R (R Z2695 u114 114) u124 124),Z4101,Z989⟩,⟨Z1504,Z3433,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1933 101),(R Z3932 u114 114),(R u65 Z443 65)⟩,⟨Z777,Z2391,Z4024,Z777⟩,⟨(R u85 Z1106 85),Z2858,Z4128,(R u85 Z1106 85)⟩,⟨Z1559,Z3566,Z1559,Z1559⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1629 u28 28) u64 64),Z3725,Z88⟩,⟨Z521,Z2049,Z3960,Z521⟩,⟨Z807,Z2435,Z4058,Z807⟩,⟨Z1218,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4149,Z1218⟩⟩,⟨⟨Z176,Z1808,Z3863,Z176⟩,⟨Z558,(R (R Z2221 u108 108) u123 123),Z3987,Z558⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2642 u113 113) u123 123),(R Z4079 u36 36),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3310,(R Z4167 u126 126),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z293,(R u101 Z1891 101),(R Z3914 u56 56),Z293⟩,⟨Z645,(R u106 Z2362 106),(R Z4010 u56 56),Z645⟩,⟨Z1039,Z2753,(R (R Z4106 u36 36) u114 114),Z1039⟩,⟨Z1513,Z3456,Z1513,Z1513⟩⟩,⟨⟨Z465,Z1957,(R Z3937 u124 124),Z465⟩,⟨Z783,Z2411,Z4028,Z783⟩,⟨(R u85 Z1158 85),Z2908,Z4132,(R u85 Z1158 85)⟩,⟨Z1563,Z3610,Z1563,Z1563⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2536816 ok2536816)
