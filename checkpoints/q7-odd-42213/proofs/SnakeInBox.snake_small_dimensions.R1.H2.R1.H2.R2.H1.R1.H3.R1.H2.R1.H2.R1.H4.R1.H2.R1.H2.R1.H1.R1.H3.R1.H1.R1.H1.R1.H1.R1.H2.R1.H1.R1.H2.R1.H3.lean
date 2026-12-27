import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1885730 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1876165) (lf 3227907) (lf 141838207991812)) (node (lf 10330573015638421454868) (lf 999917328870719638) (lf 3326269) (lf 10330573015638421454868)) (node (lf 10920940892388331929636) (lf 107598678058756990325784612) (lf 3252619) (lf 10920940892388331929636)) (node (lf 136902151184565) (lf 2056403) (lf 100067638165556) (lf 136902151184565))) (node (node (lf 11342651529) (lf 1794253) (lf 3457297) (lf 11342651529)) (node (lf 85837127537679366701088780) (lf 12839492372788972978204) (lf 3162443) (lf 85837127537679366701088780)) (node (lf 4228259887) (lf 1908841) (lf 139647641436176) (lf 4228259887)) (node (lf 68723570860085) (lf 7986667575) (lf 139650862661696) (lf 68723570860085))) (node (node (lf 29138736029715) (lf 6375989263) (lf 3522847) (lf 29138736029715)) (node (lf 53328528793625) (lf 53332689936415) (lf 3211615) (lf 53328528793625)) (node (lf 1482805) (lf 16712016041) (lf 100066027552796) (lf 1482805)) (node (lf 35738356244535) (lf 16712007864) (lf 139654889193596) (lf 35738356244535))) (node (node (lf 47830836387863) (lf 5839151123) (lf 3260721) (lf 47830836387863)) (node (lf 29139809902597) (lf 9371950412022486253726) (lf 3457383) (lf 29139809902597)) (node (lf 11437512784544503578662) (lf 130857454665904) (lf 1572928) (lf 11437512784544503578662)) (node (lf 4362592317) (lf 1148555359906676926) (lf 4362592317) (lf 4362592317)))) (node (node (node (lf 2483200005) (lf 14430101703) (lf 3293443) (lf 2483200005)) (node (lf 101715631349909) (lf 66526963769431) (lf 3350935) (lf 101715631349909)) (node (lf 127555698237576) (lf 15839592677) (lf 3449251) (lf 127555698237576)) (node (lf 136902151184553) (lf 8121131061) (lf 105565330604086) (lf 136902151184553))) (node (node (lf 17043571204103) (lf 7315529805) (lf 3211543) (lf 17043571204103)) (node (lf 1302559) (lf 15101305037) (lf 3342667) (lf 1302559)) (node (lf 7449600047) (lf 66527500738601) (lf 98966247473176) (lf 7449600047)) (node (lf 68723570810925) (lf 16712130743) (lf 139652339056726) (lf 68723570810925))) (node (node (lf 29139004465157) (lf 16040845519) (lf 3375401) (lf 29139004465157)) (node (lf 53330676293657) (lf 140202833862875) (lf 3342687) (lf 53330676293657)) (node (lf 11363716796102272647188) (lf 16980484325) (lf 138548935098396) (lf 11363716796102272647188)) (node (lf 69823216672815) (lf 17114816731) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 47832447049751) (lf 14765670596) (lf 3391797) (lf 47832447049751)) (node (lf 10773348923201055662084) (lf 6510338081) (lf 3244397) (lf 10773348923201055662084)) (node (lf 135252682408119) (lf 958515) (lf 1884262) (lf 135252682408119)) (node (lf 106115691323553) (lf 8523849793) (lf 106115691323553) (lf 106115691323553)))) (node (node (node (lf 2617434119) (lf 15637995657) (lf 3383707) (lf 2617434119)) (node (lf 828750302635278472) (lf 8255152219) (lf 3178821) (lf 828750302635278472)) (node (lf 163831125229612) (lf 108203214782563847118798918) (lf 3187075) (lf 163831125229612)) (node (lf 9150449853405433495704) (lf 8121147495) (lf 126456051843126) (lf 9150449853405433495704))) (node (node (lf 44533509398543) (lf 7315628109) (lf 3408153) (lf 44533509398543)) (node (lf 86441664234464075638292494) (lf 139103322218653) (lf 3359063) (lf 86441664234464075638292494)) (node (lf 26941055115281) (lf 15638257833) (lf 125354526933016) (lf 26941055115281)) (node (lf 106115557138589) (lf 16577781975) (lf 139653010145376) (lf 106115557138589))) (node (node (lf 12147990677) (lf 1513254010252525584) (lf 3162411) (lf 12147990677)) (node (lf 106113677893785) (lf 123710025097375) (lf 3514795) (lf 106113677893785)) (node (lf 103366442524820) (lf 1648386740299874350) (lf 100066161770526) (lf 103366442524820)) (node (lf 96114251527134608856825886) (lf 139105000063164) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 118208171548823) (lf 14765555860) (lf 3359031) (lf 118208171548823)) (node (lf 56628540137479) (lf 123709958095008) (lf 3162479) (lf 56628540137479)) (node (lf 106115288719541) (lf 974899) (lf 100066832859176) (lf 106115288719541)) (node (lf 106115288670369) (lf 8389599329) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 22541666164743) (lf 745549) (lf 3162383) (lf 22541666164743)) (node (lf 10404369013426366930962) (lf 104576584825608357357961242) (lf 3342661) (lf 10404369013426366930962)) (node (lf 7315267629) (lf 135255904026855) (lf 3211649) (lf 7315267629)) (node (lf 94905178124558541550665754) (lf 8523800663) (lf 125357211287616) (lf 94905178124558541550665754))) (node (node (lf 5570207763) (lf 5436465167) (lf 3522841) (lf 5570207763)) (node (lf 1318945) (lf 1826911) (lf 3391835) (lf 1318945)) (node (lf 12953460881) (lf 15638241449) (lf 139648178307096) (lf 12953460881)) (node (lf 105565801316508) (lf 13872496543863466164312) (lf 136354877866086) (lf 105565801316508))) (node (node (lf 30238247673875) (lf 1843409) (lf 3326251) (lf 30238247673875)) (node (lf 123708011454617) (lf 140202699579599) (lf 3457381) (lf 123708011454617)) (node (lf 1499191) (lf 139654017630414) (lf 139648580960286) (lf 1499191)) (node (lf 140200686117023) (lf 8523735103) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 117658348617879) (lf 103367511432038939215151126) (lf 3522871) (lf 117658348617879)) (node (lf 26940786663461) (lf 6913040483) (lf 3285391) (lf 26940786663461)) (node (lf 136902151184567) (lf 679987) (lf 125355600674856) (lf 136902151184567)) (node (lf 1613893) (lf 1729451534465105984) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1409359877) (lf 15369609413) (lf 3252619) (lf 1409359877)) (node (lf 10330573011789929414664) (lf 1108007568553951382) (lf 3162431) (lf 10330573011789929414664)) (node (lf 10920940888539839889416) (lf 107598678076773038304034852) (lf 3375481) (lf 10920940888539839889416)) (node (lf 136901614280873) (lf 16779231442) (lf 105565196386356) (lf 136901614280873))) (node (node (lf 42333143965709) (lf 1794255) (lf 3522833) (lf 42333143965709)) (node (lf 85837127663781805736280076) (lf 15101305051) (lf 3195211) (lf 85837127663781805736280076)) (node (lf 3288719375) (lf 66527500755045) (lf 85772107743256) (lf 3288719375)) (node (lf 35738221977629) (lf 17114800375) (lf 123159664394326) (lf 35738221977629))) (node (node (lf 15944596496389) (lf 14966989007) (lf 3178789) (lf 15944596496389)) (node (lf 18143888220177) (lf 69825364418591) (lf 3244383) (lf 18143888220177)) (node (lf 11363464594523139899412) (lf 1941613) (lf 105563585773596) (lf 11363464594523139899412)) (node (lf 35738356211743) (lf 8255135803) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 30238247673863) (lf 6107586579) (lf 3309873) (lf 30238247673863)) (node (lf 55528894308389) (lf 1843297) (lf 3539303) (lf 55528894308389)) (node (lf 11437512784544503578646) (lf 129757943038128) (lf 1753174) (lf 11437512784544503578646)) (node (lf 4362592305) (lf 1148553160883421374) (lf 4362592305) (lf 4362592305)))) (node (node (node (lf 4630683653) (lf 15503909063) (lf 3326211) (lf 4630683653)) (node (lf 720660063086346376) (lf 53332287348761) (lf 3375425) (lf 720660063086346376)) (node (lf 385069) (lf 15571132612) (lf 3473785) (lf 385069)) (node (lf 136902151184537) (lf 8389566517) (lf 117659958689846) (lf 136902151184537))) (node (node (lf 43432789811215) (lf 5436448781) (lf 3227927) (lf 43432789811215)) (node (lf 34636696870935) (lf 16980386013) (lf 3178833) (lf 34636696870935)) (node (lf 1450033) (lf 15638257893) (lf 100065759117336) (lf 1450033)) (node (lf 68723570810909) (lf 17114783975) (lf 125359358771296) (lf 68723570810909))) (node (node (lf 10182836931262867980292) (lf 1712209) (lf 3408169) (lf 10182836931262867980292)) (node (lf 106113677910169) (lf 123710025162959) (lf 3408225) (lf 106113677910169)) (node (lf 11363716799950764670996) (lf 16980484301) (lf 139648446742556) (lf 11363716799950764670996)) (node (lf 69823216672799) (lf 2072701) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 47832446984199) (lf 14765670548) (lf 3473717) (lf 47832446984199)) (node (lf 30239724216359) (lf 6510321745) (lf 3260781) (lf 30239724216359)) (node (lf 1107989974287310998) (lf 1007735) (lf 2031736) (lf 1107989974287310998)) (node (lf 106115557171377) (lf 8523817057) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 4764917767) (lf 127557309087940) (lf 3178765) (lf 4764917767)) (node (lf 828750302635262088) (lf 6241869851) (lf 3195205) (lf 828750302635262088)) (node (lf 3288703013) (lf 108203214782563847118798886) (lf 3219847) (lf 3288703013)) (node (lf 4228358203) (lf 8121147479) (lf 138550679928886) (lf 4228358203))) (node (node (lf 82209907356971112272592904) (lf 14832738501) (lf 3424537) (lf 82209907356971112272592904)) (node (lf 86441664369572614550798358) (lf 16980353229) (lf 3473751) (lf 86441664369572614550798358)) (node (lf 35737416572945) (lf 16712016103) (lf 126454038577176) (lf 35737416572945)) (node (lf 139101174472885) (lf 16577781943) (lf 126459138850916) (lf 139101174472885))) (node (node (lf 98966516727957) (lf 15101206735) (lf 3244331) (lf 98966516727957)) (node (lf 123705863938201) (lf 140202833862815) (lf 3539297) (lf 123705863938201)) (node (lf 12349513876) (lf 17114718439) (lf 105563719991326) (lf 12349513876)) (node (lf 96114251527134608588390430) (lf 139104999932092) (lf 96114251527134608588390430) (lf 96114251527134608588390430))) (node (node (lf 118209782161559) (lf 1761367) (lf 3408183) (lf 118209782161559)) (node (lf 10847144907794660253702) (lf 1013431976714698912) (lf 3211631) (lf 10847144907794660253702)) (node (lf 101717107974297) (lf 1007715) (lf 105564391079976) (lf 101717107974297)) (node (lf 7121298999747529801888) (lf 8389599297) (lf 7121298999747529801888) (lf 7121298999747529801888)))) (node (node (node (lf 22541129293829) (lf 745551) (lf 3244303) (lf 22541129293829)) (node (lf 10404369013426501148690) (lf 1810525) (lf 3162439) (lf 10404369013426501148690)) (node (lf 7315365933) (lf 130857454854342) (lf 3342721) (lf 7315365933)) (node (lf 1548349) (lf 8523800631) (lf 126456722931776) (lf 1548349))) (node (node (lf 82814444134824463330082835) (lf 6375989319) (lf 3244315) (lf 82814444134824463330082835)) (node (lf 18144022470681) (lf 53332690034719) (lf 3539291) (lf 18144022470681)) (node (lf 3691421747) (lf 16712016101) (lf 86871887822876) (lf 3691421747)) (node (lf 138551351550108) (lf 16712122600) (lf 138553901154406) (lf 138551351550108))) (node (node (lf 47830433718291) (lf 15101206673) (lf 3178801) (lf 47830433718291)) (node (lf 123708011454609) (lf 140202699579551) (lf 3539301) (lf 123708011454609)) (node (lf 30239992635415) (lf 16040960233) (lf 1376296) (lf 30239992635415)) (node (lf 140200551833759) (lf 1148555360443678942) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 117659959279767) (lf 103367511405016791359471638) (lf 3440955) (lf 117659959279767)) (node (lf 22542605918217) (lf 59930162274341) (lf 3309935) (lf 22542605918217)) (node (lf 136901614297241) (lf 111830139851395718072385586) (lf 136350717116456) (lf 136901614297241)) (node (lf 55530505150469) (lf 3162371) (lf 55530505150469) (lf 55530505150469))))) (node (node (node (node (lf 4630585349) (lf 1630279) (lf 3260675) (lf 4630585349)) (node (lf 10330573015638421454856) (lf 1108003719927611542) (lf 3244351) (lf 10330573015638421454856)) (node (lf 10920940892388331929608) (lf 130307766132933) (lf 3408249) (lf 10920940892388331929608)) (node (lf 136901614280857) (lf 8389599349) (lf 125356405981236) (lf 136901614280857))) (node (node (lf 9887797121270329483268) (lf 14631420108) (lf 3391763) (lf 9887797121270329483268)) (node (lf 85837127663781805736230924) (lf 139103322218715) (lf 3244363) (lf 85837127663781805736230924)) (node (lf 7449485359) (lf 57731273498665) (lf 1245208) (lf 7449485359)) (node (lf 68723839311925) (lf 16712130791) (lf 125358687682646) (lf 68723839311925))) (node (node (lf 29139004497941) (lf 16040730831) (lf 3162407) (lf 29139004497941)) (node (lf 35736342732825) (lf 105785658223678075989245982) (lf 3277151) (lf 35736342732825)) (node (lf 11363716799950764785700) (lf 68726792429613) (lf 125354795368476) (lf 11363716799950764785700)) (node (lf 69823350956087) (lf 17114833147) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 47832447000599) (lf 1761491) (lf 3326257) (lf 47832447000599)) (node (lf 55528088969221) (lf 6510338141) (lf 3178861) (lf 55528088969221)) (node (lf 11437512780695877238806) (lf 974965) (lf 1835104) (lf 11437512780695877238806)) (node (lf 11806208975238779502624) (lf 8523849849) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 4630814725) (lf 127008023109831) (lf 3350935) (lf 4630814725)) (node (lf 828750302635278484) (lf 66526426882073) (lf 3522881) (lf 828750302635278484)) (node (lf 483373) (lf 15839568068) (lf 3506553) (lf 483373)) (node (lf 136901614182553) (lf 7852564533) (lf 123157516910646) (lf 136901614182553))) (node (node (lf 9961593105863934074886) (lf 6241755205) (lf 3277079) (lf 9961593105863934074886)) (node (lf 52228882882575) (lf 15101304989) (lf 3211601) (lf 52228882882575)) (node (lf 26941189333009) (lf 16712016103) (lf 105563317338136) (lf 26941189333009)) (node (lf 95509714830349899919687724) (lf 17114783959) (lf 126458870415456) (lf 95509714830349899919687724))) (node (node (lf 10537345173) (lf 53331750412305) (lf 3457321) (lf 10537345173)) (node (lf 123705863954585) (lf 140202833862871) (lf 3440993) (lf 123705863954585)) (node (lf 103916265447573) (lf 138554371768524) (lf 1294366) (lf 103916265447573)) (node (lf 96114251527134608856891438) (lf 8389500989) (lf 96114251527134608856891438) (lf 96114251527134608856891438))) (node (node (lf 84023517546408279781031942) (lf 14094467220) (lf 3506485) (lf 84023517546408279781031942)) (node (lf 30239321546759) (lf 106389051217826615441096736) (lf 3309933) (lf 30239321546759)) (node (lf 135252279746710) (lf 974947) (lf 2064508) (lf 135252279746710)) (node (lf 106115557171361) (lf 8523817025) (lf 106115557171361) (lf 106115557171361)))) (node (node (node (lf 4765048839) (lf 127557309087880) (lf 3244301) (lf 4765048839)) (node (lf 32437673615379) (lf 8255168603) (lf 3227973) (lf 32437673615379)) (node (lf 4094042157) (lf 108203214755541699262988326) (lf 3416479) (lf 4094042157)) (node (lf 4094124083) (lf 8121147447) (lf 139650191573046) (lf 4094124083))) (node (node (lf 1543675923) (lf 15906480325) (lf 3473689) (lf 1543675923)) (node (lf 86441664369572614550798350) (lf 14832738461) (lf 3490135) (lf 86441664369572614550798350)) (node (lf 11215908654132681342992) (lf 16712016101) (lf 136349643374616) (lf 11215908654132681342992)) (node (lf 139101174472861) (lf 16577650871) (lf 138553766936676) (lf 139101174472861))) (node (node (lf 1237015) (lf 15101206733) (lf 3260715) (lf 1237015)) (node (lf 123708011454621) (lf 140202699612375) (lf 3375461) (lf 123708011454621)) (node (lf 12617949332) (lf 16040911055) (lf 126454441230366) (lf 12617949332)) (node (lf 106115691372703) (lf 139104060407996) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 118209782210711) (lf 48934106488855) (lf 3473719) (lf 118209782210711)) (node (lf 10847144912193109417990) (lf 123709957996704) (lf 3244399) (lf 10847144912193109417990)) (node (lf 106115288719529) (lf 811091) (lf 117659019165736) (lf 106115288719529)) (node (lf 869299194305118384) (lf 8389402689) (lf 869299194305118384) (lf 869299194305118384)))) (node (node (node (lf 22541666164741) (lf 181425459019852) (lf 3260687) (lf 22541666164741)) (node (lf 1286173) (lf 53332555816989) (lf 3211591) (lf 1286173)) (node (lf 7315234829) (lf 135255501365446) (lf 86871082516496) (lf 7315234829)) (node (lf 35738222026805) (lf 7986798679) (lf 136352327729216) (lf 35738222026805))) (node (node (lf 1220629) (lf 7449731143) (lf 3522845) (lf 1220629)) (node (lf 53328528793629) (lf 69825498701911) (lf 3277149) (lf 53328528793629)) (node (lf 3959873587) (lf 2040041) (lf 1277980) (lf 3959873587)) (node (lf 138551150149788) (lf 16712122552) (lf 139653412798566) (lf 138551150149788))) (node (node (lf 17044108140551) (lf 1712273) (lf 3211569) (lf 17044108140551)) (node (lf 29140078370853) (lf 140202699514015) (lf 3359079) (lf 29140078370853)) (node (lf 34638307581975) (lf 130857723297968) (lf 1474612) (lf 34638307581975)) (node (lf 139650863194270) (lf 1148555360443678910) (lf 139650863194270) (lf 139650863194270))) (node (node (lf 1253401) (lf 103367511432038939215052822) (lf 3506491) (lf 1253401)) (node (lf 26940786663433) (lf 107598678076773038304280644) (lf 3482023) (lf 26940786663433)) (node (lf 106115288703145) (lf 2056439) (lf 138549740404776) (lf 106115288703145)) (node (lf 178125984538628) (lf 3187075) (lf 178125984538628) (lf 178125984538628))))) (node (node (node (node (lf 1409392645) (lf 1468220762757849094) (lf 3285391) (lf 1409392645)) (node (lf 10330573015638421438472) (lf 1108007568553853078) (lf 3277119) (lf 10330573015638421438472)) (node (lf 127555698294953) (lf 129757943210180) (lf 3424633) (lf 127555698294953)) (node (lf 106115288604825) (lf 8121131109) (lf 139650057355316) (lf 106115288604825))) (node (node (lf 9887797121271134789636) (lf 5436448837) (lf 3277077) (lf 9887797121271134789636)) (node (lf 103914654638229) (lf 16980353243) (lf 3293515) (lf 103914654638229)) (node (lf 4228243495) (lf 66527500754985) (lf 92369177608216) (lf 4228243495)) (node (lf 33538661785629) (lf 16712130775) (lf 126458199326806) (lf 33538661785629))) (node (node (lf 29138736029701) (lf 14966972615) (lf 3309863) (lf 29138736029701)) (node (lf 53328528777241) (lf 123710025195735) (lf 3318163) (lf 53328528777241)) (node (lf 11363716799950764785684) (lf 1639378441399271468) (lf 126454307012636) (lf 11363716799950764785684)) (node (lf 69823216705591) (lf 16980599003) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 47832446984211) (lf 1794259) (lf 3375413) (lf 47832446984211)) (node (lf 55528894275589) (lf 6510338129) (lf 3195245) (lf 55528894275589)) (node (lf 11437512784544503480342) (lf 958547) (lf 1867876) (lf 11437512784544503480342)) (node (lf 106115691389105) (lf 8523849825) (lf 106115691389105) (lf 106115691389105)))) (node (node (node (lf 4764803079) (lf 126458200178887) (lf 3547567) (lf 4764803079)) (node (lf 828746454143238280) (lf 66526963769369) (lf 3547567) (lf 828746454143238280)) (node (lf 483375) (lf 1892455) (lf 3539321) (lf 483375)) (node (lf 7084382990303170461848) (lf 2023543) (lf 125356540198966) (lf 7084382990303170461848))) (node (node (lf 9961593105864873598982) (lf 7315497029) (lf 3375385) (lf 9961593105864873598982)) (node (lf 86440483642843358226989070) (lf 139103322218701) (lf 3244369) (lf 86440483642843358226989070)) (node (lf 35737416605737) (lf 1908967) (lf 117657945423896) (lf 35737416605737)) (node (lf 95509714830349899516968988) (lf 17114783927) (lf 138553498501216) (lf 95509714830349899516968988))) (node (node (lf 12147957909) (lf 53331750395921) (lf 3522857) (lf 12147957909)) (node (lf 123708011454623) (lf 140202833862863) (lf 3490145) (lf 123708011454623)) (node (lf 12617973941) (lf 1957999) (lf 92369580261406) (lf 12617973941)) (node (lf 96114251527134608856891422) (lf 139105000063196) (lf 96114251527134608856891422) (lf 96114251527134608856891422))) (node (node (lf 100615985504407) (lf 120960373522580) (lf 3522869) (lf 100615985504407)) (node (lf 56628540153895) (lf 123709958095056) (lf 3342701) (lf 56628540153895)) (node (lf 135252682399894) (lf 974931) (lf 2080894) (lf 135252682399894)) (node (lf 106115557105825) (lf 8523620417) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1122313) (lf 647245) (lf 3326221) (lf 1122313)) (node (lf 50031738740763) (lf 6376087579) (lf 3293509) (lf 50031738740763)) (node (lf 3288702989) (lf 108203214782563847118569510) (lf 3383707) (lf 3288702989)) (node (lf 4228341787) (lf 8523800679) (lf 117660629778496) (lf 4228341787))) (node (node (lf 1812111379) (lf 7449747535) (lf 3490073) (lf 1812111379)) (node (lf 86441664369572614550765582) (lf 16980353181) (lf 3359067) (lf 86441664369572614550765582)) (node (lf 12953460905) (lf 1908965) (lf 138548666662936) (lf 12953460905)) (node (lf 139100905971869) (lf 2039929) (lf 139653278580836) (lf 139100905971869))) (node (node (lf 17044108140563) (lf 15101206733) (lf 3309867) (lf 17044108140563)) (node (lf 123705863905425) (lf 140202699612319) (lf 3391845) (lf 123705863905425)) (node (lf 103366442524820) (lf 17114718415) (lf 138549069316126) (lf 103366442524820)) (node (lf 140200686117047) (lf 2089087) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 100066162573463) (lf 103366625961301253300994070) (lf 3506487) (lf 100066162573463)) (node (lf 1384489) (lf 123709823778976) (lf 3260783) (lf 1384489)) (node (lf 106115288719513) (lf 811059) (lf 123156577386536) (lf 106115288719513)) (node (lf 869299194305052832) (lf 8120967233) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 22541666230281) (lf 1695949) (lf 3326223) (lf 22541666230281)) (node (lf 33537050976269) (lf 53332555702301) (lf 3260743) (lf 33537050976269)) (node (lf 3288719399) (lf 1108016365787996358) (lf 1179664) (lf 3288719399)) (node (lf 33539064504349) (lf 7986798647) (lf 138551351017536) (lf 33539064504349))) (node (node (lf 15944596496403) (lf 7449862223) (lf 3359007) (lf 15944596496403)) (node (lf 18144022437905) (lf 53332690001951) (lf 3162463) (lf 18144022437905)) (node (lf 3691405331) (lf 1908905) (lf 92369446043676) (lf 3691405331)) (node (lf 1564735) (lf 136905708339384) (lf 139654620758136) (lf 1564735))) (node (node (lf 30238650343447) (lf 15101206673) (lf 3244337) (lf 30238650343447)) (node (lf 55528357437477) (lf 8265145767599913156766) (lf 3408231) (lf 55528357437477)) (node (lf 11437260579116744491030) (lf 130857723101360) (lf 1490998) (lf 11437260579116744491030)) (node (lf 1581121) (lf 1148555360443547838) (lf 1581121) (lf 1581121))) (node (node (lf 13745439023113) (lf 1108007568553951430) (lf 3244349) (lf 13745439023113)) (node (lf 26940786647049) (lf 107598678076773038304280612) (lf 3539315) (lf 26940786647049)) (node (lf 106115288703129) (lf 2023635) (lf 139649252048936) (lf 106115288703129)) (node (lf 1679557) (lf 3195139) (lf 1679557) (lf 1679557))))))
set_option maxRecDepth 65536 in
private def p1885730 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da26bc51509ad 0x9fa13bc27d06de 0x12c213ec3ad05b2 0x145c238427f8a2e) (w 0x5822e1c42f0963 0x3a408881c901d6 0xff4201844308a6 0xe6c00083fb0802)) (q (w 0x9e413f842e81d3 0xdc41bc82788887 0x171e1c0826a8b8b 0x4ec0b145c9879e) (w 0xf3a2e6c0690b97 0xeb414145cf878a 0xa041bf82868ba3 0x51a140c2cb0412))) (q (q (w 0x6342b94287808a 0xf141e9459d8b3a 0x1756027826a8ba7 0xf022ebc18b0b39) (w 0xd242e745d9867a 0x128e28984a28bb7 0x16742eb81870af5 0x12f427c84ea8af7)) (q (w 0x13ae12c82ee897b 0x12ca2cec1b30ba5 0x119a259c4e109fa 0xd4c1ee45d78962) (w 0x15641d983c503ae 0xece2a885550aae 0xc1a2eec3410781 0x134426743078692)))) (q (q (q (w 0x14b40c48534899f 0x9a22bdc57b0a4e 0xf141e845df83fe 0x101e203841c8bc3) (w 0xbb20c1c1830bb9 0x9c220ec2970526 0x11c40b045e383fe 0x179e12c82f68bcb)) (q (w 0x50a2f4c13b0291 0x16a20a1c14b06d2 0x129a0a5c3a3074e 0x44410e8457098e) (w 0x129e1d483bc86d3 0x11622f5c1b307a5 0x141222cc111081a 0x9aa2f6c4690a2a))) (q (q (w 0xebc0b545ef84ca 0x17ce1bb83008be3 0x16fa0dbc1b707a5 0x140421545f58732) (w 0x17de15b826a8857 0x11b22fcc51508d1 0xf140db45fb89a2 0xe8c1dd45fd856e)) (q (w 0x15ec1f785390bff 0xf52300c5350782 0x142428346038686 0x137628b84dc8a0f) (w 0x115c088460589aa 0x158c038854c88af 0x157c1da816c80e3 0x18261d283ba8c0f))))) (q (q (q (q (w 0x14c4305c2010615 0xf141ed460d81c6 0x183e280840087b7 0x1292308c00108a6) (w 0x183e10e80010c1e 0x582309c13b0289 0x103420546158276 0x11dc26884b48817)) (q (w 0x11de0718100881b 0x173225ac19b03ed 0x10340b245cd8742 0x10e62078438881b) (w 0x100620184010001 0x113a201c4110bc9 0x103c23c444f881e 0x103e207846e88f3))) (q (q (w 0x442237c6110221 0x129410e445388a6 0x11a428a8430894b 0x324063854288d3) (w 0xff41fd80008bcb 0xff627e844c87f7 0x10ca206c40d04f5 0xf141ee44338a12)) (q (w 0x59c1b8815e87bb 0x165c0bc858a82bf 0x1136030855082cf 0x1046208847102c9) (w 0xd9421b85fb028d 0x15d415e857e86cb 0x10361d0840c88e3 0x1302284c2650505)))) (q (q (q (w 0x128e162821d0946 0x51a049c0210125 0x994136458b8bae 0x5241bb82fe8bf7) (w 0xefe0c583be8c23 0x185e13d83750621 0xbda249c5130925 0xabe157861984aa)) (q (w 0x181a270c4fd09c1 0xb2c17a407380e6 0x13f426c461b84a6 0xebc0eb816889b3) (w 0x187e1a483d08c3b 0xc62205c40b0001 0xec418e46218756 0xc4e17c8312863b))) (q (q (w 0x12322e8c2cd0ba1 0xbe418a448d891e 0x17c60eb85f08c47 0x54a039c15900e5) (w 0xaac1354625809e 0x110624784408c4f 0xf8a2fac3930be9 0xeea1f0c3e106fa)) (q (w 0x5c42f843e3874e 0x17a61c485e88be3 0x2204c4090001 0x101400043ff87fe) (w 0xee212803a8003 0x442202c4510221 0x11ec0cc411188aa 0x66623e8198884b)))))) (q (q (q (q (q (w 0x872228c4a10439 0x12dc14c421d8952 0x11ee25c829888ab 0xdea14cc4bb0531) (w 0x145c21f437b89fe 0x115628b8454887f 0x11ea01dc5150075 0x13f4210447b8a2a)) (q (w 0x10de26884368843 0x108a21ec48f0879 0x14442414423891e 0x1066288841888fb) (w 0x126a222c5110889 0x144425f44838a22 0x126e28884f0891f 0x1142202c5110809))) (q (q (w 0x144c27344518a22 0xffe28983fe8943 0x13da24ac5010929 0x13e423044a989f2) (w 0x127e27c849e88c3 0x442000c4f90001 0x131c24b411189f2 0x10262638408892f)) (q (w 0x120220fc489083d 0x122420b44818912 0x11962448464882f 0xc0a244c0e30c21) (w 0x17cc0a244b781c6 0xe342fc84d701c6 0x12ee2f681468973 0xb3c25fc25305dd)))) (q (q (q (w 0xe1c1c48584898f 0x139e0fc826e89a3 0x1002278c3c507bd 0x3bc18944f780b2) (w 0x13f602c860e89f3 0x13fe03680010859 0x58a280c0630815 0x5aa288c059027e)) (q (w 0xed40b8807503aa 0x144e1d684f082d7 0x73e0e7810f03a5 0x74e2ca81d90aa1) (w 0x74c0ea81d70ab1 0x14561bc816283a7 0x7f228bc001084d 0xe1c17e82ff01ca))) (q (q (w 0x17b6028826a8b0b 0x184613285f3856e 0x18a602c803f0101 0x177a104c20904f9) (w 0x3b40b2427d8566 0x18b60ec81f68c57 0x31c2f2816b0a81 0x6402e80848c5f)) (q (w 0x13de03184f68c63 0x1402319c05f02c5 0x21c31480850086 0x304317853a8a03) (w 0x444243462f818e 0x3d231ac19303a2 0x17b42a1463785f2 0x17430745ed84ca))))) (q (q (q (q (w 0x21400881028c1f 0x18e622784390032 0x117231dc1db0a25 0x18f609a83470942) (w 0xd1a31fc1190452 0x8a4320c45109ca 0x7408146438232 0x4d40fe811f0c8b)) (q (w 0x13bc2768465092e 0x46417d822f068e 0x119608c864085f7 0x191e09a840508b5) (w 0x12aa324c00b0605 0x582228c25108a2 0xbf4181837701f2 0x141426b850f08f2))) (q (q (w 0x192e08c83468957 0x19360fe840b0931 0x5c40a8464f8016 0x9942f9854a82a3) (w 0x178427785010be7 0x14060d98343068e 0x16541d8835307b5 0x3f40b246518b22)) (q (w 0x194e21c8479010a 0xc0c32ac00b010d 0x18c1ff80e5003a 0xeb41c1465780b2) (w 0x168432cc265078a 0xd4c27c859a8cb7 0x16841d683db069e 0x183e30784a287b7)))) (q (q (q (w 0x5c42ca862d0aa1 0x7ce0e981b103e6 0x18b6090811f02bd 0x4d40fe849708c5) (w 0x145e28b804a88c7 0xec62de83b10a11 0x18de08186370601 0x19762a982db0b41)) (q (w 0xeca328c6510b25 0x4c18a465f82d6 0x154c31d85a08027 0x18ee328865f0b3e) (w 0x496092811f0625 0x4f41ff80630ca5 0x198609a864708ba 0x144c1f083530b75))) (q (q (w 0xf6e1ed859e8cc7 0xee417f84d90a15 0x19961c3839105f2 0x1992303c1710c0d) (w 0x864189864b01f2 0x137409282c506a2 0xe441c383b90a06 0x8ec11f83108627)) (q (w 0x123c24d823b8626 0x4d422e845b0942 0xee428184dd024a 0x123e1c3839105f2) (w 0x100407281fb0601 0x128e16284c30946 0x128a333c64b0955 0x57c0b0806306ee))))))) (q (q (q (q (q (q (w 0x4d4090811f0a22 0x11e416284c508c2 0x118628284d70a1e 0x1284329864b0cad) (w 0x4d4323845d027a 0x195e10c84a38872 0x1264277864b0b09 0xc02334c0e50816)) (q (w 0x19a417dc2ff05f6 0x57c0b0806306ee 0x11e4090811f0a22 0x141426b850f089e) (w 0x195c1c383950772 0x135c28784610432 0xe1c1ca83b90a0a 0x193c277866688c3))) (q (q (w 0x3fc07280870816 0x143c23c85110872 0x584031837705f6 0x128c090811f02be) (w 0x113c26b8461042e 0xee4287850508f2 0xe1c247863b072a 0x7432a44618572)) (q (w 0x123c10c864c891f 0xb1410b864c8947 0x123c20584c90946 0xc0c1bb865300b2) (w 0x10e431c84d705fe 0xe541dc850f0a0a 0x46408986650c76 0x118615c838708c2)))) (q (q (q (w 0x21c04280350815 0x7f2251c0ff01ca 0x128c18184c9891e 0x1904252821d092a) (w 0x190632d859e8a23 0x195609286070ca1 0x154200845f026a 0x3940438085006a)) (q (w 0x6c42a4465781fe 0x5c40fa81b18366 0x2bc18b81bf0ca2 0xfc016820706a2) (w 0x1064241849b006e 0x4d422e845b07fe 0x6cc0a840af8256 0x2bc09286510ada))) (q (q (w 0x21401e801d01fa 0x18da057c6310102 0xffc222801d03f6 0x195409a845d08b6) (w 0x195c057805500ae 0x135c26e86310a22 0x140c21c844f0882 0xe1c1dc850f0a0a)) (q (w 0x5460d9814e815f 0x19440fdc1710ada 0x120a24dc3910907 0x2bc08c81130cca) (w 0xbea057c6410936 0x135c042837701fe 0x141421c844f0ca6 0xe5402f83b90a1e))))) (q (q (q (q (w 0x118415d82c1015e 0xae41748387051e 0x2be1fb83f107d6 0x8ea008c0110025) (w 0x10ac25084a90986 0x440368429085a 0x13740428087006a 0xee428785030872)) (q (w 0xe1c31d839105f2 0xbc019423b8572 0x13141ff8407000e 0x198c1d842fb8982) (w 0xcc04f8425037e 0x114c0178313027a 0x145c20d84e909ea 0x141c09882b90802))) (q (q (w 0xbec1628295052e 0xe541dc850f0846 0x13ba04fc12d070e 0xcc1a3802f083e) (w 0x39400580070606 0xbec1628219013e 0x143c211812d0262 0xe541dc850509ae)) (q (w 0x6fc331402f870e 0x1004274864b0956 0xcc32783b1000e 0x85c11f824109f2) (w 0x1540318059005e 0x108c26e8085010e 0xee428785030872 0xe1c0a0823b072a)))) (q (q (q (w 0x183a017c01f0572 0xcc00385170046 0x21404380ad00ae 0x143c21c84230c62) (w 0x504320849b0772 0xbc00f82b9070e 0x8e21c850e800f 0x17c04fc3b9010a)) (q (w 0xaec1608007072a 0xb9c057801f005e 0xfdc1c3828f05d2 0xf7a003c3eb07e2) (w 0xf140ed83ad05b6 0x167c2a985a10b12 0x2e40f9862e805f 0x195c0098084815b))) (q (q (w 0xbfc08980ff01f2 0x133c09282ed0c7e 0x143421c84d709ba 0xee428785050a06) (w 0xa3c31d839105f2 0x4ac01780ad070e 0xecc16d85948027 0xd427f40af8cbe)) (q (w 0x3fc04280870022 0x18fc17e82ff091e 0x1374267812505da 0x140c286843909ae) (w 0xbe41dc850f0a0a 0xa3c00980af0722 0x4ac01780ad070e 0x39400583008027)))))) (q (q (q (q (q (w 0x21c008803509fe 0x10e426b84dd010a 0xee428785050a06 0xe1c31d839105f2) (w 0xd441038310827b 0x1b421684a9093e 0xbb40088035049a 0x13742678085010e)) (q (w 0x143c281850d0872 0x2bc1c882f90772 0x4c00f812d027a 0x4ac147802f015a) (w 0x184429d4013870e 0x17cc2e0406d8aae 0x6c40fb806d03b2 0x17942fe85a080db))) (q (q (w 0x31c05c806d0b3e 0xbfa056c12b00db 0x18b407f83770c7e 0x10e423c80850ca6) (w 0x4f61a983dc815f 0x7f20edc2db0aad 0x8a432541f3844e 0x12640f983030477)) (q (w 0x906200840b09d2 0x135c14ac01d01fe 0xe1c1ca83b90a0a 0xb060d981548577) (w 0xb04173c3f10ad9 0xfac28184dd07b6 0x21c01e83f707e2 0xe541dc850f0872)))) (q (q (q (w 0x1702174c387051e 0xb6c2a641db83b6 0xfac174856f05f7 0x2bc02c80630576) (w 0x141426b83eb015a 0xfc41ca83b90a1e 0xaee147838707ee 0x16f4197820b0639)) (q (w 0x144c0ec854c85d3 0xcbc1a983608623 0x140417c82fc8627 0xf6c17383110762) (w 0x135c1f583f107ee 0x15428184dd0a0a 0x16404380630c9e 0xee42878439010a))) (q (q (w 0xc761478387072a 0x874229819708f5 0x128c1b983750802 0xc0c25582fd01ca) (w 0xc7432e81db0a02 0x21c03180590c9e 0x4b4126824f010a 0xbb415d801f0262)) (q (w 0x10e426b84cf015a 0xee428785050a1a 0xe1c1478013072a 0x4e1f583f107ee) (w 0x20404380570529 0x44c12040ad8c62 0xe1c200845f026a 0x93e07286488483))))) (q (q (q (q (w 0xdcc113845508a1 0x3fc11c82ff0606 0xdc02b80850162 0x93c31882410072) (w 0xe61c3863f015a 0x13bc1fd84a30c89 0xc4c2c840ad89ca 0x181c2b042278b2a)) (q (w 0x2dc02a82270483 0xe40908123024a 0x137426782ed0496 0x143421c844109ae) (w 0xee428785050a06 0x3041c3812b051e 0x89e02b83fe8073 0xc0407f80e5010a))) (q (q (w 0x1174250864b045e 0x132c26b8119026a 0x92e26984390c62 0x4d4042822708b9) (w 0xbfc08980ff01ca 0x18c426584d70496 0x902113c4d30872 0xa5605b824b80aa)) (q (w 0x110411381210246 0x124c0f9422789a6 0xc4e0b881508577 0x39409a82bb08b9) (w 0x18fc17f82fd0226 0xc7631884a28577 0x2dc02b805d0801 0x39418e842f087e)))) (q (q (q (w 0x100218ec4e909de 0x40c02b805d003a 0x10d421f83fd016e 0xc7418084c9085e) (w 0x8ec27684e9092e 0x92c042431d8452 0x10bc21f82948497 0xc7417f80ff0496)) (q (w 0xaec090811f0246 0xa56060822705da 0xb2125c0ff0495 0x73405b82bb8472) (w 0x106c22f8135021a 0x4340e64373890a 0x101c22d8487026a 0x2c411c802d0832))) (q (q (w 0xdcc20080370166 0x18c40428081003a 0x86c10c8250805b 0x26415d80b4806f) (w 0x73403f80a5006e 0x43408b81150206 0x12bc223813501ea 0x121420d843b08be)) (q (w 0x45e02b84010812 0x167c2d085fd0a85 0x21c021816d02e2 0xb402a8117003a) (w 0x92016c6310abe 0xdc04c80a50456 0x10ec23f84af035a 0x1fc02b8401082a)))))))) (q (q (q (q (q (q (q (w 0x40c05b80b5003a 0x42c090811f0246 0x504125802d021e 0x110421e86310abe) (w 0xa5426d8439089e 0x157c060822705da 0xe41c7836d0722 0x157a016c387051e)) (q (w 0x26602a80398482 0x134c21c80a5810a 0xc740558298816b 0x121c0e640ab8c86) (w 0x2dc05881970222 0xbf424881f28163 0x15c02e80ab07f6 0x15e07c80e50162))) (q (q (w 0x139414c80970809 0x15c17f823b0c86 0xee41b5836d06de 0x10e426b843f0a1a) (w 0x294218842f086e 0x2d41768031049a 0x7c0608387051e 0xb6016812d0262)) (q (w 0x214176801f015d 0x143421c84d7099e 0x17c1dc850f0a0a 0x4c060802d072a) (w 0xfdc1f883eb000e 0xc0a003c387051e 0x18f2009c22d0462 0x5c42a9402d8232)))) (q (q (q (w 0xed40b7816900ea 0x123c27e86528063 0x119417f830306ee 0x15e21c86390026) (w 0x176325845909dd 0xbf2025c29d0095 0x304036407586ee 0x55a036c3eb0256)) (q (w 0x17b404bc1710362 0xa4334803b007a 0x9c0cc8033039e 0x11f42408417035e) (w 0x1394277829d0526 0x192c02e8465005a 0x3fc089829b0282 0x9e26b855f01ca))) (q (q (w 0xce2af865f005d 0x25620e809506d1 0x167c2d0813d0b35 0x6fc01e803f012e) (w 0x19a404a80b30076 0xcc05884630052 0xdbc1c8802705fa 0xee41b8836b06da)) (q (w 0x10fc21084cd0a1a 0x10d4219843709ae 0xa3c0428431085e 0x39407f8113070e) (w 0x2da013c55f076a 0xbf201dc1210246 0xec013822d0462 0xee41b683910066))))) (q (q (q (q (w 0x10dc26b843f0a1a 0x1540428431085e 0x3fc1c3828f0072 0x87414f8516804f) (w 0x102c00084270096 0x214043805900c6 0xe541dc850f0872 0xbac013403f851e)) (q (w 0x3fc1c38141007e 0x124c2c2402781ca 0xac016813508ba 0xe44019803b0162) (w 0x10fc28683b906da 0x10c4217843709ae 0xa3c01c8055010a 0xf82015c217070e))) (q (q (w 0x17042dd81db06a6 0x12e32e83da8073 0xe41f0834f09f1 0x17042ab81db03b2) (w 0xf402582c1012b 0x1374042808700be 0xee428785030872 0x3fc013802b072a)) (q (w 0x9e1c3828f0226 0x7c01480f50205 0x1394058802d088a 0xcc08c864b0076) (w 0xee41b6839105fe 0x10fc1fe850d0026 0x10bc21a843709ae 0x17ba014c3870862)))) (q (q (q (w 0xa3c0148081007a 0xb9401380990536 0x4fc32783008053 0x10e4329808106ee) (w 0x6ba015c0130c72 0x17427784250902 0xa4c14881190c96 0xfc02b824f0086)) (q (w 0x10e404380130a0e 0x40c0ad815d023e 0x141426b802b089e 0xe1c1ca83b90a1e) (w 0x193c181402d851e 0x18e420084e90c96 0x21c01580590026 0x12f415040338872))) (q (q (w 0xcc12780430c96 0x504043802d0436 0x141426b80130872 0xe1c14783b90a1e) (w 0x434330402d872a 0xddc0b0812103a2 0x2b4243864b05fe 0x7400f80fd0002)) (q (w 0xac02c805f005a 0x113c31c84d70026 0x143c28284790872 0x9c01483950772) (w 0xb941c3828f00da 0x188a000c00707d6 0xfdc00040078722 0x24081400187e2)))))) (q (q (q (q (q (w 0x600085668013 0x4e2af81fb0ac1 0x15b2013c3fd0209 0xd4c18f40298366) (w 0xfac2b7402b875a 0xa42b685d3005b 0xa6c1f885610067 0xfdc2b0403b87ee)) (q (w 0x4e0ef8012807f 0xce01f83f10065 0x10e1fb83f10b3d 0x156201cc5130071) (w 0xed40b5856d09e2 0x17ca025c55f03a6 0xec202bc56d0622 0x58402a81bf0072))) (q (q (w 0xd1c2c2837702ca 0x12441ca810101be 0x26c051403989ca 0xd1c086811b023a) (w 0x10ec01c80fb0606 0x18a41fd840109ca 0x10e423c8019003a 0x135c287843d089e)) (q (w 0xe1c1ca83b90a0a 0x8fc0fe84f900bb 0x137415c82170436 0x18a41fd84910a06) (w 0xe541dc850f0872 0x1b600e8019070e 0x28a003c0070071 0xc0c1a3811b023a)))) (q (q (q (w 0xa5c0fe800701f6 0x1b410382c50432 0x1274260849109ca 0x15c31483ff07f6) (w 0x113c21e84d709ba 0x141428184790872 0x12c1ca83b90a1e 0x6400e83870572)) (q (w 0x6cc09c81f4800f 0x5c40b5856d0a3a 0x14ea01cc55f03a6 0x15c2f982db056e) (w 0x65c04d404b8ada 0x5940b0807f0142 0xd1c2c2805786ee 0x7408080df004a))) (q (q (w 0x86c10b8395003e 0xd0c2f082e8804b 0x6cc01280fb0606 0x8dc27c805d03b6) (w 0x10f423c82170436 0x140c26e850509ae 0x100421d84e50826 0x18a41fd849103e6)) (q (w 0x143c22780190872 0x741c383950772 0xbf407d8056804b 0xdc114822b0606) (w 0x10ec0f9802504a2 0xfec20084ad0922 0xbb4025862907fe 0x10e421e84d7099e))))) (q (q (q (q (w 0x143c282850d08f2 0x1c01c83950772 0xa3c00e8019003e 0x5ac2a64007870e) (w 0xeb428440198abe 0xb040ed40258762 0x15401e80ef004a 0x113c0428087020a)) (q (w 0xe541dc850f0872 0xa3c01f80070032 0x1e1f883eb070e 0x20401e82c10ad9) (w 0x17c1dc850f0872 0x1c01f8013072a 0x1e1f88387051e 0x4e2af81d30061))) (q (q (w 0xcc01d8001000d 0xee4270850a8003 0xbc32e839507b6 0xbec1884007870e) (w 0xfc41f580068033 0x406080c9051e 0x25400c85f2800f 0xe541dc850309ba)) (q (w 0xe1c14783f10026 0x406080c9018e 0x62b383eb000e 0x158c00083290acd) (w 0x1e105802a8003 0x13e2000c0010ad5 0xcbc0034013873e 0x13e411e8314800f)))) (q (q (q (w 0x3bc1cf82f9064a 0x9623c84e28033 0xae04285c302bd 0xeea017c4030891) (w 0xce1d38031867a 0xacc2e740378002 0x53413540398696 0x52c1dd403b87a6)) (q (w 0xdc2cb800107de 0xf0201bc001067a 0xcf400080370302 0x3c40b240018002) (w 0x115c229840909ee 0x91c1074037873e 0x12e1558270807f 0x174a02bc349079d))) (q (q (w 0xc5202ec1b5056e 0x994134406d8966 0x2561008268810f 0x25e13f84dd0c2d) (w 0xd8a04cc2ab07a9 0xb2c25f409b84b2 0x28e12c82f48143 0x140a052c06504f5)) (q (w 0xb3c1f040ab8962 0x32c04640ad86ae 0x2c6100826c815f 0x2ba059c1b507a9) (w 0x8404740af830e 0x2d60da83d2811f 0x5f405bc33f020d 0xb741f040c1826e))))))) (q (q (q (q (q (q (w 0x103c26d40c986ae 0x39619e85fe81bf 0x1732078c13b0c65 0xccc30440f588f2) (w 0x3ee0c583c081f3 0x1762078c1cb01e1 0xd2418440fd8302 0x4ec1c5814681ff)) (q (w 0x42e132827c820f 0x51a086c04d0bed 0xe041e9410f8356 0x44e09d81468223) (w 0x9c208bc2d305e5 0xca41dc411d8402 0x48e1ca83b8823f 0x84a08fc395023d))) (q (q (w 0x994104412d8402 0x4d628283b88263 0x9a209ec17b094d 0xaac2e7414b8556) (w 0x56e0108090829b 0x59209ac4d70269 0xe241dc415d8b8a 0x65e2e2816282d7)) (q (w 0x9fc25880650742 0x6b615485de8333 0x8e04080230771 0x2c20d7c0ab02c9) (w 0xd9c13c40b184ca 0xd3c15c83e08363 0xab406a82f6839b 0x66c30141cf84b2)))) (q (q (q (w 0xaac088862683a3 0x74e12182f68223 0xd620edc2ab0bcd 0x7ce1ae8363048a) (w 0x7d61a5825706c5 0xc620fdc25f05e9 0xe1c08f4207874a 0x8260c28624823f)) (q (w 0x292105c38d096d 0xe7404b40a58742 0x83e1c68488812f 0x4a0aec3a102b9) (w 0xe341804013864a 0x6da10bc2f901c6 0x6de15b80510b8e 0xe441918135042d))) (q (q (w 0xe2425d816a826b 0xd4008846e8433 0x5240a281210326 0x103c30a81650202) (w 0xe7c09d8479089e 0x4540a2412181de 0x113c20781210202 0x402090c0ef0276)) (q (w 0xc940928129005e 0xbe00980ef073e 0x2c00880350811 0x12c40a4830102ca) (w 0x112c22485f909ae 0xe7c17c813b071a 0x2e077832501c6 0x103c09080030291))))) (q (q (q (q (w 0x8bc0fe40118276 0x136c18082ff000a 0x125c00581030022 0x3bc192838d08ae) (w 0x38c09d802f05f2 0xf0c131837a806b 0x129424a81fc8243 0x4843264125845e)) (q (w 0x8bc08c8035024a 0x4426d830105fe 0x3c0808019071a 0x3bc19283150206) (w 0x522007c2f9073e 0x3bc0b240e781ce 0x49611a83d48243 0x4a6258827f02b9))) (q (q (w 0xe340a480df0601 0x64c0ca816081bf 0xe4c1ce85b882bb 0x20e032808282c3) (w 0x64e1e283af0705 0x5920cac3290afd 0x140a033c067027e 0x19408f813f8252)) (q (w 0x5fc31241fd851a 0x74e0e982f08437 0x164210ec3e30ae9 0x111c0794227874a) (w 0xc8c2c840f38812 0x2ac1dc42298b1e 0x49611981248457 0xbda0a4c0e30291)))) (q (q (q (w 0x1940b1422d81b2 0xc62118c13b0742 0xa341dc42338656 0x8e60778614846f) (w 0x8ee077805f02bd 0x21211ec3350781 0x3bc0fe40bf817e 0x416077810483fb)) (q (w 0x5140e3811b0069 0x17e41cb813b0472 0xbfc22484dd0962 0xbe4071844b09ae) (w 0x406080811b864a 0x9da11fc0db05ed 0x5cc312424180ca 0x19428a80a482e7))) (q (q (w 0x140c13f850f08f2 0x52e132814a8487 0x3bc071838d0201 0x1340464101864a) (w 0x38c1c68144811b 0x90615e8240848b 0x3b622980ed0801 0x40a123c25f06bd)) (q (w 0x4607182f90022 0x84a046c0d10119 0xc00440d184b2 0x4ec06e80e88013) (w 0x34c2f340e981c6 0x5be1d7816e81a7 0x5be0b781d70ac1 0xa60bf802902ad)))))) (q (q (q (q (q (w 0x8ca069c2b101a5 0xf7a0abc3ab06a6 0xc5a109c3af03ae 0x5dc30e423381de) (w 0x3400281028497 0x15a2006c0670816 0x55e2b3856f02ae 0x9360b8817f0a55)) (q (w 0x7ea125c24b0abd 0x3d428741fb81b6 0x93e17c82fe81eb 0x26a128c34f07c1) (w 0x1e40b64263867e 0x18405d802284e3 0x92416f427b8726 0xbfa13ec4f107ba))) (q (q (w 0x94c17942918686 0x1b603680a48527 0xa4a052c0650101 0xce4184429585a2) (w 0x1d40b142978692 0xa66234808080eb 0x177214dc1270c69 0x6fc25a429d831a)) (q (w 0xa8626e800e853f 0xa82070c0e101d1 0xbfc26d84d5089e 0x3a609d82f901c6) (w 0x83a150c18102a1 0xeea0e8c14303a2 0x3fc298420f8676 0xaee067854e8563)))) (q (q (q (w 0x159a160c35506c1 0xc842ad832901fe 0x6560ca85b6858b 0x14940c380210211) (w 0x4260ea81688043 0xf1c10383550449 0xc9412741d58696 0x16f2127c4d9040f)) (q (w 0xcd407f42cb8bfe 0x37606e814485a3 0x85a037c06f0abd 0xe840334145864a) (w 0x48e1c4812280cf 0x44a0bec17d02a1 0xe1c09a41138712 0x39e1c680e6826b))) (q (q (w 0x412041c28d0105 0xe7c11c4105864e 0x8ce1cf8232842f 0x75211cc28b0481) (w 0xe8412141d5865a 0x90e022827a8483 0x3a074c32501d1 0xe3408d400f81c6)) (q (w 0x90e14682428237 0x11aa074c38d01d1 0x175c10b424f849e 0x13741fe800e84f7) (w 0xea40bc83bc85b7 0x59413a823285bb 0x8ce077847309be 0x137c0af82750629))))) (q (q (q (q (w 0xc1a13ac39d08e6 0x9418a42df866e 0xb96208842e804b 0xe8403683770819) (w 0x5fc0a8406d80ca 0x159c191856882a3 0x15bc1a9862082ff 0xbae1dd853485d3)) (q (w 0x38c2fc84d703a1 0x16c221808083a3 0xadc059405b84c2 0xbce15b853c85db) (w 0xf4a17dc05304d5 0x42413841d583aa 0x72413080f28213 0x9fc0cc812904f2))) (q (q (w 0x522079c0650742 0x80c1124149871a 0x3cc00a82388407 0xaf4032827f0252) (w 0x6d40ea82ec802b 0x19422640f3856e 0x724075861483ab 0x1ae035862a8393)) (q (w 0x74425c803d09cd 0x98609d82448473 0xa24138c0f90ad5 0xbf6144856a857b) (w 0xd20c9c2670325 0xf6413a42ff8c0a 0xbe412285f90466 0x8ce077813b064a)))) (q (q (q (w 0xff413a81e308ed 0xbe4077846b0bf2 0xfbc14e857e84eb 0x1682180c57b0c02) (w 0x81a181c5390316 0xf4426f834309ae 0x69c0cf819b006a 0x150c1c680e30466)) (q (w 0x4342cd85890b32 0x67c17f43078316 0xadc1a18523040e 0x4540cd83d307a2) (w 0x14ac1c681010466 0xc1c299860d0562 0xe3c1bf837d0606 0x91208ac3bb0752))) (q (q (w 0xc9413a854b0346 0x16542db810d0276 0x77c1f7818f0596 0xc0407b82d1022a) (w 0x17fc1dd837f0752 0xa2414585d9067a 0x3de17e82bd0282 0x4360c581850b05)) (q (w 0x17fc08ac3ef0b0d 0x8242ec833d021a 0x14b41f78538821b 0x176419e81810bfe) (w 0x3dc17e810d0a52 0x99c13440f78516 0x3bc094410d854e 0x3bc17280808347))))))))) (q (q (q (q (q (q (q (q (w 0xa6a119c0650276 0x44c1188165034e 0x10c421785f90962 0xe4c032813b0102) (w 0x1240074113808a 0x17e41fe84e10292 0x9d609d847308ea 0x37c23583fd0019)) (q (w 0x19c1ff804901ce 0xc9417c827500d6 0x36077813b01c6 0x126077813f0771) (w 0x90c162829702fd 0xe24292854d0a7a 0x31c089413f80ba 0x3bc0d7816a8227))) (q (q (w 0x14f214dc13b064e 0x2a402e83d70226 0x2da089c13f0a4a 0x12209fc187026e) (w 0x1a409f855b058a 0xe4c2b4854d057e 0x842ad40498712 0x159c1ad81350043)) (q (w 0x176c2e783e103f2 0x15a415382d7021a 0x1240ec80c9044a 0x158401c811300fa) (w 0x157c03c816e8093 0x44e024824b04e6 0x3242af81930449 0x12401c811303b2)))) (q (q (q (w 0xcbc17440498ac2 0x15ac1fb80490227 0x51a024c0f707ae 0x10bc2fc827f0362) (w 0x31c02280810862 0x51a09ac13b00ca 0x9fc13c85c506ce 0x204218842f0bf2)) (q (w 0x3d607a8122828f 0x15aa0c9c0690345 0x8ca024c049005a 0x44a0d1c045018e) (w 0x5542ae41b187ae 0x5560aa85808467 0x140a13cc1b30ab9 0x8a0c9c11f0326))) (q (q (w 0x64c2ad42b1807a 0x15742a6856702fa 0x15a41e282790c3e 0xafc2a641938362) (w 0x75401141938326 0xf405e8387049a 0x1504114858f029e 0xebc2c081550aa2)) (q (w 0xf1430f81b10726 0x9f40eb855e817b 0x174c1538193017a 0x174171827304f2) (w 0x8a05ec04901ee 0x2f42b74023870e 0x9fc0cb40bd87d6 0xee4287850308f2))))) (q (q (q (q (w 0x2f42b041558726 0xa9c11240bd87ee 0xe406482790ba6 0xfac024856f03b2) (w 0x15ac1fb8561017a 0x89413383828093 0x64e0728048817b 0x4d629f81350a4d)) (q (w 0x51c040837106c9 0x65e0c585d8828f 0x113c20780090291 0x38c074820709b6) (w 0x3bc09d838d064a 0x49c01b80148013 0x12c4094819901ce 0x204218842f0bf2))) (q (q (w 0x69c0cf806500b6 0x149c09a8045018e 0x15fc238853f0af2 0x5609d83a104e6) (w 0x114c323801b0801 0x1ac0e48119038e 0x2430a810300ce 0x46c080832504ea)) (q (w 0x38c09d83a101de 0xcb41d282ea8037 0x148c298801b0a66 0xde0ef83b70a72) (w 0x1384081801d001d 0x11d408d80e3064a 0x68c0b2854b0a8a 0x19409d83a101de)))) (q (q (q (w 0x31c14c8148803b 0x16cc2a3805b808a 0xdc032801d01f2 0x15a200ac13b002a) (w 0xd0c2ad85670012 0x5415b80f30166 0x761d48030802b 0x5401883a90abd)) (q (w 0xde1d48226802b 0x157416881970029 0x560c9804901ee 0x19e2bf83ef0ae5) (w 0x1ae2db83ef0b31 0x2ce2cd83ef0b79 0x39e2c483ef0b29 0x103c10b81e10489))) (q (q (w 0x11da074c13b08f2 0x13ec250800b0c96 0xbc117835109e6 0x138c0a280130032) (w 0x4ec2d080e909b6 0x2419280e301de 0xadc02685c88017 0x2c1f7801b0a86)) (q (w 0x39c1e580090686 0x1aa005c049027a 0x3e4059800b05a2 0x64c00a80670092) (w 0x5640c785d88017 0x2e00580150092 0x2c073801d0091 0x160a005c0150326)))))) (q (q (q (q (q (w 0x64c00a800b022a 0x5615b80b48017 0x15ba00cc1890bb9 0xfbc2b0401b8326) (w 0x12400580190036 0x5941ba80248017 0x39429c401b881a 0x9a017c209004b)) (q (w 0x214015843503c6 0x1b41bc801a804f 0x148412e8215040a 0x16840138017003e) (w 0xe842ec833d0302 0x16da00dc0ef00ca 0x6c190832501fe 0x152c063804901ee))) (q (q (w 0x16f200dc00b036e 0x6e024801b01f2 0x12400d801d0b29 0x2c01780e50afe) (w 0xa842b0401b8092 0x2c024801b07de 0x2e00580490306 0x174c0f681db0ac9)) (q (w 0x6c15585648037 0xf4c0f685e68037 0x156200ec2ab06fa 0x33c29c854b0486) (w 0x13440ed80d901aa 0x16fc2c385b1032a 0x342af401b8036 0x15a430e851b0a32)))) (q (q (q (w 0x157429e855b0ace 0x15bc0d8805d02c2 0x5342b2400d8036 0x3640ed401b8692) (w 0x3400d856e804f 0x77c00583cb07f2 0x9bc0fc820a801b 0x159200dc3810686)) (q (w 0xa441e7402b8016 0x8e4122838106ee 0xbe07184d70556 0x66c04c801b07a5) (w 0xaac0e8803d005e 0xe04134401b89ae 0x1414207801a805f 0x159c29282370a1e))) (q (q (w 0xe64268801b858a 0x15742ad856b004e 0xd7a006c00d0056 0x12612982930492) (w 0x1494033c2430a99 0x124067806b8a7a 0xa5403540498712 0x15741c4804903de)) (q (w 0xc8418682030ad6 0x2641e783c70612 0xbb42b282ab004e 0x2e005800d0692) (w 0x6a006c2c909d5 0xe4c2ad81b901a6 0x1574015800b09a2 0xfb42b0401b8ad6))))) (q (q (q (q (w 0x174c2b5856f0093 0xac155800b0036 0x15c1c080948017 0xac155800b0037) (w 0xb0c0e581548017 0x544292405780d2 0x189c05c82b080d7 0xa3403282ab0bce)) (q (w 0xe1c194806b0abe 0x17ac1c0859d0bea 0x159c15583130ab6 0x1ae2b5802b0016) (w 0x1b615584c70179 0x122c26d84b100e9 0x1a40e181e5091a 0x14842ac83870266))) (q (q (w 0x1b42d085b7032a 0x7e411a819b0686 0x35c066837f0702 0x12c08885c90172) (w 0xaac02781db0baa 0x1242ad85250726 0x1d6035802b0016 0x8d403681730b29)) (q (w 0x12c2e4837f0702 0x1494155804f0baa 0x14b40b985888097 0x2c03a804b07da) (w 0x8a025c06b0056 0xb142b3853d018a 0x6dc0a9803d0ac2 0x564032807d0322)))) (q (q (q (w 0x1b2011c28d0726 0x157c01c83c5075e 0x12c024856f0046 0x15ac035800b0056) (w 0x2e01582ab0036 0x179a00dc1d90191 0x4ec2af4023819e 0x5fc1d780450432)) (q (w 0x2f42ae853d0336 0x5f402e85d30362 0x149415583c50072 0x11429e404b804e) (w 0x7dc0cd81b50432 0x8c42a681bf019e 0x143c23c80570276 0x15e1c9828d02d6))) (q (q (w 0x1ae09b8175016d 0x8940e7826705f5 0x157c02b832103ea 0x4dc155855d00d6) (w 0x12c2b78567070e 0xe4c0138525051a 0x14f40bf80668097 0xe1c02e81b10036)) (q (w 0xb040bf401b8ace 0x6c2b780570642 0x1ac025855f04a6 0x14941c3817d0aba) (w 0x9c00581370ace 0x89200dc56b0056 0xaac2b78039001a 0x131c2b7400d8092))))))) (q (q (q (q (q (q (w 0x15ac00680490556 0x2c14b802b0036 0x3602780288017 0x90404b81bf04a1) (w 0xbba00dc0650a06 0x162c118402984aa 0x80419d830a8073 0x74044818e8093)) (q (w 0xea4313803b0bce 0x1764155837d06fe 0x76005802b0062 0x189c2f380a700a5) (w 0xeec1be837f07a6 0x7414e83410306 0x2e005802b0556 0x6c13f82b904ed))) (q (q (w 0x4200dc0650a06 0x732008c44f01de 0x31c052401d837e 0xbe01783d28057) (w 0x15ca01dc14f0ab9 0x5e41e0404b8576 0x15e07580ec809f 0x13aa02ec39b01e1)) (q (w 0x84a033c2c7054a 0x2c2b1406b8592 0x189a03ac06700db 0x892042c26500a6) (w 0x6d406a812503a6 0x158c0a580850556 0x1d600580750626 0x1d2042c01f017d)))) (q (q (q (w 0x2ac30a4027804e 0x19c157822480eb 0x1da044c0d90c36 0x89430d8281019e) (w 0x42c0338089004e 0x2260d480dc80cf 0x15b201cc13b0071 0xf942b2856100ce)) (q (w 0x1572033c3eb07da 0x361c28389001a 0x184a04ac3e90ac1 0x77204bc1c504f6) (w 0x5ec0b4816d00de 0xd2037c55f0752 0x11d4097819d09c2 0x38c10b8101012e))) (q (q (w 0xe342ec818d0ab6 0x15842b7806f038a 0x1be07282090aba 0x15ac03782710ad1) (w 0x25e1f4856e80df 0xd242b6820f0746 0x1bc2b383350612 0x1be292856b0ac2)) (q (w 0x2661e282650705 0x1582052c3c90179 0xfcc2b640a787e6 0x1bc2b080ab8016) (w 0x2d61f6856e8167 0x26405a40b7875a 0x2d61f9856d016e 0x182a05bc5630ac2))))) (q (q (q (q (w 0xb6411240bd8642 0x2cc05b40bf85aa 0x844142406f80de 0x62c1d383bf0122) (w 0x5fa048c2650196 0x182a059c30f017a 0x61c0ad40b7866e 0x2dc2b380110ab6)) (q (w 0xee4287850309ba 0x15ac05980cb073e 0xe24292806f0122 0x158c03880910ad6) (w 0x1c62a6806f0a4a 0xf4048c10f0a79 0x1bc0c380af011a 0x4ec008855b0a4a))) (q (q (w 0x143c207800b0ada 0x2cc1dc850309ba 0x134048408d873e 0x4ac0fb404d807a) (w 0x5c10b8105037e 0x6f4057808b0ab6 0x11e403780cb0282 0x143c207804d089e)) (q (w 0x15b41cf80b30772 0x47200bc5250276 0xfc42b2408b855a 0x13400b808b0123) (w 0x143c207808d0ace 0x2c059856d0772 0x14942a6813b073e 0x22e005856c802f)))) (q (q (q (w 0x149400b81970ad5 0x62c11e401780de 0xe241c6856b0ace 0x5c046c06f0a4a) (w 0x3bc049855a802f 0x11e42078165009a 0x2c1dc856d0a1e 0x4ec1cf833d0ad6)) (q (w 0x1c400b8055011a 0x1bc292854d0196 0x3bc0d740938642 0x15ac2ad80af8772) (w 0xc84049818b030e 0x154046813b073e 0x1bc2928071002e 0x156c05980ae8127))) (q (q (w 0x14940c581870ad6 0x82057c39f00de 0x143c23c816501de 0xe7c03780b30772) (w 0x8407d856a8043 0x23400b80550126 0x1c403785250276 0x14940cb806e802f)) (q (w 0x134047855a8043 0x2bc0b2856d01de 0x158c03d80690016 0x2a409d81590a4a) (w 0xee4287840f08f2 0x1a61cf83890166 0x44038c13f0ab5 0x1bc29280b10ace)))))) (q (q (q (q (q (w 0x15b402680b30712 0x103c09d83ad0132 0xee428184dd0a1e 0x1a41cf83890166) (w 0x85c03840118a4a 0x1494008856f0396 0xee4287847900de 0x5c1cf83890166)) (q (w 0x15ba008c0210ad6 0x2c2b1865900ce 0x1361f2856c802f 0xb340514067802e) (w 0x244037852501b2 0x5c2b680670ade 0x1ee154861880d3 0x28c16782c9044a))) (q (q (w 0x23e1f2856e811b 0xa242b280d9011a 0x5c2b680690ac6 0x46008806f0a4a) (w 0x4600880210ad5 0x2c2b6824b011d 0x1bc0bb80730ac6 0x842b585250abe)) (q (w 0x86c2ae40118022 0x15740d9803a802f 0x149400880168043 0x364046401180de) (w 0x88c11080a4802f 0x119c16d846a80d3 0x1440dd40738276 0xee2ae803b02a6)))) (q (q (q (w 0x14615482a30449 0x8fa049c2ad04d1 0x2c2e0409984be 0xa2c01540a587ea) (w 0x2a61f885c08057 0x50a057c2650359 0x15a058c0450356 0x22402080470342)) (q (w 0x103c0b285e90c26 0x10609d838508f2 0xc202bc33b0259 0x4e4123408986fe) (w 0x7640eb80768167 0x44003856880ef 0x1dc2e88564817b 0x99405e807d051e))) (q (q (w 0x1574060855a80ef 0x8ac02f85cb0476 0x2dc02fc56902fe 0x15b41c28395000e) (w 0x44c02f40078cb2 0x2c2b68385016e 0xe541eb80070ac6 0x2fc15a826a800f)) (q (w 0x1540d582830a7a 0x58c309856d007a 0x103c13286590bd2 0x143c2b180e308f2) (w 0xcc41dc80f50ab6 0xeac174813b0642 0x342b481570aba 0x1c29280110436))))) (q (q (q (q (w 0x7642a681bf07ae 0x1e0eb855f072a 0xa342b280170a49 0x1c03b85630512) (w 0x2d40558562800f 0xcdc184400d8ac2 0xfbc05240178692 0xa6154802880ab)) (q (w 0x3a02fc3c900d5 0xe7c14d400f8276 0x19416e858e80d7 0xe2c0d5828680ef) (w 0x1400180de814b 0x46c309810300e6 0x38c17c813b01de 0x16005857c8007))) (q (q (w 0x3a039c34d04c5 0x11cc2fc8149008e 0x3e23a84e107fa 0xd7c1b083050699) (w 0x1d603a8122808f 0x191a055c0fd0ab9 0x3c2db40b5803e 0x194077860b02ca)) (q (w 0x16a42de857f0276 0x2c2da40bd8b2a 0xf9c2dd40bf87ce 0xf42a385f70183) (w 0x2fc0a4805b001e 0x3e423985f90092 0x19409d803106fe 0x151c00a80c0817f)))) (q (q (q (w 0x306032813b00b6 0x4ec05fc0bf0241 0x3e42c785b300ee 0x3160188049071e) (w 0xe3c09d8065017d 0x2c2c940bf8062 0xe3c05e80bf07ce 0xcf407c85ff0062)) (q (w 0x2ac00c85d902f2 0x2fc0608036817f 0xe3c05e837d018a 0x5e407c85ff0062) (w 0x2ac19e80190bb2 0x161f38004806f 0x17fc1c780bd006e 0xcf42ec817901f2))) (q (q (w 0xde05580190062 0x1854095829f0005 0x3bc0808325001e 0x59c2d3838d0276) (w 0x12401b85a50aea 0xc42ff838f017a 0x6419e81df01f2 0xde05585d902f2)) (q (w 0x4640e4815d0169 0x46c00780030206 0x38c19280090202 0x2d6077813b072e) (w 0xda05fc1e703e5 0xe3405a40378066 0xeec1d385a68183 0x2d42b740c781f2)))))))) (q (q (q (q (q (q (w 0x31c0ef838d01ca 0x31e145833d043a 0xcf41f180490b49 0x31c1f181668193) (w 0xcf400c85d90192 0x2ac0ef80370516 0x66c05f81f6806f 0x40400183430256)) (q (w 0x14cc18183250012 0x149c0ef80f90bfe 0x13c29585d90032 0x14c2027c38d067a) (w 0x65c01b80bf8092 0x2ac0cb8037009e 0x13e02780be806f 0x17fc1f1838f0179))) (q (q (w 0xcf400c80f90062 0x65c055804f02b2 0x17fc0bc8594817f 0x2fe05f833d0bb2) (w 0x15a2064c2dd0abd 0xe2c2ad8567016a 0xaac01f856d00ae 0x28c12c82f701f2)) (q (w 0xcf41f1801903be 0x3c02485aa807f 0x15dc09d80ef02ca 0x3e42d6400f80ca) (w 0xe6c01985a3001e 0x64064803f001f 0x65c0558037009e 0x19402d4037817e)))) (q (q (q (w 0x2406385a70a8e 0xfe019813b001e 0x77c01f800b02cd 0xa2c062403f8066) (w 0xfc2d585a5009f 0xe3c2ff80bd0bb2 0xcf416e803301f2 0x56018837d002a)) (q (w 0x542bb80050439 0xf441e983430556 0x7b41be838f017a 0x176407c80310bfe) (w 0x5c16e8033067a 0xd0c12780b0800b 0x38c06a809b0a82 0x3e007858c802b))) (q (q (w 0x14fc2a080b50a8d 0xf9c00740178a8a 0x5e00b80d5007f 0x2f40ef838b0356) (w 0x3e4018838f0bfe 0xcf42ec817907c6 0x16ec060859280af 0x3a02dc57d0b6a)) (q (w 0x1742aa83e7019e 0x2d412284670962 0x17609d838b03be 0x11cc2a285f90149) (w 0x3bc007816501aa 0x169403b85b3009e 0x17fc05e813b00ba 0xf8c07c8031071e))))) (q (q (q (q (w 0x15c19e85d902f2 0x164400a803e809f 0x2f40f8804f0b1e 0x3e4018838f0bfe) (w 0xcf42ec817907c6 0x77c00b40158716 0xc41c785ff017a 0xcf41f1838b01f2)) (q (w 0x3a00bc5d902f2 0x72c21b804b0056 0x114052803908da 0x15c42ba813b002e) (w 0x16c1c58057002a 0xf8c0bc838f017a 0x176407c80310bfe 0xdc0ef80050092))) (q (q (w 0xa002c019067a 0x14c40048325079a 0xe2c07c85330092 0x5e429580250a4e) (w 0x65c00280190bb2 0xc00585368007 0x14ba001c197000a 0x1419e800307c6)) (q (w 0x40a001c0ab032e 0x103c07085e900fe 0x1640318479089e 0x1d4035850f038e) (w 0x16077839502d6 0x3e1ca80e30081 0x5606a82ad05e1 0x157200bc2a90bc5)))) (q (q (q (w 0x2b4112402582e2 0x15b2015c1d700be 0x9e0158027011e 0x13aa015c13700e5) (w 0x36403c4031858e 0xde154807b0046 0x36417085f100a5 0xaa403d80170046)) (q (w 0x2bc01b81cf0052 0x5e013821f0442 0x5c1f583e50b5d 0x5c430e80a88047) (w 0x157401180170aca 0x862ae81710042 0x5e00b802d0ac9 0xc6a000c0010ab9))) (q (q (w 0x41a011c355041a 0x9b2013c08108d2 0x6142ae40298702 0xe60a9855c806f) (w 0x89201fc14100a5 0x9940d680a10062 0xbd40f680388063 0xc4155804c8083)) (q (w 0x4c4019856f0ad6 0xd2018c03100a2 0x12c426e86150382 0x24130834508ce) (w 0x9a004c39f01de 0xc2b5402780ca 0x126018806c806b 0x44c008c0110ad1)))))) (q (q (q (q (q (w 0x13612480508097 0x7ac02085e706be 0xf401c82330322 0x56404f80830172) (w 0x9641d0806500fa 0x26201cc28d076e 0xf605981fb009a 0x147c01e81910075)) (q (w 0x10e40078039003e 0xd34194811f0a1e 0xa3405b81ff0ace 0x5642ad83b7070a) (w 0x158c03283cb00fa 0x15840728096801f 0x3c2b5801f8006 0xe60678116801f))) (q (q (w 0x157c00780b70055 0x8b403c852502de 0x77c0ff80310072 0x11a007c0490ada) (w 0x2b41ab82f503d2 0x7fc0078051059e 0x15aa007c2590092 0x3c2b7800307ca)) (q (w 0x254007c0490ada 0x36006856a8057 0x22a007c00f01ca 0x158c007856f0056) (w 0x1964016400f8062 0x15b400785650ac6 0xae007856507e2 0x158c01580330ad5)))) (q (q (q (w 0x15ac00582e68057 0xac00785650006 0xac0058042805b 0xee016800f0aca) (w 0xec2b580e500a9 0x3c2b2802d0ac2 0xfac2b5400f8056 0x1b4019800c8057)) (q (w 0x64015400d8ada 0x15b400680490aca 0x1400b855e8033 0x15a4005828f0002) (w 0xb7c001832f0ad6 0xf5c0248565001e 0x42002c3210ab6 0x892002c005065e))) (q (q (w 0x440368023021a 0xfc2fd4011801e 0xb7c005806d0002 0x156c0248565001e) (w 0xba000c07d013a 0x429e82f3036a 0x1b2000c00f0a4a 0x1f400882b3010e)) (q (w 0x3c00c80050002 0x1b2000c00d0ada 0x15b4000856f0cb2 0x1619f855a8003) (w 0x159a005c3310ab5 0xfc4000400d816e 0x1ba00bc5650023 0x3200cc07d00e2))))) (q (q (q (q (w 0xf94025400d8652 0x159a011c07d0002 0x157c18581a50012 0x3c000817b006e) (w 0x65c2b080f90ad2 0xf0400c80230ad6 0x15ac19e80230ad6 0x2c17440098046)) (q (w 0xcc008856a8017 0x4401885648023 0x18405d81468023 0xf942b782d30a9a) (w 0xae40088563051a 0x6ac0048525008a 0x14f4001856b0002 0x96c28f4019839e))) (q (q (w 0x9c05c80c305ea 0xf942b782130abe 0x1140d5856b051a 0xfc29e80290006) (w 0x3c0008019002a 0x442b180090a4a 0x15ac044826c8007 0x3c000803f07e6)) (q (w 0x5600185610012 0x3c00a80890125 0x541f9856a802b 0xe00080030ac2) (w 0xfd42b08035002e 0xe00185650002 0x562b5801f0001 0x2e005801780ce)))) (q (q (q (w 0x5400683230ad2 0x6601080a6801b 0x3c10280d10121 0x6c00a8001000a) (w 0x2c2b480170ade 0x1494146800d0772 0xe4c00083850012 0x1600a80110ac6)) (q (w 0x400280190abd 0x422002c0150006 0x15842b78025075e 0x42af83f307ca) (w 0x4400a80030012 0x147c06d808c8007 0x95c01c854d010a 0x1c0568051044a))) (q (q (w 0x442b1828d00d2 0xfcc2b080090a4a 0xf942b783f10aca 0x143c21c80150002) (w 0xe14146800d0772 0x1942b380050726 0x149400885630006 0x1e00a80010012)) (q (w 0x4c0fe801d02bd 0x1c1d5856901de 0x143c23c83e50ade 0x341dc850309ba) (w 0xe4c0008385051a 0x1942b38005002a 0x149400885630006 0xb70012)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885730 : (runProg 5 (evenMask 217) (s1885730,get4 s1885730 0) p1885730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h64 h81 h100 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u106 := (R u81 (R Z3996 u42 42) 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u120 := (R u81 (R Z4010 u56 56) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885730 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u106 (R u100 Z1752 100) 106),Z3321,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z588 u28 28),(R Z2218 u108 108),Z3604,(R Z588 u28 28)⟩,⟨(R Z1011 u28 28),Z2565,Z3854,(R Z1011 u28 28)⟩,⟨Z1433,(R u121 Z2940 121),Z4034,Z1433⟩⟩,⟨⟨(R u100 Z187 100),(R u101 Z1891 101),Z3395,(R u100 Z187 100)⟩,⟨Z693,(R Z2354 u42 42),Z3661,Z693⟩,⟨(R u21 Z1131 21),Z2647,Z3917,(R u21 Z1131 21)⟩,⟨Z1507,(R u57 Z3015 57),Z4078,Z1507⟩⟩,⟨⟨Z462,(R u37 Z1973 37),Z3467,Z462⟩,⟨Z784,Z2391,Z3752,Z784⟩,⟨Z1288,(R u100 Z2693 100),Z3945,Z1288⟩,⟨Z1554,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4167,Z1554⟩⟩,⟨⟨Z519,(R u57 Z2080 57),Z3548,Z519⟩,⟨Z897,Z2434,Z3789,Z897⟩,⟨(R Z1363 u28 28),(R (R u120 Z2910 120) u128 128),(R u81 Z3988 81),(R Z1363 u28 28)⟩,⟨(R u64 Z1610 64),(R Z3261 u128 128),(R u64 Z1610 64),(R u64 Z1610 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1796 100),Z3325,(R u1 Z43 1)⟩,⟨Z603,Z2229,Z3613,Z603⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3861,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1438,(R u57 Z2950 57),Z4050,Z1438⟩⟩,⟨⟨Z305,(R u37 Z1908 37),Z3424,Z305⟩,⟨Z724,(R u106 Z2366 106),Z3670,Z724⟩,⟨(R u21 Z1144 21),Z2662,Z3923,(R u21 Z1144 21)⟩,⟨Z1518,(R u121 Z3029 121),Z4132,Z1518⟩⟩,⟨⟨Z476,(R u101 Z1998 101),Z3508,Z476⟩,⟨Z796,Z2411,Z3757,Z796⟩,⟨(R Z1312 u28 28),(R u120 Z2790 120),Z3959,(R Z1312 u28 28)⟩,⟨Z1571,(R u121 Z3143 121),Z1571,Z1571⟩⟩,⟨⟨Z531,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3564,Z531⟩,⟨(R Z906 u17 17),(R u64 Z2445 64),Z3813,(R Z906 u17 17)⟩,⟨(R (R Z1389 u83 83) u89 89),(R u57 Z2918 57),(R u81 Z4004 81),(R (R Z1389 u83 83) u89 89)⟩,⟨Z1640,(R u64 Z3268 64),Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u100 Z1854 100),Z3341,(R u1 Z102 1)⟩,⟨(R Z616 u108 108),(R u37 Z2284 37),Z3632,(R Z616 u108 108)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2615,Z3866,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1445,(R u57 Z3001 57),Z4058,Z1445⟩⟩,⟨⟨Z363,(R u37 Z1913 37),Z3433,Z363⟩,⟨Z746,Z2371,Z3716,Z746⟩,⟨Z1194,(R u120 Z2680 120),Z3932,Z1194⟩,⟨Z1538,(R u121 Z3039 121),Z4140,Z1538⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z2034 u36 36) u56 56),Z3517,(R u106 Z504 106)⟩,⟨Z815,Z2417,Z3763,Z815⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z2830 u53 53) u56 56),Z3965,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1577,(R (R Z3206 u122 122) u128 128),Z1577,Z1577⟩⟩,⟨⟨Z545,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3572,Z545⟩,⟨Z956,(R (R Z2484 u108 108) u128 128),Z3818,Z956⟩,⟨Z1421,(R u57 Z2922 57),Z4018,Z1421⟩,⟨Z1649,(R u64 Z3276 64),Z1649,Z1649⟩⟩⟩,⟨⟨⟨Z149,(R u37 Z1875 37),Z3382,Z149⟩,⟨(R Z643 u5 5),Z2299,Z3641,(R Z643 u5 5)⟩,⟨(R u21 Z1080 21),(R (R Z2642 u83 83) u113 113),Z3888,(R u21 Z1080 21)⟩,⟨Z1470,(R u57 Z3011 57),Z4071,Z1470⟩⟩,⟨⟨(R u1 Z415 1),(R u37 Z1962 37),Z3439,(R u1 Z415 1)⟩,⟨Z777,Z2382,Z3735,Z777⟩,⟨(R u120 Z1228 120),(R u120 Z2686 120),Z3939,(R u120 Z1228 120)⟩,⟨(R (R Z1547 u86 86) u93 93),(R Z3076 u28 28),Z4151,(R (R Z1547 u86 86) u93 93)⟩⟩,⟨⟨Z515,(R u120 (R u100 Z2054 100) 120),Z3525,Z515⟩,⟨Z822,Z2425,Z3780,Z822⟩,⟨Z1341,(R (R Z2858 u87 87) u117 117),Z3980,Z1341⟩,⟨Z1589,(R u64 Z3220 64),Z1589,Z1589⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2193,Z3579,(R (R Z560 u67 67) u73 73)⟩,⟨Z990,(R u57 Z2490 57),Z3823,Z990⟩,⟨Z1427,(R u57 Z2928 57),Z4026,Z1427⟩,⟨Z1712,(R u64 (R Z3288 u56 56) 64),Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u106 Z1755 106),Z3322,(R u1 Z37 1)⟩,⟨(R Z589 u28 28),(R Z2219 u108 108),Z3606,(R Z589 u28 28)⟩,⟨(R Z1013 u28 28),Z2567,Z3858,(R Z1013 u28 28)⟩,⟨Z1435,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z4035,Z1435⟩⟩,⟨⟨Z262,(R u101 Z1895 101),Z3399,Z262⟩,⟨Z695,(R u106 Z2356 106),Z3663,Z695⟩,⟨(R u21 Z1132 21),Z2649,Z3918,(R u21 Z1132 21)⟩,⟨Z1512,(R u121 Z3026 121),Z4124,Z1512⟩⟩,⟨⟨Z470,(R u101 Z1986 101),Z3488,Z470⟩,⟨Z788,Z2401,Z3753,Z788⟩,⟨(R Z1309 u28 28),Z2753,Z3946,(R Z1309 u28 28)⟩,⟨Z1559,(R u57 Z3124 57),Z1559,Z1559⟩⟩,⟨⟨Z520,(R u57 Z2083 57),Z3550,Z520⟩,⟨Z898,Z2435,Z3792,Z898⟩,⟨(R Z1364 u28 28),(R (R u120 Z2911 120) u128 128),(R u81 Z3998 81),(R Z1364 u28 28)⟩,⟨(R u64 Z1615 64),(R Z3262 u128 128),(R u64 Z1615 64),(R u64 Z1615 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u100 Z1799 100),Z3327,(R u1 Z44 1)⟩,⟨(R Z613 u108 108),Z2230,Z3614,(R Z613 u108 108)⟩,⟨(R u21 Z1044 21),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3862,(R u21 Z1044 21)⟩,⟨Z1439,(R u57 Z2953 57),Z4055,Z1439⟩⟩,⟨⟨Z309,(R u37 Z1909 37),Z3425,Z309⟩,⟨Z736,(R u106 Z2367 106),Z3689,Z736⟩,⟨Z1182,(R u120 Z2674 120),Z3924,Z1182⟩,⟨Z1519,(R u121 Z3036 121),Z4133,Z1519⟩⟩,⟨⟨(R Z484 u42 42),Z2011,Z3509,(R Z484 u42 42)⟩,⟨Z809,Z2413,Z3759,Z809⟩,⟨(R Z1314 u28 28),(R u120 Z2793 120),Z3960,(R Z1314 u28 28)⟩,⟨Z1572,Z3158,Z1572,Z1572⟩⟩,⟨⟨Z532,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3568,Z532⟩,⟨Z941,(R u64 Z2449 64),Z3814,Z941⟩,⟨(R Z1390 u89 89),(R u57 Z2919 57),(R u81 Z4012 81),(R Z1390 u89 89)⟩,⟨Z1643,(R u64 Z3270 64),Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u100 Z1865 100) u108 108),Z3372,(R u1 Z103 1)⟩,⟨(R Z617 u108 108),(R u37 Z2285 37),Z3633,(R Z617 u108 108)⟩,⟨(R u21 Z1077 21),Z2616,Z3868,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),(R u57 Z3002 57),Z4063,(R u21 Z1449 21)⟩⟩,⟨⟨Z375,(R u101 Z1936 101),Z3434,Z375⟩,⟨Z747,(R u106 Z2372 106),Z3721,Z747⟩,⟨Z1199,(R u100 Z2681 100),Z3933,Z1199⟩,⟨Z1539,(R u121 Z3040 121),Z4141,Z1539⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u120 Z2045 120),Z3521,(R (R Z506 u66 66) u73 73)⟩,⟨Z816,Z2418,Z3764,Z816⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u120 Z2837 120),Z3966,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨Z1578,(R (R Z3207 u122 122) u128 128),Z1578,Z1578⟩⟩,⟨⟨Z548,Z2170,Z3574,Z548⟩,⟨(R Z959 u17 17),(R Z2485 u128 128),Z3820,(R Z959 u17 17)⟩,⟨Z1423,(R u57 Z2923 57),Z4019,Z1423⟩,⟨Z1653,(R u64 Z3277 64),Z1653,Z1653⟩⟩⟩,⟨⟨⟨Z153,(R u37 Z1879 37),Z3385,Z153⟩,⟨(R Z644 u5 5),Z2329,Z3642,(R Z644 u5 5)⟩,⟨(R u21 Z1085 21),(R (R Z2643 u83 83) u113 113),Z3892,(R u21 Z1085 21)⟩,⟨Z1500,(R u57 Z3012 57),Z4072,Z1500⟩⟩,⟨⟨Z429,(R u37 Z1969 37),Z3445,Z429⟩,⟨Z778,Z2386,Z3741,Z778⟩,⟨(R u57 Z1239 57),(R u100 Z2687 100),Z3940,(R u57 Z1239 57)⟩,⟨(R (R Z1550 u86 86) u93 93),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4152,(R (R Z1550 u86 86) u93 93)⟩⟩,⟨⟨Z516,(R u100 Z2055 100),Z3545,Z516⟩,⟨Z823,Z2427,Z3783,Z823⟩,⟨Z1355,(R u120 Z2886 120),(R u81 Z3982 81),Z1355⟩,⟨Z1598,(R Z3258 u128 128),Z1598,Z1598⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2194,Z3593,(R (R Z564 u67 67) u73 73)⟩,⟨Z992,Z2560,Z3824,Z992⟩,⟨Z1430,(R u57 Z2929 57),Z4031,Z1430⟩,⟨Z1731,Z3317,Z1731,Z1731⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1765,Z3323,(R u1 Z39 1)⟩,⟨(R Z590 u28 28),(R Z2220 u108 108),Z3609,(R Z590 u28 28)⟩,⟨(R Z1014 u28 28),Z2579,Z3859,(R Z1014 u28 28)⟩,⟨Z1436,(R u57 Z2947 57),Z4042,Z1436⟩⟩,⟨⟨(R Z270 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3403,(R Z270 u5 5)⟩,⟨Z697,Z2358,Z3665,Z697⟩,⟨(R u21 Z1133 21),Z2651,(R u81 Z3921 81),(R u21 Z1133 21)⟩,⟨Z1513,(R u121 Z3027 121),Z4125,Z1513⟩⟩,⟨⟨Z471,(R u101 Z1987 101),Z3498,Z471⟩,⟨Z789,Z2408,Z3754,Z789⟩,⟨(R Z1310 u28 28),Z2771,Z3953,(R Z1310 u28 28)⟩,⟨Z1560,(R u121 Z3132 121),Z1560,Z1560⟩⟩,⟨⟨Z522,(R u121 (R u106 Z2093 106) 121),Z3551,Z522⟩,⟨Z899,(R u64 Z2438 64),Z3810,Z899⟩,⟨(R Z1365 u28 28),(R u57 Z2914 57),(R u81 Z4000 81),(R Z1365 u28 28)⟩,⟨(R Z1627 u28 28),(R u64 Z3265 64),(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1808,Z3328,(R u1 Z45 1)⟩,⟨(R Z614 u108 108),Z2233,Z3619,(R Z614 u108 108)⟩,⟨(R u21 Z1046 21),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3863,(R u21 Z1046 21)⟩,⟨Z1440,(R u57 Z2955 57),Z4056,Z1440⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1910 37),Z3427,(R Z323 u5 5)⟩,⟨Z742,(R u106 Z2368 106),Z3690,Z742⟩,⟨Z1188,(R u120 Z2678 120),Z3925,Z1188⟩,⟨Z1522,(R u121 Z3037 121),Z4134,Z1522⟩⟩,⟨⟨(R u106 Z498 106),Z2020,Z3512,(R u106 Z498 106)⟩,⟨Z810,Z2414,Z3760,Z810⟩,⟨Z1326,(R (R Z2804 u86 86) u117 117),(R u81 Z3962 81),Z1326⟩,⟨Z1575,(R u64 Z3173 64),Z1575,Z1575⟩⟩,⟨⟨Z538,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3569,Z538⟩,⟨Z944,Z2457,Z3816,Z944⟩,⟨(R (R Z1391 u83 83) u89 89),(R u57 Z2920 57),(R u81 Z4014 81),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1644,(R u64 Z3271 64),Z1644,Z1644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u100 Z1869 100) u108 108),Z3375,(R u1 Z104 1)⟩,⟨Z630,(R u37 Z2290 37),Z3635,Z630⟩,⟨(R u21 Z1078 21),Z2618,Z3875,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),(R u57 Z3003 57),Z4064,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1937 101),Z3436,(R u1 Z408 1)⟩,⟨Z748,(R u106 Z2373 106),Z3722,Z748⟩,⟨(R Z1206 u56 56),(R u120 Z2684 120),Z3937,(R Z1206 u56 56)⟩,⟨Z1542,(R u121 Z3041 121),Z4146,Z1542⟩⟩,⟨⟨Z512,(R u100 Z2048 100),Z3522,Z512⟩,⟨Z819,Z2420,Z3775,Z819⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u120 Z2838 120),Z3974,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1585,(R (R Z3210 u122 122) u128 128),Z1585,Z1585⟩⟩,⟨⟨Z557,Z2179,Z3577,Z557⟩,⟨(R Z962 u17 17),(R (R Z2486 u108 108) u128 128),Z3821,(R Z962 u17 17)⟩,⟨Z1425,(R u57 Z2926 57),Z4024,Z1425⟩,⟨(R Z1654 u128 128),(R u64 Z3280 64),(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩⟩,⟨⟨⟨Z155,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3386,Z155⟩,⟨Z671,Z2333,Z3644,Z671⟩,⟨(R u21 Z1086 21),(R (R Z2644 u83 83) u113 113),Z3897,(R u21 Z1086 21)⟩,⟨Z1501,(R u57 Z3013 57),Z4076,Z1501⟩⟩,⟨⟨Z459,(R u37 Z1970 37),Z3458,Z459⟩,⟨Z781,Z2388,Z3746,Z781⟩,⟨(R u57 Z1248 57),(R u120 (R u100 Z2690 100) 120),(R u81 Z3942 81),(R u57 Z1248 57)⟩,⟨(R (R Z1551 u86 86) u93 93),(R (R (R Z3101 u108 108) u122 122) u128 128),Z4153,(R (R Z1551 u86 86) u93 93)⟩⟩,⟨⟨Z517,(R u120 (R u100 Z2056 100) 120),Z3546,Z517⟩,⟨Z894,Z2428,Z3784,Z894⟩,⟨Z1358,(R (R u120 Z2907 120) u128 128),(R u81 Z3984 81),Z1358⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z3259 u128 128),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨Z565,Z2195,Z3595,Z565⟩,⟨Z995,Z2562,Z3830,Z995⟩,⟨Z1431,(R u121 Z2935 121),Z4032,Z1431⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z3318,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z1787 u33 33) u36 36),Z3324,(R u1 Z40 1)⟩,⟨(R Z591 u28 28),(R Z2221 u108 108),Z3610,(R Z591 u28 28)⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R Z2588 u113 113) u122 122),Z3860,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1437,(R u57 Z2948 57),Z4049,Z1437⟩⟩,⟨⟨(R Z272 u5 5),(R u37 Z1906 37),Z3417,(R Z272 u5 5)⟩,⟨Z709,(R u106 Z2361 106),Z3668,Z709⟩,⟨(R u21 Z1140 21),Z2656,Z3922,(R u21 Z1140 21)⟩,⟨Z1517,(R u121 Z3028 121),Z4126,Z1517⟩⟩,⟨⟨Z473,(R u101 Z1995 101),Z3505,Z473⟩,⟨Z790,Z2409,Z3756,Z790⟩,⟨(R Z1311 u28 28),(R (R Z2777 u53 53) u56 56),Z3954,(R Z1311 u28 28)⟩,⟨Z1566,(R u121 Z3137 121),Z1566,Z1566⟩⟩,⟨⟨Z528,(R u121 (R u106 Z2096 106) 121),Z3563,Z528⟩,⟨Z903,(R u64 Z2443 64),Z3811,Z903⟩,⟨(R Z1366 u28 28),(R u57 Z2917 57),(R u81 Z4002 81),(R Z1366 u28 28)⟩,⟨Z1637,(R u64 Z3267 64),Z1637,Z1637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1817 u67 67) u97 97),Z3339,(R u1 Z92 1)⟩,⟨(R Z615 u108 108),Z2242,Z3620,(R Z615 u108 108)⟩,⟨(R u21 Z1050 21),Z2594,Z3864,(R u21 Z1050 21)⟩,⟨Z1441,Z2999,Z4057,Z1441⟩⟩,⟨⟨(R Z326 u5 5),(R u37 Z1911 37),Z3432,(R Z326 u5 5)⟩,⟨Z745,Z2369,Z3691,Z745⟩,⟨Z1193,(R u120 (R u100 Z2679 100) 120),Z3930,Z1193⟩,⟨Z1526,(R u121 Z3038 121),Z4139,Z1526⟩⟩,⟨⟨(R u106 Z501 106),Z2026,Z3515,(R u106 Z501 106)⟩,⟨Z813,Z2416,Z3762,Z813⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2806,Z3963,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1576,(R (R Z3205 u122 122) u128 128),Z1576,Z1576⟩⟩,⟨⟨Z544,(R (R u106 Z2168 106) u122 122),Z3570,Z544⟩,⟨Z945,(R (R Z2482 u108 108) u128 128),Z3817,Z945⟩,⟨(R (R Z1393 u83 83) u89 89),(R u57 Z2921 57),(R u81 Z4016 81),(R (R Z1393 u83 83) u89 89)⟩,⟨Z1646,(R u64 Z3274 64),Z1646,Z1646⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1873 37),Z3380,Z141⟩,⟨Z634,(R u37 Z2291 37),Z3639,Z634⟩,⟨(R u21 Z1079 21),Z2619,Z3881,(R u21 Z1079 21)⟩,⟨(R u21 Z1461 21),(R u57 Z3010 57),Z4069,(R u21 Z1461 21)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1961 37),Z3437,(R u1 Z411 1)⟩,⟨Z749,(R u106 Z2374 106),Z3733,Z749⟩,⟨(R u120 Z1226 120),(R u120 (R u100 Z2685 100) 120),Z3938,(R u120 Z1226 120)⟩,⟨Z1545,Z3052,Z4147,Z1545⟩⟩,⟨⟨Z513,(R u120 Z2051 120),Z3524,Z513⟩,⟨Z821,Z2424,Z3776,Z821⟩,⟨(R (R Z1340 u82 82) u122 122),(R u120 Z2840 120),Z3979,(R (R Z1340 u82 82) u122 122)⟩,⟨Z1586,Z3211,Z1586,Z1586⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z2192,Z3578,(R (R Z559 u67 67) u73 73)⟩,⟨Z989,(R (R Z2487 u108 108) u128 128),Z3822,Z989⟩,⟨Z1426,(R u57 Z2927 57),Z4025,Z1426⟩,⟨(R Z1656 u128 128),(R u64 Z3283 64),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨Z158,(R u101 Z1889 101),Z3390,Z158⟩,⟨Z688,Z2344,Z3647,Z688⟩,⟨(R u21 Z1130 21),(R Z2645 u83 83),(R u81 Z3899 81),(R u21 Z1130 21)⟩,⟨Z1506,(R u57 Z3014 57),Z4077,Z1506⟩⟩,⟨⟨Z460,(R u37 Z1972 37),Z3460,Z460⟩,⟨Z782,Z2389,Z3750,Z782⟩,⟨(R u57 Z1251 57),(R u120 (R u100 Z2692 100) 120),Z3943,(R u57 Z1251 57)⟩,⟨Z1553,(R (R Z3102 u108 108) u122 122),Z4166,Z1553⟩⟩,⟨⟨Z518,(R u120 Z2057 120),Z3547,Z518⟩,⟨Z896,Z2430,Z3786,Z896⟩,⟨(R Z1362 u28 28),(R (R u120 Z2909 120) u128 128),(R u81 Z3986 81),(R Z1362 u28 28)⟩,⟨Z1606,(R Z3260 u128 128),Z1606,Z1606⟩⟩,⟨⟨Z567,(R Z2217 u108 108),Z3601,Z567⟩,⟨Z1001,Z2563,Z3841,Z1001⟩,⟨Z1432,(R u121 Z2937 121),Z4033,Z1432⟩,⟨(R u106 (R u100 Z1749 100) 106),Z3319,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885730 ok1885730)
