import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2725862 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 106114751783057) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 7674638256168252850312) (lf 106115557187741) (lf 141302345474209) (lf 3440987)) (node (lf 981886983952621714) (lf 15369609413) (lf 1941613) (lf 117657945423896)) (node (lf 1026915284316102788) (lf 14027448519) (lf 1728691) (lf 12080037940))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482805) (lf 123709890928797) (lf 17249067261)) (node (lf 117110136283283) (lf 9298023808194401632412) (lf 128108474179749) (lf 3211631)) (node (lf 88521357615255) (lf 118211393151111) (lf 69826438094895) (lf 123155772080156)) (node (lf 128104447402149) (lf 15101206735) (lf 7986798647) (lf 1597494))) (node (node (lf 10268778631) (lf 8120705079) (lf 69825364418591) (lf 141303956119745)) (node (lf 47832447000599) (lf 140200686117039) (lf 8781695141208057757862) (lf 3416479)) (node (lf 106113677910173) (lf 127557309071496) (lf 16040730801) (lf 139648580960286)) (node (lf 1925307) (lf 121510330671253) (lf 8523849851) (lf 125357211287616))) (node (node (lf 918828892453732493) (lf 12685107355) (lf 140202699514015) (lf 3506487)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 16712016101) (lf 105562780467216)) (node (lf 303139) (lf 14027432133) (lf 1007735) (lf 17046683683)) (node (lf 7449468967) (lf 135804653068439) (lf 139104127525053) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 139652339056726) (lf 1597575) (lf 1597575)) (lf 97318390276241) (lf 1810525) (lf 2105473)) (node (lf 10403111059) (lf 139100906021021) (lf 1153045214564843680) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 16980484325) (lf 10201423896)) (node (lf 56628540153895) (lf 16040714439) (lf 8121131061) (lf 14228553780))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 103366241173668) (lf 139103053717661) (lf 141304358969537)) (node (lf 117108257235077) (lf 35738356211743) (lf 1044961022799544484) (lf 3391859)) (node (lf 53328528793629) (lf 15637995717) (lf 16040911055) (lf 92369580261406)) (node (lf 792726454291169416) (lf 15101206733) (lf 16712130775) (lf 15301640246))) (node (node (lf 10268778629) (lf 4362510377) (lf 123710025162959) (lf 3416479)) (node (lf 87421443301511) (lf 864796144299262110) (lf 66527500755045) (lf 3359103)) (node (lf 123705863954585) (lf 1794253) (lf 15906513073) (lf 12885426211)) (node (lf 7315234853) (lf 990909030104334484) (lf 8523833403) (lf 136352327729216))) (node (node (lf 43432789811215) (lf 16845856923) (lf 9371950412022486253726) (lf 3547567)) (node (lf 87971199090824) (lf 1153027620096835744) (lf 136904835899561) (lf 126453501706256)) (node (lf 1351717) (lf 15906480325) (lf 1007699) (lf 11274838056)) (node (lf 12819243183) (lf 1108003719927611542) (lf 1153060608667254972) (lf 17046683715)))) (node (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 68725987057693) (lf 70927023808609)) (node (lf 14161240211) (lf 106115557073053) (lf 1053968771944571074) (lf 3375461)) (node (lf 103914654638229) (lf 1630279) (lf 16980484269) (lf 139648178307096)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 8523817079) (lf 126455917625396))) (node (node (lf 11208417415) (lf 103366241058964) (lf 9298154428528259072156) (lf 17249050873)) (node (lf 117110136348821) (lf 69823216705591) (lf 61029942616135) (lf 3449251)) (node (lf 53328528777241) (lf 15638077637) (lf 16040714415) (lf 10603749406)) (node (lf 1044931881915957384) (lf 1728595) (lf 2039929) (lf 16643981366))) (node (node (lf 11342585993) (lf 8120606761) (lf 123710025097375) (lf 3522845)) (node (lf 118208171532423) (lf 1581121) (lf 15638257893) (lf 3506559)) (node (lf 123705863938201) (lf 1794243) (lf 1153052362330144944) (lf 14362001443)) (node (lf 15906250925) (lf 103366625961301253300994070) (lf 17114816731) (lf 1736899))) (node (node (lf 96217938927759) (lf 68723570860061) (lf 53332555800609) (lf 3178833)) (node (lf 87421711769747) (lf 680003) (lf 1908905) (lf 10200834072)) (node (lf 125905692598437) (lf 15906480269) (lf 2023651) (lf 123156577386536)) (node (lf 12819226767) (lf 66526426882073) (lf 115457138711704186634616894) (lf 15302557796)))) (node (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 121510733455517) (lf 70926889590849)) (node (lf 99516071190675) (lf 139100905971885) (lf 107598678058756990325784612) (lf 3424615)) (node (lf 8117414157133615890572) (lf 15503909063) (lf 9298226494919463764140) (lf 10469425180)) (node (lf 126455515504774) (lf 1513254010252525584) (lf 8523800679) (lf 138550545711156))) (node (node (lf 84122371432583) (lf 3691421721) (lf 69825498701911) (lf 17249050817)) (node (lf 7822230220957683957892) (lf 69823216607263) (lf 128108608413863) (lf 3187075)) (node (lf 53330676293657) (lf 114362498449544) (lf 16040960209) (lf 123155906297886)) (node (lf 1433773) (lf 14295916691) (lf 17181909238) (lf 13087801408))) (node (node (lf 42333143965709) (lf 8120705049) (lf 140202699612319) (lf 3309867)) (node (lf 84122774184073) (lf 106115557105825) (lf 15638257833) (lf 86871082516496)) (node (lf 123708011454609) (lf 6241787981) (lf 1153051262549885104) (lf 876579)) (node (lf 12684992653) (lf 103367511432038389123694614) (lf 114852675792889672658419772) (lf 15033983072))) (node (node (lf 927837191354310790) (lf 68723570810909) (lf 106390194929471084095471648) (lf 3408215)) (node (lf 837756402579759250) (lf 1728707) (lf 1941739) (lf 105563317338136)) (node (lf 99517413499013) (lf 6375989319) (lf 2056403) (lf 15771959336)) (node (lf 35737416605713) (lf 14967087323) (lf 140204578824415) (lf 16913170556))))) (node (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 12953460911) (lf 14967070875) (lf 9445881521099197104318)) (node (lf 10134659219) (lf 139101174472891) (lf 1153045214564942032) (lf 3318163)) (node (lf 1286173) (lf 15369674949) (lf 68726792429645) (lf 123155503644696)) (node (lf 1026919682362613892) (lf 14966989007) (lf 1126035161941164210) (lf 105565196386356))) (node (node (node (lf 9597689991) (lf 16643981419) (lf 9597689991) (lf 9597689991)) (lf 93091568025196665124454420) (lf 139103322218701) (lf 141304359002337)) (node (lf 99516339658901) (lf 9298010295745849426076) (lf 130307497435301) (lf 3342703)) (node (lf 105014166282391) (lf 127008023044231) (lf 13503516619794991923246) (lf 136349911810076)) (node (lf 97318121824393) (lf 14027448465) (lf 7986667575) (lf 1736758))) (node (node (lf 11342520455) (lf 3691323417) (lf 123710025195735) (lf 17248821441)) (node (lf 47832447049751) (lf 140200686117023) (lf 9076843046387410583718) (lf 3441021)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 17248919785) (lf 11274616867)) (node (lf 128655344124076) (lf 120960574963908) (lf 8389615707) (lf 126456722931776))) (node (node (lf 918828892453707908) (lf 12819325083) (lf 8265145767599913156766) (lf 3522871)) (node (lf 87971199107220) (lf 1153027620231151776) (lf 1908965) (lf 13087408144)) (node (lf 319523) (lf 14832771277) (lf 974931) (lf 98967321215016)) (node (lf 7449600047) (lf 1108007568553951430) (lf 1153060609606910172) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 125359358771296) (lf 1597587) (lf 1597587)) (lf 11879686313) (lf 68725987057755) (lf 70927023841401)) (node (lf 12013723795) (lf 106115557138605) (lf 1153045214430625952) (lf 3490145)) (node (lf 88521223397525) (lf 125907840311429) (lf 15906676941) (lf 15771828248)) (node (lf 56628540203047) (lf 13893165199) (lf 8389566565) (lf 117659824472116))) (node (node (node (lf 10134610055) (lf 139654620758136) (lf 10134610055) (lf 10134610055)) (lf 103366241173652) (lf 139103053652125) (lf 17249067233)) (node (lf 117110136316053) (lf 69823350956087) (lf 1062975421309026468) (lf 3375481)) (node (lf 53328528793625) (lf 13356277897) (lf 16040911023) (lf 98966650126366)) (node (lf 1044931881915957412) (lf 14027432081) (lf 17114783975) (lf 15435874358))) (node (node (lf 11342520453) (lf 4362510361) (lf 140202833862871) (lf 3547567)) (node (lf 118208171548823) (lf 1144019871287689374) (lf 57731273498665) (lf 3383707)) (node (lf 106113677910161) (lf 1695939) (lf 17248886961) (lf 548899)) (node (lf 7315365933) (lf 120960574849172) (lf 17114833147) (lf 138551351017536))) (node (node (lf 87420906365063) (lf 9224227824150620029082) (lf 1843297) (lf 3162443)) (node (lf 1269787) (lf 1597507) (lf 15638241449) (lf 136349106503696)) (node (lf 55528894341157) (lf 13758931085) (lf 679987) (lf 13087604776)) (node (lf 16040468655) (lf 1108007568553853078) (lf 2089087) (lf 17047249022)))) (node (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 12953460905) (lf 123709890978005) (lf 70927023808577)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 1876069) (lf 3391845)) (node (lf 121508719763613) (lf 14430101703) (lf 15906480301) (lf 86871887822876)) (node (lf 95668787273862) (lf 1712209) (lf 8121147495) (lf 12080472116))) (node (node (lf 13355901063) (lf 93696104730988573316399126) (lf 1826911) (lf 141304224751841)) (node (lf 117110136283269) (lf 69823216705567) (lf 108203214782563847118798918) (lf 3473785)) (node (lf 53328528777233) (lf 14027366537) (lf 140203773452463) (lf 13087522846)) (node (lf 1044931881915941000) (lf 6107619411) (lf 113643749955258445950943320) (lf 16912449590))) (node (node (lf 11342651529) (lf 8120606745) (lf 140202833862815) (lf 3490079)) (node (lf 711652314142883974) (lf 96718788228421268288176160) (lf 15638257893) (lf 3539327)) (node (lf 123708011454621) (lf 1925339) (lf 1071986469257216176) (lf 15033172003)) (node (lf 12684992677) (lf 103367511432038939215151126) (lf 17114816699) (lf 14362001475))) (node (node (lf 113810124972175) (lf 68723839311925) (lf 70925010280481) (lf 3211601)) (node (lf 120407194837147) (lf 811075) (lf 16712016041) (lf 92369177608216)) (node (lf 99517145063557) (lf 5436465223) (lf 2023635) (lf 125355600674856)) (node (lf 16040583343) (lf 66526963769369) (lf 115457138711704186097745982) (lf 15436775526)))) (node (node (node (node (lf 11074183301) (lf 138553766936676) (lf 11074183301) (lf 11074183301)) (lf 3691421747) (lf 139103053766813) (lf 70926889394241)) (node (lf 117108257235091) (lf 139100905971869) (lf 107598678076773038304034852) (lf 3457383)) (node (lf 1302559) (lf 14430036103) (lf 1957999) (lf 105563585773596)) (node (lf 1384489) (lf 15101206735) (lf 8523800663) (lf 139650057355316))) (node (node (lf 92918464454791) (lf 8120623157) (lf 53332690001951) (lf 141304224555201)) (node (lf 1237015) (lf 106115691405471) (lf 131407143526567) (lf 3219847)) (node (lf 53330676293649) (lf 1044949476048404616) (lf 16040960177) (lf 125354929586206)) (node (lf 1532077) (lf 14698602707) (lf 16712122600) (lf 14228652096))) (node (node (lf 86321394720901) (lf 8120508441) (lf 140202699579599) (lf 3326251)) (node (lf 88520954929289) (lf 141300197728433) (lf 16712016103) (lf 92368640737296)) (node (lf 7084274890716363292816) (lf 7315529805) (lf 974965) (lf 1925155)) (node (lf 15906349229) (lf 122609976631447) (lf 114852675792889672658288700) (lf 15301640259))) (node (node (lf 6493974569610265067656) (lf 68723570745373) (lf 106390194929471083827036192) (lf 3424599)) (node (lf 981871590655615122) (lf 1859779) (lf 1958123) (lf 10201096216)) (node (lf 125906229502117) (lf 7449731143) (lf 2056371) (lf 136350717116456)) (node (lf 106114751783081) (lf 14832853203) (lf 140203773386943) (lf 17047388286))))) (node (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (lf 11879702673) (lf 14698569883) (lf 9445881518900173848766)) (node (lf 10403094675) (lf 103916399665309) (lf 1013431976714698912) (lf 3375457)) (node (lf 33537319477275) (lf 14295801989) (lf 68726792429613) (lf 125354526933016)) (node (lf 1026919682631049348) (lf 16040730831) (lf 8389599349) (lf 12080144436))) (node (node (node (lf 10134560903) (lf 16644923512) (lf 10134560903) (lf 10134560903)) (lf 103915996995749) (lf 139103053717709) (lf 141304359002305)) (node (lf 117108525703317) (lf 1564735) (lf 1062977070778040516) (lf 3482023)) (node (lf 1318945) (lf 8486466157489704943750) (lf 13503584176538449985582) (lf 139648446742556)) (node (lf 97318121808009) (lf 15101206733) (lf 17114800375) (lf 14362001462))) (node (node (lf 84122371432581) (lf 8120623145) (lf 140202833862875) (lf 9482770506747171569856)) (node (lf 87421443301523) (lf 140200551866527) (lf 9076870068535266164902) (lf 3506557)) (node (lf 88521357598865) (lf 1695949) (lf 17248919761) (lf 12080021539)) (node (lf 1417261) (lf 120960574963860) (lf 8389615675) (lf 12885778496))) (node (node (lf 1171471) (lf 16845889723) (lf 9371954918371161194654) (lf 3178813)) (node (lf 84122707067016) (lf 9445602264933595480224) (lf 15638241449) (lf 123154966773776)) (node (lf 417827) (lf 15906513101) (lf 974899) (lf 11274731560)) (node (lf 7449468943) (lf 999917328870719638) (lf 1153060609606910140) (lf 16912449603)))) (node (node (node (node (lf 106662426886276) (lf 126458870415456) (lf 106662426886276) (lf 106662426886276)) (lf 12953460909) (lf 53332555816989) (lf 70927023841377)) (node (lf 14161207443) (lf 106115557138589) (lf 6913040483) (lf 3514795)) (node (lf 121506840682651) (lf 125908377182341) (lf 15906676909) (lf 136349643374616)) (node (lf 96218610196615) (lf 16040845519) (lf 8389566517) (lf 123157382692916))) (node (node (node (lf 11208351879) (lf 139654889193596) (lf 11208351879) (lf 11208351879)) (lf 99517749035156) (lf 9298167940976811344076) (lf 17249067201)) (node (lf 99516339626117) (lf 69823350956079) (lf 1062977070777794724) (lf 3408249)) (node (lf 53328528793617) (lf 15638077639) (lf 17114718415) (lf 10603642910)) (node (lf 8560081976655523119240) (lf 1843409) (lf 17114783959) (lf 876598))) (node (node (lf 92919001391241) (lf 8120705077) (lf 123710025162911) (lf 3383707)) (node (lf 118207768879239) (lf 1144019871287591070) (lf 66527500754985) (lf 3408255)) (node (lf 123708011454623) (lf 1794255) (lf 17248690353) (lf 1597475)) (node (lf 11879686309) (lf 1761367) (lf 16980599003) (lf 139650862661696))) (node (node (lf 96216999387271) (lf 1548349) (lf 70925010329689) (lf 3195211)) (node (lf 32437673631771) (lf 565315) (lf 2040041) (lf 85772107743256)) (node (lf 99517413531813) (lf 15906611405) (lf 111830139851395718072385586) (lf 14228455464)) (node (lf 12819226791) (lf 66526963769431) (lf 115457138711704186634747998) (lf 14363033686)))) (node (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 11879653521) (lf 139103322218715) (lf 70927023611969)) (node (lf 1220629) (lf 139101174472861) (lf 107598678076773038304280644) (lf 3359079)) (node (lf 6936696433977169445004) (lf 15503843527) (lf 139104127590605) (lf 92369446043676)) (node (lf 126455515512999) (lf 53331750412305) (lf 8121147479) (lf 15772057652))) (node (node (lf 13356032135) (lf 4362526773) (lf 53332690034775) (lf 141304224751809)) (node (lf 6641530511650192507012) (lf 69823216672815) (lf 108203214782563847118798886) (lf 3506553)) (node (lf 53330676293661) (lf 15637979273) (lf 9372022478413690945710) (lf 14228373534)) (node (lf 385059) (lf 14430150867) (lf 140754200477928) (lf 17046683702))) (node (node (lf 6198790635083801870468) (lf 4362412057) (lf 140202699612375) (lf 3522847)) (node (lf 963857191810515078) (lf 106115691421857) (lf 16712016103) (lf 83572547584016)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 1153052362329948336) (lf 15301640227)) (node (lf 11611185293) (lf 103367511405016791359471638) (lf 2072701) (lf 14362894422))) (node (node (lf 96217938911367) (lf 68723839311917) (lf 106390194929471084095537232) (lf 3293521)) (node (lf 120407060603027) (lf 1614019) (lf 893035) (lf 98966247473176)) (node (lf 125906229469349) (lf 7449747535) (lf 2023603) (lf 126455112319016)) (node (lf 8781505959783715618958) (lf 1794139) (lf 115457138711701987074490430) (lf 1925332)))) (node (node (node (node (lf 13221666949) (lf 139653278580836) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 123709890928845) (lf 70926620958785)) (node (lf 99516339626131) (lf 139100905906333) (lf 125909316706469) (lf 3539303)) (node (lf 86441664369572614550798358) (lf 15503777927) (lf 69826438291535) (lf 10469531676)) (node (lf 97318121824421) (lf 1712335) (lf 8523800631) (lf 12885426230))) (node (node (lf 9731907719) (lf 4362526761) (lf 69825498701855) (lf 17249018081)) (node (lf 30238650343447) (lf 140200686117051) (lf 9076870068535266394310) (lf 3375485)) (node (lf 88521357631641) (lf 127556637982856) (lf 17248936169) (lf 126454441230366)) (node (lf 1925293) (lf 14430134419) (lf 17181909224) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 4228358203) (lf 122609976598687) (lf 3522869)) (node (lf 88520954912905) (lf 141300197728417) (lf 136904835915945) (lf 98965710602256)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 1007733) (lf 16643981347)) (node (lf 15906218125) (lf 135804653068487) (lf 114852675792886373586534460) (lf 15435874371))) (node (node (lf 7674638247921714299016) (lf 95507501207548606221221916) (lf 106390194929469984315408416) (lf 3490135)) (node (lf 981886983952629915) (lf 1613893) (lf 1925347) (lf 13087473688)) (node (lf 125906229436549) (lf 7449862223) (lf 1859795) (lf 138549740404776)) (node (lf 97318524493969) (lf 16846135515) (lf 9445881521099734106334) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 106114751766697) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 12013707411) (lf 139100906021045) (lf 1153045214564941984) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 15369543813) (lf 13429788191944845393964) (lf 126454038577176)) (node (lf 1368103) (lf 14966972615) (lf 8121131109) (lf 13087703092))) (node (node (node (lf 11208302727) (lf 17047576702) (lf 11208302727) (lf 11208302727)) (lf 103915996881045) (lf 121510330736797) (lf 17249067257)) (node (lf 99516071190661) (lf 69823350956091) (lf 1062977070778040484) (lf 3359091)) (node (lf 18144022470673) (lf 14027382981) (lf 17114718439) (lf 10603487262)) (node (lf 128104447385737) (lf 1712333) (lf 16712130791) (lf 15033172022))) (node (node (lf 92919001325701) (lf 8120623129) (lf 123710025195679) (lf 3350935)) (node (lf 118207768879251) (lf 140200551768223) (lf 1908841) (lf 3539325)) (node (lf 106113677910169) (lf 1679555) (lf 17248919729) (lf 442403)) (node (lf 4094009381) (lf 117112082825364) (lf 8523833435) (lf 15772155968))) (node (node (lf 25840603766799) (lf 12550824091) (lf 9371954918370892693662) (lf 3522881)) (node (lf 87971199107208) (lf 1153027620231053472) (lf 16712016101) (lf 125353990062096)) (node (lf 811043) (lf 14832738501) (lf 1007715) (lf 105564391079976)) (node (lf 11879702695) (lf 1108007568553951382) (lf 1153060609606779068) (lf 16913031292)))) (node (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 11879686289) (lf 68725987057741) (lf 70927023841345)) (node (lf 12013756563) (lf 139101174472885) (lf 15504023779) (lf 3539297)) (node (lf 121508719730843) (lf 8412670172895966150788) (lf 16980484301) (lf 138548666662936)) (node (lf 127005338443943) (lf 14966972559) (lf 2023543) (lf 125356405981236))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 9298167940976811278492) (lf 141304358772929)) (node (lf 117108525670533) (lf 69823350956063) (lf 1892455) (lf 3424633)) (node (lf 53330676293663) (lf 14027382921) (lf 17114718383) (lf 105563719991326)) (node (lf 1044928033423917192) (lf 1712273) (lf 16577781975) (lf 1925174))) (node (node (lf 10268844169) (lf 3557105689) (lf 140202833862863) (lf 3391773)) (node (lf 118208171532435) (lf 1144019321196232862) (lf 66527500738601) (lf 3441023)) (node (lf 106113677893785) (lf 1925327) (lf 1153052362330144976) (lf 1736739)) (node (lf 12685025453) (lf 103367511432038939215151174) (lf 16980598971) (lf 1736771))) (node (node (lf 113809185431687) (lf 68723839311931) (lf 70925010313305) (lf 3293515)) (node (lf 50029859676187) (lf 581699) (lf 16712016041) (lf 86871619387416)) (node (lf 95119098552453) (lf 14832738445) (lf 2056439) (lf 117659019165736)) (node (lf 16040452263) (lf 53332287348761) (lf 115457138711704186634747966) (lf 15034122336)))) (node (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 12953460881) (lf 139103053766869) (lf 70926889590881)) (node (lf 86321931657363) (lf 103915996946589) (lf 107598678076773038304280612) (lf 3408231)) (node (lf 8117414157133615939732) (lf 13893165191) (lf 139104127590573) (lf 98966515908636)) (node (lf 126455112851590) (lf 53331750395921) (lf 8121147447) (lf 136351522422836))) (node (node (lf 7305658333200028598407) (lf 3691421737) (lf 69825498701915) (lf 17249050849)) (node (lf 7822122132367603810436) (lf 69823216672799) (lf 108203214755541699262988326) (lf 3539321)) (node (lf 53328528744465) (lf 127557309087940) (lf 16040960233) (lf 117658348077086)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 140754200477928) (lf 12885450816))) (node (node (lf 24740957921293) (lf 8120705065) (lf 122610245099679) (lf 3162411)) (node (lf 1253401) (lf 141300197744801) (lf 1908967) (lf 85771570872336)) (node (lf 123708011454617) (lf 5436448837) (lf 1153052362061512880) (lf 15435874339)) (node (lf 15906218149) (lf 103367511432038939215052822) (lf 114852675792889672658419804) (lf 15033172035))) (node (node (lf 927828394321764486) (lf 68723839311901) (lf 106390194929471084095537184) (lf 3359063)) (node (lf 120407194820755) (lf 1630403) (lf 909419) (lf 10200989720)) (node (lf 125905424130181) (lf 5436465167) (lf 2056419) (lf 11275165736)) (node (lf 1450033) (lf 104576584825608357357961242) (lf 141304358887647) (lf 16644735096)))) (node (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 139103322218709) (lf 141304359002361)) (node (lf 117108525670547) (lf 7084401006900703232156) (lf 130307766132901) (lf 3178861)) (node (lf 86441664369572614550765582) (lf 127008023109831) (lf 69826438291503) (lf 14228357148)) (node (lf 92919941079177) (lf 14027448465) (lf 7986798679) (lf 548918))) (node (node (lf 92919001325703) (lf 4362526745) (lf 69825364451415) (lf 17249018049)) (node (lf 47830836387863) (lf 106115691307167) (lf 9076870068535266394278) (lf 3391869)) (node (lf 88521357631633) (lf 127557309087880) (lf 16040927441) (lf 136350046027806)) (node (lf 1532079) (lf 14698569875) (lf 2056315) (lf 123158187999296))) (node (node (lf 112711552966797) (lf 12819341499) (lf 140202699579551) (lf 3408183)) (node (lf 720660063086346376) (lf 869299194305052832) (lf 15638257833) (lf 9664118800)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 958547) (lf 16912449571)) (node (lf 8707709976289488437388) (lf 122609976533143) (lf 141304224522429) (lf 1925187))) (node (node (lf 7674638256168252850316) (lf 106115557187765) (lf 123710025212065) (lf 3539287)) (node (lf 981886983818403986) (lf 14295867589) (lf 2056427) (lf 14228324376)) (node (lf 810742502202318980) (lf 7449731087) (lf 1859763) (lf 139649252048936)) (node (lf 11879702697) (lf 14832853147) (lf 9445881521099734106302) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20be12b82410ec9 0x20c63de83ed0f7d 0x20ce3d283ed0f4d 0x20d63f683ed0fdd) (w 0x2b40bc82970461 0x20de2e085f0815b 0x70a41cc59d056e 0x17c215ec2bd0582)) (q (w 0x1a4a41dc5630ad2 0x158c1e846938d82 0xa3411543d187ae 0x16b422d83e287af) (w 0x20f636586768ac7 0x20fe21e860d1071 0x1a1c420c6c10d7d 0x211623b85d71087))) (q (q (w 0x1f2423c503081e 0x1be1aa806300de 0x21262b985790bf9 0xf4a425c08501f1) (w 0xf122b2c5650ad6 0x178a426c5e30af2 0x16b41f3484f8b96 0x264053800c90a3)) (q (w 0x215636586c890a7 0x176c2f888578d7a 0x21662e0859b0882 0x216e06280c90019) (w 0xf961f2857307d5 0xf1a1f5c4490626 0x217e059885d860a 0x14243c748618af2)))) (q (q (q (w 0xafc0e148638f32 0x51c07342bb8576 0x219e24684b290cb 0x1aaa327c6c10c9d) (w 0x179a434c6c90d96 0xf12435c5cb0c4a 0x13b42de486d8156 0x21c635d866c90df)) (q (w 0x21aa439c5cb0bcd 0x1b2c3424875851e 0x15b243cc6c910ef 0x16ea353c64d0d4e) (w 0x21f626d887b8b4e 0x70a43fc62f090d 0xc6c01b4881858e 0x220e27985bc806f))) (q (q (w 0x19da442c4eb0949 0x221e1e7887790ee 0xfa2345c68d0d15 0x15a42f648898632) (w 0x223617f83c29117 0xf92447c5cb0bc9 0xaac2f848918636 0x22560c681c29127)) (q (w 0x1c4a44bc62310e5 0x2ac38f4899829e 0x81c0e1489b8e2e 0x1fd415e87fa913b) (w 0x228617f83ca913f 0x122a451c21305d1 0x2ac3b148a5875a 0x2ac3d148a78eda))))) (q (q (q (q (w 0x2ac3fb48a98f02 0x14242f448ab8f2e 0x22be2bd85e4915b 0x1fea458c0ab01c9) (w 0x19ba459c79b0156 0x6dc1a186590d06 0x13ec29781c28cdf 0x16e245ac2830526)) (q (w 0x87c11548b78b52 0x16ea45dc0a11173 0x84c17048bd89e6 0x230618d800c917f) (w 0xb9a461c28f0bcd 0x196a462c1470586 0xf12323c1b70c8e 0xd40d7465b876a))) (q (q (w 0x5b415e82e0918f 0xa6c2f348c9851e 0x23362cd882a9197 0x20e2467c5cf0385) (w 0x1e22468c47910f2 0x226c469c0a3014a 0x235621483c49137 0x235e19e8361067d)) (q (w 0x3246cc1cd0385 0x143c2f448db8fc6 0xc6c1f4442b8856 0x109c04f83ca91bb) (w 0x55c3c148df85fe 0xbdc46048e18f1a 0x1fbc0ab87ba9183 0x1ff40ab87bc91c7)))) (q (q (q (w 0x239e10981b291cb 0x23a60a8814f0f7d 0x1a52475c6b10d5d 0x171c2f846958d96) (w 0x23be2e6840691db 0x6da478c5090aa1 0x16942dc46598cb2 0x97c0f682ce91e7)) (q (w 0x137c0c881b091eb 0xda61b4854e91ef 0xe1c1fc836706a9 0x101a47cc4890916) (w 0x6ca07ac3bf01ea 0xb9a47dc20702da 0x82c2ac48fd8426 0x20ec1e948ff8a22))) (q (q (w 0x193433b86c91077 0x19361f6847b0d0a 0x70c01881fb0361 0x23ec045821d01aa) (w 0x53c05180e88d93 0x31c399800c9203 0x1cda399c0cb019a 0x1cce39987d510b6)) (q (w 0x13c40d981d70aa1 0x193621c864c90b7 0x240e27882130361 0x24160a7829505d1) (w 0x21ea361c6b10d85 0x10442ed44b98972 0x241e1fe858290f7 0x176a484c4271141)))))) (q (q (q (q (q (w 0xc0c254490b8812 0xd0c43886a0921b 0x19ee358867a8d43 0x172c2fe48718d9e) (w 0xa1c14c81c2921f 0x192435f85da9223 0x1afe42185da8c93 0x244e2cd8439079d)) (q (w 0x106e079841b080d 0x70a28ac5150949 0x17c2144c289053a 0x87c049429d90f2) (w 0x129c2a381b2922b 0x1a2c23a491782ea 0x246641f843d0da2 0x22e233ec68d0cf9))) (q (q (w 0x16fc2f848b9813a 0x17342c1491b854a 0x247e421847c923b 0x15441c0851306a9) (w 0x11da289c2f70aae 0x7442a746bf8d7e 0x21dc23b49218aae 0x153c49085189247)) (q (w 0x249e2e981c2924b 0xba417382910575 0x169c2db49298282 0x7b40f382e09257) (w 0x155c1b28518925b 0x14042a9492f8aa2 0x198e32586629263 0x70a499c21f0019)))) (q (q (q (w 0x192c32e4935831e 0x197613f81c28c97 0xa1614b82850385 0x174422c80f3080d) (w 0xa5e0e9822a81e7 0x24de125823f0f01 0x24dc3ce82390f05 0x24ee28b84a69273)) (q (w 0x24f609c81310e35 0x1d9227fc4ff124d 0x1d9a493c79d04aa 0x249e493823f0486) (w 0x1cb249fc5cb0bfd 0x5400640bf817e 0x250e18684a89283 0xf2a08bc0f1022d))) (q (q (w 0x10e43bf4945861a 0xb1430349478ede 0x252e313879a9293 0x1afa4a6c04d0101) (w 0x253e2c682790252 0x160a4a8c3b507cd 0x2522134c26904ce 0x14c07449498ba6)) (q (w 0x255613c871a92a7 0xa8232ec28b0cb9 0x30c39a495783a6 0x253610a894c92b3) (w 0x1a424adc3b5078d 0xabc2f846cb8d96 0xd942a8495d8882 0x7340c0495f8aae))))) (q (q (q (q (w 0x258e320886e92c3 0x16ea4b2c19b124e 0x734114496789da 0x25a60e885e50af6) (w 0x19ba4b5c0710101 0x1b3a076c0ed01de 0xeb419f46b18d62 0x190445b496d89ae)) (q (w 0x25be31e88b68c83 0x25c617481cd0461 0xa0614082910385 0x1ec24b9c4e70b75) (w 0x2596121825b12ca 0x6ec10e81810451 0x54e0a982e892eb 0x25de28e851f0cdd))) (q (q (w 0x39a4bcc01f0301 0x4c116497b804e 0x20e24bec0a701d2 0x18f42de497f8882) (w 0xb9a4c1c4ed1303 0xe9424549858406 0x1a624c4c423130f 0x83415d46998d62)) (q (w 0x1a6a358c2e305d2 0xe84244469b8d4a 0xe8422484888d4b 0x263603380ec9317) (w 0x8b4115825f12ad 0x263e0f382e692af 0x1aba4c8c57b0455 0x182c2d985db0d86)))) (q (q (q (w 0x1aaa357c5850b82 0xc0c0c046c3907a 0x16ca4cac01f1327 0x1b0c1e9486990d2) (w 0x21a441b49978b66 0x8c24ccc5910c16 0x1bda4cdc0110026 0x2594386899d848a)) (q (w 0x9143d149659306 0x25ea4d0c8ab133f 0x25041e3497b8062 0x17924a0c581043e) (w 0x182c3fc49a38a12 0x12643658676934b 0x209412287ae8cef 0x23660f488d88d97))) (q (q (w 0x25c2261c0290985 0x87446c49718516 0x269e174822b0462 0xf1a361c6c30b65) (w 0x268c4ba49a98156 0x7a44b481c304ca 0xb8c4d382e9014e 0x55c3d98265851e)) (q (w 0x91413288289357 0x1b2c0ab819b1356 0x91441442659306 0x260c132863b0f66) (w 0x8ac4cd893284cb 0x26ae00a84a89267 0x55c11088a901d1 0x8b44be8180935b))))))) (q (q (q (q (q (q (w 0x15fc11449419282 0x88445580e8935f 0x258411849b182ae 0x26c64c189b09367) (w 0x26a24dac57f0459 0xdb428c49b7876a 0x7cc1d685550916 0x17fa4dcc20305ce)) (q (w 0x26e432e41eb83d6 0x26e62ea81570516 0x26e4174899b1365 0x26ce06c81570336) (w 0x26e627183ad0aad 0x26e24ddc37100c5 0x26f610182e703e6 0x41c084805701d9))) (q (q (w 0x26f432e4057824e 0x944d980ed9266 0x190c365815701b2 0x3664d889830fc6) (w 0x38a083c44307c9 0x55c11080d91156 0x944a040d99306 0x1e8c45480e312e2)) (q (w 0x1e840ab82210336 0x9407647e3935a 0x26b43d0815701c6 0x91411088a90fc6) (w 0x260c365864301b2 0x3b612287b281b3 0x214a06cc0d904c9 0x2ac3fa42658fa2)))) (q (q (q (w 0x214e25081808fc7 0x24ce30782af10b1 0x1ec24a0c1bf0541 0x26c63e489ad847a) (w 0x123425a49b381b2 0x26fe122879c937b 0x26ce06c89b304ae 0x8b24e0c31d067d)) (q (w 0x406a4297852e 0x19f41ec49c38006 0x21bc4d949c58da2 0x99605582649367) (w 0x26b24dfc9bf0f91 0x26fe4df89ad84ae 0x199a4e3c48101d1 0x1b4c16986678cd2))) (q (q (w 0x26cc31e89be9393 0x123425b40d981b2 0x170430785da9367 0x27360eb85e89397) (w 0x17fa06cc0d912c9 0x264c1e3496589fe 0x90c3d84993845a 0xb9a4e8c70d139f)) (q (w 0x2da4e9c14d0576 0x70a05bc0070002 0x26624eac2930506 0x6fc15149998b0a) (w 0x12407449d78372 0x276e00a83c693b3 0x1e0232ac6690ca9 0x1ec24eec797048a))))) (q (q (q (q (w 0x278612889df846e 0x258c3c149dd93ba 0x3643c089dd047a 0x8dc4b1879c93c7) (w 0x278c06c89dd0492 0x1bd412d879681b3 0x944127870c92c7 0x1654466496392c6)) (q (w 0x278e18e896c919b 0x1c624aec5c112b9 0x13fa4f2c7b304ee 0x279e30286010a5e) (w 0x144428489790459 0x21b41e5884d0b02 0x279a4f4c0ab083e 0x16ac29389491102))) (q (q (w 0xa2c10682e89103 0x70c162860093d7 0x13e42f249ed89fe 0xb8c11589a70af6) (w 0x15bc30249a7851e 0x87c06a46038c06 0x5c0ea81808c0b 0x14d627d8534802f)) (q (w 0x1242192c2f70649 0xbd4187449185f6 0x146627c8518861f 0x16ea4f7c5a90b69) (w 0x28c1eb49f18b52 0x141e27a850687af 0x14924f9c5750455 0x13dc291452589ee)))) (q (q (q (w 0x23de02188f68a47 0x2572449c59d1125 0xa644b4495d8b36 0x1abe2c886ae92d3) (w 0x23e242dc20b10b5 0x6f428948f985ea 0x246630689188a27 0x1932423c58b108d)) (q (w 0x10444a7464d8b2a 0x25de27b8976929f 0x6da037c00900dd 0x19ac1a141b78cae) (w 0xd0e33683428caf 0x15b21fbc68107ed 0x194a2b6c6c10d52 0x19a432846538d1a))) (q (q (w 0x6de35c81b68ca3 0xd0a32bc6b90cad 0x1a0c33a43438d76 0xd2e1a5800c8cd3) (w 0x3217cc2f90019 0x1d3400642f585ea 0xbae175800c8cd7 0x3217bc2f70019)) (q (w 0xd1c00642fb85f6 0xd461a8800c868f 0x32336c76b0019 0x1ee400646758fa2) (w 0x1a0e3f3800c8d03 0x32346c7eb0019 0x1e8400646a98faa 0x1aee37e800c8d73)))))) (q (q (q (q (q (w 0x32360c7d90019 0x1b8c00646fd8f0e 0x2e0058354801b 0xd52002c00506a9) (w 0x183c4ae40098012 0x1936308864c86ab 0x1ba274c4e9122d 0x1417c406f8002)) (q (w 0x212429686e38012 0x113c371474d8772 0xedc27c850f0e9a 0x107c1e2884d0772) (w 0xee418282f88dc7 0x1d3620f83c50796 0x1dae27183030681 0x4c0c04787875a))) (q (q (w 0x236a3d0c22d052e 0x209400280090016 0x87428682a08f73 0x26d4118822d094e) (w 0x223e8c4e502ea 0x179a3eac445089e 0x7340c247d983b6 0x64426f88f7035e)) (q (w 0xa5c150822a8fcf 0x8b22e9c57b0ba6 0xcfa3f5c175043e 0x21361d6884989e2) (w 0x1e0248bc5870fe1 0x15424aec241049a 0xb224fac4d90a4e 0x172c487860103e6)))) (q (q (q (w 0xabc15487b48593 0x27e60b9822c93ef 0x27ee30c86131059 0x27f613982770e2d) (w 0x206e2c285871035 0x21b44ffc3b905e9 0x16243c74a018796 0x263408f4a038b0e)) (q (w 0x263608f8069023a 0xf22502c2c105cd 0x6c1144a0785fa 0x25d64ba821d1413) (w 0xb8c4b481e90386 0x462505c9a705d2 0x233a506c231002e 0x233e2f485e703a2))) (q (q (w 0x282a507c5cb0c01 0x75c0c04a0b851e 0x15ec114822b0036 0x8aa508c5e90bce) (w 0x23b24bac21d12ea 0x15e41f44437886e 0x284e0c489bc91db 0x173422b83bb0835)) (q (w 0xef406780928837 0x274078821f142b 0x3c62d68a0e813b 0x179a50bc4550f71) (w 0xb0c0784a198b9e 0x18a50dc62508be 0x2cc175436b86d6 0x2c41e24a1d8142))))) (q (q (q (q (w 0x179a510c429143f 0xc4c2b14a2386da 0xdb420b87b88ac7 0x28962e5888f0bce) (w 0x1ee2513c4251119 0x1a02514c45d08ae 0x28ae00280090016 0x209c00280090d19)) (q (w 0x1ac02e807a945b 0x1ee15985f080bb 0x5840b384970ea9 0x224606888908567) (w 0x9f2517c6550239 0x34446e427d8cca 0x237622e83e48ccb 0x236a2e2c5c50bb5))) (q (q (w 0x223a518c0cf01a2 0x1a7c2834a338c4a 0x19c251ac4f50cae 0xf8a32bc3990cae) (w 0x243a338c5af0632 0x18840784a378c42 0x171613785c49473 0xde61bc837d0965)) (q (w 0x12521bec5270aad 0x18e43ce4a3b891a 0x144415d4a3d8f66 0x8bc2bd85e6947f) (w 0x188431c87cc9483 0x1f2c316882c9487 0x21d43f44a439486 0x26ce2c989b2948b)))) (q (q (q (w 0xbd2523c3b5143d 0x14440c04a49803e 0x293629386069497 0x1a0a527c3b51111) (w 0x1f1c5154a518166 0x126e0b4849a9457 0x294e30e86170f95 0x10ba52ac2170dbd)) (q (w 0x243a52bc3c706ce 0x1a6c3594a598a5a 0x1ace288888e8d37 0x18844394a5b8532) (w 0x297600582f690e7 0x5044f3820d05c9 0x148a52fc62d0586 0x28fc2ac45238d46))) (q (q (w 0x188452d46a385ca 0x1400486a8947f 0x1f2401c8030016 0xa5c4c9407980f2) (w 0x298642f821f0142 0x17ce2fa85610be5 0x168450945f590aa 0x18b415e89e68b43)) (q (w 0x80c15e89649427 0x1a8a4b2c62d041a 0x18e410b83af0296 0x19c61da86708d47) (w 0x135c531c319067d 0xe741d387b894cb 0x29a62e785e494cf 0x3c448781f313d9)))))))) (q (q (q (q (q (q (q (w 0x14442f24a6b94b6 0x1afa536c1c31222 0x10f43068a6f8b82 0x29ce0048a4894e3) (w 0x29d62fe85770979 0x28b234ec6630d39 0x1a12413c8270016 0x215441b45f58bea)) (q (w 0x83410181c2945b 0x296e52d82bc94ef 0xb8253cc57b0459 0x14cc3014a7b94ee) (w 0x29f6145865d057a 0x297253fc6930929 0xbda52ec3130636 0xed442f4a818142))) (q (q (w 0x235c187833c9507 0xf41d7833e950b 0x2a2627e8490950f 0x2a2e19f8015066d) (w 0xf1a546c30f066d 0x28241154a8f8142 0x2a4601283389413 0x21e623b88790bd9)) (q (w 0x17b2549c39308f1 0x14b44924a958b82 0x2a6629785fe952f 0x2a6e2878425109d) (w 0x2a7629782c70bfd 0x2a7e05882850455 0x16942dac6270b69 0x29ee4ba8a7a9543)))) (q (q (q (w 0x17945048a4b0451 0x11ea551c56f0aea 0xdcc259437986f2 0x154a1b9c37906ea) (w 0x11541f143798a4e 0x2a9647585b28967 0x11dc35f86890ac2 0x2aa621d8728954f)) (q (w 0x11dc555c68b0d69 0x2abe31f85bc955b 0x3c0314ab189da 0x1b32007c07f0102) (w 0xe2c1924ab38ada 0xb2c0df82cc956b 0xb361c383248597 0x39c04c80410cd9))) (q (q (w 0x8ec3b24ab781c6 0x12405380e89573 0xaf255bcab71577 0x1db255ec62f12e2) (w 0x104336808d14c2 0x2aec55b88a701d2 0x260c3bd8ab90ec6 0x229e31d89a6811b)) (q (w 0x2ade41789830ef5 0x1d9a55fc6370bc5 0x2360468157156e 0x259255bc5090bc5) (w 0x242a4b2c5ab0a4e 0x9c261490b84da 0x2b0600989428987 0x2b0e064804101cd))))) (q (q (q (q (w 0xf1a479c62911e5 0x210c23c4ac5866a 0x11dc43b83d29087 0x1d9c11a876490ef) (w 0xf2a563c86f0c7e 0x14ec5194ac9860a 0x24fc29789d505c2 0x10f42e0894e8a77)) (q (w 0x170432486cc9597 0x19262088279106e 0x2ae65638ab90ef5 0x16ea563c625127d) (w 0x18c42dc4acd89aa 0x2b4602082f8959f 0x266c336821f07ad 0x240414680e3004a))) (q (q (w 0x19b2569c0a3029e 0x3a406280c9008a 0x39a022c14501c6 0x2b5601c81450192) (w 0x11405380990cd9 0xaf4171404595aa 0x11436d4ad793d6 0x11609481330e52)) (q (w 0x8b414b801f1325 0x264e2b985751352 0x2ae43b1876d0156 0x2b6e417876695b3) (w 0x2b642dc877b051e 0x25e256ecab90ec6 0x17944d481d70946 0x8ac118857b0b02)))) (q (q (q (w 0x1d8c3b680ab15ba 0xe7c03e44a39572 0x324015863902be 0x73402080e501d2) (w 0xc0c00f80170302 0x292420b84250012 0x87c4d4886d1442 0x1de411582310b02)) (q (w 0x1d8c3b680ab011a 0x1dea1cfc4a31572 0x604250882f0b76 0xf2c2c0822d003e) (w 0x177c14c876710da 0x2b64251839f051e 0x2ae43b1876d0156 0x128600f8852873f))) (q (q (w 0x1d9c41789670ef5 0x3a4012866c8947 0x8ac16e80e312fa 0x214e05585810772) (w 0xa5c2c1849d0301 0x18b43bf449d845a 0x11dc342885512fe 0x1dbc39483ed0876)) (q (w 0x10407280cd0192 0x9407449798c12 0x25e43b24a2181c6 0x2ac24e821f0cda) (w 0x1df438a8411008a 0xd9c21783fd0ee2 0x2341cf8ad31352 0x1db4251885310da)))))) (q (q (q (q (q (w 0x8c2022cab90ec6 0x5400f80e905ba 0x11431f877a893b 0x128c42989a9093a) (w 0x2ae43b1876d0156 0x12762b48876808b 0x264c02244a38d7e 0x2ae43b1876d0156)) (q (w 0x1d9c5698714808b 0x2b6a429c12f0252 0x1dec3bc843314fa 0x1d8c0228ad90b72) (w 0x214c35f49799572 0x2b6a429c5c1087a 0x1dc4208871515a6 0x1dec1cf877d011a))) (q (q (w 0x1d8c0228ad90b72 0x211c4c649939572 0x21dc34785690caa 0x1dbc21d83ed08ee) (w 0x33439486db054a 0x51c0aa82e10176 0x7340728715024a 0x10456981c512e2)) (q (w 0x165c3b387730302 0x1d9441783031492 0x160410f89a910be 0x1da43a1822b0462) (w 0x1dec30b80ab0eee 0x1db40228ad90b72 0x2343b88ab90ec6 0x1b6e4c9839f0efa)))) (q (q (q (w 0xff416a86010efd 0x1d9c1f6885307f2 0x20bc3b78729085e 0x3a406680c90226) (w 0xd9c336804101ca 0x26a4436885f14c2 0x2343b886170156 0x2b642dc877b0b0a)) (q (w 0x2ae43b1876d008a 0x9b44c9839f0efa 0x2aa443b47158db6 0x3a405d80c9024a) (w 0xce2394c04101ca 0xd8c4a38979064a 0x2ec2178877068a 0x25f407281250226))) (q (q (w 0xf2c394866d0026 0x1dbc2ca83ed132a 0xee41da822d052e 0x1c542c083b1076e) (w 0x1dec30b89930db6 0x1df40228ad90b72 0x1d8c3b680ab073e 0x11604687711572)) (q (w 0x602046c91f0bb9 0x1776116839f852e 0x1b6e2d9855d0be1 0x10ec2d98aab08e9) (w 0x1aac2d947158b2a 0x1dde55685b28e53 0x249a429c4e10b6d 0x247e02286f305a2))))) (q (q (q (q (w 0x16da493c3b507d1 0x296c29d494789da 0x1bcc12387648a77 0x18a42dc4765808a) (w 0x25e62d2896692e3 0x25c23b2c7650ef5 0xa7423b49718b5a 0x247c5588766853b)) (q (w 0x72451a47658eca 0x264e1da83c2923f 0xf0a250c2970941 0x107c2f44a7d8606) (w 0x2ae61d685589553 0x21da2f7c6990bdd 0x102c21a86998766 0x2b661d6848895a7))) (q (q (w 0x160a56dc0c107a9 0x741e24add891e 0xadc08e4adf8786 0x20fc21e86d30caa) (w 0x8ac10f8a48823b 0x2141754ae18462 0x101456f83c515c7 0x2712572c7cf07fe)) (q (w 0xbbc06183550882 0x180a1aac5a305e2 0x1fa416089c58a5e 0x2a45714ae78c22) (w 0x2ba611d878495c7 0x2bae21d812910ed 0xeb42414aed8186 0x2bc612386fa95df)))) (q (q (q (w 0x1e7a579c0af1591 0x9043db4af5848e 0x2be618a84bc95ef 0x17f257dc1750461) (w 0x1e7a57ec5ab0a4e 0x19fa57fc7b70482 0xbc417783d9145e 0x2c00282ea945f)) (q (w 0x2c0e13b89ca9603 0x2c16130828d01fd 0x5cc583c2450ed1 0x2b8c1758b050462) (w 0x2c2e0a380e29613 0x8ac1eb826101fa 0x2b8c5848089011e 0x53c0a380fa9613))) (q (q (w 0x2c3e2d783e8961b 0x17a2588c1d702fd 0x84c4624b13852a 0x3a40448b0c962b) (w 0x14c0724b1781ca 0x2c5e0298b169633 0x27661758b0d13b1 0x179a444c5af1111)) (q (w 0x29143f24b1b852a 0x1f3a522c6170c22 0x5cc1754b099612 0x2c761158231043e) (w 0x1e7c11d8b090f09 0xf1a57fcaff15ca 0xed43e94b098606 0x2c8618c833c963f))))))) (q (q (q (q (q (q (w 0x2c8e29684610c05 0xbaa545ca8b1519 0x2bc2546c085015e 0x28ba57fc79f15fe) (w 0x2b22517c0c30876 0x3a2564c0a90852 0x124090c0e50242 0x2a45648b2581f6)) (q (w 0x2b26175823f0df6 0x1f3a593c5cb1539 0x1edc572879f1592 0x2ca621487ce9593) (w 0x2a3408c80190791 0x173c08081410f9e 0x18d417585e70af2 0x2b245728b29052a))) (q (q (w 0xb8a594caff0fc2 0x1e1411c86fb161a 0x99c13082631412 0x2b2431a8b2901fe) (w 0x1f84572879f05d6 0x2b1407240ff95fe 0x8e43c242638b7a 0x98c37d822b04cf)) (q (w 0x8ac3c242638c6a 0x21413187ce958b 0x98e04780890122 0xbc417785a307a9) (w 0x2b262d483e687ab 0x23c04282351589 0x28be2d18a2e961b 0x98e1318b0d0f6d)))) (q (q (q (w 0xf1c2ef83350b79 0x21407287cf078a 0x1e1219ac0890122 0xcd41314b0d846a) (w 0x1edc1478266866b 0x98c19a86fb047e 0x2bfc3f0879f01fe 0xf141b383c681ff)) (q (w 0xcd652b83c484c7 0x287458e8b050122 0x8e43db87690f0a 0xbe250ec23f0486) (w 0x2b8c19a8091164a 0x28ba50eca1d0df6 0x49409e87310552 0x2a34075804901d2))) (q (q (w 0x1e7c1da87d305d6 0xaa654689d881d7 0x2b9415480eb0f6d 0x3ae1758a8d10ba) (w 0x16040878a0904cd 0x2a3418283c70796 0x287407586fb05d6 0x1f5c3cf8ae501fe)) (q (w 0x8e407186fa81d7 0x43c0868ac50112 0x3ac048808f078a 0x2b943cf8a1d151a) (w 0x224a044c7cf01fe 0x2acc047c5c10c1e 0x260c3f040918b82 0x2260448aff01d7))))) (q (q (q (q (w 0x3fe1f1803307cd 0x199424882690201 0x100c00384e709b6 0x1f3c1da85a901fe) (w 0xf92087c0890fbe 0x9a606882678642 0xaa62d483b501fd 0xfa2087c10f13e1)) (q (w 0x26043eb43218062 0xc0c252440389da 0xbbc1f78ada8923 0x23a332c5a305e2) (w 0x1fa43db89d98872 0x244c43886270c7e 0x189c31887e90fca 0x2c32438c2f105de))) (q (q (w 0xd5439881210156 0x18c431f87e50f6e 0x13cc2dd85a50fd2 0xfbc37d87cf0082) (w 0x8f43db412190e2 0x21bc09087690c7e 0x1e7c08787d30806 0xed451340898112)) (q (w 0x48605288d4821f 0xaec16f4355876a 0x21c61ce83408807 0x5d43ee84c90fb5) (w 0x84c0d881b30322 0x131c3b48785007e 0x165c2d982450476 0x282601f886491ab)))) (q (q (q (w 0x101620283ff0789 0x2876204812508ed 0x1e140558405162d 0x1edc122823b0eca) (w 0x2243f087cf0482 0xa3c57d4a2f8f3e 0x16142c387e50fb6 0x1f845178af094af)) (q (w 0xcf2044c79f0112 0x11344484a2f863a 0x2ace05587ce951b 0x2ec06683d50fa5) (w 0x2b6e1098558958b 0x2b8e05583030795 0xbe2572c4f1160d 0xcc5004aff8772))) (q (q (w 0x2c16055830501ca 0x26410f83bd0125 0x2c143e74b0d818e 0x2c1c0298341067e) (w 0x2bc41d6879f15ca 0xee41e24ae58f3e 0x1edc0ab86fa95e3 0x2c0258bc241048e)) (q (w 0xdb41c68b018012 0xfe43ef85590aae 0x29a62848a68964b 0x2c02592cb250911) (w 0x7a42aa4b018fbe 0x2c1e583879e9653 0x2bdc32182131649 0x2c1c58b83ad09e2)))))) (q (q (q (q (q (w 0x99a572c79f15ca 0xee45844267819a 0x84610882e895ef 0x2c1e22285d1080d) (w 0x2c5e1c183850c05 0x1e14592c23b0f3d 0x55c2444ae595ca 0x3ae57280ea9657)) (q (w 0x2222572c4dd0b75 0x13b44f84b2d877a 0xbc421c8090965f 0x168c07587d705e6) (w 0x2462c6879f0436 0x13b40488aa10fd1 0x1e82048cb2f0fa6 0x15d458487a180a6))) (q (q (w 0x16ec05580e50ae6 0x19941ec86fb0176 0x23c3e786cf0cf6 0x1e1455087e90872) (w 0x1f5c17882ef0122 0x1f4c2d184ed01d6 0x21ba048c79f165e 0x2443f283d98c62)) (q (w 0x24455887b68123 0x132453f86788123 0x10cc3e987dd079e 0x24fc30185ad0b56) (w 0x2c0415e85870a5a 0x105c28085110fb6 0x21ac44789a3084a 0xbc43ef82ef0b96)))) (q (q (q (w 0x1f842cb82f305da 0x155a332c79f0122 0xe142a84a7f873a 0x2c9a599c5591663) (w 0x18845354b278c42 0x24457a87e094d7 0x138c181833695eb 0x154259ac313073a)) (q (w 0xc5419f4b378a62 0x131c3618ac49673 0x7ec0c681b101ca 0x8740b6803f0386) (w 0x8ac52b8231163a 0x1edc3c280ab051e 0x914120823b0ed2 0x2443f085970fbe))) (q (q (w 0x1b0e57a86fb0f3e 0xa3c07280cd1639 0x1edc3c280530156 0x914120823b008a) (w 0x1bec04887e10f3e 0xe0c19c404595ea 0x33406382ea958b 0xfb402287d29677)) (q (w 0x1f8407587d70d86 0xee448a40458122 0xfc02382ea8d87 0x8ec4588784967b) (w 0x1bec04887e10f3e 0x2cf259fc0bb15ea 0x22405d8b3f0d86 0x1e1405582450ed2))))) (q (q (q (q (w 0x2443f0879f0476 0x11da361caf50df6 0x1cc434281290876 0xf54062871d107a) (w 0x1f4c48a83d707da 0x1e7c58683b9043e 0x1f8407587d70112 0x2bd437d80ab0122)) (q (w 0xf5426386768113 0x6343e981b107da 0x2cec17587db03f6 0x5a40b981750cba) (w 0xbb43ef822d0456 0x3ac3eb879f05e6 0x1bec59e80910fc2 0x8940d943d795ea))) (q (q (w 0xaf40a381fb05be 0x131c47d86c90386 0x1aac2e085b30fd2 0xf5433c883d0ada) (w 0xbc43ef83cd07da 0x165c07587d705e6 0x161457a86fb0f3e 0x87410c80910fc2)) (q (w 0x1f4c5418b3a87ab 0x1f942c283d707aa 0x22459e80ab008a 0x1edc11d87850d86) (w 0x9143b484090482 0x1bec3cf80910fc2 0x22459e80e515ea 0x1edc3c280ab0d86)))) (q (q (q (w 0x914120823b0ed2 0x1bec3cf80910fc2 0x1552022c40915ea 0x80c1608089962e) (w 0x14b43ef85e113aa 0xf5e1da856287ab 0xf5433283ed0fa6 0x1f9420b84251602)) (q (w 0x184430b87b70fd2 0x1f5c02286090c3a 0x1f3c04887e101d6 0x2bd455986fa808b) (w 0x6cc3f58b3c87ab 0xe14580456382ea 0x15f41db84bd067e 0x21b458282ff0ae6))) (q (q (w 0x13243ee80530796 0x131c02280910fc2 0xe1657a86fb0156 0x8740d7889505d5) (w 0x8b40e78b3d1286 0x2bec2b187eb136a 0x2ac1c287db02ea 0x2bd437d87df0f9e)) (q (w 0x2b8c3e741cf898e 0x73c3b484cf0fb6 0x2bd437d80910fc2 0x2b8c37d41cf808a) (w 0x21b2175c04515ea 0x2ac022822d0b02 0x12640b48af50df6 0xbb417986ad0d26))))))))) (q (q (q (q (q (q (q (q (w 0x165c2d982eb0fb6 0x1f5c30b85850f3e 0x1f3c04887e101d6 0x21b20e7c7e5039e) (w 0x1f3c0e783ed163e 0x2443f080eb0fae 0x2ba40228af50df6 0x73e3cf80910fc2)) (q (w 0x1e7c11d83d50f09 0x2c72175c0910fc2 0x1aac1758a5711aa 0xa3c3f48913107a) (w 0x1da43db878510ea 0xbbc12282410476 0x2bd437d879f05e2 0x1f5c1f681cf008a))) (q (q (w 0xbae04887e101d6 0xfb40e786650f9d 0x1fa430e87b70c12 0x3ac3eb82eb0c22) (w 0x12521c2c0910fc2 0xbb617982ed0992 0x1a4c17685090fb5 0x213c33c87dd0a02)) (q (w 0x10cc2ff83cf0b56 0x275457382c10a5e 0x172c3c28589070a 0x18443db87e9148a) (w 0xfb417586090c3a 0x1f5c17887df05de 0x2443f0859701d6 0x3ae0e780450f3e)))) (q (q (q (w 0x2460488b250fc1 0x1f3c0e7c0ab0cb5 0x2bd437d80910f0a 0x11607587d3008a) (w 0xd02048c3031325 0xeec1f340eb874e 0xbb62be84a485d7 0x1292177c0990fd5)) (q (w 0x15f4178c4a91622 0xe161d6834085e7 0x178a1e7c09b15ed 0xf562e585090c42) (w 0x16da1f3c61f0b71 0x1a6c2d945638c62 0x199602983408c3f 0x213a33bc41f0785))) (q (q (w 0x8b233cc41f0c46 0x18fc2dc469b8156 0x135626a85628d87 0x3922b1c05301cd) (w 0x113c52c46c98f42 0xd141d08a968df7 0x2c33a471d8c56 0x1cc63fa8009000a)) (q (w 0x1da60ba821d0451 0x6c23cfc1fb1139 0xc923d0c18f03fe 0xcdc1a083890052) (w 0x741e0830e8f6f 0x1f4e2d78a4e8f9f 0x1f5e29385ab0989 0x1f6e15882b50cdd))))) (q (q (q (q (w 0x1f760d981e7035d 0x1bda3efc911044e 0x1fa612587e5846a 0x14004800b0d75) (w 0x28448a48958e16 0xe94004489d8772 0x97c0e148d58736 0x244e2f385e303b6)) (q (w 0x245630e83ed08ed 0x12ce2d683bb0965 0x21ee2e0827910f5 0x15f4446c41d1119) (w 0x189e31387609327 0x291620882770d7d 0x1d3a527c31107a1 0x27e252bc66b0142))) (q (q (w 0x27a43a749f98166 0x264053866a93d3 0x222e44583d294b3 0x170415985090ebd) (w 0x21ba2aec5010aba 0x16041164a978c66 0xa3c0ab88a29567 0x1d1c4f482410e92)) (q (w 0x1f7a4f4ca970eba 0x129c4da89af00a6 0x1f7e0ba875b0a12 0x1bc24f4c63713d1) (w 0x27a63a389e9048e 0x27a43ae86370b79 0x27a4276875c95cf 0x51c17149e995ce)))) (q (q (q (w 0xb8c4b482ba95cf 0xa3c3ad814705d2 0x2ba61da8b0892d3 0x2bd629385ab127d) (w 0x131c26487df0ea9 0x268c1098a7a8fbf 0x296c3ad828f05c2 0x1d2253dc5cb0eb6)) (q (w 0x1d8453d8af78482 0x29ee3a3886f0eba 0x2a0c06680c70cd5 0x70c10e822a9603) (w 0x23dc3d088fb14b2 0x1364109875b00a6 0x1bc43a1828f160b 0x90412382450e92))) (q (q (w 0x2c46437875d0e8e 0x17c42df855d0bc9 0x25a4393843d056e 0x18443a38597051e) (w 0x1d744f4875314f6 0x2154356869310de 0x1f7c3ab455d8d56 0x1d0c12386f11622)) (q (w 0x21bc3ae8747048a 0x1d3c0558b188e4f 0x9143a182470de2 0x2ac57d47df8e8e) (w 0x1bc42c3874f0eaa 0x1d1c1228743048e 0x1d44580874e92d3 0x1f7e2d983ed0fbe)))))) (q (q (q (q (q (w 0x1bc4393855d12d2 0x18443a38597048e 0x1d744f4875314f6 0x1d1c57b828f10de) (w 0x1d722aec86f0eba 0x15743a382410c62 0x157631c855c8e4f 0x15762ae87270e91)) (q (w 0x22dc3a3859d0c4d 0x189e3a385a30ea2 0x1d0a2dac4ef0b69 0x16a43a3823d117a) (w 0x22de2d486c28e4f 0xb9a393c7270e92 0x15d434d496982ae 0x10e42f649e98b76))) (q (q (w 0x18a42db45ed8b82 0x14c05d88b08c53 0x1d0c119874f1163 0x224c369823d0cc6) (w 0x1d842e084390556 0x1d1c0b281631542 0x13b439387510c4e 0x1d7c4c187530c36)) (q (w 0x8fc37846278aba 0x1d22313c7470c4e 0x1d72313c6271562 0x1c9e3a386270482) (w 0x3a406380470cd5 0x254a449c15701c6 0x2bde0ab8a7b8156 0xfc43a9874f0de2)))) (q (q (q (w 0x1d24313875d07da 0x1e8432e4afb8e4e 0x1d243ad8053160a 0x2982580c4d90e4e) (w 0x149c4974a618772 0x51c2014b058c5a 0x91c58086f08807 0x1d743a382450e86)) (q (w 0x9fc3b44b018c4e 0x26d44d5866a9623 0x6ac0d980270fd6 0x1d6c588879f09ca) (w 0x19ae0ba87270e92 0x9c335801114ad 0x1e7c27281b30356 0x1d243ad81751622))) (q (q (w 0x9143a3466b8e4e 0x189c3ae866b0e86 0x1d7412387468cd7 0xaf44c247eb8c4e) (w 0x26ae56b89eb0cba 0x1d1c2cb86170fbd 0x13242ae875f0b0a 0x2c043ab866b0eaa)) (q (w 0x1fac37886270eba 0x1d6c31789aa8fbf 0x1d243ef875302ae 0x1d6e3f586f10e4e) (w 0x16cc1228afb0e85 0x13243ad87610c16 0x2c043ab866b0eaa 0x1d742c287470b2e))))) (q (q (q (q (w 0x1d6e2ae875f0c4e 0x39c07480cd14b1 0x1d243ef875302ae 0x1d443f586f10e4e) (w 0x296444947618eb6 0x1d6c3a88761007e 0x9143a187df0ea6 0x1bc4313875d0e8e)) (q (w 0x1c9e39387490fd6 0x17042e186a10a49 0x140c3ac874b036a 0x161435686930566) (w 0x12d41bd855d0ebe 0x1c9c3558695096e 0x13243a3859702ce 0x2c043ab866b0eaa))) (q (q (w 0x58e0b186270eba 0x15b41d889a90e9d 0x1a4c24c82fd02c6 0x1fac37887270d5a) (w 0x1d5c33587550992 0x1d742cb85851602 0x1d1c2ae875f0c4e 0x5860b3816102ca)) (q (w 0x1d1a0b1c52d14fd 0x5960b087450476 0x18fc3a382350e91 0x5843a284ed0b7a) (w 0x27520b0c1650eba 0x7f44b541658a5e 0x6d61c1848a82cf 0x2cb20fec04701d1)))) (q (q (q (w 0xea42ac42b3818e 0xa5421544b58a1e 0x14961b387ce8857 0x2bd22aec3b51591) (w 0x16941f3456d8c42 0x170e2d2862887cf 0x26ca215c6390855 0x13643d046278992)) (q (w 0x174e2e585d28c53 0x1c72335c60d1595 0x163443d434f869e 0x17b630685ec8d43) (w 0x1b8a378c6251191 0x43f346e38c56 0x1c9e0558a008e3b 0x296a3a1c62d1355))) (q (q (w 0x183432447458c5a 0x1d1e2cd888a8c93 0x2a9a3a4c5ab1499 0x18b429d474b8b0a) (w 0x11941a684668a77 0x13042b884c488cb 0x130626585a088cf 0x17b2262c60d0d41)) (q (w 0x10c38e44cb8b36 0x17b62c686488b43 0x1d2a324c5ad14d5 0x7454246a18c2e) (w 0x133c40b471d867a 0x1324374474b899a 0x10c46d46e78dce 0x2c53946e98ef6))))))) (q (q (q (q (q (q (w 0xa6c4c888ca8e9f 0x15623a8c4290162 0x1a6a3a9c511041e 0x15cc2ba89a90942) (w 0x207a250c0ab0b72 0x1ea22dcc5950b3e 0xa642f44755848a 0x31c34642998a22)) (q (w 0x2aac23e4757819a 0x2cc540447d8b66 0x1a6a3adc3c50eb3 0x3a21cfc0ab073e) (w 0x160442f475d82ae 0x10bc1e4475f93f2 0xf261a3835105ea 0x1d8621e843b1011))) (q (q (w 0x1d8439b84390e81 0x4a420886a08ec3 0x16542cb87a48f43 0x1cec06188768f9f) (w 0x157c2c387a90ffe 0x11dc34488eb0b66 0x1ec42d188048fbf 0xadc41d47e78f9e)) (q (w 0x26623f5c0c30882 0x6a2220c441056e 0x3143604817831a 0x694074487b8192) (w 0x14c0d8488b85b2 0x222e055888b1127 0x23260e181ef125d 0xfc3cf88170385)))) (q (q (q (w 0x87c19a83c906a6 0xa3c13f828d0b02 0x2ac118822d0516 0xbe41e4479f8ebe) (w 0xcd41a988c88793 0x9fc16e83c90772 0x5b40ba875f051e 0x3a448081a1033a)) (q (w 0x1e7c0cf80e50062 0x26dc302419d8156 0xc40ce822b15c2 0x67c07480e5028e) (w 0x240a0cec79f0156 0x87c1e382f5007e 0x1d7c055822b0b02 0xfb44cb41a1833a))) (q (q (w 0x222c0d389028793 0x6763cf819d0342 0x68636c81330e25 0x684094812d0dad) (w 0x69e0da84868343 0xf920dac2750bb5 0xf9213ac031006a 0x11da3afc0250052)) (q (w 0x15a1acc47b06b2 0x5844bb405782c2 0x19660b086588f3f 0x191a40bc1611319) (w 0x5840db464782c2 0x19be0b0866e836f 0x118a0b0c1610fb5 0x16a456747db87f2))))) (q (q (q (q (w 0x19cc0fc83989117 0x1eca0fcc3430cde 0x20dc1a1c5bd0c62 0xabc30a843d046a) (w 0x19ce124876509e6 0x1d92464c4f30ec9 0x14c0d948cb89e2 0x8d433987b092d7)) (q (w 0x13243d54673849a 0x8d43d849778f52 0x26461248764931b 0x1ec24cbc0a905ed) (w 0x16442c78991117a 0x25aa339c6730b3a 0x26ae0fb896b89e6 0x17b41e280a50e31))) (q (q (w 0x16ec1a185730b1e 0xc0c3d1434389de 0xd40cc81b9030a 0xd0419f801f0972) (w 0xd0c3d144b980a6 0x12e41c984790812 0x13bc11080530362 0x1a2c21e87e91356)) (q (w 0x8d416981f70da2 0x19cc36986671322 0x263430a812f055e 0x7342a94343849a) (w 0x169c41041cd83ae 0x2436044b98b4a 0x19ce407800b000a 0x1fa628783a70a9d)))) (q (q (q (w 0x1bca0a9c28102a5 0xe3444a49ab917e 0xdb45098ac707f2 0x1d141478a3310ea) (w 0x66c5518a3f0e16 0x189438587451356 0x172c31289a3051e 0x157c55249ab851e)) (q (w 0x280609486ee9367 0xce20b2c165158d 0x4c0d54a4d86c6 0x258c3b24a578362) (w 0x24d649a846692c7 0x33413a875f006d 0x6e40df829e94b3 0x29ae0ee806094b7))) (q (q (w 0x29ce18280a90795 0x26a253fc23b0f5d 0x8ac5708a818b02 0x3a2552c0ab1442) (w 0x1242553c0e70106 0x25ca248c4fd09f2 0x8ec3ca44fd8b52 0x12843fa4aab8f5e)) (q (w 0x18fc121870b0b7a 0x1de436587af0ef2 0x2b2642f839e958f 0x1eba565c0a90eb9) (w 0x1de45638795046e 0x2b5e57b819c958f 0x16f2563c213158d 0x16ac2ff44db89b6)))))) (q (q (q (q (q (w 0x170430585d695eb 0x13c0aa80e895ef 0x2c0606c876495f7 0x392588c09b05ed) (w 0x1eba58ec0c70136 0x9043e34b1f8482 0x21417b4b25958e 0x2c7c412401d803a)) (q (w 0x2cb61da8676810b 0x1eba59dc2350f29 0x2c7c3e34b25964a 0x2cf60198324963f) (w 0x71e0e381cb092d 0x203a59fc1e30cdd 0x8fc3d74b418c7a 0x2d165638b438f8e))) (q (q (w 0x8ac2ef81130541 0x2ac43681a501d2 0x2b1c0e081bd13d2 0x16ec2ba85730b7a) (w 0x2b1c3e387af1676 0x20945a2870b0fea 0x8f43e341bd964a 0x6f43d78ac70ef2)) (q (w 0x15d411441bd89da 0x1f1c0de80848383 0xd41904085958e 0xc862e085d8837b) (w 0x21427c84fb0aa1 0x21227cc63f010b 0x44c4a944fb8c62 0x21b41158335073e)))) (q (q (q (w 0x15d4055849110be 0xd4c2dd87f50ae6 0x1eba1a9c46b09f6 0x1f1c1a98795046a) (w 0x2160428b4109f2 0x21438584f91685 0xd4e205879e810b 0x11d2042c4ed0109)) (q (w 0x29421744918872 0x38a27cc3c3078e 0xe407344fb814a 0x21412388248073) (w 0x12122ecc70b0f5e 0x1a7a226c421089a 0xa9c32c469f836e 0x1f8c2ec42ad855a))) (q (q (w 0x1c2e05789448cb3 0x1ebe0428b1f1049 0x17640ab865912a5 0x20945558b010f5e) (w 0x1fd232cc80f010a 0x21436547c7833a 0x1b2c3e387788d97 0x11ac2ec87950f5e)) (q (w 0x2144128a7f0cb2 0x176605480e4810b 0xc9227dc14f09f5 0xcec040838b00d6) (w 0xe2e3058a9480d7 0xa4652f829113cd 0x1a0a32cc3ad066d 0xa3450646cb8082))))) (q (q (q (q (w 0x18ec17440a38146 0x26ac3884779851e 0x28a3cac6f50e1e 0x140424d40a3829e) (w 0x1f5a24dc5e91482 0x55c45347af89ae 0x1de23e3c6f70f4e 0x172403d477982ae)) (q (w 0x184c30587ca80f7 0x1c6414a879c8faf 0x142427184ac8fc7 0x18dc31c87be8feb) (w 0x20962938af4901f 0x1292453c6370f19 0x134425249458aee 0x55c55e82e289a3))) (q (q (w 0x145c0bf49ab810a 0x134624784d08a2f 0x70a15ec0850579 0x21403741c3810a) (w 0x23e604288f880df 0x1bc215dc0850575 0x21449446f1810a 0x24be042892e9253)) (q (w 0xa12144c0850511 0x21432e4285810a 0xa0604282808cbb 0x1ac2492c0851249) (w 0x21444046b1810a 0x236604288d89103 0x27524e9c08513a5 0x21448849d5810a)))) (q (q (q (w 0x279e04289ec9223 0x282a002c0850009 0x21446749ed810a 0x260428008919f) (w 0x1f52005c0850015 0x21435147d5810a 0x192604286488d47 0x284a505c08514d9)) (q (w 0x21454f4a0d810a 0x14ee042853a9427 0x1d0a520c08514ed 0x2143a24743810a) (w 0x259604289648e8b 0x244a52ec08514b9 0x21446a4913810a 0x100e042840291ab))) (q (q (w 0x2c123a7c0850e9d 0x2140a94a5f810a 0x24d6042893482a7 0x1a0a042c08502c9) (w 0x1437e4165818a 0x6de0db827c94db 0x9f6002800b0d71 0x1caa53bc00b0d05)) (q (w 0xa2c15e4a7f962a 0xb8a54fc2e705d2 0x7ec103865d057a 0x13c41c24a9f953e) (w 0x245364aab80a6 0x81c15e4a6d8016 0x12b255ec2e305d2 0x143627281710a1a)))))))) (q (q (q (q (q (q (q (w 0xa3c11882130de1 0x2b1e3128a7e8de3 0x19b2582c745117d 0x23f2336c0050016) (w 0x189455e8293057a 0xa3c3128b04962b 0x22660a38898960b 0x279a58fc28f1145)) (q (w 0xb1c4e24a9d953a 0x8ac59dc911164b 0x172c51f8a9d0aea 0x15d410e82c8953b) (w 0x5b459389e68593 0x8ac11885750592 0x140048a7693cf 0x2c9e029884c94ef))) (q (q (w 0x2d0627285090959 0x126254ec6211539 0x1340744b43891a 0x2d1e2788ab8968b) (w 0x9645a4c2410ded 0x188459d88729697 0x85427881b09677 0x7fc10581c2969b)) (q (w 0x226409e872e969f 0x2d463ca86f89133 0x283c49f838d08c5 0x2d56278833c96a7) (w 0x2d5e22c84611455 0xeb45acc4f10aad 0x19b6004866c96b7 0x125a13ec00904f9)))) (q (q (q (w 0x1bf224bc1690a02 0x18ec58f4b5d8106 0x13c43db8b5a963f 0x13ac4734b5f8426) (w 0x81c15d4b6182ea 0x6a2573cae705d2 0x6125b1c18d007e 0x2d960d481b109ca)) (q (w 0x2512169c1c705a5 0x251655b84e50a12 0xb925b3c70f0e0a 0x4a45384b699482) (w 0x6de0e581b696d7 0x13744954b6d83c6 0x5c60b8893a89bb 0x236a495c0511699))) (q (q (w 0x1f725a6c0c50192 0x6340d847dd89e2 0x11443dc4b6f83fe 0x173428787b896e3) (w 0x14c42aa4b738bd2 0x24442f081ff16eb 0x2de622c87b896ef 0x2ada02ec03b00b9)) (q (w 0x13942534b7b8c6e 0x24ec0e14b7d8a12 0x2c9c27888c69277 0x55c58f48c780a6) (w 0x2dfe1a48468963f 0x24443b489af1275 0x1da60d781b303ce 0x24ee0ba805309d6))))) (q (q (q (q (w 0x26025c0c0c50d71 0xc3c1a04b8389de 0x2e1601a8198861f 0x2a141a28381061d) (w 0x2bb62d18aec861f 0x16f23b4c1750ed1 0x2b925c3c4ef0c62 0x5b40e14ae58b4e)) (q (w 0x2e261158231043a 0x82402e4b8b850a 0x826319888280bb 0x2d6a319c0c50df9) (w 0x70c3dc8b8d8a62 0x173c2e6850f169e 0xeb447f85e70bd2 0x1ee25c7c63709e2))) (q (q (w 0x2de25c8c445089e 0x16942da4b7988c2 0x10542118a6c8b6b 0x59606481649727) (w 0xcf41a083810649 0x5dc18384ac972b 0xe943dc4b9789d6 0x15c42544b998736)) (q (w 0x2e060648b809737 0x2e7606480c50d19 0x1afa1ccc13b0731 0x17bc4de45618ac2) (w 0x26f60f381988bdf 0x2aaa5cfc1b3035e 0x2e861d68b2711f2 0x2e8e4e5885713b1)))) (q (q (q (w 0x19ba55ec2811579 0xa04174416b82d6 0x53c55e466f829e 0xb040fd82e6957b) (w 0x20255ec14f157a 0x1fa45bc407380e6 0xa4c15d88fc8103 0x233a3f4c14715ce)) (q (w 0x32434048fd83f6 0x1440354ae7818a 0x1164230827c80d7 0x17fc1c68a0e974b) (w 0x93c3b24a0f8b96 0x18d41478aa2849f 0x2ea62948466974f 0x59a5d5c5110579))) (q (q (w 0x144415d416780a2 0x155a5d6c5e505c2 0x145c2544baf8a52 0x2eac2a84517894a) (w 0x15b64b285270ada 0x12a247dc05311f5 0x1d3a254c30702fa 0x173452083011666)) (q (w 0x1d923a7c4a7094a 0x15dc3a74bb184a2 0x1d3e28489a314d2 0x2ece3c784cf0ec5) (w 0x1cea5dac74f0e09 0x16402b4bb78e9e 0x135c2b640598212 0x15b6271874e8213)))))) (q (q (q (q (q (w 0xaec5b4474f9016 0x23f647e82e496d3 0x2ea2534ca691481 0xc0428a4ba9862a) (w 0x2ebe1ce8bae8a2b 0x70a5dcc50f0ab1 0x14a457c4bbb8a22 0x2ef60f3855095f3)) (q (w 0x2ef25dfc5310a9d 0x11442414bbd83de 0x641b54bc18736 0xdae1b88a6a8033) (w 0x2ea21b8c1031131 0x188c37d489989ae 0x12d631b84b48df7 0x2bda1c5c5910715))) (q (q (w 0x50c2264a6b8b0a 0x113626b8af88287 0x1faa324c45f0c91 0x18bc4d547eb8b36) (w 0xf262ca83c89357 0x205a148c2c30521 0x1f3c3ef4817824e 0x8ac2c083c48f9f)) (q (w 0xa6e14d80b10852 0xa4202ec13f00b9 0x1bc44f3413f8c5a 0x13562d384d48523) (w 0x169e22384150905 0x179c2f485cf1775 0xe7429885568de3 0x4f45c080e68fbf)))) (q (q (q (w 0x2bde0ba8b7c93cf 0x2dc240ec4e71039 0x10419f4af9888e 0x223e511888e96e3) (w 0x288e07485250671 0x59a5bec28712e9 0x2043014167875e 0x206310852f058e)) (q (w 0x1dd2163c9111711 0x1d2e3a587730992 0x1dd637984cd0e0d 0x1e425d4c31d05ed) (w 0x1c1a5ddc78f0992 0xb1a5e1c7050992 0x70a5e2c0530c52 0xbea50cc9111432))) (q (q (w 0x2f1e004800b000a 0x19b2319c0c90c65 0x2c4a5e4c417084a 0x14ac2ab4b138852) (w 0x250c00d83ca9797 0x13544b14bcd861a 0x172c3ec884e979f 0xdee1bd8b3e8fb3)) (q (w 0x16e02d80af0231 0x2be20a84230e61 0x46624784d31219 0x6ac52b81d70309) (w 0x105c21287b88847 0x105c212827c909f 0x1ec431884dc94af 0x289c3dc44dd979e))))) (q (q (q (q (w 0x1f2259fc5790b9a 0xedc5cc424b8496 0xc140258adf0682 0x123c0bb89429733) (w 0xecc2e383f6979f 0x15e455f43f7887e 0x1e0221fc50f144e 0x137637b84dd04a6)) (q (w 0x27c08b4bd1848e 0x2f4e11c84dc822f 0x1e5a5eac23f0f91 0x13565e98bd109aa) (w 0x1bd426e823b0e19 0x18c426d84d589aa 0xd145bf44d589aa 0x2400582f489bb))) (q (q (w 0x92a184c30d0612 0x166c41d424b84a6 0x2fe06080be861b 0x118a41dc2390f4d) (w 0x1e8a5bfc3450692 0x10945364bd18472 0x8ec37b4bd3882e 0x2f6611d87a697af)) (q (w 0x18dc5edc41f1149 0x148e323852297bb 0x17a42e7851116d1 0x8ec3d146478bce) (w 0x2cfc4ea85e696d3 0x14c5d78629109e 0x1f24386877b0426 0x136c26b89e117bf)))) (q (q (q (w 0xfb41f786090c2a 0x2f8e4c687c897c3 0xfb4304882b0212 0x136e30484db17c2) (w 0x29cc3ec81850365 0x13c40b1884f07aa 0xfb44c64be180a6 0x2f861098be097cb)) (q (w 0x27843e4870d0ef6 0x2f9e11086091056 0xb9c17481ed13a9 0xf140188afe97d3) (w 0x1f7c4274aff81ca 0x270c0188aff0332 0x6ec0c24aff81ca 0x6342b682e1059e))) (q (q (w 0x2a402c88db04da 0x1a457f80950136 0x193c329811f00ce 0x30c119865f0cc2) (w 0xf343d8821b056e 0x17ac2dc88230442 0x61c3f4873f0366 0x55437589050e46)) (q (w 0x14c27881b117d2 0x1c34022877b0426 0x2f9c4f080598f92 0x11cc237860917ca) (w 0x136c1f683ef08da 0x1a6304886e80cf 0x6e40c0406780ce 0x15ec2c08a0b10be))))))) (q (q (q (q (q (q (w 0x15b4118822b16fa 0x6c2236c19d051e 0x2040ff862915fe 0x1dec16384f100a6) (w 0x15d456440818f2e 0xbb4584446f8ae6 0xbb6284830309c6 0x1c34236823d0f91)) (q (w 0x20ac04087b10c12 0x22ac23687c90c2a 0x18241e6870d0f2e 0x19c1f683ef08d6) (w 0x20625085bc80cf 0x19e304886f00cd 0x11ce20b83b70785 0x2f84250c2370ef5))) (q (q (w 0x1ec226dc7b10442 0x136c2dcc70d0472 0x8d43e444db8c12 0xb8226dc7b109b6) (w 0x180a327ca331756 0x2f2422c886b116a 0xb0c5918a9b0cda 0x197e109864e8ca7)) (q (w 0x28ea330c2530ded 0x25da336c50105fa 0x118a45ac4c711e2 0x105c2f080898112) (w 0x3743ee48f18c06 0xf5456f83c5030a 0x214297857311e2 0x193c16a829313aa)))) (q (q (q (w 0x2ec4327c213162a 0x88423583cd0cc2 0x2e945924ac98476 0x105c13e4aff93aa) (w 0x2c8c54d8aff10d6 0x2b2611d8ac90586 0x187457fc23b0f3a 0x16226dc60909b6)) (q (w 0x2df621c80598812 0xf125d2c0531205 0x17341db84071096 0x236c0c68b649097) (w 0x2b7c1e2809b01ba 0x19429881f481bb 0x1954119811f030e 0x143c33f87b90cc6))) (q (q (w 0x15e41d885e307a6 0xb9c5be884b01ba 0x86c16882210336 0xadc11c870d0186) (w 0x29044ea82930872 0xa5439181290506 0x2e92032c4a10e7e 0x11944ea806503da)) (q (w 0x1c34250846b079a 0x136c466882b0472 0x2e92032c60900ce 0x1642f34067925a) (w 0x22fc03382cf0b9e 0x2414391812900ca 0x1c34250819b0426 0xb44304873f0472))))) (q (q (q (q (w 0x16626d882b0872 0x1fa4032c2390e19 0x1ec430480590942 0x19e4ef877a80b3) (w 0x13642dc80d717bd 0x37603382d10336 0x128621481410c8d 0x16630480dd00b1)) (q (w 0x184406ec23b0f69 0x1f2202cc4db00b2 0x1f32323c82b0c2a 0x191e323861d0c22) (w 0x1bd202cc4db00b2 0x91c5a844db848e 0x91c32787948cff 0xa3c3c082450ec6))) (q (q (w 0x197c3b1464f8baa 0xf34235864f048a 0x212e5828aa28cbf 0x268c15e8b530cbe) (w 0x144443584170b96 0xf34235864f1466 0x268c42587808cbf 0xaf45a9484b8b96)) (q (w 0x105c288865f1096 0xf34327886b1466 0x164304864f88d6 0x91c388465f8c22) (w 0x1dfa425c46b033a 0x1e6c4258a33848a 0x197c5a9c7b51097 0x1be232fc61100b2)))) (q (q (q (w 0x23c42b9886d048e 0x7fc29783cd127e 0x23c648882450ece 0x91c5a884f11125) (w 0x1d9c0ff88f103da 0x244423585d5048a 0x2ac5a848938f06 0x2d62478c24713e6)) (q (w 0x2d440558b8903fe 0x23c44878383048e 0x14b42ea82450ece 0x1e0c43984171456) (w 0x1e743b3c8931536 0x164304865f0c8e 0x2c9232fc6110c3a 0xa0c53681c308b2))) (q (q (w 0xb0c591828f0526 0x194c12286b890e7 0x29b40058005160a 0x21cc43584170012) (w 0x194e1618a9b1646 0xaec2bd816d0451 0xa3c10988bf175a 0x194c3cd8a3310d7)) (q (w 0x16430486530f6a 0x2c8a439c65f0c22 0xb165058a2b058a 0x2d5c59d8b25082e) (w 0x1e0c32385cb1536 0x182430e865f10e6 0x2a8c507465f80b2 0xa3c51289a310e7)))))) (q (q (q (q (q (w 0x172c3048745160a 0x1ec411e877a9127 0x8fc38648f18f92 0xfc2788b6e927f) (w 0x16041dc89f911b6 0x283e3cb891110da 0x2a8e427839d16ed 0x24fa591c38316b1)) (q (w 0x23c43d88aa3141e 0x2c8a507c7970f92 0x2ac5c4829103fe 0x24fc3cb8a250a5a) (w 0x1f244788a0f0f62 0x182402c87971126 0x2ac23642918cbe 0x273c3bd446d88d6))) (q (q (w 0x11b623688938e1a 0xa3c4278b731185 0x236c014806e91e3 0x7c410f81730722) (w 0x8ac11881b903e6 0x24fe1a683451712 0x283e0dc81bb059d 0x2cc46d803b00de)) (q (w 0xd341d1893f0142 0x22fc0ae88f1068a 0x11b40ce82131146 0xa443238465051e) (w 0x1e5c3a8846b079a 0x119630480590cbe 0x27440a380ab134d 0xa44323886b0ef6)))) (q (q (q (w 0x16432f879708ca 0xaf404240598c12 0x8e435c40858526 0x119611b87648523) (w 0x2c6a02cc06900b1 0x173418440698852 0x2252236cab7128a 0x9443b8465f882e)) (q (w 0x2d23bdc78d1022 0x55c5ee48f18016 0x23c600288f0927f 0x1dea4a2c5790785) (w 0x2dd23bdcb0100b2 0xa0e14189d51482 0x19ca4d3c44515f9 0x21d43a2841710e6))) (q (q (w 0x1efa439ca9b051e 0x1dc44398a2584ae 0x2ac3e348739022 0x96c12287030f8f) (w 0x21cc40a86130f7e 0x1dc4408877b0c12 0x2ac115487380b2 0x124c147874e9547)) (q (w 0x20443b88873144a 0x1d3e304877b00b2 0x15e41478a070935 0x2c043a7449b9186) (w 0xf4036807c8e9f 0x289c57c815b040a 0xeb420f83c30032 0xf620f88a515de))))) (q (q (q (q (w 0x1c0a036c9d50de1 0x2f643c646f184a6 0x1e9a439c0590ef7 0x28963818a07848e) (w 0x20443a78873033a 0x9043d3487380b2 0x204443987bf1637 0x1094339487380b2)) (q (w 0x2d662368b23882e 0x5c45a78b370385 0x139428485770b9e 0x84c59b89d482e3) (w 0x2afc29b84228b9f 0x136a211c41f0b9a 0x108a26dc23b127e 0x1982211c46903de))) (q (q (w 0x136e26d8781127e 0x91c13e453790e6 0x2aa42e6850f112a 0x24fc29b828f1186) (w 0x2e344398609083e 0x84c20f860900da 0x1e5a29bc8730e9e 0x19649f87b100ca)) (q (w 0x14dc032828f171d 0x196439841f0e9e 0x14de37187d51621 0xa7c1db8261160d) (w 0x2a6c44b87d914da 0x1bd43cd8bdd02a2 0x1ed214fc23b083e 0x2aac53982ff0a6e)))) (q (q (q (w 0xa7c37b8aef164e 0x9643c1429f883e 0x444478466184a6 0x2a6c44b86e3088a) (w 0x198414f47d5883e 0x96438847d98c12 0x209c3e683b710da 0x13c45ad84b50a5e)) (q (w 0x107c14c8a1903fe 0x1f6630487d9112f 0xf1404d88c705ed 0x29cc2348185076e) (w 0x1be2463c149164e 0x2bbc47f88c70cc2 0xf341d688a509e2 0x56a478c5eb083e))) (q (q (w 0xedc2d3886d1256 0x2d6c25a81ef1456 0x7fc1d688a509e2 0x23c43a882991432) (w 0x107c30487d90c26 0xa26144815a8b4f 0x2c9c0ff8215119e 0x2f041c6838716b6)) (q (w 0x107c3ecc8a515de 0x18243ec85a6919f 0x14403c45a7883e 0x2d40ad8007042a) (w 0x4441d688c714b6 0x28401e88da80f3 0x18c03c8a1910da 0xedc22283c50222)))))))))) (q (q (q (q (q (w 0x2afc28787b915f2 0x2bbc59f8b9911fe 0xeb44528b8f09e2 0x169c20f8609079a) (w 0xf63a7887300ca 0x2c9c0ff82150511 0x2f041c6838716b6 0xf44528b8f15de)) (q (w 0x1d3c30480650b4e 0x11b201ec873083e 0xf455b806582e2 0x18243a78873083e) (w 0x1e61cd8482807b 0x1e32088c0830169 0x220c04087a708ca 0x90c3b842898c12))) (q (q (w 0xa2438188830f4e 0x16602c8609007a 0xa26383893f0f85 0xf601e8a9700b1) (w 0x91c3c48b1f0dfd 0xa6450c40598476 0x169e122876c8533 0x1d3e01e87a3007a)) (q (w 0x1e8a3b6cba70b6d 0x1db43ecc78908ca 0x18243a787f709da 0xa3c3ec474f807a) (w 0x1d3c01e86090ada 0x1fdc1f387fa8e9f 0xf9e3dd861d0c2a 0x185601e87ef0e9e)))) (q (q (q (w 0x1fec5828b690f11 0x18543f787f70c22 0xf9c30a8b87007a 0x2c041f3c03d0fde) (w 0x1d3e10189d48c2b 0x58c29780af00d9 0x1db6278821316b6 0x1eec3ecc2410f45)) (q (w 0x18541f386090eda 0x55c5d0476d807a 0x23c612986fe90e7 0x184c3dd80590f45) (w 0xf9c30a876d0ff6 0x8243fb4059807a 0x18541f3803d00b2 0x166329864e807b))) (q (q (w 0x1a2104c2950941 0x1f8c38c82e51236 0x1a652a86df02aa 0x27b214acb530f99) (w 0xb96055849b143a 0x2b421f3c1310e31 0x126e1e280e10772 0x1ce10b804f00e5)) (q (w 0x2ec414a80590f05 0x1d9c5ab8b3a8943 0x185654d822110ea 0x105c5ab8b250589) (w 0x2a6c2e586150ece 0x1e74162c22100b2 0x1284110829500b2 0x126e539849a852b))))) (w 0x1a603481290e59 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,657604719426961424),(7,515044718053547161499015979150),(11,125355601207437),(12,108313439338637),(14,896324638145159302),(27,7932847631706153353351),(28,720660063086321799),(30,16979599447),(34,67),(43,3166850113202627131669033295454382120826470417),(44,42540468506028281408187563112458281012),(45,66498779238544706290983045),(46,6383334645262242160775),(50,77380587638366979531382953),(51,136350717116469),(52,19184392368112077570552935020390584084610814997977529485369360),(53,38552277361872608387087034337868374161),(54,1153060607593291950),(55,4422080338314117699579800034803847),(57,62871780441289932523380881),(60,1153045214564942031),(61,115457138711701986000461855),(64,9445854479156642119833),(66,1148557009710751933),(68,348491517697204491855658795427862783852702),(70,21270183520993844115684454984462073888),(71,14093884498192558989367),(72,125908847091925),(78,968373436358566035),(81,68916889154720540321357977),(86,99517413433477),(87,1139534415615656142),(91,954848893111279751),(95,86867257270295),(108,1843241),(110,139646433435701),(117,127557107744904),(118,138546787590185),(120,9445881522747390746814),(121,9408830389920510238877),(122,9224371956933029240979),(127,1108007568553951367),(131,1013430327111630998),(132,1153061709319823553),(135,139102651064525),(136,6641530511650326749316),(139,66498779238544706425299091),(140,127008962683044),(142,314474552489265612859512143894),(144,1139527817807241369),(159,9408947485158948462749),(161,8302003224201131188381),(169,9445746381770133455005),(176,2576128490155799620174094440783916),(177,1153061707910340784),(178,9297875169613139968124),(179,788222854261104785),(181,17614319690372888063741565640496234533),(184,9445872514449094074537),(206,8265100717857529208985),(208,711654512695975969),(211,1153045214430617760),(218,940873120095352198416701071405),(219,269902967459890680502558244892),(222,1108003719927357575),(224,135802303979684),(225,12483674284),(227,107598678058756990325727277),(230,1071984268623061157),(231,990910129817165977),(245,77380661420849018577494191),(252,17614096561584327188230061121174118446),(254,761196308224704645),(260,9445872493555956834461),(264,9445602263832808652945),(293,136352327180313),(295,11274723353),(305,117112082899092),(306,99516071190662),(307,999917328669024391),(308,999917328669073543),(314,122060220457095),(318,119860593524790),(320,106115557081245),(321,77380587570801439376154813),(322,103915996954781),(324,76473044606326222686257176),(328,657599221733957657),(330,5192923320576204598957445260959808),(331,99517749108884),(332,1153060607593193646),(333,139102516584605),(334,21270224100671354205007912149505785888),(335,348491185126477270096101668912207661834264),(340,1121518367436087431),(342,14905541226988472623148),(345,127008022667411),(349,106115691282591),(350,140200686117036),(354,348491518001383677669095058173370714030135),(355,1139510223205376148),(356,633902378470167539337812926622),(357,139650863194270),(358,1035950524204638342),(361,3969968228038110670021325696417984933622292512),(370,146467583489538958396360329687054286012370267698157193599086477400),(373,1108007568822427798),(374,139103590588564),(375,1031423831812808851),(376,70126147164355531113824388),(377,70126147096801536703266948),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(388,1031444175731146949),(390,7748727258272121426105486132363286),(391,8560316187478397616260),(400,114852675801898521180602428),(402,1035945575865442438),(410,76170591758968490734878868),(417,4685909879624235917343),(419,112709740839044),(421,113809252466820),(423,9408974512256620175567),(424,120406322233476),(425,21104030009139818081447655068085469228),(426,1139528917520195737),(428,106390194929471083827011616),(436,9445804950007913750725),(437,130302598054029),(440,725165861937610782),(441,487342838059039030530517150028707184369696),(444,9408902454662783434928),(445,2251609936497299083896645445173292),(446,9445881511203122577584),(450,127558449922184),(453,14093884498194371297374),(460,101553347880813606199631905),(463,68916630846258663591714948),(484,2596448045819607004784198146474006),(487,125908376821907),(488,12617996333166656798742),(490,140204712960220),(491,140202162692303),(492,2072825),(498,122060220711062),(499,702614871807893529),(501,123709488226454),(507,15495837029652341907482),(513,7121289985950399848601),(514,120410818699412),(525,1139531116677685405),(529,190088477591498983741049150878794394419573535186165918),(533,139101979811997),(539,115457138711701986202050622),(543,1139534415548555469),(544,314474553374930035569395687455),(550,135255434215631),(562,11274739765),(563,1071984270166769830),(566,77380587539282839457087657),(567,9113718510237695410329),(569,139102919499972),(574,21270102396309607776060446783033704480),(584,871548477969045276132096270416),(587,107603142445550652047007842),(589,8117526747124031733908),(590,21270142961123072312800723517537779734),(593,1427417853497886287820331148575534319357132822),(596,1044961022799421573),(601,140202431144134),(602,1139538264174731440),(604,136905774579814),(608,13208364209366676987945),(609,9076843046387410083975),(610,14020097521897922011165),(613,14093884498193632993367),(616,129757876101316),(618,139103724535960),(621,9335065928324133322873),(622,1144036915261579422),(628,77682671420237203461447816),(636,623989487689469876103349305497),(637,959372834039341206),(638,16711983319),(639,140204578291884),(643,1639378441399271468),(646,125907236135081),(649,77380034150470326601253037),(650,1139538264443338957),(651,626467786025566774630070681732),(652,1135037413527748780),(657,33551602663459632861003820),(658,125359158239381),(666,1144045712428351662),(667,5172640914601359921084297743900804),(669,1148557009710751925),(686,1121518367436087446),(688,21270183528423902203044975291021099040),(689,92919471218838),(690,12617996333166656643094),(694,1153060608197271740),(720,1040456870329131143),(723,116559507824695),(730,17114800297),(732,136349643374645),(737,140204444549313),(738,114852675792886372512571451),(743,633901773380113477760517120169),(745,9408969986663605567636),(748,959350843336884357),(750,8412530547011919970436),(758,314474553264218049226603929629),(759,21270224100671354684668300110414200870),(761,14093889002892771967038),(762,13023977846617617973310),(769,1153061708313116862),(770,7896021713497137275014),(783,108505815221896271958442072),(787,13208413748962578186278),(788,127005338443912),(793,6641544022998964535348),(800,136904298913985),(803,1144050657679908961),(804,1148557007630278815),(805,3547445),(806,314473343563590139808772784150),(808,3547421),(810,3547423),(811,32039854998555396720312336),(812,127558449938628),(813,120960709206164),(814,106115557138606),(815,76472712510885858941009944),(816,105565196853273),(817,3547447),(818,1044949475913965721),(819,3547457),(820,3318097),(821,38388006895680449608409117),(822,107603142589665840122880101),(823,9445602257236074406041),(824,127008492937429),(825,1008926177124515936),(826,116558031536260),(827,1139534415078768836),(828,1148557009039925461),(829,3449175),(830,3514711),(831,45943830283375361988681780),(832,864771401797632064),(833,1134987379439861884),(837,3514721),(838,1143994578694602878),(841,3416421),(842,3383655),(844,21270041497080665636306441369171525654),(845,959366238378950809),(846,2941239),(847,1643872141999194156),(848,2535600813381616266739538607964192),(849,9335097442526072922257),(850,1153045214564835488),(851,124826092412252981700476978),(852,963850593599782998),(855,38388007003775639376035900),(856,1153027620096704671),(857,1153061709319471277),(860,80273342496822),(861,684627416702812184),(863,21270183535851542438757256940415844384),(864,1008886589873487968),(865,16712122561),(868,8412530547010913353876),(869,9297848144166145523836),(877,63478263301691743875709853919997526078),(881,1148557008301629588),(883,8486529173794392449040),(884,9150242661430939549736),(888,1008889887535661109),(893,1148557009711014095),(894,810728206269186100),(901,1031445275242373253),(906,21270102391354220583183144566752149535),(910,8560316187477793742984),(915,8117526758668903694468),(916,124524082331790108523298904),(920,119860996194508),(921,689133764974657566),(929,140200686035104),(930,1148557006153965749),(931,7748727258272121498166378772488214),(932,1148555359436914878),(933,1035953269896061033),(934,1139534415078260870),(935,139101174472881),(936,1153060607123431581),(937,9445872504002324045969),(938,125352446558249),(939,9371914347487110922366),(940,959376134184804486),(941,8117526774614909689990),(942,1013416029299310728),(943,122060220211335),(944,1144031963700273247),(946,1376296),(947,23386869886708409259700872576754225952910318428212),(948,9335097462316812542088),(949,125908377272456),(954,8486258962214796730392),(955,21270102396309607776060447882813833248),(956,9335065917328211706009),(957,123157382897760),(963,125909182619784),(970,7121127828872801714200),(975,314470321470415540720478142508),(976,2535600813381616266737337705422877),(983,140203236311206),(987,8818588628804915822788),(988,1117012568181407864),(995,626462042299555346206033362968),(999,310373078685720791779062206161386184835104),(1000,76170776109298042581254292),(1001,127008023158934),(1002,42540468506031909292842911324951552152),(1003,1135012667871715449),(1004,14228070465),(1005,8265145769249180598430),(1006,96218610172040),(1007,1153049061848645807),(1009,1139514613868970012),(1010,83567246221336),(1011,16644751479),(1012,9445872482559229943961),(1013,945889557894546069224040095775),(1018,139103590449316),(1025,981902380337037398),(1031,141304223498304),(1035,389300641935232441916208542080267184160785),(1037,138553766912117),(1038,1144051210187161700),(1042,1153061709118496958),(1043,1144034165945630846),(1047,11275280449),(1048,8265105220903373578304),(1049,1008923972396064822),(1050,1008923978503233625),(1051,115457138711705835902058558),(1052,115457138711705834291126303),(1053,123151745196057),(1054,3383639),(1055,14093884498192760234015),(1056,3416445),(1057,115154907121677145612091424),(1058,21270183535851542844599138460688384032),(1059,2596457951153199336783898911285280),(1060,114362498228360),(1061,628937922377878391184207306804),(1062,123708347064456),(1063,9335169515514951745656),(1064,1148539965200285846),(1065,140754200477925),(1066,3383679),(1067,3137917),(1068,2596462903820604222816333502840863),(1069,1153052358101770376),(1070,117112082432133),(1071,117112082702469),(1072,138003004956805),(1073,1067452076055625780),(1074,869282149525799048),(1075,108203214782563847118823494),(1076,115759370139584047006679128),(1077,9445872482560035332255),(1078,990909030104211609),(1079,2097401),(1080,127557241962632),(1081,1153045212618367129),(1082,1148557007965921461),(1083,21270041497080665636292930020198055958),(1084,21270224100671354684636769964616515616),(1085,8264857501485405077600),(1086,2040039),(1087,9408852909568585900192),(1088,9445881510652762488991),(1089,17181909161),(1090,1062975421309026473),(1091,106692057435979169445593158),(1092,127008023134358),(1093,16980582615),(1094,123709354033357),(1095,9445881522749269713084),(1096,122060220391559),(1097,136350717378680),(1098,981897982155882520),(1099,42540427871884432384778036305640538233),(1100,15503843494),(1101,84122639171612),(1102,959366236768223379),(1103,954869236693827710),(1104,120960574922900),(1105,1153027620096778400),(1106,140752589652128),(1107,1157564204535513140),(1108,84122639188020),(1109,1116976830227611700),(1110,1153060608197492924),(1111,1153060608666992819),(1112,959366237774880791),(1113,1143998427991883828),(1114,633901773453891429808837828662),(1115,16711868609),(1116,103366241001619),(1117,117110606307475),(1118,16712122537),(1119,1153027620231151785),(1120,118210855846020),(1121,9445872513898734166197),(1122,9445881489758954447001),(1123,23203881083871903239408768961330814966572581658777),(1124,16712015912),(1125,1908776),(1126,139654620700759),(1127,77380587521264592254140585),(1128,21270224108092647469477738754936668191),(1129,86321931657268),(1130,123709689569415),(1131,127557107761288),(1132,105015844151461),(1133,1116972980930379896),(1134,968387732626989206),(1135,117111746961555),(1136,6641553030194527731764),(1137,954851641957023808),(1138,7895931627206777421888),(1139,1044941227764777096),(1140,725165861937872960),(1141,3449209),(1142,1130538760830238870),(1143,9335052421375286984858),(1144,116558434082869),(1145,17114800321),(1146,1144019321397502110),(1147,127005405552775),(1148,9445746390018014355616),(1149,8560158544446727987353),(1150,633901772789642017670159474848),(1151,9445872504002324045993),(1152,869294244422164616),(1153,106114214838408),(1154,9445872482559699689625),(1155,9076816019291618558130),(1156,117111746961556),(1157,114856107175521057925709940),(1158,1044961022799683748),(1159,9445881522749001547998),(1160,139100905971886),(1161,9445872513898734149806),(1162,871546361242042795309518037024),(1163,125358553636981),(1164,314474552489432276835339001887),(1166,9335160511064878760114),(1167,37480722203628425615786021),(1168,1153052362061512877),(1169,103670111835338168452448288),(1170,77380550686333686760734924),(1171,1108003720128938134),(1172,1153027619291390109),(1173,11342758033),(1174,1153027620096827559),(1175,77380550686333686760472748),(1176,1071984268623085677),(1177,314474553190408551085539557407),(1178,71939646596761015184359593),(1179,12080128025),(1180,12886376473),(1181,1139536611954204825),(1182,864776896871931929),(1183,1139534415078629529),(1184,9298023808193663434908),(1185,8560320698775009263749),(1186,138003474981060),(1187,17181909238),(1188,9408947493956987871391),(1189,1157562005512503348),(1190,7674606730971398152334),(1191,2596457951153051749317209468690461),(1192,1108007568553975958),(1193,92919471218836),(1194,7084252354570109820981),(1195,76169411045732989051043988),(1196,954849988260061207),(1197,118211795779732),(1198,12080586817),(1199,1153052362061488304),(1200,1026918033095172228),(1201,136351522816152),(1202,140203236270257),(1203,2040054),(1204,9445746381771072995481),(1205,1121493075581239449),(1206,127008694124680),(1207,16711950551),(1208,140204444410049),(1209,16712122597),(1210,1026924081684324520),(1211,1035953266741813302),(1212,2089209),(1213,91819959591047),(1214,815249399827603589),(1215,115457138711705833821364255),(1216,16712007905),(1217,2040033),(1218,1153027620231045280),(1219,1153045214430601376),(1220,1153060607928934560),(1221,1153045214095073440),(1222,136347495440437),(1223,9445602264932722991264),(1224,11274821685),(1225,124809670992077),(1226,959375034069352613),(1227,7859209275848755658886),(1228,38388007003775639510253630),(1229,103366240837765),(1230,83571004219416),(1231,14228070441),(1232,9150539907803579318313),(1233,1153060609606852796),(1234,1135023662987993209),(1235,9445881521098727366875),(1236,959382182505652377),(1237,77077322904563873509220500),(1238,16643530793),(1239,124807187701924),(1240,136352327729193),(1241,127244165425923023360950355),(1242,124806717800596),(1243,968391031027835033),(1244,1153052361860325552),(1245,1067447680156934276),(1246,126455716831366),(1247,16644571177),(1248,1044962121102721159),(1249,117658348609669),(1250,1153061707239112879),(1251,9482639885309171630216),(1252,115759369887351677789798432),(1253,114852638899398225093468220),(1254,9445872497403912102053),(1255,136347495243801),(1256,136349643374633),(1257,9445746381770133438623),(1258,139101174472878),(1259,1135011022027219100),(1260,115457101809195093984813111),(1261,959382179284066437),(1262,16644472873),(1263,136347495342121),(1264,16643432489),(1265,127008693616775),(1266,1134992872366907446),(1267,5866771764702901993526),(1268,9187523500931043066009),(1269,1153027619627049120),(1270,77380587534764394274947232),(1271,140754200363223),(1272,16712007895),(1273,135802303979668),(1274,9445881513402145570985),(1275,139642339319839),(1276,959366238378991749),(1277,1144052852475240513),(1278,810733703222796349),(1279,959382732328190084),(1280,5829855727764107403288),(1281,125356406153333),(1282,9445881489758954578080),(1283,123153423269913),(1284,7121204408210355830919),(1285,9445872513896452366510),(1286,1148553159809441964),(1287,139650795937950),(1288,77380587534779238151790760),(1289,959366238379032733),(1290,7932901679850289528979),(1291,77078171589914098054824056),(1292,9445872497403442348204),(1293,1148557007630377119),(1294,106393626312117862257115224),(1295,990909030104211613),(1296,87971199090823),(1297,68916926115772027462951048),(1298,123155503849568),(1299,139102516822221),(1300,9150589481488032718968),(1301,981897982156210240),(1302,124826313813719212006031422),(1303,1044962120297414791),(1304,9150553421901131186296),(1305,1144006672785547319),(1306,37480722203628425615786028),(1307,1148557009711120606),(1308,1148557008100319422),(1309,107598678076773038438522948),(1310,141295566192694),(1311,140204712566957),(1312,12953534641),(1313,141295700901952),(1314,21270183535851542438757254739848855581),(1315,990910129817165981),(1316,108312969494662),(1317,9335119979764321132676),(1318,995408230879887496),(1319,12618469214426132832278),(1320,76170185763930494244798588),(1321,1135012667871666273),(1323,1139532216055480374),(1324,999917325045055623),(1326,981902929958592644),(1327,631425590922509368908993396908),(1328,117110136438931),(1329,1044962121573073032),(1330,127008023117960),(1331,136354073288824),(1332,9445872502352050094257),(1333,14020097521899533074524),(1334,981897982156111924),(1335,21270224108098389977810386484313161760),(1336,2576175539736011340464119670374431),(1337,120960574496901),(1338,633902378211985201893505482950),(1339,1135026966690889852),(1340,138000857333908),(1341,959366237774938265),(1342,125908847075538),(1343,633902376256369086662053363742),(1344,959374484917608601),(1345,118211795656837),(1346,8560316187477793636484),(1347,127556637565063),(1348,15436906723),(1349,8560316187478465282246),(1350,123709487833223),(1351,959382182505652371),(1352,936857587298787463),(1353,106393183441624262893076512),(1354,115457138711705835902189662),(1356,9445881521099733713071),(1357,1153061709319676109),(1358,9408979010355534749844),(1359,9445881489759290073248),(1360,17114800360),(1361,959370086871089305),(1362,959370086870941849),(1363,87971199082632),(1365,123708212846745),(1366,113945981302062516437450784),(1367,16712007873),(1368,2040001),(1369,116010624778388),(1370,1035945575395221638),(1371,1153060609606852828),(1372,1153051262550024368),(1373,99516540985477),(1374,9445881489758484668569),(1375,1139548160517742812),(1376,8560320698775009042565),(1377,87971601784967),(1378,1004416529646256264),(1379,631425891714888518797667762206),(1380,5192928284427280445332645497987125),(1381,8301994206003068993669),(1382,16712122599),(1383,16980582646),(1384,950343643813716100),(1385,2596457949944125916191783693582358),(1386,87421443252359),(1387,959372835650085017),(1388,140752589668512),(1389,9445795942808658911401),(1390,9224480049372071608498),(1391,120960574963845),(1392,887312492832915590),(1393,1031445275242569881),(1394,16711999657),(1395,7084265880767993774144),(1396,125908511531156),(1397,21270041497080061025804663764105273366),(1398,2596388617443576047990273743249437),(1399,140752589668572),(1400,120960574455955),(1401,120960574529669),(1402,9445881521099197178046),(1403,1139536614974202025),(1405,106113140949137),(1406,1153061709118496990),(1407,5192928284427280121060277516501045),(1408,1843368),(1409,114852638899398225093468189),(1410,1148557006153883817),(1412,125908377288852),(1413,869282149525799060),(1414,968373436022988947),(1415,1040449725517054102),(1417,9445872506201683009693),(1418,1148557006153785504),(1419,1153061706366836926),(1420,92919001432212),(1421,123153423269953),(1422,968391028141875336),(1424,1044962121572974728),(1425,9335061429123894853728),(1427,123708347064473),(1428,9445804952206936891567),(1429,9445746397715199697049),(1430,1139534415213011140),(1431,2040023),(1432,9445795942808726134960),(1433,1153051262549876912),(1434,125908511531215),(1436,1044962121103302792),(1438,1035945575865442455),(1440,1139536612960837796),(1441,107598678058758090038738980),(1442,761196308224704657),(1443,1153051262079860905),(1444,83571004416024),(1445,10201538625),(1446,9150301217023463555192),(1447,12483698857),(1448,5608377720134768689176),(1450,108864805871752),(1452,633901773121823035230971568224),(1453,1153052361591488681),(1454,6641507992001781465140),(1455,633894821650741259777816928425),(1456,1031430429688012936),(1457,6494042136800291659911),(1458,54408155911284314405404804),(1459,633891798266078374155336319000),(1460,14228070453),(1461,2576175539736011340464119670366237),(1462,2251617368972795316747496375877660),(1463,1044931332159897735),(1464,1044949476048052359),(1468,9408956492908697215096),(1469,1139548160047980764),(1471,1008928926440464542),(1472,716156463525953590),(1473,16711950505),(1474,126457193283751),(1475,16980582569),(1477,815247201408360596),(1480,9408956494009484279928),(1481,9335065932723052249140),(1482,8560325195776425787526),(1483,129757741392005),(1485,1112516666678870180),(1486,9371662145907978174590),(1487,8560325171035266678918),(1489,2576175539736011340463570250334263),(1490,106114214838425),(1492,127006948868228),(1495,1153049063459512496),(1496,11275280437),(1497,8412526037911579992116),(1498,633901773232363874337260601368),(1499,633901773232363874337663254558),(1500,9445872504002324308144),(1501,8486529193585601749044),(1502,1153051262549614759),(1503,9445795942808659026095),(1505,8486529178192438960152),(1506,9335092932328100667540),(1507,124809201172684),(1509,9445777927860393476271),(1510,8560320698775479427205),(1511,8560329707623531487365),(1512,14227513369),(1513,9335047913926496256052),(1514,1116998268757663769),(1515,83571004317720),(1516,123153423269941),(1517,1153060607929000096),(1518,139103322153120),(1521,136352327729205),(1524,9445872482559699771552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725862,get4 s2725862 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725862 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2250c1310e25 0xb94377461594ae 0x31417a464f8e56 0x29cc24d83cb0192) (w 0x80c15f82e68937 0x1282329c14700da 0x1286395864f0ea2 0xe4c09980730db9)) (q (w 0x109423a871714da 0x194c2048429082e 0x1e02039c12505ca 0x4b403442e585ca) (w 0x128409586f70942 0x258c1478a1080d3 0xb9623b840905ca 0x1a44f680730de9))) (q (q (w 0x9143ce82e5024a 0xa5421c8bb104b6 0x1ad434988550d16 0x133c2d986ad0d56) (w 0x16c401e85870eca 0x2bfc02c40698b2a 0x1a43aa877280e7 0xa5612287a680d3)) (q (w 0x1a641780690ee2 0x2ec412287c70f19 0xfb41f887030ee2 0xbfc33942e580d2) (w 0xb9441787be8943 0x3a034c06907da 0x29b2007c07f03b2 0x277203fc28f0506)))) (q (q (q (w 0x22b44df8765051e 0xe7453642e58eca 0x142403f828f0c9f 0x27743b2407f9762) (w 0x194c55186f68ca7 0x91403f89a30af6 0x96c1728425082e 0x1d944df85b10eca)) (q (w 0x70a034c0690b62 0x4cc36a407f840a 0x4a43f142058dda 0x194e5408aa285cb) (w 0x11d22f3c9450bcd 0x28f21ccc9150732 0x1a42ea8765048a 0x1b236ac82f08d6))) (q (q (w 0xe4c20485570a56 0x14ae31c847b08ee 0x1db606e86391591 0x16631c80591095) (w 0x1cb23b8c0a90df9 0xb9616882e50fd2 0x1fa417282110341 0x2a45c04211824a)) (q (w 0x14c4a9872d01ce 0xb9609287190252 0x1f323b3c7670f99 0x9343ce477395fe) (w 0x212e31c8ada8f8f 0x84c48286390421 0xc0c33242118c72 0x22b61c9866589ca))))) (q (q (q (q (w 0x1fac52180590ecd 0x157c2d986ab10aa 0x175408d80c307a6 0x8ec1f68595007a) (w 0x18e43f440598482 0x1f023b3c19d0e56 0x280c2c38905833a 0x2ac57380e49237)) (q (w 0x1cbc3c1805314e6 0x2a9c06486fc928b 0x14c539814710ca 0x1644a2819d0e56) (w 0x20f434584770812 0x11ac01e86ab0d6a 0x90411d86d507da 0xc44443847a80b3))) (q (q (w 0x13ac332833d0726 0x157c48d830300a6 0xf412080590b66 0x1b541f6846b0b2a) (w 0x29cc0c287dc80b3 0x18e403681b900a6 0x102411086d5110f 0x16cc35a868b08ee)) (q (w 0xf41f685950b12 0x11ec45680590f3a 0x16242d986b50d16 0x11ac0ce8886928b) (w 0x1e7401e84770812 0x246c2d986b50d16 0xfb42358595007a 0x1e02443c0590daa)))) (q (q (q (w 0x14c44384eb0ed2 0xf44a280590daa 0x221e36a83ed0b2a 0x157c50188b107a5) (w 0x247c24a48b18b2a 0x246e1e182fd0932 0x3941d880bb0791 0x14c4ae80ab10da)) (q (w 0xfb401e883d1162 0x1ea21d8c8870daa 0xec435585b30b0e 0x1641f68595007a) (w 0x23ac45885b280b3 0x24543428689107a 0x165401e80590812 0x16644386d507da))) (q (q (w 0x14c275876912b9 0x16636a888700b2 0x1bf409480c90e55 0x2a9c05580a91136) (w 0x8ec029895301ce 0x29417243b1824a 0x1641d8812512a6 0x2b1c3cd40598daa)) (q (w 0x18943f442e5833a 0x18843b687728793 0x14523b4c0590872 0x2ac54e47738afa) (w 0x1da417287830e5e 0x10e421986d508d6 0xb9612080590876 0x32434681730fb9)))))) (q (q (q (q (q (w 0x22cc16380e5018a 0x1d84029823b0f36 0x10e436a83cd05ca 0xf243ce42e580b2) (w 0x10ec172824d0e5a 0x27e21e4c6d500b2 0xc143c089a90b02 0x14c45480e51702)) (q (w 0x10ec36a83c90e5a 0xb943da82e500b2 0x19fa02cc0590872 0x17ac02c85d50476) (w 0x21aa172c0591696 0x26cc36743c98c72 0x30c2ca87eb07a6 0x1aac36886da87a7))) (q (q (w 0xa941e9883d0cfa 0x18e41e488bf0dde 0x1bd41478595007a 0x1be438884390476) (w 0xb9402c86d507da 0x275435142e5848e 0x13c4104820502ce 0xb920b3c1250c72)) (q (w 0x1bda104c0591696 0xcea172c20900b2 0x2d0219dc4eb0606 0xb921e9c1750606) (w 0x8243c0467d84a6 0x2c143ce467d8cfa 0x1b4496892a8cff 0x5c44d146a3851e)))) (q (q (q (w 0x105c21287cf04fa 0x1d440ae86a30812 0x28f414783c91146 0xf41e685d50f3a) (w 0x16436a83ed08d6 0xb9412c867d0412 0x96433f87b480b3 0x82433e80590872)) (q (w 0x23f202cc2e50daa 0x1ae402e82bb147a 0x1b7c214805b022e 0x1e7438c87e30e5a) (w 0x49410486d50baa 0x4dc09581310272 0x1ca02cc2e500b2 0x1e6a02dc6210bd6))) (q (q (w 0x22b45dd405d8eda 0xadc061823b0c9a 0x1ce02c84af0daa 0x240c19e81ef1709) (w 0x25dc45a830300a6 0x84c31c84af098e 0x14c5de8902822f 0x1cec5db850913aa)) (q (w 0x1b543f4811700e6 0x18e402c84c9098e 0x2d9c1d3865e80e7 0x1424181884b0b9e) (w 0x18e40398bc3176a 0x131c26484af0baa 0x16c02e86d500b2 0x1a04239800880bb))))) (q (q (q (q (w 0xc0c054839d074e 0x1f041768665079e 0x132436a805d0df2 0x1354383405d80b2) (w 0x1eac11d879080e7 0x37606e879a82e3 0xf43f5823b0ecd 0x82636a83ed08d6)) (q (w 0x14c5d786290c29 0x20f442a80dd0412 0x1d840b8852b0d0a 0xf3410986390fd2) (w 0x16426383ed007a 0x17402d86d500e6 0xc0c5d4833c80b7 0x1765e78053079e))) (q (q (w 0x16c3c1823b0f39 0x11b420b8a6c80b7 0x15b442585cf074e 0x131c2ea8bbb10c6) (w 0x1b5412986390992 0x16c02c80d709aa 0x37612387aa80e7 0x16c06b84d500e6)) (q (w 0x129202dc05b0cc2 0x16a039c36506c2 0x1884162405b92ba 0x5c636a85eb0cfe) (w 0x26ba104c9050e09 0x5d457b86f9051e 0x1ea2104c2091276 0x8241e9827d8482)))) (q (q (q (w 0x16426486d508d6 0x28f4147856c8413 0x1754123879d12ee 0xb161048059095e) (w 0x16c16282590411 0x1c1c0ce87c285cb 0xf4e0558bc486c3 0x20f442a87eb0ded)) (q (w 0x10e4377852b0d0a 0x1be45a883c90426 0xf42ea836107a6 0x131c36a83ed08d6) (w 0xb9402d822100b2 0x20f442a830c8853 0x2fc29582a50d0a 0xf2410988bf0872))) (q (q (w 0x28f43da87ab051e 0x5c421482470f3a 0x1b541f6803d0baa 0xb9402d8059098e) (w 0x1eaa0b8c241017f 0x1b540b886f707a6 0x2fc12c82e500b6 0x18e45f48ba480b7)) (q (w 0x13243e040bf8426 0x8ec5dd41718f86 0xe7451542e580b2 0x199405f8a2708e6) (w 0xebc0d040bf8606 0x59c31c884b1626 0x12942be80bf0df2 0x142402c84c70606))))))) (q (q (q (q (q (q (w 0x2fe36a812505ca 0x212c58983af0dad 0xebc03544298c72 0x10a439786e1042a) (w 0x4c409581370606 0xf341728509017e 0x49402c84c70daa 0xb14123836080d7)) (q (w 0x16c36a846b00d6 0x1bdc58983e680d7 0x1eac4bb81170a12 0x1754035879d147a) (w 0x1ae02d80590daa 0x16c36a83b109a9 0x280437640bf80d6 0xa6c1e986f902ce))) (q (q (w 0x1b5402d80bf022f 0x8443ce40bf80d6 0x1b5408b84d5017e 0x1cb205fc06b00b6) (w 0x4ac123879d0792 0x1ac05f80d709aa 0x2ad2035c05b0daa 0xebc4a6833f005e)) (q (w 0x131c5e186e700a6 0x2fe4ae806a805f 0x2fc104893b0e0d 0x16436a83cd005e) (w 0x1ac09d8139024a 0xf4c5a4402f80b6 0x1ac09c802f017e 0x289a017c05b0daa)))) (q (q (q (w 0xe0419280090ee6 0x14c3328473067a 0x7fc5e540598606 0x2841e2405b8532) (w 0x1417c406b8772 0x203c5808068817f 0x11a2034c82f005e 0x80c0a685cd0fbe)) (q (w 0x11a208bc8c310ea 0x1b8c1db8b71062e 0x2ac43681490e9a 0x107c57788a5075a) (w 0x107c21f41498c6e 0x82605482f282cf 0xcda079c3b701e5 0x1dea108c3410052))) (q (q (w 0x1c0c01787bf033a 0x231a162c069005e 0x52447f83870a6e 0x59c5778b2714e6) (w 0xf345ee84f1075a 0x59e017880f083e 0x2294577811709b5 0x59c37c806d09e2)) (q (w 0x1a401783cd101e 0x281c162c2c5083e 0x1f5421142e5805e 0x84c20f83cd00da) (w 0xd861c6814d00d2 0x2d6c1b081170531 0x84c2788aef114a 0xb1406b8069079a))))) (q (q (q (q (w 0xb9420f802f101e 0x156433687b6822f 0x1e0c14c81ff16b6 0x1a4c27883ad04a6) (w 0x5c42c385b30d5a 0xb9420f81170f82 0x165401e83cd101e 0xb141f88069005e)) (q (w 0x45c0178b1a822f 0x18dc467829e8533 0x18dc4678896853f 0x2cc35d429f853e) (w 0xd861208116858b 0xec657782cd164d 0x23fc18b8149118d 0xeb45778b270762))) (q (q (w 0x2f7431b841f09e2 0x17ac03483cd0293 0xb44034829f0dee 0xa661b08299022e) (w 0xd861ce83a70009 0x45e08b82590531 0x19620f806516f5 0x1c0c02cc4eb00b1)) (q (w 0x45c034802f079a 0x19631b80648533 0xa6608b80690532 0x84c4258b3116b1) (w 0x1efc2728509101e 0xa640328259005e 0x2032032c069022e 0x45e032802f0512)))) (q (q (q (w 0xbc406829f00d1 0x45e08b82d100ca 0x45c2f581490e0d 0xf34034802f101a) (w 0x1a4383805900ca 0x37202cc065079a 0xb9202cc05900ca 0x2c04017c02f1636)) (q (w 0x1640b384d480cb 0xa7a034c065005e 0x37601780d70bd6 0x2c9c1c388ff118d) (w 0x18dc5ee8aef075a 0xb4426f80dd083e 0xf3426a806500d2 0x2862034c02f00b2))) (q (q (w 0x16a06ec911139a 0x16426f8637075a 0x194034802f083e 0x16e12087b4805f) (w 0x134c18185090949 0xbe0178059091e 0x16631886390f91 0xf12032c23d0f01)) (q (w 0x16ec2b989f30bbe 0xac42f840698156 0x1242ec41178b92 0x59e1da83e28293) (w 0xf0a144c2790d7d 0x17ba104c3cb0412 0x62e2ce82b50316 0x1ac44e9827f1481)))))) (q (q (q (q (q (w 0x7b44c7429993d6 0xb961298bd6853f 0xe1e37a82470f01 0xbc3de43b185ca) (w 0x105457743d38f76 0x964123879c87cf 0x108e22183e6882b 0x10a628882930bd1)) (q (w 0x1e221fc31307c5 0x112421f40798892 0xbe433b8730887f 0x14004800b05ea) (w 0x55c4c584231312 0x15bc476446d8c76 0xf4306882889b7 0x3ce20c80f289bf))) (q (q (w 0x10ba295c3f30fed 0x14de1e583c707f6 0x12436c80c50019 0x3a40718a21009e) (w 0x13e14982ba801b 0x17260be89b51285 0x173e2ba858107c5 0x9b413b889b0455)) (q (w 0x9cc1a145ef8442 0x185601787ee8687 0x18a622d845514d9 0x18de3c5802f0f11) (w 0x1ae2178c4e105e1 0x18844d144e1846a 0x10744c3464d8b96 0x198621083ca8cbf)))) (q (q (q (w 0x291a336c413090d 0x236417446778842 0x112407f467d85c6 0x1a8e22180fe8cff) (w 0xa8236ac15710fd 0x1b5e12f81b90582 0xf1a1f3c62307cd 0x2ac3f646238152)) (q (w 0x1b6e12087a48db3 0x1b8e01f80470d51 0x1a2373c4cf0b65 0x202034c88309e6) (w 0x259a034c0690c62 0x15cc4b3470793e6 0x8942ee801f078e 0x15cc4b9473b8e0e))) (q (q (w 0x1cee39d874d9612 0x24ac0df80310331 0x44c5ce82a102be 0x254c58c8ad70902) (w 0x16ec2b989f310da 0x5b42778ae50b7a 0x22cc034873b02e6 0x1f32034c79b0ff6)) (q (w 0x16f43da863f047e 0x20ac034871109de 0x208425c8acc8903 0x1c4412187b48973) (w 0x20ac03484810efe 0x93e127871080d3 0x214a240c30305e5 0x20742de473b8c7e))))) (q (q (q (q (w 0x8840c1863f0926 0xf1c2b986c28ea3 0x7e3a880a9003e 0xbaa240c4811611) (w 0x26443e646c388ae 0x7e415824f003e 0x2aba127c2350f69 0x20ac12787cd09de)) (q (w 0x115c413401f803e 0x1fec00f80688ea3 0x109c20c8004803f 0x1d9e12287b480d3) (w 0x91c3da47698efe 0x1dce30b847c8edb 0x2a3a080c3ff0201 0x1db400f477b8772))) (q (q (w 0x660ea80188edb 0x7f20eac05b003d 0x2b5c3cd41fd8036 0x7c3fd87b50476) (w 0x1db438881d50f9a 0xbaa00fc01f0ed2 0xd419f41d58886 0x14c2a681af173e)) (q (w 0x20241f7871112d6 0x7c27785bd13e2 0x1ed225cc4b9095e 0x21bc31f87cd047a) (w 0x188a25cc4b90efe 0xe743a84623860a 0x2945b888d702be 0x158c58c831b04ea)))) (q (q (q (w 0x2c7427887570d1a 0x2c845cf456380a6 0x8542b18001060a 0x14c0d781b30426) (w 0x20243da8a3309e2 0x20ac1f983ed0e22 0x11ac3fd801f0972 0x158e20c83c48973)) (q (w 0xbda330c0a50cc1 0x27fa043c01b010e 0x288407483c5002a 0x560a884210cc2) (w 0xfa2330c62b06f9 0xd342174751818e 0x10e45374757868a 0x127443c47698c1a))) (q (q (w 0x29741898004893b 0xe0c1b18a6c8edb 0x6e40c2477f87f2 0x104444d83c48fab) (w 0x215c4e547dd8812 0x1e223efc9fd011e 0x31c37e47e3883e 0x32c39547e9819a)) (q (w 0x203e1ec8798901b 0x2ee240ec3a314d9 0x405a48218756 0xe841d48a6c904f) (w 0x53c502866e8753 0x218e4bc879690a7 0x29a2435cab10f2d 0x20da43fc20313aa)))))))) (q (q (q (q (q (q (q (w 0x142c26848879392 0xcda44bc30909a3 0x22b633883190efe 0x12c0218b5d07c9) (w 0x22c619b833d0efe 0x6ca459c3cf070d 0xd440bb8b970a92 0xe9c1978a6d1166)) (q (w 0x244458831b166a 0xe1a0bbc30315d2 0x13343b181770cca 0xc0c04888ad0f22) (w 0x14c1c34177898e 0x29cc3f448ad94ca 0x22b43bf83871163 0x2eec5d986711112))) (q (q (w 0x21420bbc3b502ee 0x4ec3c148518c52 0x22ce5e98788915b 0xe6c53648b5873a) (w 0x1e24463c3630826 0x17602e8386919f 0xf1c5aa809b132d 0x1e6a46cc3b700a6)) (q (w 0x160c39585ab1232 0x292458c808b018a 0x14c0d988d90782 0x91c3c186f50426) (w 0xff41db878112ba 0x22e3c683ed0812 0x1e6c0c2862d10b5 0x240c48c81b30976)))) (q (q (q (w 0x1e040af872b0426 0xe1c3c680e9018a 0xccc1e082f50126 0x15fc1ff83b7060a) (w 0x106402e85a10116 0xebc3c683ed0812 0x1e240bb878b119e 0xe4c45a8799098e)) (q (w 0x22c46c83868117 0x1e24263805d0b42 0x22e4ee876280bb 0x2d5202ec5b100ba) (w 0x14c46c8ba5006a 0xc0c3c082470dea 0x1e0a049c4cd0ec6 0x2eec04984bb92ba))) (q (q (w 0x193c3c4805d0f22 0x16bc0b3405d86c6 0x15fe3168afc8127 0x1dfc2d0c6710f11) (w 0x15fc09a878290b7 0x15fe20c83fd0e2e 0xe8c09f88ad0db9 0x16ac2bf8a6d085e)) (q (w 0x1a2c23a84390f36 0x16cc23e872b0d6a 0x1e2c2ca87150f12 0x1dfc204839310b6) (w 0x185c02e858506c6 0x22d43cc83ad0f1a 0xfb42d0878a827f 0x1dfc1d6878d027e))))) (q (q (q (q (w 0x15fe1b1864e827f 0xd422d0c43d11a1 0xc9c1e3809b0152 0x15fe2bf83b50636) (w 0x15fc1f286230fd1 0x1bd43c58789076a 0x15fe3bf83f307da 0x15fc42dc8c70f19)) (q (w 0x2e943c1457f8f12 0x6243cf876304de 0x189c4338503030e 0x14040e584a50f1e) (w 0x1aac420869514d6 0x182c35785b30d5a 0x2144175879b0ae2 0xfd42c985850f0a))) (q (q (w 0x4b43b941cb8f02 0xebc1d686dd0f1a 0x32c39585850726 0xcb41fd81cb04df) (w 0xd8c188876d064e 0x1e442c9857f0efe 0x1e64204805d027e 0x9bc1f241cb916a)) (q (w 0x1e643bf84090396 0x1e442c9805d116a 0x1dca0e5c57f027e 0xeb436e878d026e) (w 0xe4c0e586f5075e 0x22d43cc85850812 0x4fc3c8859300ba 0x3cc40e41378afe)))) (q (q (q (w 0x4d439586dd0e2e 0xe4c23e87150276 0x164c2c283630812 0x1e242bf813f0f22) (w 0x186402e81370f16 0xb9a079c8b50f32 0xb0c31686030a82 0x3cc092872b0f06)) (q (w 0x1e3430b847d0e2a 0x1dfc2048393118e 0x164c45a87990b0a 0x1e242bf813f0f22) (w 0x3ce02e81370f16 0x1ad4345849110b5 0x3cc3cd860b0b66 0x15fc09b878b0f12))) (q (q (w 0x17409f87910b26 0xe4c45a87990b0a 0x104c3c4405d8812 0x3ce3c683a90f1a) (w 0x16dc2d2853f0bf9 0x1743cb877f0b4a 0x6d4291413787fa 0x16641bf81e50b8a)) (q (w 0x47c41b85f30ab6 0x1a1432a884110aa 0xabc23c868f0d0e 0x4ee2e0861b087a) (w 0x1e0a09fc4190f11 0x1740dac86b126e 0x7964ec87808397 0x9be3428855101e)))))) (q (q (q (q (q (w 0x2ec065813b0e55 0x203c3c985a905d6 0x10e413784788277 0x203c30d813b0f16) (w 0x4fc38b413b8dea 0x72c09d813f826a 0x10241c981370f36 0x1e0c3cb80f30efe)) (q (w 0x59a09bc05d10d6 0x4dc327413b8b52 0x7943cd413786c6 0x11e20b3c80f0b4a) (w 0x2764368868b027e 0x252c30d84090872 0x3cc1b1839314da 0x21ac3c18797101e))) (q (q (w 0xe743c0813700ba 0xe0409d842c826f 0x27c209fc363069a 0xfec2d483e3065a) (w 0x1754235813f14da 0x4dc3c58363101e 0x1dfc02e879701e6 0x10f440683e481e7)) (q (w 0x28b43cc41378866 0x154424c86390d22 0x14d40b4818503ae 0x1e442468b6f0366) (w 0x57c109879b0f1e 0xebc4ee876301ce 0x1e343958611056e 0x1bf4536844308ae)))) (q (q (q (w 0xccc19881771406 0x29404d82fd05fe 0xf0c3cd87970f02 0x163c2d685a9078a) (w 0xf941f484330706 0x24453988b11112 0x212409fc3b501e6 0x1bd41ee81cb80a6)) (q (w 0x102448d41e5848e 0x11ec23b835906ea 0xed40bb87170252 0x280c3c7878506aa) (w 0x1a7a137c7990c6e 0xb0e51a85070a42 0x11d43c48b2d0f19 0x1e5c31b835d06ae))) (q (q (w 0xc9e17e8799101e 0x1e34123826f0de9 0x171c2b385f3165a 0x18dc15b859d0be2) (w 0x20e43cc880f0f2e 0x1ad434586ad0d26 0xcb6278808a84df 0x16cc17e826f0f11)) (q (w 0x167441c880f0f2e 0x724161426f8926 0x1e1413784950932 0x159c2f981170f26) (w 0x1a4c15b85f10b8e 0x203c3cb85b30d5a 0x2afa08bc59d1072 0xd7c23a878d083e))))) (q (q (q (q (w 0x1e2424a850106b6 0x16fc3cc8117064e 0x1a4c15b85f10ace 0x16cc35a868b0d5a) (w 0x167441c880f0f2e 0x115c22e8a6c822f 0x1e3445384228393 0x175440787970c6e)) (q (w 0x33e06786fc84df 0x1e5c31b81770f11 0x21fa161c5d5101e 0x2cd45e943278c72) (w 0x203c3cb86370122 0x3a048c7890baa 0x3e100814b00e2 0x2142038ca490679))) (q (q (w 0x1e5c31b83b5021e 0x2b420a5c5d5101e 0x43c3c442018092 0x203c3cb86370667) (w 0x26c37e43558baa 0xd76539865b06af 0x28da1afcbd315bd 0xccc3b6437f8b5a)) (q (w 0x1e5c31b841b0753 0x120a1fac5d5101e 0x1e3445383ad1726 0x106e00e88ee87f7) (w 0xfcc3c4835d0de9 0x175440787970c6e 0xf0c20d876c86bb 0xc6c3c483b5021e)))) (q (q (q (w 0x175440787970c6e 0x106c32d87888837 0x175440787970c6e 0x18dc18984331166) (w 0x108e2ea880f0f2e 0xc6c18988b306b9 0x175440787970c6e 0x187430f8866885b)) (q (w 0x286c1bf87830a36 0x244501878f0586 0xc643c885930622 0x18dc18983fb085a) (w 0x11f62ea880f0f2e 0x1e24204841b0cb5 0x1ad4345841b88ee 0x11f43cd86110b66))) (q (q (w 0xb0c1fd8133085a 0x164c18980911406 0x1e5c31b83190f22 0x72223ec5d5101e) (w 0x1c5c211847d0666 0x203c3cb863707ea 0x1e0a0e4c6dd0baa 0x45c3c043f5905e)) (q (w 0x16cc3558855022f 0x280c161842d0c22 0x1e3c18c87910b26 0x10cc0e4872b0122) (w 0x175440787970c6e 0x108c13783a88847 0x175440787970c6e 0x1e6c0a587888753))))))) (q (q (q (q (q (q (w 0x1e5c31b83df0752 0xb4a0a5c5d5101e 0x11ec21b879f03f2 0x10f4157807b06b2) (w 0x146c0f0837f0f36 0x1a2c4338373096e 0x199c349869510aa 0x1adc35686ab0d6a)) (q (w 0x1e4c3c2861d0b66 0x164c1888a030586 0x1e3c18c8791091a 0xfec096842d0122) (w 0x1e5c31b83130296 0x72439585d5101e 0x10f420d407b8dba 0x219c28d837f0f36))) (q (q (w 0x1aac35a86950d16 0x280c3c782c30b66 0x1e442c983110122 0xfec096842d0632) (w 0x1e5c31b83130296 0x72439585d5101e 0x13c4425412d8dba 0x17a4122805d0ec6)) (q (w 0x16b450680850a22 0x4b4308879b0f02 0xfec03d87830c72 0x1e5c31b83130296) (w 0x1d8a02ec5d5101e 0x28343a984f1048a 0x1e0c3cd87810b5a 0xebc304861d0c22)))) (q (q (q (w 0x18dc18983fb00ba 0x1ee2ea880f0f2e 0xca43b684730f11 0x15542ab850f025b) (w 0x1741d78639042e 0x1aac34a88670a36 0x10b4501807b0b66 0x2443c7831307f6)) (q (w 0x1e4416185930622 0x203c3cb86370632 0x20bc3cb414b8baa 0x52c3c185d5101e) (w 0x154c24b81ac8297 0x52c278821500a2 0x219c25b851b030e 0x1ab435586930d2a))) (q (q (w 0xfec216807b0b66 0xc4c1888a030586 0xc643c8848d0b26 0x175440787970c6e) (w 0x1741d780910f1e 0x1404304855880f7 0x1a4c3558a3b0b66 0x61c31386970d2a)) (q (w 0x13c41d785931256 0x12d43b6414b842a 0x52c216878d04de 0x854028834105fa) (w 0x280c3c782c309e2 0xc643c883110122 0x1e5c31b805d075e 0x1e320a5c5d5101e))))) (q (q (q (q (w 0xfd20e4c14b1602 0x17544078797042e 0x1ca20f0c14b00ba 0x219c3cd86950c22) (w 0x155c410851b0c52 0x244501878f0586 0xc643c885930622 0x175440787970c6e)) (q (w 0x10b403d805d075e 0xfd202ec1c903c2 0x203c3cb805d0c72 0x18dc096814b0baa) (w 0xccc2ea880f0f2e 0x175440787970c6e 0x29b43f1807880bb 0x1e34453826f06aa))) (q (q (w 0x175440787970c6e 0x7cc459891280f3 0x172c31b837f1472 0x203c3cb879b0c42) (w 0xccc314407b8baa 0x1e5c31b879b00f6 0x33a03dc5d5101e 0x33e22b83e51122)) (q (w 0x4b64ee81cb0ec5 0x4fc1ae832d16e1 0xfcc3c486f517a6 0x203c3cb805d0c6e) (w 0x1e3a09fc0790baa 0x16cc3558855022e 0xb0c03c8611027e 0x1ec2c880911406)))) (q (q (q (w 0x45e2ea880f0f2e 0x18dc3c483b506bd 0x4fe2ea880f0f2e 0x4fc067833314d9) (w 0x17431b81170e56 0x33e2ea880f0f2e 0x1ec0678137070d 0x1e5c31b805d00f2)) (q (w 0x2a2a03cc5d5101e 0x27743b184f10396 0x1bd41ce834500ba 0x1e40488781048e) (w 0x175440787970c6e 0x14b422d837e80bb 0x175c5b6838a80f3 0x1aac12e884110aa))) (q (q (w 0x16cc4cc86af0d5a 0x25ea03dc5910b82 0x19ba048c2d111c2 0x76403140cf8426) (w 0x53c44d80de80c7 0x37e018803f0e2e 0x21543f5862d0f35 0x10ec23b8685107a)) (q (w 0x10cc55641178c12 0x1e2c0bb8a590b66 0x16143048597022e 0x45e435805d0f32) (w 0x296409bc1e50379 0x45c1f6878b076a 0x21ac02e87990822 0x1cac07280b9005a)))))) (q (q (q (q (q (w 0x2444bd8125028e 0x4018803f0f02 0x37e06f8103000e 0x2e421981770eed) (w 0x16142088b1914b2 0x4003805d0f32 0x1e042cb8031005a 0x244094810310d6)) (q (w 0x185c02e8798805b 0xb6048886b005a 0x9b411982a5117d 0x15a434786bf0cc6) (w 0x104457584770ad6 0x30c3cc85850c2e 0xb43c586370876 0x1e042cb81870252))) (q (q (w 0xb606f809110d6 0x4da05cc0311411 0x1e2c3c48275076a 0x2e4395802d07da) (w 0xb6048878110d6 0x37c01680cf0e2d 0x226c4a9402d831a 0xfc01689028123)) (q (w 0x2e62d68a0c805b 0xcea067c323161d 0x6d206fc043062e 0x1bd408bc781048e) (w 0xfa42d4812c826f 0xed418d8137019a 0x4fe029808a825b 0x1fa20a5c0a913b5)))) (q (q (q (w 0x16c409f41778092 0x26c195895a827f 0x52c1f480290dfa 0xed409f87970b52) (w 0xc144ad413f82ee 0x3920bbc7e90152 0x4fc0968b1d0ee2 0x20c17b412d82ee)) (q (w 0x4ee09d82a90aba 0x2cbc3cb812d070d 0x4e4098807a827f 0x16cc35a868b08ee) (w 0x18442c883f30b0a 0x1c41341778822 0xf0c00e84068393 0x72e07b8a14803b))) (q (q (w 0x2a6a0ecc5850641 0x7cc48741e18c42 0x7962e586011226 0x163414441f38c42) (w 0x7e62e084110c1a 0x112c2d680af03c9 0x1fbc01e87ed00f2 0x184c30e87f90ff6)) (q (w 0x1c2057c6090c32 0x2192038c2b30632 0x13242d942178196 0x9be2c987f1122e) (w 0x241a13ac1351489 0xeec48e4289877e 0x5f418584aa8553 0xb0e18484a4855f))))) (q (q (q (q (w 0xf1c1e184190391 0x28416242d3876e 0xbd426b833c858b 0xbfc075430985ee) (w 0x6de12e81b681d7 0xc2e209841d0f71 0xf9a190c41f1645 0x2ac1624323888a)) (q (w 0xca63218872858b 0x1aca196c0b30b91 0xeec35143338c42 0xd561de87508677) (w 0x4220ecc60b03b1 0x18e42b641098c4a 0x1b631c806c86b3 0x6da1aec5870dcd))) (q (q (w 0x13dc29141b789ea 0xa0e31c828286bf 0x168214cc6430531 0x186c13a43738c1a) (w 0xdfe307888684eb 0x2b621c3c3ad0cc1 0x13421d4c64302ae 0x17444d343bb8602)) (q (w 0xfe445243bd8c56 0x24921dfc1570752 0x27ec3e6436986d2 0xf9e4b2866087bf) (w 0x15dc27f81e7097d 0xe841c843f58b56 0x183420888588723 0x106e0dc894087f7)))) (q (q (q (w 0x1e7c0f1837506bd 0x185c4cc838b08ea 0x31c06686c086bf 0xe2e053823086eb) (w 0x1fca211c09f15e1 0x111c336442d805e 0x48e09182ca886f 0x29f2223c8f90709)) (q (w 0x1b2a23dc3b70826 0x8542a9447d8092 0x59429a815f075e 0x1b244a985190eae) (w 0x5b40b9826310da 0x27a420d85730aea 0x16d43e887070b76 0x2b944c1819d09de))) (q (q (w 0x9043e541658ff2 0x59441487b30837 0x674029875c8907 0x202241c7f90906) (w 0x1df2040c8290c7e 0x1fe4241808101da 0x52c2c0897c8103 0x2aec5108682892b)) (q (w 0x18b41be449794c2 0x334063868286fb 0xedc209886c8933 0xa5c24189948957) (w 0x2ac1e580150d36 0x56409886d0b02 0x204a24bc0ab092d 0x5421084831602))))))))) (q (q (q (q (q (q (q (q (w 0x125a00ac0ab1026 0x298423e442194f6 0x11f605580e51632 0x11f44db83050931) (w 0x1ecc11e87ca892f 0x240404044998efa 0x11f406d80ab0932 0x67420d40818842)) (q (w 0x1ecc00a846b0102 0x2dbc0898726802b 0x2ac5c584f30e0e 0x20a424b89c302ca) (w 0x11f406d8081002a 0x1df200ac4210156 0x2ac3d98483047a 0x540a387cb027a))) (q (q (w 0x4c55940158842 0x1fe2009c0ab0296 0x138c5114015802a 0x218c12087808103) (w 0x59605280e88297 0x76220dc4f11601 0x21043498505038e 0x1abc082807a838f)) (q (w 0x23ac20583f708ee 0x10e41f686b50d16 0x1e24096878a80f7 0x4161f983ed0dea) (w 0x76617f8aab1601 0x1fa1fbc62b15dd 0xe24492407f841e 0x4b60968788841f)))) (q (q (q (w 0x102e2be8ac105e5 0x22f20dac5b10369 0x3cc10483c30ae6 0x1bd427383030682) (w 0x1943c14421836a 0x24c2032c5b110d6 0x9ac2eb8389169e 0x21042e0833f14da)) (q (w 0x3cc20c8113021a 0x1b343cd81230b16 0x2c643c787dd078a 0x15d40b385a50122) (w 0x2424210856f0ae6 0x13cc3c485bb014a 0x186c032876300a6 0x1e0c40789830f1a))) (q (q (w 0x2cbc3c585b110d6 0x19638b81b50dea 0x1e3c11e86650ec5 0x1f7c23c858b0726) (w 0x1e043cd868b0872 0x259c0b385a50da2 0x2cbc3c5861b0f12 0x4d408181b50dea)) (q (w 0x10442d8886b0f06 0x260c3c6880f00ca 0x29ac0db85da80cb 0x24630585c10b0a) (w 0x3ce321814d1149 0x103c23a835b0bad 0x2c640a483568207 0x22e032808a8247))))) (q (q (q (q (w 0x5260a381fd0c65 0x198c33d85650465 0xadc0b3c6d30d9e 0x2ec0a4872b107e) (w 0x2e9409181b3030e 0x84c1d888f700a6 0x1e042cb82410f06 0x1e5c02e8799020a)) (q (w 0x4fc3c5843900ca 0x17604584f10f1a 0x66418283030fa9 0xb45d281b3172a) (w 0xb602984f10426 0x1e0c045805d0762 0x1e5c3c0813f0482 0x1e6a02ec78900ca))) (q (q (w 0x2af2091c05d0296 0x22c25d813f8c5a 0x1c5c09b805d0f36 0x18dc3cc878d0822) (w 0x5260328797079a 0x48c3c1862d14fd 0x4dc02e879b0116 0x14044fa802c8247)) (q (w 0x4a42b488450f12 0x18b409f871715d6 0x22c08285970426 0x185c2c2805d0f36) (w 0x1e5c1e686370f32 0x30c0a4813700ca 0x1e34091843b0f02 0xb603287970976)))) (q (q (q (w 0x4da02ec1dd1375 0xb6016878b025a 0x19603284bb0f2d 0x1bd4045c3291601) (w 0xb60168065022e 0xa3c19389751481 0x6743f640658426 0x228c08bc157020b)) (q (w 0x45c14f8ba48247 0x41208bc1230cba 0x1a92082c1170c86 0xa0c2f24117889e) (w 0xd9419188028247 0x107c33c848b034e 0xb2096c6090fda 0x8ec3d241378e86))) (q (q (w 0x2a7c0a4c02d027f 0x18643de86091602 0x1b52096c12d100e 0x1974016414b888a) (w 0x6de12387a4836b 0x7763b782450f49 0x185c3de8807162a 0x4b609687fd0c3a)) (q (w 0x1ff44038bdb0fd9 0x4b440486110c16 0x91c380412d8c12 0x1e94096815703fb) (w 0xa7e12987008507 0x184440488750291 0x22fa0a4c2830ffa 0x172c58b81230bc2)))))) (q (q (q (q (q (w 0x1fb421284171006 0x1ff430888090292 0x1dba091c6090506 0xaf2091c123048a) (w 0x4b409182d50666 0xa0c3fe86111012 0x135c1f341238f4a 0xeb45af4149875a)) (q (w 0xb4447281fc8507 0x4b409188070c2e 0x1b6c3de412d8f4a 0xa3c016412d825a) (w 0xf430b87f885ab 0x54123870e8647 0xc9e01787b3005e 0x22199c0a114a1))) (q (q (w 0x1fe219dc33b0cfe 0x285a1abc71f0822 0x225c515435b88b6 0xf9e06680ce8763) (w 0x1252210c5d30059 0x194174447581b6 0x10ec39a428f851e 0x21dc2b4829c88f3)) (q (w 0x3d4460447d8872 0xbaa07ac5d108aa 0x2282241c5ad08aa 0xc5c19b448b883a) (w 0x125e570895a892b 0x70c15e84ff04d5 0x2640638b188933 0x12de0298b60896b)))) (q (q (q (w 0x20021b6c36d0a31 0x1fb225dc5950b26 0xed444644d187e2 0x944268b0089e7) (w 0x13fe21e883689eb 0xb2283c41116d5 0xc9c3fc45219416 0x543874327900e)) (q (w 0x1a2c081835e8a47 0x1ad403d884110aa 0x9ec13886ad0d56 0x16441f686af0b66) (w 0x10442e085850c22 0x5e60bc838a80f7 0x23ea138c4110e3d 0xf4091435f89e2))) (q (q (w 0xe2e008834a8247 0x1ff2216c42d1001 0x80c170452d8c2a 0xd4e20783528407) (w 0xf42207c9831025 0x34406745359246 0x150609981f88a7f 0x1fc2223c3ad088d)) (q (w 0x76c28c455b8b16 0x87c050822e83b7 0x125e24b802c845f 0xa722aec0cb11b9) (w 0x167421e82b70252 0x159e55886f88acb 0x27022b1c3b70ac5 0x8ac01644c38986))))) (q (q (q (q (w 0x15ae11f87ba8457 0x2fa2b6c02708cd 0xe6e1d2839b11aa 0x4e42d182ab08f9) (w 0x2fa09cc3ef0182 0x103434c40bf8012 0x17d423b43a5886a 0x10d655887ba881b)) (q (w 0xb22bfc3051729 0xed421f428d851a 0x2a94016443f8b52 0x304098849c8b33) (w 0xcd224ec43907de 0x2c2a2d0c5790ba2 0x29448445a38196 0x1576189855c8b53))) (q (q (w 0xb9e173874f05c5 0xe1a104c3030411 0x19dc016438789ae 0x2c6058802c8b6f) (w 0x16fe2978b290bfd 0x10a210fc21f0059 0x25643d144298c72 0x20f415282bb061a)) (q (w 0xca437f430d90aa 0xb1a268c83509a2 0xb41328ba5031e 0x91c11d88f70dfe) (w 0x84c01e826f085a 0x1bfc49d83cd09a2 0xb1e11d802d048e 0xb2216c0cd0fa5)))) (q (q (q (w 0x8a4016416d82da 0x8b6116802c8453 0xb2056c0ad0059 0xa2c016427f84fe) (w 0x2ae055802c8517 0x2d2118c2310059 0x26401640b58442 0x286050802c8133)) (q (w 0xb2053c0a70059 0x5cc01640b38166 0xa8e11082a282e7 0xb2112c2250059) (w 0xa1c016421d843a 0x5d60ba802c850f 0xb20bdc17b0059 0x2184016417d82fa))) (q (q (w 0x5fe110817e8b8b 0x6120c1c2210305 0x89c01641858442 0x171e436802c844f) (w 0x24e2274c4e90059 0xa1401645c98442 0x174e4cd802c850b 0xb22f8c9a90059)) (q (w 0xa5c01645f3936e 0x17d64ab802c852f 0xb2300c9110059 0x8844eb460f936a) (w 0x27604e802c8c2b 0xb2302c6050059 0x1924016461f947e 0x18a6530802c8c4f))))))) (q (q (q (q (q (q (w 0xb2319c85f0059 0x14ec01646379426 0x192655d802c8a77 0xb2327c7450059) (w 0x2b8c016465b948e 0x1996570802c8cbb 0xb2333c8c30059 0x994016466d961a)) (q (w 0x19be4fc802c84cb 0xb233bc6c90059 0x8841794679913a 0x19fe541802c85e7) (w 0xb20e7c1cf0059 0x1d6c01642ef85de 0x1a1e4f4802c8d0b 0xb20cec19d0059))) (q (q (w 0x1d64016439f873e 0x1a4656b802c8d1f 0xb234aca7b0059 0x1de401641c18382) (w 0x1a664d5802c8d2f 0xb2051c0a30059 0x2a7401642c98592 0x1a7e5b0802c8d37)) (q (w 0xb2351c22116c9 0x27cc01646a59172 0x1ade582802c8d67 0x145a14dc29b0059) (w 0x12a401645178442 0x1afe551802c8953 0xb226ac22109a9 0x11bc01646c99432)))) (q (q (q (w 0xf261e4802c88df 0xb206ec0dd0059 0x17bc01646538ca6 0xcb6196802c8bdf) (w 0xbc214cc2990059 0x88408842f18442 0x1ae035802c8223 0xb22eec5dd0059)) (q (w 0x22ec01646cb8ef6 0xabe157802c8dab 0xb2169c22105a5 0x8840e442c5858a) (w 0x12ae255802c8393 0xb200ac0150059 0x88420546dd94f2 0x1b9e559802c8817))) (q (q (w 0xb2009c0130059 0x148c01646d98db2 0xa3e147802c8a47 0xb2082c1050059) (w 0x8bc0164327864e 0x5e60bc802c845f 0xb223ac4750059 0x19401643338666)) (q (w 0x1206110848080cb 0xb225ac4b50059 0x12dc016435f86be 0xb650f802c896f) (w 0x1fca104c2210411 0xcfa110c7f710fa 0xeb432188a50102 0x8ec082408182ae))))) (q (q (q (q (w 0x1dbc0fe87a5020b 0x21a454a41fd8f4a 0x3f237ac60b0b22 0x3c0da43ff87fe) (w 0x1b5c16c81f4801f 0x13120dfc1bf0542 0xa8630684111086 0x9d216cc23f0f61)) (q (w 0x20622afc55f0ad2 0x2a44493427d84fa 0xf9400e800a8ad3 0x2b7c08880b507d6) (w 0x7627983b50ade 0x25bc079841511b5 0x6411440f3858a 0xac2a5807d00c6))) (q (q (w 0x1d7c2ba83e5150e 0x661d6833b0636 0x91c031cb4b0df1 0x7543b683e88a97) (w 0x220eac33b01a6 0x41e18d83eb020e 0x1214321801902b5 0x2b7c27983ad15de)) (q (w 0x41c1f083b50786 0x2b7c1e180b505ea 0x6627983b503aa 0x2c221801d05d5) (w 0x1c035808307d6 0x19fc079401d89e6 0x2b7c05a40f3951a 0xed400e801901e6)))) (q (q (q (w 0xbd406681068033 0xed4539809b0786 0xe44004401d89e6 0xcfc085853d080e) (w 0xac1d68aef090a 0xc6c08383e1004a 0x7400c84f3076a 0xa4435d402b8ade)) (q (w 0x27c2db8af30056 0x50a015c01d0032 0x27c01581d5075a 0x13cc1da801d0032) (w 0x16e200cc3b5078a 0x190c5a3401d85ca 0x21343e481db034a 0x2c0411f86d5045a))) (q (q (w 0x742e7870d0f62 0xfac063808315d2 0x1db4005843f0892 0x6420f841d0826) (w 0x84c0ed8b468057 0x2c042a586d50c86 0x190c1098b4681e7 0x31c00e80f2820f)) (q (w 0x20c574802b087e 0x1074209800b07d6 0x1992079c019083e 0x41c2ee410b800e) (w 0x1bdc08581db082a 0x107c00e802b01e6 0x31c2e7843f0006 0x1db422483c715d2)))))) (q (q (q (q (q (w 0x104c00583eb0106 0xe1da8019083a 0xf0419c875f0715 0xc27a80d2803b) (w 0xd2a015c31307d6 0xc4c1da801d10ba 0x640158a8d003b 0xae22483ad0006)) (q (w 0x112401582670039 0x761d680030032 0xbdc17a841b066d 0xeb400e8009000a) (w 0x64209841d0006 0x664c187f68007 0x1fec44f862505c1 0xae31a8882803b))) (q (q (w 0xb84355830d0039 0x10ec31c82c706be 0xf416a81470e6a 0xac3fb86970fde) (w 0x1fdc12384d10dfe 0x18e41478ab10f46 0x6ca00ec7ed0426 0x7447b805300e2)) (q (w 0x1d9426380650dfe 0xd742d987f3048e 0xd643f8891704de 0x372015c59705aa) (w 0x10f423b892d0812 0x2e9439a87fb0366 0x13c4092805311c6 0xa3c37f83c90d6e)))) (q (q (q (w 0x91c122876500ca 0x1a2c31c82d505a2 0x181a015c02b0d6a 0x2a12038c5fd05ae) (w 0x6cc0b986750636 0x14c25a821309e2 0xdac157806081a7 0x183c0a781550516)) (q (w 0x12418382310042 0x17f206ec17d0c92 0x3ce2d685d108aa 0x41e20e84131455) (w 0x69a085c5750459 0x50e1a2834d0862 0xc0428584e30949 0x10406680e0834f))) (q (q (w 0x6c0eb817e81c3 0x15cc5cd84a5078e 0x5d425641d58ae2 0x18b410141db89d6) (w 0x8ac2c08b088407 0x4a41b9426f8156 0xcc52685368523 0x1aa410080e50eba)) (q (w 0x19741e780dd1612 0x9bc14682d50606 0xd02019c7bd0156 0x1ac206ec4e306c2) (w 0x13e31c82e7009e 0x2012137cab10f79 0x2ac440242af9306 0xbbc37184e8858f))))) (q (q (q (q (w 0x16ea16bc805046a 0x201427782d70ae2 0xb9e45e880485af 0x1af43998855107d) (w 0x2ac33789cb0cee 0x162c3fe87ed0bde 0xb5c3ff82e70aea 0x1fb216bc7bd055e)) (q (w 0x15cc3fe82d70fba 0x1ef411a82af05ce 0x2012157c8051106 0xabe15788090b6a) (w 0x20141578b87100d 0x220c402863f0f4a 0x8f43de42af900a 0xabc3d2876f058e))) (q (q (w 0xabc36d8032855f 0xb5e10f822a8067 0x1fb2173c8d301d1 0x77415740338066) (w 0xbbe15e860285d7 0xabc3d2810505d5 0x6dc38041058f7a 0x4163de82c7020a)) (q (w 0x2c220a6c14d0531 0x9e43d941b7814a 0x8043b542998e32 0xd8c21742c7879e) (w 0xbac271820885d7 0xf3c1db82c70736 0x15cc45e8a668413 0x299a180c2c7076e)))) (q (q (q (w 0xb1c10480a50e9a 0x12104c301076e 0x2ec410443018702 0xd941c080be8413) (w 0xc0c2758885067a 0xf3c10083b70afa 0x14541804307858e 0x138c2be833d05e6)) (q (w 0xb1c10083030412 0x80618383cf076e 0x19741b1839d017d 0xf3c1db82c70402) (w 0x8262698a2e8403 0xd0419b804105ed 0xcf402982f0858f 0xf3c17b88db05f6))) (q (q (w 0x80431183030be2 0x153435142f189c6 0x16ea180c50d1106 0xb1c2f8830103aa) (w 0xd410083cf0c46 0xc0c2718041067a 0x19c5d28be28603 0x10419e80350602)) (q (w 0x80427185f105e2 0x8ec3e340678606 0x8042f88ba505e3 0x104271833d006a) (w 0x19c5d880670606 0x19e18182010be2 0xcf421780530a2d 0x19c17b835105f6)))))))) (q (q (q (q (q (q (q (w 0x138c1638363075a 0x17c40db8a7d0c46 0x19e18183cf0402 0x10bc5e385090585) (w 0x9e4102808c836f 0x1bb2046c58904a6 0x94c387420184a6 0x7a046c201011a)) (q (w 0x2343088a5305de 0x16e4378829f07da 0x140429c85451106 0x138c0338885121a) (w 0x14341d783ad0726 0x25cc2dc408d8606 0x19c172420180ce 0x2342b88201053f))) (q (q (w 0x4402a811107ca 0xedc1fc84171612 0xeb41d7839d036e 0xc0c19e833706c6) (w 0x23620484e300ce 0xa0a088c23b0f65 0x4402a42018c86 0x122420581591612)) (q (w 0x19c18182cd0402 0x190c3c383ad09c6 0x5663eb83de80ab 0x12c008840b1611) (w 0x6940bf42018606 0x15144f785b882ff 0x4400d8341095a 0x2ba427180670606)))) (q (q (q (w 0x4409d85b88023 0x1ec2008cae900ce 0x25cc386823909fa 0x234033801107ba) (w 0xeec1924011853e 0x154125413b868a 0x23402ac3250eae 0xa7c033870d0022)) (q (w 0x7c2d58adc834b 0x4c45848769010e 0x20441db83fd07de 0x69418a830b036e) (w 0x138c414858d04f2 0x1c34046813b0812 0xa7c402872300ce 0x5fc2a940878022))) (q (q (w 0x6c1c48b95039a 0x142442784d514ce 0xc0c043847305da 0xa7c033808d09c6) (w 0x1fd402a401b8022 0xc0c386801b0232 0x4414f808d00ce 0x18f40ea89468037)) (q (w 0x15627183031706 0x1d5c28486310a9d 0xc94197838900aa 0x4400d887d172a) (w 0x462718303011a 0x10c0d38787085d 0x2c2417684810afa 0x4400081c905a6))))) (q (q (q (q (w 0x4627180670606 0x15f41dc8bcd0169 0xc0c00883c30796 0x22008c4e300ce) (w 0xbe40d3804310e2 0x108c2be83b705e6 0x138c18183c30e16 0xe7406f401b8022)) (q (w 0xee405f82f305f2 0x125202ac4e30606 0x236a043c009073a 0x12942a2886f04a6) (w 0xbdc35d82fb066e 0x19c02a8b09013e 0x6c2138419010e 0x15618184e30022))) (q (q (w 0x106402a820101b9 0x138c18180110036 0x21c254834a8023 0x2c242b1857d017e) (w 0x1b2c27180b11212 0x6da00dc3030022 0xbe419b83c3075a 0x138c17b83470696)) (q (w 0x6c18180110d96 0x21c1d3821080ab 0xcb41818055010f 0x1d9202ac4e30022) (w 0x19c449408d84b6 0x2344ce86f2813f 0x1dca04fc067013e 0x1dd410283ed0b0a)))) (q (q (q (w 0x12ec38087030e1e 0x204c3058814816b 0x184430b882c81bb 0x23405a40dd81ba) (w 0x76c2a481b0811b 0x16ec0148035013e 0xcb41a882110ae2 0x138c00880550d96)) (q (w 0x96c05a409f8606 0xcf4021876513a2 0x123c07f85bb013e 0x11ec00d80670ae2) (w 0xf0c1fc840908e6 0x8441d78393076e 0x1b2c196805506a2 0x27e18184e30022))) (q (q (w 0x2d618d875f0679 0x37e18e856d0411 0x46609282e91279 0x2d444980df0119) (w 0x5d429c854510de 0xebc04f890d094a 0x10241fc82110726 0xedc23983510786)) (q (w 0x6c196805508f6 0x19c18180110d96 0xaf445f401189c6 0xedc05f401b8c5a) (w 0x18b454c40558772 0x27e050822c811b 0x2d62ef8bbf0c01 0x1d1a05fc5310aa5)))))) (q (q (q (q (q (w 0x37e42a883d0872 0x6203dc43900f5 0x6649f83290b4e 0x1bfc0178ab10e19) (w 0x1bfa00cc0190e02 0x6600c800308da 0x6209dca0f05c1 0x2ac43fb417f848e)) (q (w 0xe34004417f82fe 0x84c17a8aef16b6 0x17342e282ff1602 0xb5403586670bce) (w 0x5fe0bf841f0c76 0x660bf82390031 0x17920bfc1fd1009 0x1bfa0d2c9a31496))) (q (q (w 0x18643dd41a7805e 0x8fc38041b78ff2 0x1e920e4c5b1055e 0x6740ee41d58032) (w 0x11ac15787bd0fda 0x3a423a873283b7 0x76a0eec0ab01c6 0x1a541cf41db85a2)) (q (w 0x2884009811b0c0a 0x1fb43ae81dd01c6 0x76c3fe88e50db2 0x249a019c2d10066) (w 0xc17a83750636 0x19c23786290c66 0xcc1da85f30d22 0x9fc1ff866c8237)))) (q (q (q (w 0x73c33282f5051a 0x76e05585a30be6 0xfe435982d5085d 0x55c014875f124e) (w 0x33451080e509f6 0x73c2f983670156 0x6ce0d9876483bb 0x8aa0fec28d0461)) (q (w 0x22c3f7420185aa 0x9143b2408b8236 0x82636e85fe8237 0x76a0bac1750ec9) (w 0x1604115422d8026 0x1240ed87a28497 0x9e6019811b0082 0x5e2141c8a901c9))) (q (q (w 0x19fc3d141798516 0xa0c06380cd0d72 0x9e43b28033048a 0x16cc2c987f284f3) (w 0x161430b868911d6 0xa3e31c828e8507 0xa7e05581dd092d 0x34a141c28308ed)) (q (w 0x14c235819d0d3e 0x34e04582790066 0xb5413cc29f0fed 0x22c306829f802a) (w 0xb0e069882b0066 0x1fda163c09905ad 0x7740ed42cd8022 0x34c166881883b7))))) (q (q (q (q (w 0x1cfc41f87b083bb 0x176c35e88550b46 0x9b414687230822 0x162c13c85c1014e) (w 0xb36069808b0066 0xa7a169c69d0465 0xa7e0698033059a 0xb3606380cd11b5)) (q (w 0xa7c0edc1db0fed 0xcc41582c303ba 0x77601988b701a6 0x7d214fc28b0171) (w 0x17dc073897b0046 0x76a011c2db05ba 0x12407241db92e2 0x36c09b4049814e))) (q (q (w 0x7d636e8a9881b7 0x2a242c185f9037d 0x5cc0be8225032e 0x55416e807703ea) (w 0x1241ed80db01d2 0x116c0ed8001014e 0x6d42d6829f08be 0xa2c15e828d05aa)) (q (w 0x2bd42d087f68093 0xaf423580e905ba 0x14cc16a828d0516 0x29c4b881b50092) (w 0x1dc11687f680ef 0x2bd203bc00112e2 0xd1c06780230af2 0x3f43368077059a)))) (q (q (q (w 0xa3422f845506b6 0x14cc14582bd04fe 0x2e44b881b50092 0xcc0ee808b0516) (w 0x55401c402381a6 0xa412583e88073 0x8c13c404981ca 0xcc06981dd12e2)) (q (w 0xce06680488047 0x236a024c1fb16c5 0x6743148ac30c92 0x1de0a3846b0fee) (w 0x1664045ca210ce9 0x100c0a38179043e 0x51c4b0808b0d7e 0x84c201408b8462))) (q (q (w 0x2902053c23102da 0x5ec1158403043a 0xb1c05382310116 0x22c2e980e88117) (w 0x15ec115408b828e 0x1d940b6801a814f 0x1cd421d87cf099e 0xf3409b8125028e)) (q (w 0xd5c3f886170046 0xf3441a87ef002a 0x7ac170401b8046 0x28a067c2bd0386) (w 0x1302051c1150202 0x149c40f818905a6 0x1f6c2e340d38a36 0x34c03885550706))))))) (q (q (w 0xa9440c87650fee 0xb840bd81d702da 0x18b452080c3019e 0x1cfc3f387b1026e) (w 0x1acc01183cd0116 0x8641188699014e 0x23cc115821d0b02 0x1a4c5a1873c80e3)) (w 0xd743e786ad0876 0x16541e683ed0c2e 0x69c2950b0a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15101255893),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,720660062951161872),(7,515044718680813020649050218548),(8,1876181),(9,959350842464444468),(10,138548733771828),(11,125355601207437),(12,139103321989175),(13,2843688055326052421083209777817016557038936116),(14,9335016388178476343348),(15,17047003262),(17,106113140441140),(21,626461740067861734175766143028),(22,990909030104014900),(23,139102516093015),(25,74356870853012241870020660),(27,7932847631706153353351),(28,869278850789548167),(30,16979599447),(34,67),(36,7121231435306416414855),(39,139101174235295),(42,117112150016204),(43,3166850113202627131669033295454382120826470417),(44,141304223694912),(45,139646433435713),(46,130302598029444),(49,105563317805080),(50,139101174374452),(51,15369674905),(52,995412629462950021),(53,120960574447668),(54,139102986444974),(55,4422080338314117699579800034803847),(56,77076142290405914292715572),(57,1044961022799651021),(59,74960521975475922163998772),(60,140204712845519),(61,172884214037704915515739414656665107464221),(63,12483698833),(64,1013418780762775688),(66,1148557009710751933),(67,127557980160135),(68,348491517697204491855658795427862783852702),(69,7121289976603275853876),(70,9408965512751597732015),(71,14093884498192558989367),(72,63140905975324750946952262498361131036),(73,1040453574143418566),(76,84122639949876),(78,968361341596360756),(79,959364588171845684),(80,117107988783156),(81,20828550609800272672824392865937856360043361959988),(83,138001326964788),(85,117108257234996),(86,95118292983860),(87,116556890579009),(88,117108525670452),(89,117107988668468),(90,626468995062044342302247723060),(91,954848893111279751),(92,1148539965200146604),(95,8707908152267560583343),(103,633902378359595161836838142124),(105,172127261708317634477216016593854303856635695730032672),(108,1843241),(110,1144052858850648185),(111,1022577162761920219213724311574),(112,968361891083747463),(117,127557644689544),(118,138546787590185),(120,9445881522747390746814),(121,1153061708313092311),(122,77077138554231571340304516),(127,1108007568553951367),(129,63145469524914422841368397206182887501),(130,14362001472),(131,8302030245798761463872),(132,140204712976577),(133,135800693096500),(135,139102651064525),(136,138546787590197),(139,1153061707440578720),(140,77378189223827284806606873),(141,11275280439),(142,314474552489265612859512143894),(144,1139527817807241369),(145,1139528366421975161),(150,117656402206806),(155,140200685862964),(156,316951037030912844148962156569),(157,77380624270623805621510302),(159,117655865049141),(161,77380550627775895078961308),(164,140203236532417),(165,9408852908469007163545),(166,123708011438132),(169,9445746381770133455005),(172,1144052856703164537),(176,2576128490155799620174094440783916),(177,1153061707910340784),(178,959354692097482888),(179,7768455060460864901864688055533590),(181,17614319690372888063741565640496234533),(182,95119098552372),(184,8486529200182671515712),(185,92919806599220),(186,125905154768936),(187,21104030033899525819792412863057076249),(189,125905692565556),(191,1117010368284770344),(193,1026913085091250229),(194,1026915284114505781),(197,2596462902913688551228471345864751),(206,8265100717856723771444),(208,711654512695975969),(210,77380587633840836425588868),(211,1139494276729331736),(217,1044931881580167208),(218,106115557081140),(219,1135023667215868025),(222,1108003719927357575),(224,135802303840308),(225,12483674284),(227,8458079279276121550873565743300653),(228,1121513960731320375),(229,8080642276071874658451),(230,1071984268623061157),(231,990910129816936500),(234,1139534415145738326),(236,123709353992345),(240,140204712829133),(242,9445881522749001416924),(249,1148557009710989532),(252,314474552489441284032781615133),(254,869284898573287476),(256,1139516820543406132),(257,1148524020603781295),(258,5756068777312087449624),(260,633902378211985178799264399412),(263,633901471001066607665733009607),(264,127557309071495),(267,968380033428299912),(270,12550823988),(271,12013690932),(272,14228062310),(275,103914923008052),(276,103366039732276),(277,103366039601204),(279,959370085729984564),(280,103365100077108),(295,139646432976949),(305,117112082899092),(306,84122639843380),(307,999917328669024391),(308,999917328669073543),(311,136903559659584),(312,954848891298914397),(314,309521886338924840862033125405),(318,136354743484481),(319,106115557187636),(320,106115557081245),(321,313095004705609637508015152069008327114784),(322,103915527053364),(323,139100906020916),(324,9076816019291618295955),(325,106115557072948),(326,106115556941876),(327,139101174235188),(328,314474552489432272435614572573),(330,123153423269929),(331,97868145918004),(332,1134992872098414645),(333,139102516387892),(334,21270224100671354205007912149505785888),(336,314474552489441279634735104029),(337,9298010295745312423989),(340,9335160511064878801074),(342,14905541226988472623148),(343,117658012811350),(345,127008022667411),(349,106115691282591),(350,140200686117036),(354,959348643239198744),(356,633902378470167539337678536756),(357,139650863194270),(358,9150553418602596302968),(362,139101174472756),(364,136347495440409),(370,10201538613),(371,720662262310830132),(373,9298167940976811319452),(376,12885893173),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(388,1040411787399315588),(391,8560316187478397616260),(400,1139532216055480416),(401,954834047623503959),(402,1035945575865442438),(403,1135024762164027444),(409,9298118361792853803060),(410,76170591758968490734878868),(417,4686035998006323879967),(419,112709740839044),(421,113809252466820),(423,9408974512256620175567),(424,120406322233476),(425,2576175538225075449395465035399212),(426,1108003719121936531),(427,1135023664799686749),(429,9408956492909435781240),(430,113643749955258444944179241),(431,869289847180959796),(436,77380550686333686760734917),(438,1135037413527888044),(440,725165861937610782),(441,314474552489432272435614580767),(444,9408902454662783434928),(445,2251609936497299083896645445173292),(446,9408884439712974512304),(447,2576175540340363448195508410384416),(450,127558449922184),(451,140203236532400),(460,3925388515712633758514657782762701783212589121),(466,2596440612436493993450895095078934),(468,123709957873817),(472,69823915673432424395046976),(477,15504023757),(478,140203236532443),(479,1153045214363394201),(488,12617996333166656798742),(489,1139528366354800704),(490,140204712960220),(491,140202162692303),(492,2072825),(498,122060220711062),(499,1040449725516685447),(506,77078282337941882249027756),(507,140202833854684),(509,2576175539736011317931827882352669),(511,995397782834741403),(513,7121289985950399848601),(514,120410818699412),(518,2596462899286431431996622913388576),(519,138555176222816),(522,12885893145),(525,1908961),(528,9408969986661927780404),(532,139102986444973),(533,139101979811997),(534,1040449725718012039),(538,16711843904),(539,9445746396066267529375),(544,314474553374930035569395687455),(547,9445777924561254482056),(550,135255434215631),(562,11274739765),(563,1071984270166769830),(572,954849988931477591),(574,21270224090761486845677428061761699862),(577,140202431144086),(581,123709353992340),(584,871548477969045276132096270416),(587,7933059321779763331124),(588,77076142290419659933319322),(589,8117526747124434411668),(590,21270224090765416039076630741714706457),(592,8265123246852460290144),(593,1427417853497886287820331148575534319357132822),(597,1013430326977044532),(601,140202431144134),(603,1031430428882575412),(604,139646433239129),(609,9076843046387410665607),(610,14020097521897922011165),(613,14093884498193632993367),(616,7896161332782905106521),(621,138003139313814),(622,1144036915261579422),(623,9150166094738910617687),(624,657599221734055989),(636,623989487689469876103349305497),(637,959372834039341206),(639,945824880326294207709865033759),(643,314474553190431069633096441885),(649,77380034150470326601253037),(652,1135037413527748780),(656,9445872513896452309044),(657,138546787024920),(658,125359158239381),(661,1117009262330716185),(662,1139533865389334624),(666,2596388618048186536256527420096534),(669,1148557009710751796),(671,1040449725516734599),(672,314474552489441284032781590545),(685,125358553669749),(686,118211392823449),(687,37782510954694210417598493),(688,21270183528423902203044975291021099040),(689,120410818715796),(690,2596462902913208881831109944664093),(691,136899398729752),(692,74356870965632472479989895),(693,116561117896729),(703,70126184003809825900249221),(716,959370085461598260),(724,117111746961561),(732,136349643374645),(735,77380661420849021664755887),(737,140204444549313),(739,990909030103982132),(740,12885336089),(743,122060220711091),(748,959350843336884357),(758,314474553264218049226603929629),(759,6567730009707427373108),(760,959382182505422900),(762,76169411045731338307141684),(768,139100905914420),(770,7896012694752540540980),(778,1135011021691519029),(783,140204712501300),(785,117112082473093),(787,1148557007630098484),(788,117109263851572),(793,117112082309172),(795,959364588843016244),(800,136904298913985),(803,1144050657679908961),(804,87971198967860),(805,3547445),(806,140204712960188),(807,1148557006153965620),(808,3547421),(809,959374485387157556),(810,3547423),(811,32039854998555396720312336),(812,127558449938628),(813,990910129816969268),(815,1153045213960839328),(816,9408884439714115485872),(817,3547447),(818,887312490618208308),(819,9445872513898734166068),(820,3318097),(821,38388006895680449608409117),(822,968358592548855860),(824,127008492937429),(825,1008926177124515936),(826,116558031536260),(827,8412517022467934552116),(828,959351393092788276),(829,3449175),(830,9445602263833949544608),(831,118211795263540),(832,864771401797632064),(833,1134987379439861884),(834,8117526774614909304884),(835,9187523500929902125108),(837,3514721),(838,1143994578694602878),(839,959376132037197876),(844,77077322904563871630131252),(845,9408979010354058264628),(848,2535600813381616266739538607964192),(850,103364630306868),(851,124826092412252981700476978),(852,963850593599782998),(855,38388007003775639376035900),(857,135802303709236),(860,80273342496822),(861,684627416702812184),(863,959370086669557812),(864,1008886589873487968),(865,1108005919286091926),(868,9445872497402972569652),(869,117111142899764),(874,117110606028852),(875,9408974489714014150812),(877,117655865049153),(883,116009483796532),(884,9150242661430939549736),(888,1008889887535661109),(890,314474553374984090860693209176),(893,1148557009711014095),(910,8560316187477793742984),(920,119860996194508),(925,136905708314817),(932,1148555359436914878),(933,1035953269896061033),(938,125352446558249),(939,1135030266232430748),(944,1144031963700273247),(946,1376296),(947,139646433435689),(948,2576175539736011340464121482543136),(950,119861197504711),(970,7121127828872801714200),(976,2535600813381616266737337705422877),(983,140203236311206),(987,8818588628804915822788),(988,1117012568181407864),(999,310373078685720791779062206161386184835104),(1004,14228070465),(1005,8265145769249180598430),(1006,64383048216109430539526196),(1010,83567246221336),(1011,16644751479),(1035,389300641935232441916208542080267184160785),(1037,138553766912117),(1042,1153061709118496958),(1048,8265105220903373578304),(1049,1008923972396064822),(1050,1008923978503233625),(1053,123151745196057),(1054,3383639),(1055,14093884498192760234015),(1056,3416445),(1059,2596457951153199336783898911285280),(1063,9335169515514951745656),(1065,9445881489758954430617),(1066,3383679),(1067,3137917),(1074,869282149525799048),(1079,2097401),(1084,21270224100671354684636769964616515616),(1085,8264857501485405077600),(1086,2040039),(1088,9445881510652762488991),(1093,16980582615),(1095,9445881522749269713084),(1096,122060220391559),(1098,981897982155882520),(1100,15503843494),(1101,84122639171612),(1108,84122639188020),(1109,1116976830227611700),(1111,1153060608666992819),(1120,118210855846020),(1122,9445881489758954447001),(1124,16712015912),(1125,1908776),(1126,139654620700759),(1129,86321931657268),(1131,127557107761288),(1133,1116972980930379896),(1135,117111746961555),(1139,1044941227764777096),(1140,725165861937872960),(1144,116558434082869),(1146,1144019321397502110),(1153,106114214838408),(1156,117111746961556),(1157,114856107175521057925709940),(1168,1153052362061512877),(1171,1108003720128938134),(1172,1153027619291390109),(1174,1153027620096827559),(1175,77380550686333686760472748),(1177,314474553190408551085539557407),(1178,71939646596761015184359593),(1182,864776896871931929),(1188,9408947493956987871391),(1191,2596457951153051749317209468690461),(1192,1108007568553975958),(1193,92919471218836),(1194,7084252354570109820981),(1199,1153052362061488304),(1202,140203236270257),(1204,9445746381771072995481),(1206,127008694124680),(1208,140204444410049),(1209,16712122597),(1211,1035953266741813302),(1212,2089209),(1215,115457138711705833821364255),(1216,16712007905),(1217,2040033),(1218,1153027620231045280),(1222,136347495440437),(1225,124809670992077),(1226,959375034069352613),(1228,38388007003775639510253630),(1231,14228070441),(1232,9150539907803579318313),(1234,1135023662987993209),(1238,16643530793),(1240,136352327729193),(1244,1153052361860325552),(1246,126455716831366),(1247,16644571177),(1249,117658348609669),(1250,1153061707239112879),(1251,9482639885309171630216),(1253,114852638899398225093468220),(1255,136347495243801),(1260,115457101809195093984813111),(1263,136347495342121),(1264,16643432489),(1265,127008693616775),(1266,1134992872366907446),(1267,5866771764702901993526),(1272,16712007895),(1275,139642339319839),(1283,123153423269913),(1286,1148553159809441964),(1287,139650795937950),(1290,7932901679850289528979),(1293,1148557007630377119),(1294,106393626312117862257115224),(1296,87971199090823),(1298,123155503849568),(1300,9150589481488032718968),(1301,981897982156210240),(1304,9150553421901131186296),(1312,12953534641),(1319,12618469214426132832278),(1321,1135012667871666273),(1327,631425590922509368908993396908),(1329,1044962121573073032),(1331,136354073288824),(1336,2576175539736011340464119670374431),(1337,120960574496901),(1338,633902378211985201893505482950),(1339,1135026966690889852),(1346,8560316187477793636484),(1348,15436906723),(1353,106393183441624262893076512),(1360,17114800360),(1368,2040001),(1371,1153060609606852828),(1372,1153051262550024368),(1377,87971601784967),(1378,1004416529646256264),(1381,8301994206003068993669),(1383,16980582646),(1385,2596457949944125916191783693582358),(1386,87421443252359),(1388,140752589668512),(1395,7084265880767993774144),(1398,2596388617443576047990273743249437),(1399,140752589668572),(1401,120960574529669),(1405,106113140949137),(1409,114852638899398225093468189),(1413,869282149525799060),(1419,1153061706366836926),(1421,123153423269953),(1422,968391028141875336),(1429,9445746397715199697049),(1431,2040023),(1433,1153051262549876912),(1436,1044962121103302792),(1438,1035945575865442455),(1442,761196308224704657),(1445,10201538625),(1446,9150301217023463555192),(1450,108864805871752),(1460,14228070453),(1464,1044949476048052359),(1468,9408956492908697215096),(1471,1008928926440464542),(1480,9408956494009484279928),(1486,9371662145907978174590),(1489,2576175539736011340463570250334263),(1490,106114214838425),(1496,11275280437),(1505,8486529178192438960152),(1512,14227513369),(1514,1116998268757663769),(1515,83571004317720),(1516,123153423269941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2725862 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a406982fd0ca5 0x149c3a5801b024a 0x5ec0b687650eaa 0x29c10e862d019e) (w 0x8ac09b814f028e 0x5403880230d32 0x34e11886b30a76 0x34c20882450e31)) (q (w 0x18b4067816d0eca 0x4dc0a780a7043a 0x8ac359853b002a 0x1d9414a823100e2) (w 0x87431680cf02da 0x1c411586b3014e 0x194a069c2310d32 0x34c2a885550662))) (q (q (w 0x33c0bd81d70036 0x4dc3168a41029e 0x1a6405386b30a76 0x1c4115821d0462) (w 0x1c623c87ee8037 0x53c11880170145 0x1e9c1228810802f 0x33e4cf87f68147)) (q (w 0x1cfc39184110ac9 0x34e30685c10f62 0x36e2e0860d0539 0x28c3b2819d0fdd) (w 0xadc06181668147 0x61c39a87a3107e 0x1d844668ba5033a 0x22c0518023079a)))) (q (q (q (w 0x1f3a07ec01b1562 0x34c0928755099e 0x87400b85990fba 0x1b5435f80670b02) (w 0x183407e8765019e 0x2ac404580a30ec2 0x7c01183cd0036 0x205a00bc01b0462)) (q (w 0xdcc39186eb072e 0x55432a87dd038a 0x16044ca8125029e 0x1afc32985990da6) (w 0x25fc15b80c3033a 0x1cfc3d8860d0fee 0xfb43b084b91046 0x2ac401183cd008a))) (q (q (w 0x4060ce811a81fb 0x3f43d38811106a 0x8c11883cd002e 0x5e00d8ab10116) (w 0x1fdc3d188350055 0x24b45d281a50c66 0xb842c0821d059e 0x18e4032803d0402)) (q (w 0x2ac40458017002a 0x8c40538023079a 0x87411540178036 0x5c0ab86430cfa) (w 0x50c23440178462 0x35431481370037 0xa3416a8023079a 0x190c1df83a902ae))))) (q (q (q (q (w 0x288400b80e3029a 0x222032c15712a6 0x2345bf85d10a32 0x169439d89c50a5e) (w 0x22e06787648113 0x14bc49784b70022 0x5c16a828b036a 0x5c13f8a410b86)) (q (w 0x13c42e3808a814f 0x2c5c3ed84630802 0x127c08582088117 0x2dfc04585550a32) (w 0xaf429789c50112 0xa2c01183cd036a 0x29c032801705aa 0x5c13f8a41118a))) (q (q (w 0x1c8409386e48113 0x2d12045c1a10e72 0x1dc40840a782aa 0x6d415d898480ef) (w 0x33e00b828b028e 0x104413881010e31 0x1614146826d0ed2 0x8c1f682d5002a)) (q (w 0x104406184a281fb 0x3f43da87250e82 0x8c1e6876107da 0x542c2828d04da) (w 0x22405182d501ba 0x19457d80cf0116 0xf343f38017051a 0x4440c408b8046)))) (q (q (q (w 0xadc1fd87f70b16 0x1ec4391882b01fb 0x8c045873f1022 0xb5400a828d04da) (w 0x33c0448065002e 0x18fc05140899562 0x28e032808b8112 0x1c8a067c62d0111)) (q (w 0x20ac39f87b101fa 0xa3413680230c7e 0x22400b82d5002a 0x1cb207ec0cf0146) (w 0x161412287190a0e 0x682080c76707da 0x9c405d84a3014e 0x4043b2819d01c6))) (q (q (w 0x3f42ca858507da 0xf3405180cf0ec2 0x54146826d0046 0xb74304806505aa) (w 0x1fca051c0170112 0x146c18884b1126a 0x1af441e80df07a2 0x2ec35785db098e)) (q (w 0x9b40ce8b0b04e2 0x19413f828b051a 0x170405180890c12 0xb5400a85850872) (w 0x29e01183ed002e 0xeec36f8393001d 0x1eac34581330922 0x91436287a90e32)))))) (q (q (q (q (q (w 0x1abc2ed84cd099e 0x1704146826d0ed2 0x9c2007c3ed0b0a 0x1d9400784090936) (w 0xb5400a828d014e 0x5c04482dd0c12 0x222007c0230146 0x28c00780770c7e)) (q (w 0x18b43fd400f80ca 0x2e7203bc00f0112 0x28c16e80e30c66 0x7c37380170112) (w 0x22c0678077001e 0xefc00d400f80ca 0x17ac321814d0752 0x640ab88d3079a))) (q (q (w 0x3c05580230f46 0x5c09b87fa802f 0x5e0ab800f0156 0x268200dc1471585) (w 0x3c05587651562 0x1324094828280cb 0x1c4191801506ae 0x743f884d10e6a)) (q (w 0xf34455889b0fde 0x12bc05588d30046 0x100c55884b7002e 0x14c27888e7044e) (w 0x1941af8213001e 0x5e0c88ba4802b 0x46a00ec03f0ec9 0x8843f987a3002e)))) (q (q (q (w 0x5400780ab04ca 0x5603387a8801f 0x16b400bc8c1124d 0x5a011c6b9019a) (w 0x5e58e86b9019a 0x13c420b8525010d 0x194402b403f80da 0xae43638395072e)) (q (w 0x17b426282a10822 0x10f438c87b30532 0x6e40c2804880af 0x15c01fc03f001e) (w 0x1cb436f80671762 0x5c2c787b10f4e 0x55c04a80230f6a 0x39c01c80e5024a))) (q (q (w 0x11435c80cd09f6 0x85c58e8ab1001e 0x8ec00740178f5a 0xe60d787648047) (w 0x12621284170011 0x39202bc9030ec9 0x17b44148067007e 0x204410b873f056e)) (q (w 0x13ec39180e702ae 0x163c1f28433001e 0x230449385ad1056 0x119455880cd163a) (w 0x8e00b800f0046 0xbdc19e84f108c9 0x3c58e802305ea 0x1961598308807f))))) (q (q (q (q (w 0x1c617a82f716a9 0x1c0a03bc3630aa9 0x22e0078089848e 0x1c4a051c20d03bd) (w 0x18a053c135025e 0x172c44740cf84b2 0x1e9401787a281bf 0x52c21b8a0e81fb)) (q (w 0x1c2080c41302ae 0x96446d407180a6 0x46e12386b8822b 0xd2c08d8ab10f71) (w 0x2ec2093c34706a2 0x2ac446d807180e2 0xd2c0938895001e 0x1a02093c34706a2))) (q (q (w 0x17c4097c12709c2 0x1a32099c2f905ea 0x1ae409c8acf0b4a 0xbd41e184090642) (w 0x1aec093868105f2 0xbc3dc803d0266 0xd2c1a883470d06 0x1aec44581148273)) (q (w 0x1a0c09386810266 0xd4439881390d52 0x1e5208ac34b068e 0x184426f4127801e) (w 0x4e622e82688267 0x2320a1c2c10405 0x161437a408d8582 0x55613985ee8297)))) (q (q (q (w 0x71a0b3c51f0315 0x94c0bb41698b0e 0x5e62cd847c82ef 0x2d20bdc59b0939) (w 0x81c3b240b58bc2 0x626105876482fb 0x1d920b7c16f0ec9 0x7ec3b2416d82da)) (q (w 0x65e10987648317 0x1d920cec4e50ec9 0x8543b241a189b2 0x6be0ff8764834b) (w 0x1d920d1c1a30ec9 0x1443b2404d809a 0x14e029876480a3 0x1d92023c0470ec9))) (q (q (w 0x10c3b2403b8076 0x5ce0b987648087 0x1d920c6c18d0ec9 0x6443b2418f831e) (w 0x12e02587648323 0x1d920cfc19f0ec9 0x6a43b241ab8356 0x6c60d887648353)) (q (w 0x6520d6c1ad0ec9 0x66c0c941958336 0x6060cd81808327 0xcf20c1c19b0305) (w 0x19c3dd419b80a6 0x232c19e41bf8f82 0xbe41e341c580a6 0x19d417a80710156))))))) (q (q (q (q (q (q (w 0x71e464898080e3 0x2e8a0edc4f90ce9 0x18f40ed41dd84ee 0x4542ea82f50b7a) (w 0x236c1a8834705f2 0x1c446d84ed00e2 0x149c17b84bc80e3 0x27c208ac68d05f6)) (q (w 0x68408a41db9192 0x8fc34041158b56 0x1ae403886bb1562 0x1aec08d81df91b6) (w 0x454346411b80e2 0xd3c1928658822b 0x65c46581b283d7 0x7ee02981b083eb))) (q (q (w 0x1f0a0ffc3ad14c5 0x70a100c87d1562 0x15fa101c189035e 0x232c19f42078002) (w 0x2c40fe420980a6 0x82e0238aca83fb 0x8a0d3c1a70e1d 0x19c3f74023803a)) (q (w 0xfe404183ca8427 0x10c02586730d82 0xcdc19e83a7073a 0x85625986728107) (w 0x85e33f86cb0d81 0x19ca034c06915e5 0x86605889090ac6 0x1a4259841901e9)))) (q (q (q (w 0x94c10c40f587ae 0xfc43f787fd07ae 0x93447480e88433 0x324062811a844b) (w 0x2940298224844f 0x9043df422584a2 0x1c0c112800f045b 0x8663f787a70432)) (q (w 0x2042112cab10f7d 0x86610c824b92f2 0x204455882490f7d 0x95c408426984a2) (w 0x9a400787bf12f2 0x9c658d881084d3 0x9c413bc8c91541 0x644233426984d2))) (q (q (w 0x8d43d34271863a 0x38c026815e84f3 0x11c2ec427f81ca 0x20445ec800e8507) (w 0x9a43df82959562 0x6f60de819884d3 0xbfc1e182eb0671 0xed42598673021e)) (q (w 0x2a24144429d87ae 0xc8410f83350632 0x1a14460868f0022 0x16b4319829d0636) (w 0x20ec14ec3d7076a 0x9a4378429f8e06 0xf8c25080828567 0xed42d684b3124e))))) (q (q (q (q (w 0x85a041c8cb07ae 0x10c041832b0566 0x852041c9711022 0x8561eb82ff0656) (w 0x9a410c8083053d 0x96c40840838f7e 0x1c0c04187bf1562 0x2f64408408384d2)) (q (w 0x85410b429f92f2 0x86414f829d0086 0x9a4381808304aa 0x1ff41f8824a8107) (w 0x20e13487030106 0x1fba10ac8c90b75 0x242c11540838106 0x281c4084217878a))) (q (q (w 0x40114219844a 0x86414a87028047 0x89658d82198f7e 0x18c4125c8c90b79) (w 0x6cc2a384a684d3 0x9e613c8218852b 0x1ce406480c503bd 0x202c204858b1266)) (q (w 0x81c2e3815501ca 0x20c40a80ab00ce 0x9a4409887d0432 0x1ff42dd85750ae6) (w 0x204413c88c913e2 0x86411e87ef044a 0x8fc3d340838f4e 0x20c38182190193)))) (q (q (q (w 0x86411f87028107 0x94014892683bf 0xa611e87a6804b 0x14c04142198432) (w 0x20e3d381df0432 0x77e0d989bd0071 0x1fba0c4c1890365 0x14c43e83cd040e)) (q (w 0x162c49942199192 0x177c43d88130e72 0x171c072826d0812 0x205411a80ab0d7e) (w 0x16ec2b985750b4a 0x1e9c109880b0fde 0x16f40298ab10f7e 0x1efa109c2191192))) (q (q (w 0xa61098ab10052 0x90411d800f0f7d 0xa601488110f4e 0x32601480c90e05) (w 0x21210cc4550ce5 0x8ec04540858b5a 0xa4044408b8f4e 0x18041b185be8113)) (q (w 0x172c28780df0bc6 0xc8410c81e4844b 0x1fbc2d6807903c2 0x184c40a88130a5a) (w 0x182404587bf0c32 0x86620b87ba8117 0x9e6326808507aa 0x28ac14ec1e10f75)))))) (q (q (q (q (q (w 0x21403c8279053f 0x86414f42798c9a 0x11540f9421980f2 0x16b410c829d1456) (w 0x21406f421980f2 0x31c47840df8432 0x193c21484170906 0x2c22a80f10172)) (q (w 0x1e408d821901be 0x65c0b781ac81bf 0x5be02588cb0172 0x1e8a0d6c1e10f45) (w 0x115405c8429082e 0x8ec3ce81ad000a 0xf409680df00f2 0x6b6304808b0c3a))) (q (q (w 0x115415480b90591 0x189c30f8225000a 0x1e42d68a89035a 0xf409680df04f2) (w 0x6b6304808b0c3a 0x2144b280770bd1 0x3cc002850f053a 0x1e406f81ad0a4e)) (q (w 0x22c30e803d025a 0x232c2ac40778c12 0x1264051820d0306 0x22bc07d836306de) (w 0x143c112842b0bd2 0x23450d82790692 0x21604285ad0b96 0x105c0788b690c9d)))) (q (q (q (w 0x2422a80b90852 0x40038079010a 0x187401e812d00ee 0x22042c6090116) (w 0x78402481e508aa 0x2143dd80790b5a 0x182401e812d00ee 0xaf2024c08b0c3a)) (q (w 0x149c138407782da 0xc449340859196 0xc9c0d885ad1182 0x1c46580430222) (w 0x6ca046c1970002 0x63401381c302da 0x3c60e9818481bf 0x185c529808d0ff1))) (q (q (w 0x3b630b80ec811b 0x2360458049011a 0x3b6045804901d9 0x66415e816d0355) (w 0x3ce0cb81b505c2 0x1de17080770461 0xa2c05c84550669 0xc9c1da8077051a)) (q (w 0x18243fc82530666 0x3b40cb808d0c2e 0x236045804914a6 0x44205cc6150285) (w 0x23430881270c2e 0x124045861714a6 0xb840a38a0e8093 0xfa046c29305d2))))) (q (q (q (q (w 0x1fec1da80530c46 0x944007403f8f6a 0x374091803f0f9a 0x1844024861d0f9a) (w 0x96c388403f8116 0x22c3088049007e 0x63401281a881db 0x15ec10e811b0a42)) (q (w 0x70411882290166 0x94c0cb82d5045e 0x48c00f87fb01da 0x182430e87cd01ba) (w 0x1844024803f0e22 0x643d1403f8116 0xfc05780498f76 0xfc01e812d0006))) (q (q (w 0xfa045c1b7007b 0xd3a057c08b0006 0x93429140dd8836 0x3b601e861904b2) (w 0x3b41fb80dd020d 0xf4045801102b2 0x21c0f540dd807e 0x28ac17f841b0022)) (q (w 0x3b406e844f088a 0x56401f808b015e 0x8d41994087807a 0x29dc24589930986) (w 0x17f422787b30ff2 0x135c1c3892107ea 0xef43048619075a 0x21c2d58527007e)))) (q (q (q (w 0xfd2045c03d02b2 0x2be29386611242 0xd0425f81930345 0x28ac1b489930986) (w 0x7a422787bb0762 0xe1c05788250bfa 0x16ac04583ad09ae 0x56404383bd0a4e)) (q (w 0x21e01e803f0c12 0x4ba045c15705d1 0x45c002800b0012 0x197c12f82a30202) (w 0x55c429808b12d2 0x6aa057c197001e 0x1408d40dd81be 0xe84002c00b0012))) (q (q (w 0x6840cb837d12be 0x1fea004c527077a 0x12005c03d134a 0x197c24383a10826) (w 0x1ed206fc1571656 0x3b601e87b30c16 0x3ee21b84510009 0x22c0d588f512d1)) (q (w 0x197c07d81a1032e 0x1e8a06fc15701be 0xfc30486f7015e 0x36411d8087007a) (w 0x12057cbd1007e 0x197c56c844f088a 0xfc30480af01f7 0x3b611d80ec815f)))))))) (q (q (q (q (q (q (q (w 0x8e437f40af815e 0x21c05781570f46 0x111457740af807e 0x1edc17f80050826) (w 0x232c0cb81630aae 0x2bc00183ad0292 0x364043803f0c12 0x3ca057c0ed007e)) (q (w 0x6d40a98077016e 0x65c00485570a5e 0xfc30483ad1196 0x36404380af001e) (w 0x3ca005c00b007e 0x14640dd816d01ba 0x2429787b705fe 0x2ae41d685570022))) (q (q (w 0xc4658609032e 0x2bc01e803f0016 0x6d436a4077810e 0x9c0f7804b0236) (w 0x1dc00f81ab0366 0xeb446581970aae 0xf430483270c16 0x2c00180af010e)) (q (w 0x2e01f80d9007e 0x7600e8047025d 0x9e0e881d70365 0x1201ec0290ff9) (w 0x5b40c4403f844a 0x1de0a882e6808f 0x1da043c2470f45 0xd40ef407780a6)))) (q (q (q (w 0x10c0cc40398072 0x202057c1b30356 0x232c0298157088e 0xebc22c815c8103) (w 0x257c2ab89b9000a 0x1b5c29789c5125e 0x18b40b18137036a 0xa2c14682d5001e)) (q (w 0x3b601e8702816f 0x31607480c50039 0x3ce021804b0229 0x6c2080c5ab14e9) (w 0x41e0d081af031e 0xfe31586fb007d 0x220408082030a25 0x149c2d584531292))) (q (q (w 0x40631583bd0342 0x1bfa088c2410f75 0x1f643dd800f048e 0x1208acb690f46) (w 0x3c37b411788b2 0x1e72093c9bf0247 0x3c38241238246 0xcc24b412d8f82)) (q (w 0xce0e780ab0bbe 0x7cc097c4170009 0x4de2d681e100f2 0x3d446088df0ed9) (w 0xb92034c3d700d2 0x6f40b788c1018e 0x28340dc895107c6 0x4541da85ad05e2))))) (q (q (q (q (w 0x3d4338811481eb 0x87c144833481eb 0x230434780690d0a 0x19fc07f83e31512) (w 0x4dc1da85ad0022 0x19c408a80f500d3 0x3d608a8003022a 0x19c403440ff84a2)) (q (w 0x3d2034c0ff022a 0x1c2034c06901b2 0x105403140718152 0xed4055826280c7) (w 0x3fe0d0837881eb 0x4de465805301d5 0x116c22a8005022a 0x25520a1cbd700d2))) (q (q (w 0x9440a1415184e6 0x1c6c094872e8287 0xbac2b44129814e 0xf0c05882c51182) (w 0x43c17f82630d96 0xed42d681430cfe 0x1154002844b022a 0x50e129806908b6)) (q (w 0xbac46085690235 0x98c1e186cb0162 0x50c33f810f05fe 0x112c08a83b50b5a) (w 0x1a422d8455000a 0x13e0a3804e80d3 0x15dc29880730009 0xd6a039c5590aa2)))) (q (q (q (w 0x43e2d681f303c2 0x1ca0a1c1e70329 0x6742e68ab70a12 0x1640368197156e) (w 0x6600c87b080e7 0x6742848b33109d 0xb4402c819700e6 0x109c20c800480e7)) (q (w 0x1e4427810e82a7 0x43e361800480f3 0x8c58e86230235 0x8e02987f7076a) (w 0x16e20acc84f0851 0x26344f087c90046 0x5be15d82e28047 0x39c07180970039))) (q (q (w 0x25e3168852803b 0x60e1ce83130411 0x24a40a0817d02dd 0x5f620e800482df) (w 0x2d32011cb2f0045 0x51c43280e90152 0x6144e182828153 0x14c46581b3011a)) (q (w 0x13c0cb80590bd6 0x1fdc3e480730b72 0x5640c2404f8046 0x232c0b181b3040e) (w 0x13c415810900a6 0x1f242dc819700e6 0x278402c80230fee 0x62c140404f9052)))))) (q (q (q (q (q (w 0x25a02cc92902de 0x2a43fb4073832e 0x17b415b87b0811b 0x2334415843b0e46) (w 0x1fda04bc023100a 0x1cfc04b814f02ca 0x25e2dc8053011a 0x1542054c5610945)) (q (w 0x65c2938a5f004e 0xf0420341098c5a 0xd407c80e5038a 0x17ec0cc80070062) (w 0x9c0e9855105c2 0x42410381850376 0x4dc3dc80550ba2 0x6cc0d880230022))) (q (q (w 0x232c0cb816300a6 0x16e403980b90c5a 0x14c04680970fee 0x13c2ea87c90b72) (w 0xc5c5b8400793be 0x9e465813700aa 0x1c2003c235000d 0x1c3d840358136)) (q (w 0x13e01a80e8800f 0x18bc07d407195aa 0x206321808080e7 0x1f2400388110b72) (w 0x107c3fb408d931a 0x204406c808c812f 0x1340384007800e 0x1c655887c4809b)))) (q (q (q (w 0x1b82046cab10f99 0xabc380404d809a 0x4f4062801c8137 0x12c021811a803b) (w 0x5600a86f68097 0x1f2a05ccab10e5d 0x1a062c6310c7e 0x18fc2e440f990de)) (q (w 0x20a07cc00701f2 0xeac002415987de 0x76052801c82df 0x7e42a081250099) (w 0x31437c801d0e36 0x26c21c80070c7e 0x1c62026c02301f2 0x28741e24189803a))) (q (q (w 0x1c6c34580a502ca 0x2e441f894f0da2 0x1343ce85730b82 0x85421c8609018a) (w 0x23437c824b00a6 0x2ac401180f90136 0x10e4127404d800e 0x8c07c809b009a)) (q (w 0x63e11a804c818b 0x1c0c782690f65 0x1cb413a81888327 0x1ed437b83430b82) (w 0x3140c9858d031e 0x1e8a026c0f9009a 0x2ac402687bb046a 0x1360038277000e))))) (q (q (q (q (w 0x924062cab10f39 0x1360268007046e 0x1c07c81c701d9 0x13407680d90046) (w 0x1a026c02301f2 0x5aa076c0f90ace 0xe5c1ca82230766 0xa84370864b0d4e)) (q (w 0x1b1c35e82b1056a 0x17b40928145012a 0x54407380e5098a 0x11400e8ae70e36) (w 0x163421c859f00e2 0x123413487cb0b82 0x81c1008ab1037e 0x86c464887d00a6))) (q (q (w 0x71c1098435018a 0x3e4011809b01da 0x9ac101401d800e 0x61c089810d0362) (w 0x2940b28233078a 0x17b4369871b0cc6 0xb2c06182b7107e 0x15cc2ba801d0172)) (q (w 0x31410a821b0ade 0x10e43e5843500a6 0x71c464821304d2 0x8c04d82010b3e) (w 0x3e404680ed1562 0x8dc062401d800e 0x1c4bc801d000e 0x1c607c87e5003b)))) (q (q (q (w 0x612046c2350039 0x132c01c851b039a 0x1af41c988550412 0x1c6409a84c50542) (w 0xd0c311872d13ce 0x1ecc2b9849300a6 0x2343d185bb002a 0x84c13484b90872)) (q (w 0x21f44648071038e 0x8c07c809b000e 0x74124801d009a 0xcdc1088324803b) (w 0x1c4bc801c8047 0x760ea87bc800f 0x201a024c0490ff1 0x1a43da401d803a))) (q (q (w 0x1a440a404d8f4a 0x3f43d940718ffa 0x2561e987ca811b 0x1ff2052c425025d) (w 0xbc024401d803a 0x1ef200ec52d003a 0xc3d1404982fe 0x104c0be40b98f4a)) (q (w 0x232c00883f7069e 0x20e1f980828187 0x1a073c24d000d 0xc1408d40ed85ca) (w 0x232c025838513c6 0x69446f815a81f3 0x3e41a7800501f6 0x18ac0808149070e))))))) (q (q (q (q (q (q (w 0x3e600888cb077a 0x1a07ec13f000d 0x4363d181018476 0x82c04580f101bd) (w 0x7fa045c1970c86 0x3b406fc1a100a6 0x2043e140f181fa 0x2f6407680f101ce)) (q (w 0x22c3ce40f1800e 0x1e8c07685eb0052 0x1c11d80f101ce 0xc541de80048117) (w 0x2044b681370f9a 0x1c08a80ed00a6 0x1ce0ab8072825f 0xa404580e7025d))) (q (q (w 0x3b403380f101da 0x1eaa045c00716d2 0x22e003808b0476 0x10b40cd830500c9) (w 0x1960d080530632 0x65c084801f0365 0x4260a7816481e3 0x14c0d080f10f39)) (q (w 0x3b4073810100ce 0x4040268007005e 0x6c02740f1800e 0x39c080879c809f) (w 0x6c01a800c81cf 0x15040fc872d024a 0x14c08487190cd6 0x3c421c800707da)))) (q (q (q (w 0x3b408084af0116 0xbc08087b301ce 0x51c027400d800e 0x40403287a48037) (w 0x4043d180ed001a 0x32c2ae810e801b 0x20cc21d87a0806b 0x1cc0768007007a)) (q (w 0x25dc39687190532 0x19c003802f0f6a 0x6c080800d01da 0x3b407380530212) (w 0x1e940808007011a 0x19ac38c400d8202 0x1c1f681010e5a 0x13c040803c809f))) (q (q (w 0x34073801b0212 0x232006c0ed00a6 0x3f4003800d0476 0x188c00b400d821a) (w 0x39c02987a3076a 0x944006810101da 0x27643974007800e 0x46a006c83f0e6e)) (q (w 0x16bc1f3831f06aa 0x1c3412086f8802f 0xf610f809e8037 0xf2027c00703f9) (w 0x3c0df403d800e 0xa42032c0070926 0x230419f40678822 0x4403286fe80e7))))) (q (q (q (q (w 0x1c0400787bc80cb 0x443ec4081800e 0x19603280110fee 0x192045c0d71695) (w 0x1fdc00887a3048e 0x14c14a40658022 0x15c411e800702ea 0x1e8c37f85bd12e6)) (q (w 0x1942738011086a 0x2ac4008856a813f 0x27c03280110f46 0x19600382288023) (w 0x8aa04fc0070159 0x1c14540ad800e 0x3b6003823081cf 0x262058c0070161))) (q (q (w 0x1c0504099800e 0x2ce00380b28143 0x872078c007043d 0x1c14340fd800e) (w 0x42600382d48203 0x171a086c0071135 0x1c454410f800e 0x4fe00388aa825f)) (q (w 0x6d20a3c0070509 0x1c14b4149800e 0x54600385f4829f 0x2720abc0070c01) (w 0x1c302409d800e 0x5ae003842082b7 0x18da0bac0070c65 0x1c324417d800e)))) (q (q (q (w 0x616003864e82ff 0x19920c3c0070cb5 0x1c3334189800e 0x64e003866c831f) (w 0x19e20ccc0070ced 0x1c33f419b800e 0x68e00381ce833b 0x1a1a0d4c0070d09)) (q (w 0x1c0e041ab800e 0x6ce003869a835b 0x1a920dac0070d65 0x1c36441b7800e) (w 0x6fe003829a837b 0x1aa0e0c0070d7d 0x1c3ee406b800e 0x73600386d4838b))) (q (q (w 0x2420e7c0070589 0x1c3734091800e 0x4e003801283a3 0x148a0eac007092d) (w 0x1c14741d7800e 0x796003832683bf 0x1ea0f3c007045d 0x1c016407b800e)) (q (w 0x7a600384aa805b 0x234a0f5c00704c9 0x1c05541ef800e 0x7ce003828c8157) (w 0xaa0a6c0070299 0x1c05a402b800e 0x42e003810a816b 0x5ca007c007001d)))))) (q (q (q (q (q (w 0x1c0b64173800e 0x1de003807682db 0x11a05bc007016d 0x1c10b4047800e) (w 0x37600380dc83f3 0x4b201fc007007d 0x1c091412d800e 0x49e00381268247)) (q (w 0x3d2019c0070065 0x2640714007800e 0x2b0c0bf82270236 0x38e07e81c28133) (w 0x1fda07ac40f1051 0x1fda0bfc7bb0c82 0x1c440841fd822a 0x5ba014c7030052))) (q (q (w 0x1bfa038c07d0746 0x5be3dd807d801e 0x6540a181b900dd 0x384020803702be) (w 0x9840c081e68083 0x68c0c983ff0376 0xe3c02040e18022 0x38408d80cd04ce)) (q (w 0x1c055819d073a 0x1060d18417014a 0x1040d181830149 0x16442ce87b08083) (w 0x68c0c18152819b 0x206c4f289ca81c3 0x2c0a0a1c0110482 0x206439181838b16)))) (q (q (q (w 0x13fa0a1c0110286 0x1cfa0cac5eb13ee 0x21540ca872d0482 0x191c06681430d7a) (w 0x3360d184090bd6 0x173a070c9bf01c1 0x21040fc819d1182 0x64c2c3883f0d9a)) (q (w 0x1f0409187c90e5e 0xcd4066840507f2 0x191c0eb85c101c2 0x68c05583b50bd6) (w 0x1fc0af40cd8022 0x178407483830aaa 0x75400980930202 0x5c294831f0066))) (q (q (w 0x29402085af07ce 0x2ac0d180cd0242 0x6c37b4013876a 0x12009c013002f) (w 0x90404d4033889a 0x4c3d287bd0083 0x1e9c11688108027 0x1f643fb40138026)) (q (w 0x4e00987bb00ff 0x24e3d982471051 0x3363ce82470f91 0x1fda045c08b05b1) (w 0x22c06640e1810e 0x224408d40138026 0x15d40cc4101833a 0x2ac00380cb006a))))) (q (q (q (q (w 0x90437b80078022 0x1c7418d81ea806b 0x4402988cb01ca 0xd601a87d88197) (w 0x1fdc090c0070e19 0xc140104035806a 0x514113806102e6 0x2640728047027a)) (q (w 0x2ac02988cb026e 0xd402087a48043 0x1ef400386f8806b 0xb6201ac0350f76) (w 0x3340098035082a 0x6c2009c013006a 0xb7a012c0251196 0xd60f981410576))) (q (q (w 0x70c0c5818d0049 0x2b40da811b01fa 0x7cc0b68173039a 0x63a012c0b1009e) (w 0x2b1405240418c72 0x136c0da80410782 0x2304025892707ca 0x1060ce8109039a)) (q (w 0x46c020803100ad 0x4240e6819d0096 0x65c31c82e08083 0x5cc07640618212) (w 0x7340e7811b0133 0x3b602081d6819b 0x9b40e6804b00e5 0xe4c42088cb0bb6)))) (q (q (q (w 0x170441f80670d9a 0x235a039c19d0822 0x4e422b80051196 0x33402588c10202) (w 0x15a09ec19d039a 0x72a0a0c043031a 0x73c08d833501e2 0x1d401b4143876a)) (q (w 0x50c02180d1031a 0x1754012813d0292 0x1bba01bc19d01da 0x161c005803700e6) (w 0x3c01286ed025a 0x44168812301da 0x24a012c00f0dfe 0x3dc19a40378082))) (q (q (w 0x3c40508a150083 0x5b40cb803480e7 0xaec0b680ae80eb 0x2cc04c4093857e) (w 0xdc01240998236 0xac3d140378026 0x20c00580370ff2 0x46a015c013004a)) (q (w 0x70c0db81730282 0x2b407e804f02da 0x1c6401bc1f30162 0x9c408d40af848e) (w 0x25dc28d81cd033a 0x5dc43c826d098e 0x1eb4396843d14e2 0x2bc0988411048e))))))))) (q (q (q (q (q (q (q (w 0x170404185910016 0x13a041c0110b0a 0x5cc08d404f80ea 0x13c123871880eb) (w 0x25dc0bb40af8106 0x1eb4448853f0866 0x1cc08d40b38022 0xed42ea819d0166)) (q (w 0x20c02780af048e 0x4c012802b010e 0xae0e68098804b 0x4c00780251449) (w 0x96c1228122804b 0x96012801305a2 0x13e021819100ad 0x65c03088cb0125))) (q (q (w 0x1444457806480af 0x18e403082bb02da 0x91c04040658212 0x1e9400982d1004a) (w 0x205c32b4025804a 0x175c1bb85050a06 0x3bc32a8841023e 0x19c08e86d30d9a)) (q (w 0x10f405e82b7107e 0x4c4306858b0b82 0x235c51440678822 0x67437481011182) (w 0x284020819a80e7 0x1cfc020ca3100e6 0x232c01b872300ce 0x20a440c88230fc2)))) (q (q (q (w 0x14ac3d8819d076a 0x44408800f0e1a 0x273c01288050026 0x4c00780250e1a) (w 0x10240c387f680cf 0x4ac21e82b701b6 0x1ce2ce800f0e1a 0x150c002805f0145)) (q (w 0x37451881390d86 0x5b404f811b035a 0xd402c809d0376 0x20440f980730e7e) (w 0x10201ac1971052 0x34c1da819d1196 0x1fdc4148811006a 0x201403389cf0f62))) (q (q (w 0x4c00780250e1a 0x940df87f6806b 0x10242064041806a 0x155c0f6851b037a) (w 0x1441d78a0f0362 0x18e40cb85eb1196 0x16603082a500ca 0x109420b83a300dd)) (q (w 0x174038405f814a 0x63c2f481f10b9a 0x401d805f00da 0x65c084802b141e) (w 0x1fdc03280610c72 0x17ac03281df02ba 0x1040098035001e 0x9438689cf004a))))) (q (q (q (q (w 0x76c000c013001e 0x1e940e480008027 0x455880130f7a 0x9659780008027) (w 0xabc380825504dd 0x9400980010b62 0x206412087c08003 0x299c01340138022)) (q (w 0x43c03583b701aa 0x9605583cd04fe 0x1ac02a83170235 0x4dc5398209021e) (w 0xac0d2806e804f 0x3a41ce80b502be 0x4dc0528417008e 0x2ac01288cb00a6))) (q (q (w 0x84000802f037e 0xee08887f6806b 0xec01780350e19 0x1201ac00103ae) (w 0x299c19f803b841e 0x444658053026e 0x15605585630083 0x154391841103b9)) (q (w 0x1754000824100ab 0xd4c048405d8b16 0x1ab4158884102d2 0x266403d814b02ce) (w 0x1f2441881710b66 0x10e42cd83cd0f8a 0x12bc02280010266 0x442c585c1091a)))) (q (q (q (w 0x1c3402e87f680bf 0x1754322805f0482 0x17600985eb006a 0x1f043e4805f0129) (w 0x41e6805d047e 0x3f40e0405d8022 0x41c02381570386 0x38c0be405f8342)) (q (w 0x1960d08107008e 0x84397406780a6 0x19c38d84110aca 0x17041f682410f86) (w 0x1b402a87c880db 0x175432280010266 0x44411040558bd6 0xd42c5801b00aa))) (q (q (w 0x2f52009c05d0026 0x232009c013048e 0x4c00087b1079a 0xd646581fa8037) (w 0xe6202ac0110f51 0x40c15683530cd2 0x147442081690d16 0x1ab435a82a709ee)) (q (w 0x12342d989990296 0x170421c859b0992 0x11402a858507da 0x1c6403387aa80ab) (w 0xfb42c2843904ea 0x15437b87a30b82 0x4cc00d87b10f3a 0x1ec420a80130002)))))) (q (q (q (q (q (w 0x9a40eb40138026 0x8fc3e5401b8026 0x6e009801b07b2 0x4c00d83d90f65) (w 0xdb41ce80be8037 0xb40a781af02a6 0xb600880b102fa 0x15620881c50dd9)) (q (w 0x66410487571679 0x17600880ab021e 0x4438281830dd9 0x1740538a9280cf) (w 0x210434580670042 0xf3404786cd0da2 0x183443e80010872 0x17542ba802d00aa))) (q (q (w 0x15646485bb0ae6 0x840fc88570019 0x1f0437c858b0156 0x16ec2b9857500aa) (w 0x18342e08001079a 0x6c00980111192 0x9ec28e816080ab 0x10443b4817b02f2)) (q (w 0x24f438d8ad3108e 0x18342e084390b36 0x162c3e280c1008a 0x176008823f0f82) (w 0x8542b985750059 0x1f0c02e802d9192 0x402a8159047e 0x6c2ea801310fa)))) (q (q (q (w 0xc3c0c6832480ab 0x51c0b98035150a 0xdfc056810b03ee 0x10441ab8471021a) (w 0xaac0aa80531746 0x16ec3dd86ff0aea 0x21f421c859b079a 0x44464855b0baa)) (q (w 0x2ec5278a84806b 0x7bc085819902e6 0x16ec008857500a6 0x1b3c33d86ff0e3e) (w 0x170421c808f04ea 0xd43dd80110ab6 0x1542b588c90002 0x1cb201ac01b0026))) (q (q (w 0x840e281551266 0x1bdc2b985750b16 0x23242dd8015018a 0x1c642c58274802b) (w 0x442ea802d0f52 0x5643ce85c10872 0x6c0098001002a 0x4e01a87a3006a)) (q (w 0x15f41db82ff0065 0x26c200ac10f0796 0x400981d7005e 0x1f2401787ca8037) (w 0x400d8255005b 0x95c3dd401b8026 0x4c00d80338fee 0x341b8849a8037))))) (q (q (q (q (w 0x1c6c37c80ab0882 0x24420486ab10aa 0x166c1ae86ad1082 0x52c4cc81e30266) (w 0x1ec1e688310872 0x1f243e287c1099e 0x40228013135a 0x26b43ce80110036)) (q (w 0x96c3e4400d8026 0xcc009800d04aa 0x6d42dd400d8026 0x74c0ba81808037) (w 0x16ec0d5801b0ae6 0x1bdc00dc0110156 0x34009823d09da 0x6a019c01304aa))) (q (q (w 0x90c3ce401b89da 0x4c019801b0df2 0x8f43d1400d801a 0x343dd8013001a) (w 0x4e0d3870c801b 0x15c0ef805902b9 0xce00780010872 0xca01ac1e51051)) (q (w 0x18e40158119009e 0xdc0cb80350212 0x4c0ac8133079a 0x4a019c001001e) (w 0x1ec202ac00f0486 0xf340198055011a 0x812019c001001a 0x5243b4810700a2)))) (q (q (q (w 0x2f0c02780cd04da 0xdc376841100f6 0xfb4007870905a2 0x3c38680110b0a) (w 0x9ec1bd4051808a 0x36c43c853504ba 0x10441d280a9108e 0x170421c859b0262)) (q (w 0xdc39140558b16 0x91c411881900aa 0x11402881590182 0x3401980010266) (w 0xb4409140518022 0x9b4027802a80ab 0x104403d876912ee 0x1143d687190262))) (q (q (w 0x4401b82d10b0a 0x1540ac80550f62 0xcc000800d00a2 0x3c122870c8067) (w 0x90c019800d006f 0x96c01940458066 0x1ec4006804500aa 0x38403e4033808a)) (q (w 0x34558800d0066 0xf3441a87f6801b 0x3406487be8067 0x22400040458002) (w 0x343d3800d1022 0x1d2000c0451562 0x32c18d8039018e 0xeb410488cb00a6))))))) (q (q (q (q (q (q (w 0x392006c0df0006 0x39c09d4039859a 0x3606c800c808b 0x1bfc027c0030001) (w 0x2006c001001a 0x5fa028c2470172 0x43d8823f009e 0x122006c00d00a2)) (q (w 0x36400688050db6 0x3600089830002 0x12604b83ad004d 0xf34235801d0069) (w 0x146426e8aee803b 0xeb4465855906da 0xd600880010bd6 0x75c013802f012d))) (q (q (w 0x102027c3ad0026 0x822020c70d03d2 0x7a40ec803b8076 0xeb41688041019e) (w 0x10600880d91196 0x2ac02989c7004d 0x10400b8051875a 0xb4406c804f0baa)) (q (w 0x22c000807f0083 0x15e017804880ab 0x3640e380550019 0x14401d40558002) (w 0x232c1d681e903b2 0x11401a403b8022 0x17ac321814d032e 0xec00b80358002)))) (q (q (q (w 0x3641e6804f0baa 0x3d200bc16f0002 0x11ac00e802d0032 0xf3401a84148033) (w 0x762ea800101b2 0x175400e80350f91 0x406c83cd0032 0x3840068055002e)) (q (w 0x260c02a800d002e 0xbfc01140018002 0x5e0298164801b 0x1c4200cc01104f9) (w 0x13200ec70100d2 0xd600080238482 0x404d80791055 0x9a011c0010046))) (q (q (w 0x6941d78163109e 0x232c02980e902be 0x20ac02481bf0c42 0x8c009802f027e) (w 0x8e00081d705a2 0x6cc0f08461022d 0x400380ab1012 0x76000801c800f)) (q (w 0x1160b981d10c45 0x26a003c0070039 0x2de2003c0070242 0x441581b303c2) (w 0x3940228b4c803b 0x72022c13f00a6 0x1c009802f027e 0x22c0fe81d70046))))) (q (q (q (q (w 0x2ac0ce8038800f 0x2014386805303fa 0x622009c08b006a 0x8241a08113062e) (w 0x158c002839d004e 0x2c42d4801700a6 0x33c0fe80179196 0x84396401d85a2)) (q (w 0x104435080238876 0x9e26483ed026a 0x279401380410051 0x904067801d0e32) (w 0x7f400385d505a2 0x22c00080130032 0x7601d80288033 0x4c03b80170065))) (q (q (w 0xc92013c0190e1a 0x1d5c0d882090062 0x9446581a5075e 0x3a40af80e5079a) (w 0x1c3402280530156 0x175425782d108d6 0x6400380270026 0x6438685d5003a)) (q (w 0x960fe8001000e 0x9e00c80170e19 0x1c8c208855f15d9 0x1c30d843b004e) (w 0x1cfc01287b10026 0x7400c870d008a 0x6438680070baa 0x1e04581fd0002)))) (q (q (q (w 0x6a200cc00100b5 0x67c3d7889902a6 0x21407983b9007a 0x45400ec00100ca) (w 0x104401180a8804b 0xbc40d800b07da 0x39405d80e9024a 0x8e008812f00a6)) (q (w 0x7a400283ad1671 0x2794011802903b2 0x68402980250e32 0x1c12087ab0dee) (w 0x45401a802f03ae 0x6604580010032 0x1f6c0ad81510e91 0x9fc0b5805f0eae))) (q (q (w 0x740298085002a 0x2ac41585ab008a 0x207c1e680010e1a 0x11ac1688019000e) (w 0x6400382210026 0x15c01d40158116 0x5440880130e1a 0xfc07c40138032)) (q (w 0x1c40f85ab077a 0x6400a88111056 0x884000801301ae 0x6aa003c0070032) (w 0x23243fd8001003e 0x9dc0008711000e 0x8fc3da4013800e 0x1c13b80010026)))))) (q (q (q (q (w 0xf402581f4800f 0x400387cd003e 0x3fc0b8401383fa 0x14643e781a5075e) (w 0x3ac21d841102be 0x1cbc094871b01d2 0x840558017008e 0x1a4005846b00a6)) (q (w 0x1c46583ed005e 0x1c01680630022 0xaf2005c1fd0026 0xac1708043008e) (w 0x65c31688cb016e 0x1a4082800b0023 0x2e00381fd0026 0x1c00580110f91))) (q (q (w 0x182005c1fd0026 0x12c0754015830a 0x111423f800500d6 0x30c46580fb089e) (w 0x4400387bf0c56 0x1a4082802f0016 0x160fe80070026 0xeb45c8844f0019)) (q (w 0x5400180c31196 0x2400980070f92 0x143e488110c5a 0x2c0fe8013000e) (w 0xc13b87cc8007 0xa002c001000e 0x26fa001c0051562 0x1c443fd800f0036)))) (q (q (w 0xa002c0030002 0x49c0018037137e 0x1600289790006 0x1ed4003c0030486) (w 0x96c00240018002 0x1c3d840038006 0x1800112f2 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h81 h91 h100 h108 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2725862 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1216,(R u101 Z2313 101),Z3260⟩,⟨Z404,Z1529,Z2477,Z3737⟩,⟨(R Z670 u69 69),(R u100 Z1750 100),Z2753,Z3930⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R u121 Z2944 121),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,Z1288,Z2368,(R u120 Z3292 120)⟩,⟨Z495,Z1550,Z2583,Z3820⟩,⟨Z751,Z1809,Z2826,Z3952⟩,⟨Z1019,(R u120 Z2045 120),(R u57 Z3014 57),(R Z4052 u91 91)⟩⟩,⟨⟨(R u100 Z176 100),(R u28 Z1401 28),Z2401,Z3309⟩,⟨Z522,Z1588,Z2643,Z3875⟩,⟨Z806,(R (R u100 Z1870 100) u108 108),(R u120 Z2895 120),Z3980⟩,⟨(R u85 Z1073 85),Z2161,(R u57 Z3106 57),Z4071⟩⟩,⟨⟨(R Z297 u69 69),(R u85 Z1481 85),Z2428,Z3578⟩,⟨(R Z613 u108 108),(R Z1654 u92 92),(R u120 Z2684 120),Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u57 Z2919 57),Z4015⟩,⟨(R u21 Z1142 21),Z2215,Z3204,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1220,Z2329,Z3264⟩,⟨(R u65 Z443 65),Z1536,(R Z2486 u108 108),Z3760⟩,⟨Z697,Z1755,(R u120 Z2790 120),Z3934⟩,⟨Z945,(R u101 Z1996 101),(R u57 Z2950 57),(R Z4039 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1336 u92 92) u122 122),Z2374,Z3297⟩,⟨Z500,Z1559,(R Z2591 u122 122),Z3835⟩,⟨Z781,(R u100 Z1847 100),(R u120 Z2838 120),Z3963⟩,⟨(R Z1036 u92 92),(R u120 Z2051 120),(R u121 Z3028 121),(R Z4057 u91 91)⟩⟩,⟨⟨(R u100 Z182 100),(R u28 Z1405 28),Z2413,Z3331⟩,⟨Z543,(R Z1600 u91 91),Z2649,Z3880⟩,⟨Z810,(R u101 Z1891 101),(R u120 Z2901 120),Z3987⟩,⟨(R u21 Z1083 21),(R Z2168 u122 122),(R u57 Z3118 57),Z4076⟩⟩,⟨⟨Z309,(R u85 Z1493 85),Z2434,Z3620⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1658 u92 92),Z2688,Z3911⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z2924 57),Z4020⟩,⟨(R u85 Z1157 85),(R Z2220 u108 108),(R Z3210 u122 122),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1225,Z2345,Z3270⟩,⟨(R u65 Z450 65),Z1540,(R Z2537 u81 81),Z3775⟩,⟨Z709,Z1765,(R u120 Z2794 120),Z3939⟩,⟨Z972,Z2009,(R u57 Z3000 57),Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1340 u92 92) u122 122),Z2380,(R u120 Z3301 120)⟩,⟨Z504,Z1566,Z2600,Z3861⟩,⟨Z790,(R u100 Z1856 100),(R u120 Z2842 120),Z3967⟩,⟨(R Z1040 u92 92),Z2064,Z3052,(R Z4062 u91 91)⟩⟩,⟨⟨(R u100 Z186 100),(R u28 Z1409 28),Z2417,Z3458⟩,⟨Z556,Z1606,(R u120 Z2674 120),Z3885⟩,⟨Z816,(R u101 Z1898 101),(R u120 Z2907 120),Z3997⟩,⟨(R u85 Z1106 85),Z2192,(R u121 Z3143 121),(R Z4082 u42 42)⟩⟩,⟨⟨Z334,Z1510,Z2448,Z3689⟩,⟨Z645,(R u37 (R u1 Z1677 1) 37),(R u120 (R u100 Z2692 100) 120),Z3920⟩,⟨Z922,(R u101 Z1941 101),(R u121 Z2936 121),Z4025⟩,⟨(R u85 Z1169 85),Z2233,Z3234,(R Z4116 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4145,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,Z2362,Z3277⟩,⟨Z488,Z1544,Z2565,Z3787⟩,⟨Z723,(R u100 Z1799 100),Z2804,(R Z3945 u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2034 u36 36) u56 56),(R u57 Z3010 57),Z4048⟩⟩,⟨⟨Z172,(R u28 Z1397 28),Z2388,(R u120 Z3305 120)⟩,⟨Z510,Z1573,Z2630,Z3866⟩,⟨Z796,(R (R u100 Z1866 100) u108 108),(R u120 Z2888 120),Z3972⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R (R (R Z3101 u92 92) u108 108) u122 122),Z4066⟩⟩,⟨⟨Z262,(R u28 Z1413 28),Z2424,Z3524⟩,⟨Z593,Z1646,(R u120 Z2680 120),Z3897⟩,⟨Z823,(R u37 Z1907 37),(R u120 Z2911 120),Z4005⟩,⟨(R u85 Z1110 85),Z2196,Z3180,Z4086⟩⟩,⟨⟨(R Z352 u69 69),Z1519,Z2459,Z3718⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3925⟩,⟨Z926,(R u37 Z1969 37),(R u121 Z2940 121),Z4029⟩,⟨Z1196,(R u101 Z2304 101),Z3251,(R Z4122 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1217 120),(R u101 Z2317 101),Z3261⟩,⟨(R u65 Z434 65),Z1530,(R Z2482 u108 108),Z3756⟩,⟨Z671,(R u100 Z1752 100),Z2770,Z3931⟩,⟨(R Z933 u81 81),(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122),Z4035⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1313,Z2369,Z3293⟩,⟨Z497,Z1551,Z2586,Z3825⟩,⟨Z756,Z1811,(R Z2829 u56 56),Z3958⟩,⟨Z1021,(R u120 Z2047 120),(R u57 Z3015 57),(R (R Z4054 u42 42) u91 91)⟩⟩,⟨⟨(R u100 Z177 100),(R u28 Z1402 28),Z2409,(R u120 Z3310 120)⟩,⟨Z531,Z1589,Z2644,Z3876⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R u120 Z2896 120),Z3981⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2164 u108 108) u122 122),(R u57 Z3111 57),Z4072⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1487 85),Z2430,Z3579⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1655 u92 92),(R u120 (R u100 Z2685 100) 120),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R u57 Z2921 57),Z4017⟩,⟨(R u21 Z1144 21),(R Z2217 u108 108),(R Z3205 u122 122),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1221 120),Z2332,Z3265⟩,⟨(R u65 Z446 65),Z1537,(R Z2487 u108 108),Z3762⟩,⟨Z698,Z1757,(R u120 Z2791 120),Z3935⟩,⟨Z954,(R u101 Z1997 101),(R u57 Z2951 57),Z4040⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1337 u92 92) u122 122),Z2375,(R u120 Z3298 120)⟩,⟨Z501,Z1560,(R Z2592 u122 122),Z3858⟩,⟨Z784,(R u100 Z1848 100),(R u120 Z2839 120),Z3964⟩,⟨(R Z1037 u92 92),(R u120 Z2053 120),(R u121 Z3036 121),(R Z4058 u91 91)⟩⟩,⟨⟨(R u100 Z183 100),(R u28 Z1406 28),Z2414,Z3339⟩,⟨Z545,(R Z1602 u91 91),Z2651,Z3881⟩,⟨Z811,(R u101 Z1894 101),(R u120 Z2903 120),Z3989⟩,⟨(R u21 Z1085 21),(R (R Z2169 u108 108) u122 122),(R u121 Z3132 121),Z4077⟩⟩,⟨⟨Z331,Z1496,Z2435,Z3661⟩,⟨Z618,Z1659,(R u100 Z2689 100),Z3915⟩,⟨Z901,(R u101 Z1938 101),(R u57 Z2928 57),Z4021⟩,⟨(R u85 Z1159 85),(R Z2221 u108 108),Z3211,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u120 Z1226 120),Z2356,Z3271⟩,⟨Z455,Z1541,Z2541,Z3776⟩,⟨Z713,(R u100 Z1796 100),(R u120 Z2795 120),Z3940⟩,⟨(R (R Z983 u81 81) u91 91),Z2011,(R u57 Z3001 57),Z4044⟩⟩,⟨⟨(R u65 Z129 65),Z1367,Z2382,Z3302⟩,⟨Z505,Z1569,Z2615,Z3862⟩,⟨Z792,(R u100 Z1857 100),Z2850,Z3968⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),Z3073,(R Z4063 u91 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u28 Z1410 28),Z2418,Z3465⟩,⟨(R Z559 u91 91),Z1630,(R u100 Z2676 100),Z3886⟩,⟨Z819,(R u101 Z1901 101),(R u120 Z2908 120),Z3999⟩,⟨(R u85 Z1107 85),Z2193,(R u121 Z3144 121),Z4083⟩⟩,⟨⟨Z335,Z1513,Z2454,Z3690⟩,⟨Z648,(R u37 (R u1 Z1678 1) 37),(R u100 Z2693 100),Z3922⟩,⟨Z923,(R u37 Z1959 37),(R u121 Z2937 121),Z4026⟩,⟨(R u85 Z1170 85),Z2242,Z3235,(R Z4117 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1239 57),Z2365,Z3280⟩,⟨Z489,Z1545,Z2567,Z3789⟩,⟨Z724,(R u100 Z1800 100),Z2806,Z3946⟩,⟨Z989,(R u100 Z2042 100),(R u57 Z3011 57),Z4049⟩⟩,⟨⟨Z173,(R u28 Z1398 28),Z2389,Z3306⟩,⟨Z512,Z1582,Z2633,Z3868⟩,⟨Z797,(R u100 Z1867 100),(R u120 Z2889 120),Z3973⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z4068 u42 42)⟩⟩,⟨⟨Z284,(R u28 Z1414 28),Z2425,Z3525⟩,⟨Z596,Z1647,(R u100 Z2681 100),Z3900⟩,⟨Z824,(R u37 Z1908 37),(R u57 Z2914 57),Z4006⟩,⟨(R u85 Z1111 85),Z2209,Z3181,Z4087⟩⟩,⟨⟨Z400,Z1520,Z2460,Z3719⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z927,(R u37 Z1970 37),(R u121 Z2941 121),Z4031⟩,⟨Z1213,(R u101 Z2307 101),Z3257,(R Z4123 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1218 120),(R u101 Z2320 101),Z3262⟩,⟨(R u65 Z437 65),Z1532,(R Z2483 u108 108),Z3758⟩,⟨Z674,(R u100 Z1753 100),Z2771,Z3932⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),(R u57 Z2947 57),Z4036⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4157,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1319,Z2372,Z3294⟩,⟨Z498,Z1553,(R Z2588 u122 122),Z3830⟩,⟨Z777,Z1817,(R Z2830 u56 56),Z3960⟩,⟨Z1027,(R u100 Z2048 100),(R u121 Z3026 121),(R Z4055 u91 91)⟩⟩,⟨⟨Z178,(R u28 Z1403 28),Z2411,Z3313⟩,⟨Z539,Z1595,Z2645,Z3878⟩,⟨Z808,(R u101 Z1889 101),(R u120 Z2899 120),Z3983⟩,⟨Z1076,(R (R Z2166 u108 108) u122 122),(R u57 Z3112 57),Z4073⟩⟩,⟨⟨Z300,(R u85 Z1488 85),Z2431,Z3598⟩,⟨(R (R Z615 u92 92) u108 108),Z1656,(R u120 Z2686 120),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R u57 Z2922 57),(R Z4018 u91 91)⟩,⟨(R u21 Z1145 21),(R Z2218 u108 108),(R Z3206 u122 122),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4134,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u120 Z1223 120),Z2333,Z3267⟩,⟨(R u65 Z447 65),Z1538,(R u57 Z2490 57),Z3763⟩,⟨Z701,Z1758,(R u120 Z2792 120),Z3937⟩,⟨Z968,(R u101 Z1998 101),(R u57 Z2953 57),Z4041⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1338 u92 92) u122 122),Z2376,(R u120 Z3299 120)⟩,⟨Z502,Z1562,(R Z2593 u122 122),Z3859⟩,⟨Z786,(R u100 Z1850 100),(R u120 Z2840 120),(R Z3965 u91 91)⟩,⟨Z1038,(R u120 (R u100 Z2054 100) 120),(R u121 Z3037 121),(R Z4059 u91 91)⟩⟩,⟨⟨Z184,(R u28 Z1407 28),Z2415,Z3341⟩,⟨Z547,(R Z1604 u91 91),Z2656,Z3882⟩,⟨Z813,(R u101 Z1895 101),(R u120 Z2905 120),Z3990⟩,⟨(R u85 Z1103 85),Z2170,(R u121 Z3137 121),Z4078⟩⟩,⟨⟨Z332,Z1500,Z2441,Z3663⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2690 100) 120),Z3918⟩,⟨Z920,(R u101 Z1939 101),(R u57 Z2929 57),(R Z4023 u42 42)⟩,⟨(R u85 Z1166 85),Z2229,Z3232,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1227 120),Z2358,Z3274⟩,⟨Z459,Z1542,Z2562,Z3784⟩,⟨Z718,(R u100 Z1797 100),Z2796,Z3943⟩,⟨(R (R Z984 u81 81) u91 91),Z2020,(R u57 Z3002 57),Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1395 28),Z2383,Z3303⟩,⟨Z506,Z1571,Z2616,Z3863⟩,⟨Z793,(R u100 Z1860 100),Z2858,(R Z3970 u42 42)⟩,⟨(R u21 Z1049 21),(R u121 Z2093 121),(R (R Z3099 u108 108) u122 122),(R Z4064 u91 91)⟩⟩,⟨⟨Z188,(R u28 Z1411 28),Z2420,Z3467⟩,⟨(R Z564 u91 91),Z1635,(R u120 Z2678 120),Z3895⟩,⟨Z820,(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120),Z4001⟩,⟨(R u85 Z1108 85),Z2194,Z3158,Z4084⟩⟩,⟨⟨Z343,Z1515,Z2456,Z3694⟩,⟨Z651,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3923⟩,⟨Z924,(R u37 Z1961 37),(R u121 Z2938 121),Z4027⟩,⟨Z1180,Z2276,Z3236,(R Z4119 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4147,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),Z2366,Z3283⟩,⟨Z491,Z1546,Z2577,Z3792⟩,⟨Z747,(R u100 Z1801 100),Z2823,Z3947⟩,⟨Z1016,(R u120 (R u100 Z2043 100) 120),(R u57 Z3012 57),(R Z4050 u91 91)⟩⟩,⟨⟨(R u100 Z174 100),(R u28 Z1399 28),Z2392,(R u120 Z3307 120)⟩,⟨Z518,Z1583,Z2641,Z3873⟩,⟨Z804,(R (R u100 Z1868 100) u108 108),(R u120 Z2890 120),Z3974⟩,⟨(R u85 Z1064 85),(R u121 Z2106 121),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4069⟩⟩,⟨⟨Z287,(R u21 Z1449 21),Z2426,Z3570⟩,⟨Z602,Z1648,Z2682,Z3901⟩,⟨Z825,(R u37 Z1910 37),(R u57 Z2915 57),Z4011⟩,⟨(R u85 Z1112 85),Z2213,Z3184,Z4089⟩⟩,⟨⟨Z402,Z1521,Z2461,Z3722⟩,⟨(R Z668 u69 69),Z1712,(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨Z929,(R u37 Z1972 37),(R u121 Z2942 121),Z4032⟩,⟨Z1214,(R u101 Z2310 101),Z3258,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1219,Z2325,Z3263⟩,⟨(R u65 Z440 65),Z1533,(R Z2484 u108 108),Z3759⟩,⟨Z694,(R u100 Z1754 100),(R Z2777 u56 56),Z3933⟩,⟨Z936,(R u101 Z1995 101),(R u57 Z2948 57),Z4037⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4161,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1331,Z2373,(R u120 Z3295 120)⟩,⟨Z499,Z1557,(R Z2589 u122 122),Z3833⟩,⟨Z779,(R u100 Z1845 100),(R u120 Z2837 120),Z3961⟩,⟨Z1031,(R u120 (R u100 Z2049 100) 120),(R u121 Z3027 121),(R Z4056 u91 91)⟩⟩,⟨⟨Z181,(R u28 Z1404 28),Z2412,Z3328⟩,⟨Z542,Z1599,Z2647,Z3879⟩,⟨Z809,(R u101 Z1890 101),(R u120 Z2900 120),(R Z3985 u91 91)⟩,⟨(R u21 Z1081 21),(R (R Z2167 u108 108) u122 122),(R u57 Z3117 57),Z4074⟩⟩,⟨⟨Z308,(R u85 Z1490 85),Z2433,Z3619⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1657 u92 92),(R u100 Z2687 100),Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),(R u57 Z2923 57),Z4019⟩,⟨(R u85 Z1156 85),(R Z2219 u108 108),(R Z3207 u122 122),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1224 120),Z2343,Z3268⟩,⟨(R u65 Z449 65),Z1539,(R u121 Z2516 121),Z3764⟩,⟨Z707,Z1763,(R u120 Z2793 120),Z3938⟩,⟨Z969,(R u101 Z1999 101),Z2999,Z4042⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),Z2379,Z3300⟩,⟨Z503,Z1563,Z2594,Z3860⟩,⟨Z787,(R u100 Z1851 100),(R u120 Z2841 120),Z3966⟩,⟨(R Z1039 u92 92),(R u120 (R u100 Z2056 100) 120),(R u121 Z3039 121),(R Z4060 u91 91)⟩⟩,⟨⟨(R u100 Z185 100),(R u28 Z1408 28),Z2416,Z3452⟩,⟨Z551,(R Z1605 u91 91),Z2662,Z3883⟩,⟨Z815,(R u101 Z1896 101),(R u120 Z2906 120),(R Z3995 u42 42)⟩,⟨(R u85 Z1104 85),Z2191,(R u121 Z3138 121),(R Z4081 u42 42)⟩⟩,⟨⟨Z333,Z1504,Z2447,Z3668⟩,⟨Z622,(R u37 (R u1 Z1672 1) 37),(R u120 Z2691 120),Z3919⟩,⟨Z921,(R u101 Z1940 101),(R u121 Z2935 121),Z4024⟩,⟨(R u85 Z1168 85),Z2230,Z3233,(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1228 120),Z2361,Z3276⟩,⟨Z486,Z1543,Z2563,Z3786⟩,⟨Z720,(R u100 Z1798 100),Z2797,Z3944⟩,⟨(R (R Z986 u81 81) u91 91),Z2026,(R u57 Z3003 57),Z4047⟩⟩,⟨⟨Z139,(R u28 Z1396 28),Z2385,(R u120 Z3304 120)⟩,⟨Z507,Z1572,Z2618,Z3864⟩,⟨Z795,(R (R u100 Z1865 100) u108 108),(R u120 Z2886 120),Z3971⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),(R (R Z3100 u92 92) u122 122),Z4065⟩⟩,⟨⟨Z261,(R u28 Z1412 28),Z2421,Z3517⟩,⟨Z565,Z1642,(R u120 (R u100 Z2679 100) 120),Z3896⟩,⟨Z822,(R u37 Z1906 37),(R u120 Z2910 120),Z4003⟩,⟨(R u85 Z1109 85),Z2195,Z3179,Z4085⟩⟩,⟨⟨(R Z348 u69 69),Z1516,Z2458,Z3716⟩,⟨Z657,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3924 u91 91)⟩,⟨Z925,(R u37 Z1962 37),(R u121 Z2939 121),Z4028⟩,⟨Z1182,Z2299,Z3245,(R Z4121 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),Z2367,Z3291⟩,⟨Z492,Z1547,Z2580,Z3810⟩,⟨Z749,Z1808,Z2824,(R Z3950 u42 42)⟩,⟨Z1018,(R u100 Z2044 100),(R u57 Z3013 57),(R Z4051 u91 91)⟩⟩,⟨⟨Z175,(R u28 Z1400 28),Z2394,(R u120 Z3308 120)⟩,⟨Z519,Z1587,Z2642,Z3874⟩,⟨Z805,(R (R u100 Z1869 100) u108 108),(R u120 Z2891 120),Z3978⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),Z3105,Z4070⟩⟩,⟨⟨Z293,(R u85 Z1475 85),Z2427,Z3574⟩,⟨(R Z612 u92 92),(R Z1653 u92 92),(R u100 Z2683 100),(R Z3902 u91 91)⟩,⟨Z827,(R u37 Z1913 37),(R u57 Z2917 57),Z4013⟩,⟨Z1128,Z2214,Z3200,Z4092⟩⟩,⟨⟨Z403,Z1527,Z2465,Z3724⟩,⟨(R Z669 u69 69),(R u100 Z1749 100),(R u101 (R u85 Z2746 85) 101),(R Z3929 u42 42)⟩,⟨(R Z930 u81 81),(R u37 Z1974 37),(R u121 Z2943 121),Z4033⟩,⟨(R u120 Z1215 120),(R u101 Z2311 101),Z3259,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
