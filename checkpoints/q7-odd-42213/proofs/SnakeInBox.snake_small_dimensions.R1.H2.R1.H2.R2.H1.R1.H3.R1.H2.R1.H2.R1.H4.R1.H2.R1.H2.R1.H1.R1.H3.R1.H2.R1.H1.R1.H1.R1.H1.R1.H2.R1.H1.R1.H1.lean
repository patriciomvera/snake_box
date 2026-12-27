import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 1794255) (lf 1007723)) (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 8265082710607389065360) (lf 811059)) (node (node (lf 99516339658901) (lf 13087604776) (lf 99516339658901) (lf 99516339658901)) (lf 3691421721) (lf 69825498701915) (lf 3187075)) (node (node (lf 121506572181645) (lf 2064579) (lf 121506572181645) (lf 121506572181645)) (lf 12953567392) (lf 1892455) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (lf 35737416605713) (lf 1777753) (lf 1693423836756508760)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 8120705049) (lf 140202699514015) (lf 3490067)) (node (node (lf 8191210140627843072142) (lf 16913268832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6778626117) (lf 9076843046387410583718) (lf 3359055))) (node (node (node (lf 2617368583) (lf 13087408144) (lf 2617368583) (lf 2617368583)) (lf 3288670245) (lf 16040714439) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 11274616867) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 123709622395033) (lf 16980590828)) (node (node (lf 88520954912905) (lf 876598) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956091) (lf 123710025212121) (lf 3440925)) (node (node (lf 53330676293657) (lf 16643981419) (lf 53330676293657) (lf 53330676293657)) (lf 113812943986823) (lf 62129454227497) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 105563317338136) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 62127843385361) (lf 111225344864161882050265136)) (node (node (lf 1677893651) (lf 15435874339) (lf 1677893651) (lf 1677893651)) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 1148555360443678910)) (node (node (lf 981871590655615122) (lf 16913006656) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866527) (lf 15504023779) (lf 3326251)) (node (lf 106113677861009) (lf 128106595147913) (lf 136904835915945) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 55528357404677) (lf 7315529805) (lf 2056427)) (node (node (lf 7379454317793297612932) (lf 10469531676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468943) (lf 6241689621) (lf 2023635)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 8120705079) (lf 6510338079) (lf 3293443)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 7449747535) (lf 69826572574823)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 729113) (lf 16712122584)) (node (node (lf 86871553228934) (lf 15772057652) (lf 86871553228934) (lf 86871553228934)) (lf 12819325107) (lf 1144037465621381278) (lf 3326229)) (node (node (lf 35736342749213) (lf 15772450916) (lf 35736342749213) (lf 35736342749213)) (lf 125907571875973) (lf 62129454243941) (lf 3391829))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 8781650092566125265038) (lf 140203773255855)) (node (node (lf 1204243) (lf 442403) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 123159866572952) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 2064438) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956063) (lf 123710025113761) (lf 3522847)) (node (node (lf 106113677910173) (lf 17046683755) (lf 106113677910173) (lf 106113677910173)) (lf 1646665) (lf 66528037642313) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 132505178595529) (lf 132507192107241)) (node (node (lf 1946361877) (lf 16107044899) (lf 1946361877) (lf 1946361877)) (lf 99517749035156) (lf 6510321741) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 1144019871287689374) (lf 13134568226422340206628) (lf 3506485)) (node (lf 8264866511433774596240) (lf 128107132035209) (lf 132506789388457) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 99517145063557) (lf 14027432133) (lf 13429734148749316948012)) (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 186922882859028) (lf 1859763)) (node (node (lf 1677910023) (lf 136350717116456) (lf 1677910023) (lf 1677910023)) (lf 4362510377) (lf 8523603999) (lf 3416479)) (node (node (lf 86441664369572614550798358) (lf 136352864600136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1614019) (lf 13208364209916567142438) (lf 3424585))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 5302181903) (lf 69826438291535)) (node (node (lf 783713206245908614) (lf 123155906297886) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849705) (lf 8120901705) (lf 8523833435)) (node (node (lf 1677910025) (lf 139650057355316) (lf 1677910025) (lf 1677910025)) (lf 16845856923) (lf 70925010329681) (lf 3326231)) (node (node (lf 53328528793617) (lf 139653278580836) (lf 53328528793617) (lf 53328528793617)) (lf 5302198343) (lf 66528037642343) (lf 3539285))) (node (node (node (lf 10134610055) (lf 139647641436176) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957412) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 3422740499) (lf 1597475) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 8255152219) (lf 69827243663423)) (node (node (lf 972865490711117960) (lf 109964048269376) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216672799) (lf 1013431976714764496) (lf 3227943)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 57729796874309) (lf 132506789404901) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 132505178579145) (lf 132507057856721)) (node (node (lf 1946329093) (lf 2064419) (lf 1946329093) (lf 1946329093)) (lf 4228309031) (lf 139103322218715) (lf 70927023743073)) (node (node (lf 51131384602653) (lf 15435874371) (lf 51131384602653) (lf 51131384602653)) (lf 4362592289) (lf 130307766132963) (lf 3522871)) (node (lf 319523) (lf 8560262138234951729288) (lf 136905372803273) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 15906480325) (lf 139104396091597)) (node (node (lf 918828891648401540) (lf 136349911810076) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 1540282755513368598) (lf 17114783975)) (node (node (lf 2080563207) (lf 105565196386356) (lf 2080563207) (lf 2080563207)) (lf 8120606761) (lf 140202833862863) (lf 3178761)) (node (node (lf 105014032031887) (lf 126458870415456) (lf 105014032031887) (lf 105014032031887)) (lf 1613893) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 14027448519) (lf 132507192058063)) (node (node (lf 82209907429028706310520840) (lf 131951999451166) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 8120901705) (lf 16980598971)) (node (node (lf 84628054144109948558278664) (lf 13422362678) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221977645) (lf 106390194929471084095537184) (lf 3522841)) (node (node (lf 35736342732817) (lf 16913317990) (lf 35736342732817) (lf 35736342732817)) (lf 6912860231) (lf 66527500754985) (lf 3473751))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 10403111059) (lf 15033172003) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 14832853203) (lf 14093889002892771967038)) (node (node (lf 10404369013426366930962) (lf 12885778496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 140200686117051) (lf 1013430876934635680) (lf 3162411)) (node (lf 106113677893785) (lf 99135754527523827993837576) (lf 136905372803303) (lf 3375461))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 123709085524113) (lf 1085498367650955440)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 34638307581975) (lf 139103053652125) (lf 70926621089857)) (node (node (lf 85837127663781805736230924) (lf 16107724912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8657575969) (lf 1062977070778040484) (lf 3350935)) (node (lf 1368227) (lf 1695949) (lf 8855486620552901755048) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 1053962173398220994) (lf 1941739)) (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 14698569875) (lf 203417839222834)) (node (node (lf 99516071190661) (lf 109962437656616) (lf 99516071190661) (lf 99516071190661)) (lf 8120623157) (lf 53332690034719) (lf 3195139)) (node (node (lf 720662262378037388) (lf 17046683715) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115624206496) (lf 57731273482279) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 9961593105863934074886) (lf 92369580261406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446957) (lf 794713) (lf 136905775456473)) (node (node (lf 87421443301511) (lf 125356405981236) (lf 87421443301511) (lf 87421443301511)) (lf 8120508441) (lf 1144037465621479630) (lf 3522835)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 6778560517) (lf 9076870068535266164902) (lf 3178833))) (node (node (node (lf 2617434119) (lf 109960827043856) (lf 2617434119) (lf 2617434119)) (lf 3288670217) (lf 16040845519) (lf 140203773452495)) (node (node (lf 7674638247921714299016) (lf 11275624488) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 136904298930329) (lf 16980590812)) (node (node (lf 119307817394325) (lf 1925174) (lf 119307817394325) (lf 119307817394325)) (lf 35738356211743) (lf 123710025212065) (lf 3522845)) (node (node (lf 53330676293649) (lf 16644923512) (lf 53330676293649) (lf 53330676293649)) (lf 127007083520135) (lf 66527500738633) (lf 3211615))) (node (node (node (lf 40133315338245) (lf 10201096216) (lf 40133315338245) (lf 40133315338245)) (lf 1532067) (lf 62128917192721) (lf 111225898279995991998988336)) (node (node (lf 29139004465171) (lf 15436374118) (lf 29139004465171) (lf 29139004465171)) (lf 99517816152213) (lf 1810525) (lf 1148555360443547838)) (node (node (lf 981886983952629915) (lf 139650862661696) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551768223) (lf 8634112179769926238370) (lf 3211569)) (node (lf 123705863905425) (lf 119311039013061) (lf 128108608430249) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 6241755205) (lf 1941613)) (node (node (lf 1155085) (lf 13087506460) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 186923151458372) (lf 2023603)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 3691323417) (lf 69825498701855) (lf 3318163)) (node (node (lf 34636831121431) (lf 126457259802696) (lf 34636831121431) (lf 34636831121431)) (lf 565315) (lf 13208364209916567371846) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 5436465167) (lf 62129856897071)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 6510288969) (lf 136905708339416)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 1144036915530023070) (lf 3211543)) (node (node (lf 53328528793629) (lf 131956697071716) (lf 53328528793629) (lf 53328528793629)) (lf 918844288368394372) (lf 66527500755045) (lf 3424597))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 97318121808009) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 1543675923) (lf 1335350) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 136354476007576) (lf 70927023825007)) (node (node (lf 972865490711134356) (lf 17046683702) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216705591) (lf 123709890961617) (lf 3244321)) (node (node (lf 123705863954589) (lf 17047576702) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453701) (lf 66528037642281) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 125354526933016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4094009381) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 1677893637) (lf 16107462768) (lf 1677893637) (lf 1677893637)) (lf 12148048020) (lf 6510321693) (lf 70927023808625)) (node (node (lf 51129237069845) (lf 15033983072) (lf 51129237069845) (lf 51129237069845)) (lf 1144019871287591070) (lf 13134550210374361710628) (lf 3522869)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 136904835899593) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 14832771277) (lf 13429720636300764741676)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 186923151294484) (lf 1126035161941164210)) (node (node (lf 3691192343) (lf 16912810024) (lf 3691192343) (lf 3691192343)) (lf 4362510361) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 16913072200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1630403) (lf 13208364209366475784230) (lf 3457353))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 783718705347707014) (lf 7449862223) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 5973286937) (lf 8523833403)) (node (node (lf 18143619751945) (lf 12885426230) (lf 18143619751945) (lf 18143619751945)) (lf 1126004372998078618) (lf 70925010313249) (lf 3375385)) (node (node (lf 53330676293663) (lf 15435915366) (lf 53330676293663) (lf 53330676293663)) (lf 56630151028807) (lf 62129454243913) (lf 3359063))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 53331750412305) (lf 9372022478413690945710)) (node (node (lf 10109040946669330530323) (lf 1335363) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3691405331) (lf 6376087579) (lf 14093889002893577404510)) (node (node (lf 17044376608787) (lf 123158187999296) (lf 17044376608787) (lf 17044376608787)) (lf 69823216607263) (lf 1013431976714764448) (lf 3309863)) (node (node (lf 106113677910161) (lf 16913465464) (lf 106113677910161) (lf 106113677910161)) (lf 57729796874249) (lf 136904835916005) (lf 3539297))) (node (node (node (lf 110511187370119) (lf 131951596797976) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 132506252353741) (lf 132507057856689)) (node (node (lf 3557007381) (lf 2064547) (lf 3557007381) (lf 3557007381)) (lf 4228309015) (lf 139103053766813) (lf 70927023743041)) (node (node (lf 51131384569877) (lf 15436636262) (lf 51131384569877) (lf 51131384569877)) (lf 8657575999) (lf 130307766132901) (lf 3211577)) (node (lf 417827) (lf 8560262142083443769480) (lf 136905372803241) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 13758931085) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 16912711708) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 188022797303830) (lf 139654621749478)) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (lf 8120606745) (lf 123710025097375) (lf 3244303)) (node (node (lf 7010483411371519295630) (lf 15033262176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5167980613) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 1543577607) (lf 9664118800) (lf 1543577607) (lf 1543577607)) (lf 22542605918217) (lf 14966989007) (lf 132507192058031)) (node (node (lf 82209907429036952849072140) (lf 136350046027806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030833321) (lf 5973286937) (lf 17114816731)) (node (node (lf 88520954929301) (lf 15033172022) (lf 88520954929301) (lf 88520954929301)) (lf 35738221912093) (lf 106390194929471084095471648) (lf 3244315)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 6912794631) (lf 57731273269289) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 92369177608216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 12013756563) (lf 15033720928) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 87421711769747) (lf 15772155968) (lf 87421711769747) (lf 87421711769747)) (lf 106115691307167) (lf 1859683) (lf 3195179)) (node (lf 123705863938201) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3391845))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 99516071190675) (lf 11274731560) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579116744491030) (lf 1008927827197264028) (lf 70926620958785)) (node (node (lf 121506840682651) (lf 16643981379) (lf 121506840682651) (lf 121506840682651)) (lf 96718788228421268288176160) (lf 1044961022799544484) (lf 3375425)) (node (lf 1466531) (lf 1794253) (lf 893035) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 55528088969221) (lf 5436448837) (lf 1958123)) (node (node (lf 110512261177481) (lf 10469425180) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 119860928987282) (lf 2056439)) (node (node (lf 99516339626117) (lf 123156577386536) (lf 99516339626117) (lf 99516339626117)) (lf 4362526761) (lf 6510338127) (lf 3227907)) (node (node (lf 990879889489084564) (lf 17047249022) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115624206496) (lf 61029942616135) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 729161) (lf 136905708339416)) (node (node (lf 86871620378770) (lf 126455917625396) (lf 86871620378770) (lf 86871620378770)) (lf 11511056562061215858712) (lf 1008928926708908190) (lf 3178773)) (node (node (lf 18144022470681) (lf 126459138850916) (lf 18144022470681) (lf 18144022470681)) (lf 97926681079912863791333380) (lf 9076870067985174806694) (lf 3211601))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 7046832169) (lf 14966972559) (lf 140203773452463)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 136903761928345) (lf 139105000063196)) (node (node (lf 119307280490633) (lf 16107044918) (lf 119307280490633) (lf 119307280490633)) (lf 69823350956087) (lf 123710025179345) (lf 3359007)) (node (node (lf 87045020344130017658339344) (lf 2064491) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 927851487757353094) (lf 66527500738601) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 101553901283135817486237712) (lf 111225898279995991730552880)) (node (node (lf 1946329107) (lf 1925155) (lf 1946329107) (lf 1946329107)) (lf 12148162724) (lf 6510321755) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 13422362691) (lf 981886983818403986) (lf 981886983818403986)) (lf 864796144299262110) (lf 1876069) (lf 3375413)) (node (lf 123708011454617) (lf 119310502109321) (lf 136905372803301) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 7315497029) (lf 62129722662989)) (node (node (lf 15944059559941) (lf 109961632350236) (lf 15944059559941) (lf 15944059559941)) (lf 12819243183) (lf 1531274456746983444) (lf 2056419)) (node (node (lf 1677910035) (lf 15771959336) (lf 1677910035) (lf 1677910035)) (lf 8120623145) (lf 8523604059) (lf 3326211)) (node (node (lf 34636696870935) (lf 13422649416) (lf 34636696870935) (lf 34636696870935)) (lf 581699) (lf 13208364209916567371814) (lf 3375433))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 6375989319) (lf 69826572574799)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783081) (lf 8120967257) (lf 16712007896)) (node (node (lf 18143619768341) (lf 136351522422836) (lf 18143619768341) (lf 18143619768341)) (lf 16845889723) (lf 1843297) (lf 3227927)) (node (node (lf 18144022437905) (lf 136354743648356) (lf 18144022437905) (lf 18144022437905)) (lf 1026932878448541828) (lf 57731273498697) (lf 3473749))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 128104984289445) (lf 53331750412361) (lf 9372026984762366017710)) (node (node (lf 1812111379) (lf 12885426211) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 136354006106264) (lf 70927023726687)) (node (node (lf 972861642219094152) (lf 12885450816) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705567) (lf 123709890961569) (lf 3326241)) (node (node (lf 88521357598865) (lf 136355548954736) (lf 88521357598865) (lf 88521357598865)) (lf 57729259987013) (lf 62129453998121) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 123709085573265) (lf 132507192074417)) (node (node (lf 3556974613) (lf 16643981347) (lf 3556974613) (lf 3556974613)) (lf 4228309043) (lf 6241755165) (lf 70927023808609)) (node (node (lf 51131384569883) (lf 15301640259) (lf 51131384569883) (lf 51131384569883)) (lf 1144019321196232862) (lf 13134568224772871192612) (lf 3473719)) (node (lf 1335331) (lf 7969930299079227113608) (lf 136904835899561) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 15906513101) (lf 139104396091621)) (node (node (lf 112710479126669) (lf 10469859356) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 6375923735) (lf 17114800375)) (node (node (lf 2080563219) (lf 139649252048936) (lf 2080563219) (lf 2080563219)) (lf 8120705077) (lf 140202833862875) (lf 3383707)) (node (node (lf 86441664369572614550765582) (lf 139651399532616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1728707) (lf 131407277777063) (lf 3490121))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487970) (lf 7449731087) (lf 110620845065368920025317422)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607919) (lf 6510288969) (lf 17114833147)) (node (node (lf 2214797333) (lf 548918) (lf 2214797333) (lf 2214797333)) (lf 35738222026781) (lf 106390194929471084095537232) (lf 3408153)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 6912811079) (lf 62129454243881) (lf 3408215))) (node (node (node (lf 11208417415) (lf 86871619387416) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 53331750395977) (lf 1974385)) (node (node (lf 10134659219) (lf 13422362659) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 12765696389844770185242) (lf 14093889002893577404478)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 96111964126363120197550110) (lf 1013431976714698912) (lf 3326247)) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (lf 99135754527527676485877828) (lf 128108608659657) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 136349643374616) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 123709085556881) (lf 1085498367919587536)) (node (node (lf 3556941829) (lf 17046683683) (lf 3556941829) (lf 3556941829)) (lf 3691307031) (lf 139103322218701) (lf 70927023611969)) (node (node (lf 51131384569869) (lf 1925187) (lf 51131384569869) (lf 51131384569869)) (lf 35738356162593) (lf 130307497435301) (lf 3309887)) (node (lf 811043) (lf 8560262142083443753096) (lf 132506789159081) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 15906611405) (lf 139104127590605)) (node (node (lf 1171471) (lf 139648446742556) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 188022394503190) (lf 2039929)) (node (node (lf 3691175943) (lf 13087703092) (lf 3691175943) (lf 3691175943)) (lf 4362412057) (lf 140202833862815) (lf 3326223)) (node (node (lf 8191075032088930599054) (lf 131956428636256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 6778593349) (lf 9076870068535266394278) (lf 3293515))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 16040730831) (lf 140203907735759)) (node (node (lf 82209907429036952849072136) (lf 16912728094) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 53332287234073) (lf 17114816699)) (node (node (lf 84122774184073) (lf 15301640246) (lf 84122774184073) (lf 84122774184073)) (lf 33538661785629) (lf 106390194929471083827036192) (lf 3293467)) (node (node (lf 53330676293661) (lf 16107044971) (lf 53330676293661) (lf 53330676293661)) (lf 98531217785703672605851654) (lf 66528037642341) (lf 3539287))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 62128917192777) (lf 111225898279995991999184976)) (node (node (lf 7748434236364146507923) (lf 15301640227) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187605) (lf 14967070875) (lf 140204310388927)) (node (node (lf 102815008792731) (lf 131954281152576) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 6913040483) (lf 3244331)) (node (lf 106113677893777) (lf 99135754527527676485861384) (lf 132506789404841) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 10469269532) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 132506252353681) (lf 1007715)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 4362526773) (lf 1826911) (lf 70926084087873)) (node (node (lf 121506572230805) (lf 16644595832) (lf 121506572230805) (lf 121506572230805)) (lf 106115624206496) (lf 1062975421309026468) (lf 3408193)) (node (lf 1859747) (lf 1925325) (lf 909419) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 6241787981) (lf 1925347)) (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 6241853509) (lf 2023651)) (node (node (lf 702645114753925252) (lf 125355600674856) (lf 702645114753925252) (lf 702645114753925252)) (lf 4362526745) (lf 8523620447) (lf 3252619)) (node (node (lf 990879889489035404) (lf 123158724870216) (lf 990879889489035404) (lf 990879889489035404)) (lf 12953452704) (lf 61029808365607) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 6376005711) (lf 1957999)) (node (node (lf 113809185431687) (lf 10603642910) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 991321) (lf 16712122600)) (node (node (lf 86871620378758) (lf 12080472116) (lf 86871620378758) (lf 86871620378758)) (lf 1531963) (lf 1144037465621479582) (lf 3227925)) (node (node (lf 18144022470673) (lf 15301697636) (lf 18144022470673) (lf 18144022470673)) (lf 125907840344261) (lf 1908841) (lf 3375445))) (node (node (node (lf 79187223900077411688054791) (lf 125353990062096) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 89464347790445215167578120) (lf 16040714383) (lf 131407143362735)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 136354476007624) (lf 16980476124)) (node (node (lf 720660063086346376) (lf 16643981366) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956079) (lf 123710025179297) (lf 3440927)) (node (node (lf 88521357631641) (lf 2064619) (lf 88521357631641) (lf 88521357631641)) (lf 1035941177349128326) (lf 57731139051561) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 123709085573321) (lf 111225898279994892218925104)) (node (node (lf 3556941843) (lf 1335403) (lf 3556941843) (lf 3556941843)) (lf 12148162708) (lf 6241869853) (lf 1148553160883421374)) (node (node (lf 981886983952621714) (lf 13423370312) (lf 981886983952621714) (lf 981886983952621714)) (lf 1144019871287689390) (lf 13134568226422340206660) (lf 3391797)) (node (lf 123708011454609) (lf 128107668971721) (lf 132506789388489) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 7315628109) (lf 62129722662957)) (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (lf 16040468655) (lf 186923151458324) (lf 2056371)) (node (node (lf 2080579607) (lf 131952670539816) (lf 2080579607) (lf 2080579607)) (lf 8120623129) (lf 8523604047) (lf 3350935)) (node (node (lf 34636696838159) (lf 131954818023496) (lf 34636696838159) (lf 34636696838159)) (lf 811075) (lf 13208337187768711561254) (lf 3408201))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 7449731143) (lf 69826572574767)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 97318524493969) (lf 6510288921) (lf 2056315)) (node (node (lf 1677910037) (lf 16912908340) (lf 1677910037) (lf 1677910037)) (lf 12550824091) (lf 53332690051153) (lf 3293463)) (node (node (lf 53328528793625) (lf 16913301604) (lf 53328528793625) (lf 53328528793625)) (lf 1630279) (lf 57731273498665) (lf 3490133))) (node (node (node (lf 13355786375) (lf 16912613392) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 12886237248) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 1794139) (lf 69827243663455)) (node (node (lf 972865490711134344) (lf 13087801408) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216672815) (lf 123709890896033) (lf 3211559)) (node (node (lf 106113677910169) (lf 16913399920) (lf 106113677910169) (lf 106113677910169)) (lf 57729796874311) (lf 66527500509225) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 10201423896) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 123709085556937) (lf 132507191877809)) (node (node (lf 29139004465157) (lf 16644333688) (lf 29139004465157) (lf 29139004465157)) (lf 3691405351) (lf 12839366271999406604316) (lf 70927023808577)) (node (node (lf 51129505521685) (lf 15302418532) (lf 51129505521685) (lf 51129505521685)) (lf 1581121) (lf 13134568226422339960868) (lf 3506487)) (node (lf 303139) (lf 8560226109437932765320) (lf 128108474212521) (lf 3178861)))) (node (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 14832738501) (lf 132507057823917)) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 188022797303878) (lf 16712130791)) (node (node (lf 3691175955) (lf 12080037940) (lf 3691175955) (lf 3691175955)) (lf 3557105689) (lf 123710025195679) (lf 3457287)) (node (node (lf 122608365609119) (lf 125359358771296) (lf 122608365609119) (lf 122608365609119)) (lf 1859779) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 100949364644900102929432590) (lf 140203907735783)) (node (node (lf 82208726765350394861289480) (lf 10604077086) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751766697) (lf 8120967257) (lf 16980599003)) (node (node (lf 1677893641) (lf 1597494) (lf 1677893641) (lf 1677893641)) (lf 33539064504349) (lf 106389051217826615441096736) (lf 3473689)) (node (node (lf 53328528777241) (lf 136354877866086) (lf 53328528777241) (lf 53328528777241)) (lf 4899528711) (lf 66527500755017) (lf 3424599))) (node (node (node (lf 13355901063) (lf 10200834072) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 62127843418185) (lf 70926084202605)) (node (node (lf 10403094675) (lf 13423108168) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 14967087323) (lf 14093889002893577273406)) (node (node (lf 50029859676187) (lf 126456722931776) (lf 50029859676187) (lf 50029859676187)) (lf 106115691405471) (lf 1013431976446263456) (lf 3522857)) (node (node (lf 88521223381137) (lf 17047715966) (lf 88521223381137) (lf 88521223381137)) (lf 99135164195684672269221896) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 84122371432581) (lf 16912678936) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 83417800140907063963435012) (lf 17046986878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307680295) (lf 139103322218653) (lf 70926621089889)) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8657575997) (lf 1062977070778040516) (lf 3326271)) (node (lf 1351843) (lf 12175328519692063703106) (lf 136904835670185) (lf 3309935)))) (node (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (lf 1368103) (lf 14832738445) (lf 139104127590573)) (node (node (lf 17043571204103) (lf 10603487262) (lf 17043571204103) (lf 17043571204103)) (lf 26941055115281) (lf 188022797156374) (lf 8658034793)) (node (node (lf 84022336846697872777953286) (lf 109963242962996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120705065) (lf 140202699612319) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4899512325) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 1543626759) (lf 9664225296) (lf 1543626759) (lf 1543626759)) (lf 2751782921) (lf 14966972615) (lf 140203907735727)) (node (node (lf 6493974569610265067656) (lf 139648580960286) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 136904298930377) (lf 139105000063196)) (node (node (lf 119307817394327) (lf 15435874358) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 106390194929469984315408416) (lf 3326235)) (node (node (lf 53328528744465) (lf 16108052592) (lf 53328528744465) (lf 53328528744465)) (lf 127007486189767) (lf 62129454227529) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 10200989720) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 53331750363153) (lf 111225898279995991999184944)) (node (node (lf 1220629) (lf 15302156388) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 16846119067) (lf 1148555360443678942)) (node (node (lf 102814874558611) (lf 136352327729216) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117023) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 123708011454621) (lf 128107668906183) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 10940022812) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 8855446076609906966728) (lf 1007667)) (node (node (lf 86321931657349) (lf 11274838056) (lf 86321931657349) (lf 86321931657349)) (lf 3691421737) (lf 6510338139) (lf 3162371)) (node (node (lf 121506840682645) (lf 2064451) (lf 121506840682645) (lf 121506840682645)) (lf 12953567408) (lf 1062977070777794724) (lf 3506497)) (node (lf 1351717) (lf 1695939) (lf 876643) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea1f3c3e708fd 0x125a4ecc31f0612 0x125a4edc3b50956 0x25124eec3b90a0a) (w 0x5a4efc93f0b62 0xbaa4f0c06d00ee 0x279608289e38422 0x279e1ac835d04c9)) (q (w 0x5a4f4c5e307dd 0x1f6a4f5c07300fa 0x208c3d949ed903e 0x1b524f8c78d13df) (w 0x1cca4f9c6f30c52 0x145c20149f593de 0x129424749f78a36 0x3ec081801693f3))) (q (q (w 0x27f6411882093f7 0x27fe0908123002d 0x1294500c11b0939 0x24bc30a89229407) (w 0x1a1435f4a059256 0x53a504c6a9140f 0xd6c1324a0b83a2 0x73c0a74a0d86ae)) (q (w 0x28462ae858a941f 0x284e26284c3130d 0x284c4cf84c11321 0x219c25f8868942b) (w 0x1b0a50bca1510ea 0x17dc3564a198d6a 0x24b448f88f91437 0x1ecc41187a6943b)))) (q (q (q (w 0x22ec0ea895e943f 0x1b044eb4a21933e 0x288e35486850d2a 0x1a544ca85f113a1) (w 0x22c2512c6a90d5a 0x53c513c1e5039e 0x28ae41187c69453 0x28be29e8a2d9042)) (q (w 0x125c518ca1f0921 0x1a0a51ac4a71467 0x14f2403c715100e 0x1b5a51bc6fb095a) (w 0xd8c1324a398dde 0x28a651489529477 0x28a40f281d11151 0xd7c3714a29829e))) (q (q (w 0x28fe40187b8947b 0x286c49c4a418fd2 0x1ea2521c8fb128e 0x291e3e48a45903e) (w 0x23f44af85ed12a9 0x21ac2f588749493 0x18542bb4a4b90ce 0x28ae51587b2949b)) (q (w 0x28ac24b4a4f8a6e 0x1f3e3e887ce94a3 0x294e1bd853d0efe 0x124c3a088130f55) (w 0x291c29b47ab82f2 0x2544260895294ab 0x265426089a294af 0x296e251848c94b3))))) (q (q (q (q (w 0x1b5a52ec6b50d81 0x208c3bd4a5f868a 0x298e0ec887a94c3 0x1ab2395c72b023d) (w 0x1a2c1734a658be2 0x29a615b826494cf 0x29ae48f84c51259 0x1b12536c2c3070d)) (q (w 0x208c3fd4a6f8842 0x29ce33e856a94e3 0x1cba53ac6150d8d 0x1a3c360470b8e16) (w 0xcf419b825a8e5f 0xcf610982e4866f 0xfdc3af87c50f39 0xb5c1734a7784b6))) (q (q (w 0x29ee218849694f3 0xdfa53ec5f70d55 0x8341754a7f8586 0x73c1af83849503) (w 0x96c38787609507 0x2a1602c82528ec3 0xdfa543c35f0341 0x2a2e1068a8993ce)) (q (w 0x1cb2546c6b904c9 0x10441f9472d9016 0x1c3c398441187e2 0x2a3e13882648e63) (w 0x5a3b3c81f0ecd 0x1b1a548c8ef12fa 0x2a5627c8a938c32 0x2a5e3ef88030f59)))) (q (q (q (w 0x14fa54cc56b0922 0x16f44354a9b948e 0x29844104a9d90e6 0x2a7e3e887ae94c3) (w 0x2a8649081e51231 0x2a8e0ed81d912a5 0x2a960ed81c71161 0x2a9e0fb81f904a5)) (q (w 0x203a408c8131021 0x9d41324aa9948a 0x2ab61ad83571557 0x1f64557c8230fc5) (w 0x2ace35886d69563 0x1aa255ac75f04b5 0x29c44104ab78d2a 0x178c118825494e3))) (q (q (w 0x2aee27b86c29573 0x100a55ec4410ca5 0x156421f84d7082e 0x83412b4abf8aae) (w 0xb0c1c24ac1856e 0x186c15d867a9587 0x75428e8a86958b 0x1c543d9849a950f)) (q (w 0x14f4563c7c70e2b 0x542565c4ad1593 0x5a566c1d90202 0x19da450c8a1115a) (w 0x22b62fa825704f2 0x952565c5071595 0xe1a567c5f50586 0x3fc0a84ad183b2)))))) (q (q (q (q (q (w 0x10fc26e852295a7 0x1eda0cdc1a10336 0x148e41384dd9026 0x204c3c84ad5892e) (w 0x1b7a56cc7cb15af 0x202c3824adb8d6a 0x15ec13c862295bb 0x9e412b4adf8aee)) (q (w 0x1e6a311c62304ea 0x2b761fb800315ba 0x1e6a570c7cf0a79 0x141c24b4ae39016) (w 0x1ea440f878e95cb 0x95a574c3d515cf 0x18742bc407980f2 0x2bb6109857895d7))) (q (q (w 0x1b5a577c2030ad5 0xd24285853d145a 0x674195836695e3 0x1c3c38643678342) (w 0x1c443d4848a8e1b 0x20ac3e785348e1f 0x2bd63e887ba95e7 0x3f453c4af78ede)) (q (w 0x2bee35786d695f3 0x3cc2474afd867e 0x1a5c3534aff89d6 0x15aa2cbc5971603) (w 0x14e2581c2030b8e 0xe744a84a5194a2 0x291c29c4b0592aa 0x28ae5158538960f)))) (q (q (q (w 0x1e52584c6bd04c9 0x1c4c39c47958fa2 0x2c2e0e483868e73 0x2c2c15b8a0d0701) (w 0x118c29e4b0d8392 0x2c461ce848a961f 0xe02589c0e91105 0x1c140014b158392)) (q (w 0x287c57247078e0e 0xdfa58cc48f162f 0x123a58dc2910516 0x112c33a4b1d8f52) (w 0x19e420a8624963f 0xe7449146258cee 0xe7449c4b21923e 0x1c4c3ab4b23927a))) (q (q (w 0x1dc638987708eaf 0xf6a592c22f04c9 0x1daa593c45d0b9a 0x11741ea47138e26) (w 0x1d763ae825a8ed7 0x26aa594c3071295 0x1e6c1fb4b2b8b8e 0x2cbe4018800965b)) (q (w 0x14fc3338b318f9a 0xe742df83d49667 0x2cde15c8264966b 0x245a59cc9ed0f1d) (w 0x246259dc313060e 0x2cec4998b3d8602 0x2cfe40187929677 0x3b458947378e6e))))) (q (q (q (q (w 0xb6606d82d89627 0x31a5a0cae70921 0x187c2bc447f88fe 0x2d1633f86d69687) (w 0x122a5a3ca450e69 0x1bfc0014b4989d2 0xc044a446ff8e02 0x1c463888b1c8e03)) (q (w 0x13ac24747358e6a 0x13ac29c4b1d9136 0x2d3618389489697 0x122a584c6091611) (w 0xc7447d4b4f8732 0xc2c47e4b519266 0x2b925a8cb51060e 0x1b82515c5071456))) (q (q (w 0xebc5724b538d6a 0x13ac4424b558946 0x2d6608788a696af 0x24525adc1f90465) (w 0xd843744b5d8a0e 0x229c18288a296bf 0x252c182891496c3 0x3cc2758b1896c7)) (q (w 0x1f443f0856e96cb 0x2da603b80c096cf 0x23ea5b5c4c50d55 0x2040624b6d85fa) (w 0x2dc61888b6c96df 0x25225b9c2ff1265 0x13143564b7585fa 0x2de606f848e96ef)))) (q (q (q (w 0x2dee2b48a97091d 0x2da25bec05d028d 0x1af45af40918122 0x2d7e04381508d7b) (w 0x2bdc24e4b69898a 0x7340624af785f6 0x2dbe1628b6e96ff 0x1f625c0c4a910b9)) (q (w 0xd2436b4b839046 0x46c57b4b858a22 0x105433b4b8786a2 0x9c410e44158cf2) (w 0xb9c1728387020a 0xcc1734b8983be 0xdb25c5c8cb043a 0x97c1c3837f03aa))) (q (q (w 0x2e2c5c6c27104ba 0x2e3410e4b8b85ca 0x2e2a5c6c2e70066 0x1aa42f5868b0d2a) (w 0x8e448b8b510d5a 0x2e3e25f830b062e 0x2e462c5867d0db5 0x12cc1da85110931)) (q (w 0x2e5607488849727 0x2e5e0d181df0272 0x2e66360857305c9 0x1ab435486850d16) (w 0x283428888a69737 0x20ec33e82bd0db6 0x2e7631484610b16 0xe045cfc61f13cd))))))) (q (q (q (q (q (q (w 0x279a5d0c6b50d82 0x2e8e1c08387057a 0x2d660ea8b59172d 0x2e844a28b9d1295) (w 0xe1c591833f0bca 0x2d641ec83db0702 0x1ccc3c688270fd6 0x1eec41188130fa2)) (q (w 0x250c46587b30f6e 0x2d6649c83b50966 0x1b04347827105c9 0xe1c5068b9784ea) (w 0x229c0ea8b9d8702 0x25245ac849d021e 0x12cc4a188cb0d4e 0x4e25acc939076a))) (q (q (w 0x43c0d28b9313ea 0x15341c08a0d114e 0x2e3413c88851736 0xb9c17284f701be) (w 0x250c46586c10d86 0x28324fac94b0966 0xb941c08b8d042e 0x27d64fa89489727)) (q (w 0x2d64342868b0d2a 0x24fc49c85bb00d2 0x8e45c7891716a2 0x3125c7c30b062e) (w 0x18a436940a98152 0x5540ab8a76974b 0x20865c1882082ab 0x251a538ca710cc9)))) (q (q (q (w 0x2e3e1858323171e 0x209a5a3cb470271 0x148c36d4ba79026 0x17643534ba98936) (w 0x16825d6c6971757 0x2ebe34b85d30ac2 0x2d445d8c1d50701 0x2b9c1ee4bb38472)) (q (w 0x37c2308491176b 0xaf403482eb1076 0xe1c49c8b2304e2 0x170435484a1097e) (w 0x250c49e8945141a 0x8e4465891716a2 0x2d440ea830b062e 0x2ebc5d98bb78472))) (q (q (w 0x12425d9c697175a 0x37c0d68b47968e 0x9c415e82eb1076 0x2eee50c89489773) (w 0x2ee41c38bbd8a9a 0x169414b826506da 0x250c46586910652 0x2efe25088a7021e)) (q (w 0x2d1e0d280e9168d 0x77c5c48bbf0701 0x2c8c0348b47110a 0x1aa425084bf1272) (w 0x245c5a888a7021e 0xc5c11c8bb31196 0x251c5d786970616 0x2e261858323171e))))) (q (q (q (q (w 0xbaa5c7c39d0921 0x27525d9c38704e2 0x287c2474bbf8a22 0xb9a5e1c49b1783) (w 0x1cd409c4bc581be 0x2f1e58284908e6b 0x2f264a885eb12a9 0x2f2e2c88a410939)) (q (w 0x2d440fc8b1b0469 0x8741724bcd8472 0xdb25e7c25f05aa 0xc2c1918947176e) (w 0x77c08382ea97a3 0x2f441bf838104e2 0x340028bcf04ca 0x1a9c2e98b1b0466))) (q (q (w 0x1b245e68697175a 0x245c4a181f90256 0x251c11c8b51062e 0xe1a5e6c30b0646) (w 0x2d1c5dc888503be 0x2a1c13288a7021e 0x1540298b23179e 0x8d411985d3000a)) (q (w 0x1a9c4a181f91636 0x1a5435484bf0942 0x1aa425f893900d2 0x2d445e6894b0d2a) (w 0x8e45c48947122e 0x14e1858323062e 0x6b41ed87370271 0x20ec087846101be)))) (q (q (q (w 0xaf4453894505d6 0x279c1af82bf04e2 0x1a45de8381070e 0x169c25083df1272) (w 0x252c34a86a70d52 0x251c46589171286 0xebc1858323062e 0x2d6449f423380a6)) (q (w 0x1a9c35483df0b4e 0x2a1e5c682e48e6f 0x43c3c98a3f0939 0x2edc59188a707b2) (w 0x1a439b8bad0ba6 0x169c25083df1272 0x245c1d786a70d52 0xc5c1858323128e))) (q (q (w 0x1b2411c8a868f27 0x27d251fc68b1196 0x2d6649c89f580d2 0x1b2411c8a3f0bd6) (w 0x1a5c49f868b0d0a 0x1ab425f8b58947f 0x1a2c34b893f147e 0x245c36487930d0a)) (q (w 0xc5c1858323128e 0x2d6449f47938472 0x1a143458697097e 0x28fe11c86a70d5a) (w 0x1a2c342823913e9 0x27d634b893f0d92 0x2a1a5acc81f0fc9 0x27d449c8b898bd6)))))) (q (q (q (q (q (w 0x28fc46582390d16 0x1b0c4a449f58d92 0x2a1c1c0868f0a9a 0x24e403487370ba6) (w 0x28fc4fa86a907be 0x251c46589170f26 0xc2c19183170472 0x18cc53b40698d92)) (q (w 0x1b044e943df8c62 0x14c03482328e6f 0x1a64f883d880a7 0x2d42119c8130ffd) (w 0x592029c23900a6 0x1340a7479389b6 0x27e450f849c8fff 0x1aa24fac3b5094a))) (q (q (w 0x14c4308bb78986 0x2f3608082e69773 0x40c0a8802b05d1 0x27fe0e889ff17a3) (w 0x200c5e9c7b9093d 0xed42ae858f0fd2 0x17c42f2895112aa 0x19fc17d4bd58b4e)) (q (w 0x200c413876d0db6 0x1db63f387e91026 0x16341da855d1791 0x2574314876d0b22) (w 0xd445e4c51117aa 0x253c08589ff1152 0x2f562d384c3119e 0x169c1a8811b1791)))) (q (q (q (w 0x11842f2895c9793 0x1e343d383db178e 0x1e4a5ebc9510b4e 0x154c0d0819d0656) (w 0x208c3d9849709fa 0x20f425283b517ae 0x1cc036804912a2 0x17406f89fb01f6)) (q (w 0x22a40e88a0b0296 0x24645e68bd51792 0x258c499822305fe 0x253c5dc868b0d2a) (w 0x21842618957119e 0x218426186ad00a6 0x7545c9404980a6 0x163a5dcc8550f27))) (q (q (w 0x1eec34087d10fd6 0x21545018b8717b3 0x88c17f885d0f26 0x1a2c34a887910be) (w 0x21c442c84a10472 0x1a7450b83b50b76 0x163a5edc4c30a5a 0x1e3c3f283d9047e)) (q (w 0x8fe58187db103e 0x2f6e3568bdb0d4d 0x15741ce84a5047d 0x2f7633e858a847f) (w 0x2f7e08d8bb110a9 0x2d4c43b4be19796 0x1794439862910f2 0x1fac2c7855d10d6))))) (q (q (q (q (w 0x2f7c24e87bb0fa2 0x12842d38be10c4e 0x14b434e8a17076a 0x2f6457b47bb8446) (w 0x1b0443b4bd9893a 0x2e4c1c3868f04ea 0x21540ea835f141a 0x1eec19f8bd90236)) (q (w 0x217c11182ff10ba 0x1aa42508a17076a 0x169c34e82390a5a 0x1eee438885917b6) (w 0x157443985e510d5 0x169c2c8858f0c52 0x46c2888bd297bf 0x1fa44018bb917a7))) (q (q (w 0x21c442c823917be 0x2ee642f822310f2 0x2ee41da8b8910cd 0x1a5442f82ff10ba) (w 0x8e442c87bb0d16 0x14443b647bb97b6 0x42c4ff88bd06a2 0x27ec2c68073029e)) (q (w 0x8744d782e90aba 0x169c4c989810bd6 0x2ee6261868b17a2 0x2f4627a846f0ab1) (w 0x1b045e882750c41 0x24a448f85eb125e 0x2ee25efc6550d0a 0x7dc5c682711736)))) (q (q (q (w 0x18a41c38bdf05ca 0x1a5434581e50986 0x1db63b6858c971b 0x2ee64c985f1139d) (w 0x2e6c17281f7150d 0x130c11c8bb917bf 0x24aa5dcc6950d16 0x2e345dc891f0be2)) (q (w 0x2ee61118239076a 0x159a5f0cb9b150d 0x2e244ca4be3952e 0x2ee449888f7076a) (w 0x1eec5ed823905fe 0x2e2634a868b00a6 0xcdc1fb815702ed 0x1f14405875f0f36))) (q (q (w 0xc0d387090e0a 0x27ac04180c91076 0xe641d083a307da 0x229c44280f30926) (w 0x15644fb84e309ee 0x245c110844b0aae 0x2e2c3d6858d0cc2 0x200c3f287fd0e82)) (q (w 0x1f743ef881f1026 0x232c49b82390fb6 0x15744a088c91286 0x252c4a28629127a) (w 0x15742b481e517a2 0x232c54389170406 0x1b020d3c93d0472 0x1a140d383378c16)))))))) (q (q (q (q (q (q (q (w 0x252434586950986 0xeec49c85eb0be2 0xebc5c483b9076a 0x1eec5ed85a7071a) (w 0x2a1c48b41a780a6 0x1c162b288cb0472 0x24e23a0cba70fcd 0x8fe2d385f1047e)) (q (w 0x208c3ec83370ad1 0x2514314858b0fc6 0x1c141018949047e 0x14c5ed85a70aba) (w 0x1240d3868b0d0a 0x155a11fc6951296 0xf6c24b844b09fa 0x207c02e878f0f6a))) (q (q (w 0x27e408587a9029e 0x1c1625280f313ea 0x22143828b9b122d 0x138c0f284c309ee) (w 0x17ac49c85a71292 0x1d7e3dc84968e0b 0x19844008803094a 0x112c4a48a090c16)) (q (w 0x1c142a9855909fa 0x179449c89450c52 0x252c11f893d0bd6 0x7942618bdb0b4e) (w 0x69c34a80530f76 0x1e4c45e423f8092 0x24bc47989c717a6 0x112c330860b0d82)))) (q (q (q (w 0x200c34a868b0d0a 0x1f8c41187fb0fd2 0x1c162d386290b22 0x247449489f71149) (w 0x2f4c1e485f91736 0x200c32a84c3171a 0x169c31485910fd2 0x2e4c45e479b89ea)) (q (w 0x24bc47989c717a6 0x1c142ab85590f36 0x18a42c887e91006 0x1a2c0f284c30b4e) (w 0x2f844eb47058d2a 0x2f7a3cdc93111ee 0x28323edc6950d16 0x1f761c08387057e))) (q (q (w 0x1fa44018bd3114a 0x1794491855d0b1e 0x1f6c46389291256 0x200c3f447e38b4e) (w 0x15745e9858f0fd3 0x17943c989af117a 0x24bc4e788f3138e 0x169c3cd87050fc6)) (q (w 0x1a5434581e50986 0x1e4e5ac87a88e0b 0x8fc11182ff0e09 0x1eec5ed8239034e) (w 0x2b4a0d3c04900a6 0xbfc498423f80fa 0xbfc49147059296 0x69c354479b927a))))) (q (q (q (q (w 0x12402987bb0986 0x249417f893e834f 0x130c4dc86a90fb6 0x8e402481a710da) (w 0x144445e404980a6 0x2d9c3d741a793ae 0x1eee34b86a88f53 0x200c3ef47e38986)) (q (w 0x53c014814a8fbf 0x24763f180489003 0x24a634b85d30d55 0xbaa4f5c5d90d59) (w 0x3ec4f049f78202 0x27860f1814f0296 0x2832119c2330f21 0x1e461c08387057a))) (q (q (w 0xb9a504c1e71745 0x2d9e3618b598d1e 0x12442718b8981be 0xcdc2b74b8b8916) (w 0xbac17381ff0d1e 0x188413a8386866f 0x1b04361841d0a9a 0x1b1c2a68386971b)) (q (w 0x15bc10e860b04e2 0x1a3c17281ff0066 0x1f443f08337171a 0xe7443b8b8b0f5e) (w 0x285c2d385d310d6 0x1aa43538bad0942 0x1a5c34e82390a5a 0x217a3d7c87110b2)))) (q (q (q (w 0x1ebc42e8b9385fe 0x14c024891d10c2 0x126c4f7880c8093 0x41a3d7c4a70d42) (w 0x1400686c309ee 0x148e291849a974f 0x2ee6014802b05d5 0x21d45edc30d10bd)) (q (w 0x123a5efc04900a6 0x262a554c6a11552 0x1cda5f0c5cf0b72 0xb54132838704ea) (w 0x1cde0f289c30d1e 0x2e8435a82bf1719 0x1b025f2c38713ce 0x1b044e34be78c2a))) (q (q (w 0x263a304c6090c06 0x2e0c3d949c7876a 0xed41ce849d0ad6 0xc344a14b838aba) (w 0x29c0604be99386 0x152c04d82c90806 0x187630e861509e2 0x1b0c081814513f6)) (q (w 0xcb41738a870d82 0xa345cb826505aa 0x7944a4838717ca 0xa345474be5926e) (w 0x1a3c55d8948951f 0xc345f2810105ce 0xd6c39b4be58472 0x1b0c30e86c097d7)))))) (q (q (q (q (q (w 0xa345cb8a8f065a 0x274c543838705ca 0x514081810103ca 0xdb230ec97d13f6) (w 0xb541c3828d17d6 0x18760f282390c3a 0xe1c138873705c9 0x79430e89e706ba)) (q (w 0xbac16a8a8e8c3b 0x187439bc38705ce 0x18765f481e517ca 0x1874543c1e50701) (w 0xb2423680c08c3b 0x100c04d80510c2a 0x9d409e89fb043a 0xb9427a84f1051a))) (q (q (w 0x1b041c383810e6e 0x4f60f28abb0d86 0x1b0430a89e10591 0xb541968bcf027a) (w 0x40c1468b9704ca 0x4f61c08737070e 0x27ee0f289371292 0xc344be813d13a5)) (q (w 0x18740f2823913f6 0x1261b7804917d2 0x264209ec5110f5d 0x1a44172461d93ea) (w 0xf724fdc57912fb 0x1a441744be588c2 0x1c36386800297d3 0x26aa5f5c06707b9)))) (q (q (q (w 0x2f625f6c5cb0b8a 0x26542528bef876a 0x46c45c4bf19296 0x7941c34bf3928a) (w 0x1245fbc29d17eb 0x122c0b581908093 0x204c3d387470922 0x126c3d987b71046)) (q (w 0x1b623a3c4a5073a 0x1bcc314837b14c2 0x199411983da8f67 0x251a119c4610c52) (w 0x1244af87b7860a 0x2fe62ae858c94c3 0xc7c5fdc30d1265 0x2f52530c04914c2))) (q (q (w 0x258c4ab8933047a 0x140944bd5923a 0x1d1c49c4007800e 0x2ff62f285f1127a) (w 0x2e6c13c84f50c41 0xb9434286c10d86 0x25245ffc6a90d16 0x22140d48bfd1803)) (q (w 0x14441a482e70202 0x250c4a589ff16c2 0x42c5ea8305126e 0x1a2c35680490472) (w 0x298435486970d2a 0x163c5578bd693ff 0x25442ae83b5094a 0x17942f880df12aa))))) (q (q (q (q (w 0xa9c0e8895d0296 0x8f45e4883d1152 0x255c49989e10486 0x1244a7891d12c6) (w 0x1a5c34a86ad0b4e 0x90e4ff8a610d52 0x19c5a0cb4107b1 0x24e459183b5094a)) (q (w 0x2d862d385e50be2 0x37c5b089431801 0x24fc4f0883b05ce 0x27fc1218305126e) (w 0x1ab4354868b0d2e 0x18a432f424394c2 0x27fe5fd895e93c3 0x27fc18fc31f0f6d))) (q (q (w 0x27fe1da89568f6f 0x163a3c0c7830f01 0x2e12530c3b50aba 0x1eda5b0c5110a46) (w 0x12602482430986 0x90e41782a710e5 0x2f56024832317b5 0x2f5e31483b51795)) (q (w 0x1a4a5edcb090dc1 0x2d444304bfb8d5e 0x300e18589469803 0x340924c0590ea) (w 0x28341c24125824e 0x21aa603c1d5024f 0x2eb42f2886d1706 0x29843f48bd29813)))) (q (q (q (w 0x1794433886b076a 0x2fbc50b4c0b8be2 0x302e60586ad0942 0x1a9c2508c09142d) (w 0x21e2604c52d0d52 0x21b460486951816 0x2154121811b175a 0xe1c19f81d503ce)) (q (w 0xa74296885f06fe 0x14445fe89449813 0x20ec4a5810f054e 0x79c5de8885114e) (w 0xcfc0d181df03aa 0x1aa4353837f070e 0x1f6c4a442a7853a 0xa9c34a8a3f0d46))) (q (q (w 0x30046028c090616 0x904122823d17aa 0x8f6024823917be 0xc74024830510bd) (w 0x1d0436c4049847a 0xed43148591047b 0x916252849a8483 0xb92153c8130fcd)) (q (w 0x1243a0c1f703f6 0x4f6375813c8093 0x245a3a4c7830e91 0x251a3edc92d061a) (w 0x204e18c87e785fe 0x1ea424547db8fb6 0x246414e83868f53 0xc1448e852d1542))))))) (q (q (q (q (q (q (w 0x28fe02487db122e 0xc4448e8bf71265 0x28fc17f80490fb6 0x28fe25f8a64923b) (w 0x12448e805310b9 0x247418b8b928093 0x18fc58440498092 0x1e12029c6e70dc6)) (q (w 0x24761d283f715c6 0x1af451dca3b00a5 0x2522532c6990c6e 0xe1a571c8bd0236) (w 0xd843714bbd857e 0x1b025eacb0904ca 0xb9c39b868f0c06 0x1bac4eb47378702))) (q (q (w 0x1b9434286e697bf 0x22d408d893e8dcb 0x2e5c54686c28dcf 0x264c1ce89ae97ef) (w 0x4a616b812897fb 0x7dc01882770439 0x8d60fc82348063 0x192a13bc6050ca5)) (q (w 0xe4c1e3464b8c0a 0x193e302864e878f 0x158a326c6050c99 0xe4c1e24563872e) (w 0xe561ca8484878b 0xeaa1d6c3910759 0x7e411b43ab8722 0x12163028650846f)))) (q (q (q (w 0x872310c6030c41 0x7dc10d421d83ee 0x18163028abc8437 0x2a3a16cc32f05b1) (w 0x17ec309465183ee 0x18462fd86108c27 0x8aa114c1f10451 0xe2c1d2422b83e2)) (q (w 0xef61c683bc874b 0x157a31ac5fd0c69 0x1d455c455f8bfe 0x2a3e2518ae48ca7) (w 0x2982048c1d70121 0x285450e4a618b5a 0x22b615d88ac943b 0x2c6255cc391157d))) (q (q (w 0x180c3114abd8946 0x98e1318bce8c07 0x29ea0e9c1d30f21 0x1bd457846238a1e) (w 0x9062d982408f23 0xf7a53dc5b317ad 0x7dc54543df8bfa 0x8ce2d982329517)) (q (w 0xa384c7090005 0x1c5c02340038e06 0x1c0e39080d2808f 0x96a069c72301a5) (w 0x1d6c12d47178eb2 0x1c863cb83f684b7 0xfda391c79907ed 0x1e7c1fb47598f3a))))) (q (q (q (q (w 0x10de3d0843687ef 0x157a26ac7bf09a9 0x1f542af475b8fae 0x1a0e40486828abf) (w 0x10da3a2c8230e89 0x208c26a44379046 0x1a0e40f868289ab 0x1c0a023c803008d)) (q (w 0x1e0c3a147038fa2 0x1c7e3c1871e8e87 0x1c5a069c78301a5 0x206c39047179036) (w 0xe40e80028e43 0x1c8a12dc81d04b5 0x202c3934723903a 0x1d4640587508e4f))) (q (q (w 0x1e223c1c80b0f09 0x1f1439e47859016 0x1c263e287088e7b 0x1dda3acc7c50eb1) (w 0x1de438e47778ef2 0x1cfe3bc873e8e3b 0x1ca23aac7790ea9 0x1de43a647298ef2)) (q (w 0xffe1ff80168e9b 0x5a1c8c391002d 0xe2400b477991a2 0xe4e1c980168713) (w 0x5a1cbc397002d 0x25bc00b47899202 0x1e664b380168f2f 0x5a3cec94f002d)))) (q (q (q (w 0x261400b479f9302 0x1efe4bc80168f43 0x5a3e2c937002d 0x219400b47d192e6) (w 0x1f5e4b580168fab 0x5a401c841002d 0x5420140179116 0x2e0058402802b)) (q (w 0x158a008c0110805 0x7ec16c440383fa 0x158e0f6877885b3 0xe5a1c4c8d30711) (w 0x7d43ad439783fa 0x157e0fa855e8eb7 0x1e5a3bcc8c30f11 0x235c3cc478991be))) (q (q (w 0x1e66467879c8f2f 0x1e823cec8f30f3d 0x23ac3df479f91ee 0x1efe46587c48f43) (w 0x1f523e2c8e30fa1 0x236c3eb47d190b2 0x1f5e41a88028fab 0x2d9200bc87f002d)) (q (w 0x1bb456548038946 0x1e460d987909013 0x15ba405c5ad1705 0x17144c4481b8406) (w 0x54548481d8b9e 0x207e4e1800b0022 0x208e28a85190021 0x20d610982d705d1)))))) (q (q (q (q (q (w 0x210623b85f507e5 0x21961848315122d 0x222e48f83b51249 0x23462ee86370ced) (w 0x2b6c371829706c9 0x18a449243658d6a 0xe744ca49019256 0x16f449149379362)) (q (w 0x16f44e8494f9256 0x16f44a249679362 0x170c4d8496b927a 0x170c457496f932a) (w 0x17244c449739166 0x170c49c49798b7a 0x16f44e74981927a 0x129c24d4985935e))) (q (q (w 0x16ac2de89b49387 0x247c2e18922957f 0x26bc2e189929597 0xe8c04687aa95e3) (w 0x185c1178b08811b 0x18dc46886e10b3a 0x1eae2f485610d32 0x1abc2d286270da9)) (q (w 0xcc17245a58d1a 0x98e13182d51613 0xe045cb828d04ca 0x61a58cc737070e) (w 0xf72018c2eb0062 0x9e43104b6588ba 0xb945e7c41d1707 0x1a1434586c10d86)))) (q (q (q (w 0x3016522849097af 0x1b1c36182751519 0x302635a86e2951b 0xb9c01982790439) (w 0x1b1c361868f05ca 0xb5413182e69817 0xaf4159826484c7 0x18a4111858c8567)) (q (w 0x14045594c0d8aba 0x114422c83f69567 0x304634786c4981f 0x14e2609c22317f1) (w 0x13f436f45038a06 0x1abc3614c158c4e 0x305e29a86d709c6 0x20ec4a188cb0565))) (q (q (w 0x1d643f886129287 0x2acc51685389833 0x26b2516c4e50a02 0x122a60dc5cb0b82) (w 0x140429c4c1d89ca 0x182c52e450189ca 0xe3c4b689830ace 0xd7c4534c1f8716)) (q (w 0x13942814c219296 0x308e38887c88a07 0x1ae43614c258a72 0x106c15e809a984f) (w 0x106e111858e857b 0x30a61a8850b0db1 0x15a2615c41d0d85 0x543cc4c2d8402))))) (q (q (q (q (w 0x1e7a617c00b0022 0x30c64e5800b0022 0x1972619c4e3091d 0x18a42c54c358c16) (w 0x14fa61cc55d186f 0xd3436b4c3b88b2 0x7d42b488dc869b 0xd7c6044c3d83de)) (q (w 0x31061c5848a987f 0x9fe13f82810db1 0x1842621c61b13cd 0x31162fd87210fde) (w 0x1e8e23287210f45 0x162a623c0450b1d 0x311a219c42d0866 0x307c4bf40438086))) (q (q (w 0x2cb40708706983f 0x18042fe86d2988f 0xd043598a389893 0x271450c89c89897) (w 0x103e2078566989b 0x10a627ca191305 0x11ec1f74c518aba 0x314e30586be88f7)) (q (w 0x87262ac0370721 0x7dc62a4c578c36 0x30be4ad8c2e98ab 0x159a62cc6fb12c1) (w 0x2b6a62dc5fb0bfe 0x186c52e4c5d8c7a 0x3186131826498bf 0xf72061c0b50185)))) (q (q (q (w 0x207a56cc53d15b2 0x14a631c4f909e6 0x279c5ed405393ce 0x10525edc2bf056a) (w 0x18dc5ed85db0c6e 0x31962258536882b 0x207a633c33f06fd 0x1b02634c46908e2)) (q (w 0x18ec2d14c6b8d72 0x99430d86c098db 0x31c60088c5498df 0x30c2639c68d0b39) (w 0x1b624e5c9cb002a 0x27b462d4c318c4e 0x2cae2e68b2a98eb 0x1ad436184e30e1d))) (q (q (w 0xafc15a826498ef 0xafe62f89e6856b 0xdfa63cc17f020d 0x2f3c3604c7b856a) (w 0x1f2429b4c7d8d1e 0x3206163838698ff 0x26a64d481d3108d 0x26fc00a80110f41)) (q (w 0x10441d683f08f43 0x100e30384028823 0x181e1f9802d07d5 0x273a584cb0905cd) (w 0xa5c3274c838dfa 0x30ae6158a5c990b 0x1b0a643c62717f1 0xeb41f64c8989c6))))))))) (q (q (q (q (q (q (q (q (w 0x18fc1b186e09917 0x31ee1318c7a991b 0x1b045848c5705c9 0x121262bc6850d16) (w 0x10cc29e4c8f887a 0x10a4212858a8867 0xf544b244338866 0x1672648c38d0716)) (q (w 0x1a542cbc59b0b2e 0x32563e788169927 0x325e0df845f0a79 0x315a64cc68b1799) (w 0x12dc5a54c9b97ce 0x243c2f28c569697 0x327432a8bfe993b 0x244448684c30d5a))) (q (q (w 0x32862338556993f 0x13c44894ca38a36 0x11bc00585170aa6 0x177c65183c707da) (w 0x1f40a880350d5a 0x243409081230ef2 0xa540594ca58986 0x100428b819f033a)) (q (w 0x329e65180148167 0xd6c654cb6d11f9 0x329c5e8891286b7 0x20c3bc80d70166) (w 0x20040a5814f00e6 0x2ce260890d194a 0x244a400c3811951 0x1a7426086a9193e)))) (q (q (q (w 0x542400c80111f2 0x2db447c4ca58106 0xda4130836a96db 0x20041b78ab706d3) (w 0x2d21b5c4c10166 0x2d6222829500a2 0xbc20f81810135 0xbe06080c504e6)) (q (w 0x15640a8814f016a 0x130423c80830aae 0x97c1648386816b 0x130455b836c8303) (w 0x60651f80b50302 0x23f40c0828d070d 0x2ce059880106d6 0x23ea0c0c4a71551))) (q (q (w 0x2c641b5c8f90606 0x2cc48888c3121a 0x3ec0398778888b 0x1b0223cc14b029e) (w 0xb241328615065a 0x24341c3828d172e 0x2d41b588019186 0x24444ec88fd088a)) (q (w 0x40c0a840b58166 0x11e623c844580fa 0x244a554cbb313cd 0xe0447e40b5816a) (w 0x2cc48880b513b2 0x4840918778816b 0xc0c47c844508f2 0x2cc48880b511f6))))) (q (q (q (q (w 0x2ffc48940b38982 0x244447c80b5947e 0x243447d89d905fa 0x2ece2a186c288f3) (w 0x23f2653c6150d7d 0x130405981e508f2 0x11e61ca86928167 0x1b4053846d005d)) (q (w 0xe043bc88010022 0x1cdc58c80fb0206 0x13d427888c3121a 0x18a42f2890e814f) (w 0x2abc5308591120e 0xed44fa87a705ea 0x24542d3890913f2 0x1aa455b86ad0d2e))) (q (q (w 0xc0c07989110986 0x13dc44080a711f2 0x23ec059890309c6 0x27e619f8b90814f) (w 0x1aa4654c6850d85 0xa345fb4cab8986 0xc0c47c8381070e 0x24340538cab1222)) (q (w 0x1972053c8fb1186 0x18a43dc8cad965e 0x182c48784970de6 0x1afc225867109fa) (w 0x19c62d385590aa6 0x2ffa657c82b0db1 0x2982658c4c3121a 0x27bc557849d05ea)))) (q (q (q (w 0x241c1ce848b0f4e 0x19c42718cb10bca 0x245448484a5076a 0x2adc35686970d0a) (w 0x244447c84c30d52 0x29c47e89d905fa 0x29e47d80b31206 0x23e42618c9f0d51)) (q (w 0x23f44ec82fd1222 0x29e47d80a703ca 0x18dc5ed40b39226 0xed411946718d32) (w 0x2b1e56385388467 0x17ac1538bf9120d 0x90436c8903104e 0x14f2120c6290b4e))) (q (q (w 0x243a153c6a1192a 0x297264fc9070b7a 0x32c65a9837f0cd6 0xa9a659cc950d41) (w 0x2f0a153c5c908ba 0x27bc4ed4cb589d6 0x13ac0de8c24996f 0x32ee55b8b5c9973)) (q (w 0x2c2c1c08aad0d81 0x243c3788240955b 0xbd417989030be2 0x13ac4018bc3076a) (w 0x2424556888101e6 0x1aa435686850d2e 0x32ec55b89151226 0x23f4461890d039e)))))) (q (q (q (q (q (w 0x128c181891105fa 0x90647d80b3120a 0x19cc48786f113c1 0x169c14e89090c16) (w 0x1a1434b86c1122a 0x1aa455b86ad15a2 0x2cbc57f88811226 0x126c3da87b9148a)) (q (w 0x904451811b0a12 0x23f405989050946 0x23ec181891105fa 0x1de416b8bcc8483) (w 0x2b340a5804b1772 0x1aa24f0c10103b2 0x32ee1738acd8d16 0x2cca65ec8f90202))) (q (q (w 0x32fe1548b3388c6 0x1bd435486951229 0x330e4ec89109983 0x23e44f088fd197a) (w 0x1dc3bc49e18482 0x52c0a881210246 0x48c0a74077839a 0x331603681cd197b)) (q (w 0x1424563811b11f5 0x18a436c4cc78946 0x332e1a4850b1993 0x22040de84eb198d) (w 0x331e059890513c2 0x1dc08180fb0ef1 0x331c4518077998a 0x331612088f9106e)))) (q (q (q (w 0x117c23185071449 0x29143e4853f0a72 0x13ac06f84a3091e 0x2cc4828cbb037a) (w 0x90447c89e11102 0x2442512ccc3198a 0x241451286fb1982 0x32744894a258166)) (q (w 0x1aa455b89150de2 0x185463d4c9d8d5a 0x244c48782bf14ba 0x1bb437b8cc1922a) (w 0x230c4868c9d1222 0x1b9414782c8993b 0x2e844f381e106fe 0x230c486861f0c2a))) (q (q (w 0x32b43e64cc594ba 0x118c36f853f0c4e 0x1ad44878bd70b7a 0xafc63d4cad920e) (w 0x68c0f08837195a 0x13ec26b8cc51632 0x297450c860b083a 0x220427588c3121a)) (q (w 0xe02656c905096e 0x20da662cbbd13ce 0x6ac0dd88a300ee 0x228c28489c280ef) (w 0x333608d89c2998f 0x331e0858123198d 0x333e48185b71211 0x241464e8cad1225))))) (q (q (q (q (w 0x23e44f08a2511fa 0x532656c0b30482 0x29e2668c1031772 0x3346668877901f6) (w 0x1f1c4f78ccd11f5 0x228c22f850b0a7e 0x1cc0e788371206 0x12dc0a6814b00da)) (q (w 0x37c25b8c2480db 0x327403b8cd100da 0x1b648a8b5d09d6 0x42c668cb5d158d) (w 0x13ac25b8cad00da 0x1dc51288fd193a 0x90447c89e11102 0x2f5a036c0b3120a))) (q (q (w 0x1aa45cd807798ae 0x23e403689111226 0x12c0a8406d8482 0x30542c5404b8296) (w 0x23f2120c3b513b6 0xd7c1c049e193b2 0x228c4ec88fd144b 0x2cc4828b5d0a12)) (q (w 0x305603684c51222 0x243462bcb191225 0x13146614cad9186 0x2fa42bd4cd380da) (w 0x169c656821919ab 0x291424583990f5e 0x243a656c49b0f6a 0x1bb437b8915198a)))) (q (q (q (w 0x305466988fd195a 0x230c48681470216 0x244425080b3120a 0x1f603e806d098a) (w 0x1bb437b8cc111f9 0x3056461890d0df6 0x73c1928ccd1145 0x1314488812b06de)) (q (w 0xc3b989e100da 0x29144f7848f0196 0x29443e487c7008a 0x23fc4608ac70a72) (w 0x244460a82db0942 0x2cc482806d098a 0x6603e81a30032 0x142445181cf13c1))) (q (q (w 0x2cc482807d0032 0x6603684c51222 0x23f410c81d90061 0x13ac44089d905d6) (w 0x2cc482801909c6 0x6603684c51222 0x1f62718b671225 0xe64656c44b07dd)) (q (w 0x1ebc24585350b4e 0x27bc2848a450f8e 0x15c66388a30f6a 0x1cc0a3810b0246) (w 0x330453c87789983 0x12842628911182a 0x2cc036807d120a 0x8c00140198032))))))) (q (q (q (q (q (q (w 0x29143b9848b091e 0x45408c87c9064a 0x142456385390236 0x640d181cf1146) (w 0x4ac47f88c106de 0x244460a82db0942 0x2cc482806d098a 0x131448889e100fa)) (q (w 0xaf4060401980da 0x228c1f780a5018a 0x6ec0d5844b106e 0x125c29c8535075e) (w 0x118c487407d9102 0x142451288a2857b 0x334c47e807d16ba 0x1e9c52289ef0f92))) (q (q (w 0x13ac0c0848f0b4e 0x40407d88810ef2 0x37c0a181450206 0x2cc4828c150032) (w 0x1b426289110942 0x18bc3598a768033 0x125c36c86d7085e 0xdaa03ec9ef13fa)) (q (w 0x1b426289110032 0x2cc34e84c68033 0x2892192c01900da 0x1424451836b839e) (w 0x24145ae80b3120a 0x46c5e147738166 0x13ac0798bc28ef3 0x2cc482811b13c3)))) (q (q (q (w 0x1dcc47d806d0942 0x73c45181d91102 0x20dc0d888a29983 0x24341c08ba306be) (w 0x241a662c1a31186 0x1a8448785c30c2a 0x14e43e58811054e 0x1b0466284a1182a)) (q (w 0x240c3b989130d6a 0x2cc482806d0032 0x20460a182ea854f 0x1ad43608ba10ae6) (w 0x122c54b8336982b 0x241c58c839d0286 0x1a5435385a7182a 0x243448982a71222))) (q (q (w 0x240c03684a11186 0x73c62b42a78032 0x27bc122811b1146 0x15941ce848b0f4e) (w 0x320262bc8c3121a 0x117441b890f03c2 0x6ac6684c8188be 0x46c48788810de2)) (q (w 0x1cdc45182c70202 0x24340f081d3070e 0xe02163c9151186 0x27bc12248019002) (w 0x228c3e3811b198f 0x20040d181cf0a6e 0x315c4838913058e 0x1b447d87730942))))) (q (q (q (q (w 0x644818c81054e 0x2202153c0b3120a 0x1b0c34784eb179a 0x2414153891309c6) (w 0x2bcc36b42a78166 0x1b0448a86af0de2 0xad413a890f14ba 0x230c54684e304ca)) (q (w 0x185448742c7921a 0x14d41ce86f1120e 0x27bc52287c70916 0x245408d849b0f6a) (w 0xcb41ac88a30d82 0x2a3427182c706ae 0xe041c3833f051a 0x23e466089131902))) (q (q (w 0x243447d8773054e 0x128405989051186 0xa9e00c890300da 0x12441ee80df16f9) (w 0x241c487839d08ba 0x42c48485d30bb2 0x137456b824513b6 0x1b5c4128827148a)) (q (w 0x1a9c48a85a70dea 0xb1e34286af0d6a 0x241c1abc39d0e1d 0x242434b86a70ba6) (w 0x1f243e389ef13b6 0x40410e82ea86b3 0xd6c14a88f90122 0x228c30d861504ca)))) (q (q (q (w 0x6cc41b890f1102 0x112c22f845d037a 0x230c48685350a72 0x1b425080b3120a) (w 0xa9c47e80191206 0x24243da89da8123 0x241c2ec839d0e1e 0x243c34a86150d4e)) (q (w 0x24437a86fd122a 0x1b0436184e306b2 0x12840598905058e 0x23f400c890300da) (w 0x2cc263833f054e 0x2db2048c01900da 0xa56487861504c6 0x2cc482853508ba))) (q (q (w 0x64481806d0942 0xa521adc2a711fa 0x138c1ac835b0dfa 0xc9448886c10d86) (w 0x2cc4828091065a 0x64481806d0942 0x1a9a048c2a711fa 0x1a5452e86e10cd2)) (q (w 0x1bf448a82c7121e 0x2cc48286f506e6 0x23f400c89030942 0x2460368091054e) (w 0x27bc4ed8bad1211 0x241c1ce848b0f4e 0x14d422e890f0c2a 0x1b0436184e306b2)))))) (q (q (q (q (q (w 0x24541a288fa852b 0x24414a86b5058e 0x1b425080b3120a 0xa9c47e80191206) (w 0x6403680b3098e 0x241c1ce87a88123 0x169c2b9860b09c6 0x7fc35386c10d86)) (q (w 0xb9c175868b0d1e 0x244447d82fd11f2 0x1284048814313b2 0x23f400c890300da) (w 0x1c3c3fe4091854e 0x1174483865d073a 0x994487861f0dfa 0x138c2d386270cd2))) (q (q (w 0x1b7c305836106c6 0x1b8c45186c30d4e 0x142435a869514ba 0x1284461890d16ba) (w 0x24140488cc309fa 0x64481806d0166 0x32ba00cc2a711fa 0x2464ed862915ea)) (q (w 0xa560d985090a79 0x15e2153c80d0d41 0x179435342c78ac2 0x174c2b08576864b) (w 0x6600c891286b3 0x6442d836f16a1 0xdce26486a886b7 0xacc16447738be2)))) (q (q (q (w 0x2d4c1bf828f04ea 0x30a3d4c8c3121a 0x10040028bb907ce 0x5fc27d81e9020e) (w 0x2e5c13d82eb1632 0xd7c4f382790c3e 0xb5416b87a906ba 0x286400c88c3121a)) (q (w 0xb942b98b828187 0x1ad452e8c2b0186 0x1a9c64e852d1226 0xafc65843e78d2a) (w 0x1a541f389130f53 0xc3c180891111f2 0x216c461890d11f6 0xf9e1ad88fd0032))) (q (q (w 0x2b1c3e4812f0e21 0x12bc42d412f8a72 0xc0447d47118032 0xa7432f4af391f2) (w 0x2db65a9837f0c4e 0xc0447c80c305c9 0x2db44f388fb04f2 0x216c461890d121e)) (q (w 0x30e30585a70032 0x2cbc0618c431961 0x30ac27185390f9a 0x1aa43538a5d1432) (w 0x14b4461890d0d2a 0x244c66286b507ce 0x30e1ad88fd0e22 0x24441f3c30f11f5))))) (q (q (q (q (w 0x6442d80c316db 0xf9e1f3885a8187 0x165a5bec9110032 0x165e34b85d30ac2) (w 0x126a5c1c0650271 0x6442d88fb0226 0x1a5c2e986a69887 0x310e4f78c4298af)) (q (w 0x2bca640c5390f8e 0x6442d89131816 0x9b46224c9d89c6 0x159464e8c80995f) (w 0x434088870c993b 0x10da658c3f70936 0x27bc31683b10c46 0x188e26486ac886f))) (q (q (w 0x1264660ca410b15 0x33162e989089987 0x281e30a8a070649 0x27bc4ed8cc50c45) (w 0x243c22e853d0f8e 0x32744838913140e 0x2df429680190792 0x23e264ecc8109c6)) (q (w 0xacc1c34cc58602 0xaf441b4cd183ba 0x1b0c35c8cd10be2 0x310c44087c70a7a) (w 0x243465486a709d6 0x2df41ad88fd1186 0x32744818c8109c6 0x6426442bd9226)))) (q (q (q (w 0x1a9c2f886a90a5a 0x24545be86f1121e 0x23e25bec2bd0186 0x1a1447d83011936) (w 0x1bc4489890f16fa 0x245400c885b057a 0x74c41b40c38186 0x30c0d788a3037e)) (q (w 0x230c00c885b0e22 0x30e1ad88fd121a 0x302215ec1c91449 0x2d4442d435b8d2a) (w 0xe7454c47118032 0x310e2ae85ad16fb 0x244a5aecb5d0185 0x1424451835f1812))) (q (q (w 0x1a5438880c309fa 0x286448940c396ba 0x216c0618b6c8e23 0x27bc24e40c38032) (w 0x320614786e496bb 0x6b409c8cc70e65 0x2aa445180df021e 0x13f42a3851d0702)) (q (w 0x6442d80650952 0x230c4868a09106e 0x2e320d6c0c3120a 0x1ea460486c1173e) (w 0x24340d689130d6a 0x12fc48186951186 0x23ec1878911156e 0x30c482801910b6)))))))) (q (q (q (q (q (q (q (w 0xdb40ea8386835b 0x282612e825f172e 0x220403280e90271 0x68c0f381df106e) (w 0x30c482801910b6 0x69404e8194906f 0x26c44080890182 0x152c27b8ba71612)) (q (w 0x2fdc196832909ea 0xe1c400828d0566 0x1d2441b87371632 0x144412287bd0e72) (w 0xcfc5048a0d1146 0x240c25088c3121a 0x44c0d68915097e 0x6442d80c3120a))) (q (q (w 0x1ccc2888cc68113 0x24140ea88371146 0x22448941a58186 0x216c08981a50702) (w 0x12fc48184a10032 0x6b448a80c3120a 0x14445e1408991f6 0x216c0448b6c8567)) (q (w 0x2d448140898032 0x24544868113034a 0x30c48284a9035a 0x22447d830f1222) (w 0x244a05ac01910b6 0xe1c138821d1736 0x1a2c58482e5016a 0x23ec18789110d52)))) (q (q (q (w 0x22600c885b0112 0x124205ac16d0321 0x4c424e40c397c6 0x1eb44f78b3f07b2) (w 0x2bca098c4910f4e 0x2d4400c885b0112 0x1992044c01910b6 0x16a42b4416d8552)) (q (w 0x11dc2ab41a58aba 0x876089849c835b 0x25b4138c5bd12ed 0xe0419586508653) (w 0xc3c49a454b870e 0x200603d8ad28ca3 0xbac17382d718a9 0x137c361897e906f))) (q (q (w 0x3b424848a389b6 0x282650d88fe921b 0x123607484eb0919 0x17cc4b8841b11fd) (w 0xf5422e89770bb2 0xe3c1c5838d0b4e 0x165a554c7e9167e 0x6f45154ad38c4e)) (q (w 0x7442a94af389d6 0xe34254821c96db 0x2db62618b6c973f 0x1bd427581bd0a71) (w 0x68262ac4a30a0e 0x2b9264dc6e50532 0x40c1c44c9d93de 0x3346181891a998f))))) (q (q (q (q (w 0x334e28481ab158d 0x27bc5cf4cd78236 0x3b466cc4910f4e 0x3376187886299b7) (w 0x253266fc47d0aa9 0xc2449a4ce18612 0xe345004ce392f6 0x190c1df859a9403)) (q (w 0x84c1754ce58d32 0x1a6431b86de99cf 0x76c0e8816099d3 0x280450f8c4099d7) (w 0x33be4558ced894e 0x33c600a800b0711 0x97404d4cf388d6 0x33d627a897e8137))) (q (q (w 0x33de0ec81cf02c1 0x260c44482bd1155 0x25a457284eb1402 0x20344f7838d0982) (w 0x112c2aa42bd8942 0x13f40a3805d07ae 0x127424b81e50216 0x1a741c5838d098e)) (q (w 0x205c3ca880d13de 0x2b4267cc9650942 0xaf467c4cfb8586 0xe2c620849101be) (w 0xaf6250880f148a 0x106a67cc2c31505 0x33ca20dc38f071a 0x37c51a4cf388e6)))) (q (q (q (w 0x1bb4627897e99fb 0x331e06b8cc6989f 0xe222a5c54b05d5 0xb9c17582d70422) (w 0xc0c48d8cc719ff 0x6649a830d0032 0x3372663c61514b9 0x297200cc9350032)) (q (w 0x2c2448d4d018c3e 0x2a3a681c94d05fa 0x128424587a713de 0x25c2682c38b071a) (w 0x2aa420d89650bbe 0x122c3d387ad155e 0x341e2d3838b0946 0x34261c7838b15dd))) (q (q (w 0x2594648845d12ed 0x34244b685eb0bca 0x122c3d68b3f0fbe 0x201a685c5a70716) (w 0x522686c38f0d5e 0x9e07f8187004e 0xe22687c6b51919 0x23fa681c9351a06)) (q (w 0x138c4f286a71a0e 0x1a3c55d89690d86 0xb6419781650d16 0x25ec45189351a06) (w 0x152a197c3890032 0xb64361810502f6 0x128468542d98d1e 0x23fc34286a90d4e)))))) (q (q (q (q (q (w 0xcac0b38b0d155a 0x13dc0bd89690702 0x2c364ba88d309c6 0x2c2c1c0828d1519) (w 0x1b0c35c81670392 0x59e4ba88d3161a 0x3b468687a70921 0x246a586c2cf0716)) (q (w 0x25d416c8b0902ce 0x25ec19783891146 0x2ec427d41678032 0xcac36186c1083a) (w 0x59c0b281610662 0x246a0b3c8a3065e 0xcbe18082d985ce 0x13ec1978a8710c5))) (q (q (w 0x36c06b832b02be 0x7940a5415f883a 0xa34555432f8986 0x25d44698381070e) (w 0x58c0ea84fa950f 0x58e20e8a8702f6 0x58a555c38d0939 0x57e36186c102be)) (q (w 0x35c06d82fd05b1 0x57e0af894d02c7 0x246a16cc8210acd 0x20861c682e71006) (w 0xcbc43184a91619 0x1ad44c1882112d2 0x36444482e71236 0x35c06d8163129a)))) (q (q (q (w 0x127c34187b481b3 0x56c455811b0a22 0xb9c48d82cf01b2 0x57c35786b51306) (w 0x36c06b838f071a 0x734040814681af 0x24d406b816681b3 0x6600c897b1146)) (q (w 0x106a063c2c5018d 0x234c51d40d78b76 0x7640a5415f92ea 0x25b4192897682c7) (w 0x59e34a85ad0b66 0x1b8a410c97519e5 0x1ab2198c3310656 0x330455548a38986))) (q (q (w 0x25c408984b30c52 0xe3c1c686a90d2e 0xe2c2508cda9477 0x6600c897e961b) (w 0x1daa5d8c1a30325 0x1dae1c5838d096a 0x15e266dc4bb10c5 0xeac2bd4cf38c2a)) (q (w 0x2aa43af4d0395d6 0xe342ef89650956 0x72e0e585528ebf 0x1a5c283875f0d4d) (w 0x2c345c5891a8ebf 0x29144bf84a10716 0x130c4318b9f0f6a 0x1d7e3af8b0d92d2))))) (q (q (q (q (w 0x3102486c38b1219 0x1ad43618d0789c6 0x29143af898312fe 0x12841c6821d0f6a) (w 0x25fc3d68b8a8ebf 0x25944b486a71552 0x1d7c43184c50986 0x1d7e25086970716)) (q (w 0x25b43b58b391605 0x17842e9897711fe 0xe3c1c585a70bb2 0x130c4b289690d4e) (w 0x2432581c697098a 0x218c10e87b5148a 0xe343af891b1606 0x1d7e49a87bb0942))) (q (q (w 0x1ab2581c97517fd 0x1542685cb030bca 0x125c271844b09fa 0x1e5457a848b07aa) (w 0x106c3f287eb148a 0x2c0c35685f311fe 0x16b41c5838d094a 0x25a45868d0b12da)) (q (w 0x1e9c68686c29607 0xb3c1c580df0922 0x2db44554d0b9236 0x2e7c50184fd10c6) (w 0x2db6252838d092e 0x222403881db02a1 0x35c43180f311fe 0x29143f4890d0922)))) (q (q (q (w 0x342c5b687b50f72 0x12944b48b0d0716 0x6825b6cb031236 0x2e7c085886319d6) (w 0x3cc28d89ef13ea 0x443d380af0656 0x31040b081651112 0x138c26d84f709ea)) (q (w 0x2c0c48d84a516da 0x25a44b8800d12ea 0x33ac09181a082c3 0x5844bf4b03801a) (w 0x1b7c64286e282c3 0x12447f4b6d8d2a 0x2c340b089651436 0x24d400c875f12d2))) (q (q (w 0xe34257821c82c3 0x8d41e0805a973f 0x1ad41b1819916da 0x2b9427e898306b6) (w 0x1cc3af838d092e 0x5845cf88630246 0x2bd42518019126a 0x17dc47f841b0fd6)) (q (w 0x25fc35685a70be2 0x5843af8971126a 0x106c2d386ac8333 0x142424f87b90fd2) (w 0x22ac504811b071a 0x1d7c4b889350332 0x5f4173419982c2 0x1a9c342868b0d86))))))) (q (q (q (q (q (w 0x341c53a417d8bee 0x16d42d7897712da 0x22240be88ff0836 0x2434246897f1236) (w 0x1ed43dc8a450fd2 0x12842628863043a 0x24d41c5838d0332 0x5f60b0875f12e2)) (q (w 0x314198827302bd 0x1a5405281cd0182 0x218c4c1883f12ee 0x117402e84fd1156) (w 0x2e7c572844b08be 0xf541ec89db1402 0x35c3f5879515ea 0x12ac1c5838d0b76))) (q (q (w 0xb140528b7e8183 0x117c22e883f12ee 0x1a9a0afc0710896 0x1ad44bf41998b4e) (w 0x1e3411acaaf0482 0x1a540af819907aa 0x2b9445588631306 0xe2c1c68a01173e)) (q (w 0x19e20afc4ab071e 0x189c41f8977058a 0x162c225845f08ba 0xe3c1c5838d07aa) (w 0x164c10f82548483 0xb1403786790c4e 0xe34225845f107e 0x9042d98977071e)))) (q (q (q (w 0x1ee459f87e91552 0x14f2139c4ab02be 0x59c4c185070dea 0xb0c41f894d0386) (w 0x16cc4bb84ab058a 0xbf41bf894c82cf 0x83c132891b0656 0x95412b822d0426)) (q (w 0x16b44b6897511a6 0x9cc1eb805d02ce 0x1fa455487c70482 0x57c3dc89ef167e) (w 0x259425580c111fe 0x641c5838d02fa 0x5843af8971126a 0x57e2628a7c8183))) (q (q (w 0x5920b0c07104a9 0x25b20b3c6b909be 0x8c410989710b56 0x1c4161825504ae) (w 0xc0c2d388ff1236 0x260a0bec6a1061a 0x246c50c8b8b162e 0x12b41c5838d0606)) (q (w 0x253467b8a2484e7 0x27bc57289830612 0x33b462088ab0f4e 0xe3413984e309b6) (w 0x25ec4bf84ad001a 0x9ce49a80c10032 0x3372198ca451a0d 0x24d4060897b04e6))))) (q (q (q (w 0xe2c0748cd884e7 0x25b4653897687af 0x259464885c30b92 0x15542a9844b0982) (w 0x2bc581448d83ca 0x13d40b280110656 0x2804455848d09b6 0x1eb427e89ef167e)) (q (w 0xe342488a350f4e 0x340b3838b12ea 0x222425383d710c6 0x3cc2a5891a82cf) (w 0x25d40f2816701be 0x222425383d710c6 0x3044bd801919c2 0x661398969126a))) (q (w 0xe020b3c0c119c5 0x25343638a870656 0x640ed84f702ce 0x25ec66e827312d2) (w 0xcc9350182 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019703812),(3,10604437637),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(12,16979812419),(19,66498889792906709446082693),(23,66800826099900788803485832),(24,68916889100670197430460564),(33,13208337187768711176199),(35,128450951049373550557331463),(36,1843241),(37,972865490711117959),(41,631423777865834847792350462114),(52,103669226351078687398985736),(54,118758531342376),(59,1139546510713069736),(60,8560081976655388745861),(62,37726438434178857427459052325098198816148561428514),(68,1376296),(70,250091695443251371978124304389),(72,316951037621258199603073327166),(77,918830541721149572),(83,1139534412058402856),(84,62870636662092569238446216),(89,123706333667368),(90,5801001907481576369783034735730710),(97,32644834507279763644121108),(99,72845455238512378637287560),(105,15975105562108967944211),(107,13208332667674329276457),(108,6235715653377287422097),(146,10604445847),(147,70729281683396361897377951),(148,815249949449183366),(151,38689205319407381657157657),(152,31435318265738591692070932),(158,4686017992406524485654),(170,17613853160286055090968586459025743899),(175,1121531560635736217),(176,8560081976655523029127),(177,7969862720892540469396),(182,911162558709727164256689332241),(190,62478604340496627637005575977972555831),(192,576527279736979476),(204,16712122473),(205,628941247145531512119742349454),(210,13134590746619634556964),(211,139654889455711),(214,8892344075504450085024),(229,8302034753247350349981),(233,1053948426549715089),(269,810742502202318980),(270,1540279455770402841),(276,10846928735012546469894),(277,10847144907794660253702),(281,2596462900193347130604433499627528),(282,68628332497904503620780961315496206403),(283,126455515504774),(286,13245338775502132592702),(287,7969898751339095335045),(288,59489606016180242242026277707218231363),(289,8855121781692070961176),(290,188022797180950),(301,14499618255385133416482),(305,125356876406952),(312,1080930438069657667),(315,1144045712428351662),(319,14093889002891697856559),(330,106390194929467784755159071),(339,1855553423341846616),(345,4685887374268536373268),(346,8892384591956164354210),(350,933473288548011738717336657975),(351,77078356138430072930951330),(355,1062977070912282788),(364,14130692406402655993924),(399,16643530793),(402,136905708413157),(404,1080989263015518275),(407,9187491964736656031892),(408,229263006171203),(411,107603732813436196976631876),(414,125906229543081),(422,115457138711704185023717407),(427,1878056576125435977),(428,1121526065091354820),(429,1148557009912316094),(434,77078356160941473930887326),(435,628940642424295230179183345806),(436,139650863194270),(437,140200685854873),(441,1121531562179494040),(452,80273342496835),(456,887298196832829572),(457,896305396087570564),(458,14631461010),(459,124804368744580),(466,11953940561512800755716),(469,112163609419908),(470,125358017388676),(478,12027736546106405347334),(482,113263121064070),(483,126457663250566),(495,2576140873485644109582156943425570),(499,92369178271784),(507,15053020595190753755202),(511,932334193106534532),(513,15436906723),(519,107598235323386772811522116),(520,70126110225834137407783044),(522,5172623588276919113653930648150178),(525,13208337187766631063593),(537,59490092536499556629272611392586375200),(539,1022576860013884418950186000457),(546,7969898762884168753285),(572,9224480046622554079378),(573,72846340826363998915141768),(575,39881383643391652943156546327947608200),(578,1144046262788145326),(618,15237560095721850101786),(622,3449175),(640,106390195064580722116984864),(641,106390194929469434559201311),(657,210562785673238),(687,1819510331262394434),(689,80273342496803),(715,136905171460325),(722,7748501988852120556711591684333630),(769,76171182140357687318487176),(770,1144045712428294318),(771,8560262142083443769477),(772,235),(776,1639371844329504812),(777,1639370194458083372),(782,74960780054225078959915028),(784,1080994217999302828),(785,1121523865598099608),(786,623994626362167588914137006252),(794,13503521126143398363182),(805,1144046262788341966),(806,1144046262788341934),(807,1080995317645164718),(808,8120721433),(809,1040442026653720711),(824,77077913385045457242562722),(833,229256362475570),(862,9408947493956987871391),(882,140203706269886),(883,126454441230359),(895,14351864145614343290884),(896,16911867929),(897,15827531609519291531283),(898,139650057355305),(899,14647012050793696116740),(900,14942159955973048942596),(901,3318039),(902,15089733908562725355524),(903,229254349127748),(904,140202497867816),(905,3547445),(906,227055460089878),(907,14352044302795457003554),(910,3350799),(911,3547409),(912,14352044320389790793794),(913,14499618272979467206722),(915,3252501),(916,3350805),(917,118476722705714804257079302),(918,3252503),(919,16980476083),(920,3350807),(922,27808540622222377347088392),(923,9334921795541790883988),(924,3547417),(926,3318043),(927,3350811),(928,1482915),(929,3547421),(930,3383583),(931,250092300385911634847986851862),(932,3547423),(934,3350817),(936,3252519),(938,3350823),(939,3547433),(940,14942340130748496445506),(941,1837524729771876418),(942,14610298719827390726178),(944,15089914065743839068194),(947,3416373),(949,12101573076292473528387),(950,21103725755664602793293956060455157782),(952,3547447),(953,9187586566722479194264),(955,3350847),(956,3468402265405316653076),(960,3547457),(961,3252549),(962,3252551),(964,1026900988382969956),(968,38387896215216009163317279),(969,2941269),(970,3514697),(971,900800198816596040),(972,864771401797632064),(973,125356405981225),(974,138548264091780),(975,1143994578694602878),(976,8855419053362740494448),(977,2271892346101135253292025345753104),(980,77078356160951922109980834),(981,631422266339602912440227274914),(983,576527279736995862),(985,2576145825245948775514051426254880),(987,16644571177),(989,16711999704),(991,80273342496822),(994,1035908187637710950),(999,3514721),(1000,684627416702812184),(1002,1008886589873487968),(1003,657604719426961424),(1005,16644472873),(1006,8892384591954553602207),(1007,3481957),(1009,136904701649049),(1011,136347495342121),(1012,3481959),(1023,7969745628951496278151),(1024,7969754636151019479173),(1025,572010483688054813),(1027,227057339220018),(1028,4686017983608820858902),(1029,3800484191129942917142),(1032,977380635948884121),(1033,16643432489),(1037,107598382910851808959569961),(1038,1026930674324283433),(1039,1117012568181407864),(1040,8892344073304956518467),(1041,9408893443614701092999),(1050,1031423831812767891),(1051,108314043252870),(1056,72846082639502610793832584),(1074,12080586817),(1093,1035937877538168884),(1104,711649014467035166),(1105,136904768757913),(1110,8892402610751847866504),(1128,9408924974859943280809),(1152,8855473082259450224692),(1158,1531272256314318873),(1166,2150183033198643116711202311913476),(1172,136904701681880),(1179,1144039663100477509),(1185,869296994542600208),(1191,8855464075059792781364),(1203,9372026978707803414633),(1205,1080989263015518262),(1207,9371972920119112179817),(1209,8412616104406569263134),(1212,1026930674324349033),(1214,15235195044),(1216,1026930674324283446),(1218,1135039062794510441),(1236,8412584581410751021072),(1249,188024609292310),(1251,1080973869248733255),(1253,1144034165945630846),(1260,11275280449),(1261,1540287703919870025),(1262,1540287703919820879),(1263,1080990362527146038),(1264,3579091737046694469654),(1265,99517144924293),(1266,99517144998021),(1267,9408893426020367302818),(1268,69823140833611887920095368),(1269,136905372786904),(1270,3416421),(1271,3383639),(1272,2810185),(1273,115457101795693092269465662),(1274,463921344053166100),(1275,99516809453721),(1276,7748766891393960289271083610914886),(1277,1062977070777671844),(1278,3383679),(1279,1035933472311009344),(1280,1540279455569076255),(1281,1540271209433194527),(1282,1067452075250319412),(1283,1139547611097506012),(1285,8302007698110253547656),(1286,8633945526239057166495),(1287,7969862721992052097160),(1288,13208364209916567396422),(1289,1121515614495309896),(1290,977365239832772680),(1291,977347096280104984),(1292,17114833116),(1293,136903694819497),(1294,54407307126829604659429416),(1295,2810197),(1296,9150310206077084893214),(1297,136905037119614),(1298,140200685863071),(1299,869283249036984350),(1300,65287639638491247896166430),(1301,38690312137562603112677408),(1302,38690312137562053356797984),(1303,115759370031484459931009056),(1304,188572150300692),(1305,423386748182626324),(1306,544987236656513044),(1307,106389936675054051356319776),(1308,115457101795697489711996990),(1309,5050854819793801425181254565158937),(1310,9408965512753543913631),(1311,136905372737737),(1312,2941271),(1313,972843495041974312),(1314,3416405),(1315,2892117),(1316,8597047495454515265576),(1317,8596867351469420511256),(1318,9335137996365948010692),(1319,103668968123693699798007840),(1320,38689205319407381657468960),(1321,21269615559049534883946869228933873696),(1322,103064505213886385210654752),(1323,8006751703237483102272),(1324,9371923354684687646792),(1325,1531277205794488340),(1326,17114833132),(1327,115457138711704185023766583),(1328,1612345298226061350),(1329,7121168378863580069916),(1330,631422266450292401673656877215),(1331,16577372308),(1332,70729281728435107755532450),(1333,8006697660043565269044),(1334,132504104542368),(1335,1139548159443837069),(1336,115759370103550851135701040),(1337,13134635780416750518308),(1338,139104396026076),(1339,2150158270771006118241827568320546),(1340,12147916947),(1341,38387564200844279685627926),(1343,132504104714409),(1344,99517413531796),(1345,1148524019664019609),(1346,8560185559446818193543),(1348,9408893426019360669858),(1349,77077654945953351655039141),(1350,9335106464567996563618),(1351,188025011970118),(1352,1116972980930379896),(1353,139104395952333),(1354,139104395829405),(1355,2924885),(1356,31435797993684394429415444),(1357,103065648925529754084966432),(1358,8855464059666629992472),(1359,3514709),(1360,6641553030194527731764),(1361,725165861937872960),(1362,725165861937872926),(1363,127554691555464),(1364,1052324297621463880226298159159),(1365,188022394478614),(1366,626473226376073843717709226141),(1367,3383655),(1368,2941285),(1369,14093889002891899527230),(1370,14905446625006743552034),(1371,17114800344),(1372,70730462455180858096132256),(1373,139104999973021),(1374,572010485164589076),(1375,1080990362527146085),(1376,8560158544446727987336),(1377,1085473625820438688),(1378,9335137996364538290345),(1379,38689205319407381657157654),(1380,38689205319405182097031190),(1381,8412616116501197168692),(1382,16711876787),(1383,8892235973167320187016),(1384,106114684526745),(1385,136904701681775),(1386,210562785673286),(1387,3449161),(1388,21269757543346214365297005674463756296),(1389,1148557009711120606),(1390,2150158270771006118228631549427716),(1391,623994323983129723818510745796),(1392,129662016957052695440130080),(1393,16912728087),(1394,1540300898059354182),(1395,2793801),(1396,103064763441275221303672900),(1397,9335097462319832735908),(1398,8707908163813707784361),(1399,107598235323386771133603881),(1400,1135032463845695593),(1401,38690312137560402881421341),(1402,3514711),(1403,26598950854945578003251222),(1404,12147990675),(1405,14094442946197835202622),(1406,14094442980832518856798),(1407,1531277205525930013),(1408,16712007911),(1410,1026930679088717888),(1411,103065648925530853865095200),(1412,12148162693),(1413,106114684543133),(1414,1121515610669867063),(1415,871548477452536443167740002321),(1416,1531279404817907785),(1417,98966515687445),(1418,106115624067229),(1420,626468390451434466762393141408),(1421,12953444519),(1422,12544920962997009711124),(1423,1085498367919587409),(1424,1026930678283411508),(1425,125357747904566),(1426,70730683680981960566825122),(1427,812122821504678280811744927752),(1428,139646432976921),(1429,1080989261941514281),(1430,14610298737421724516418),(1431,3481969),(1432,3023201),(1433,21269940112270350741253668587738234897),(1434,99136086627472196929921094),(1435,70729023433484029572432017),(1436,2924873),(1437,12886376473),(1438,864790088797052953),(1439,3481929),(1440,31435318265738591692029960),(1441,9335097462319832473764),(1442,14093889002891697963059),(1443,26598876928343399387545608),(1444,1531277205526126660),(1445,106390195037559124553629725),(1446,16911966233),(1447,186930197921880),(1448,12886278169),(1449,1148557009711120574),(1450,188029844054113),(1451,85768417288246),(1452,16845807764),(1453,95668787273862),(1454,227055057289238),(1455,7969898756287098986644),(1456,38690312250150393229860886),(1457,139649252048961),(1458,812122821762973238486863740936),(1459,139102986346644),(1460,9187383865151929393300),(1461,1121531562716373145),(1462,77078245493997728710770894),(1463,72845455238512379174199438),(1464,11274821685),(1465,105557411668009),(1466,16911966261),(1467,136904768561305),(1468,186926976696408),(1469,267426484283635825973005680660),(1470,31435797993684394764959764),(1472,98966247776308),(1473,693273021061213239480395399185),(1474,14093889002893577035807),(1475,38386641715003663019458591),(1476,139102986346517),(1477,1531362973674307652),(1478,626473226597619456475192303809),(1479,1531279404549349396),(1480,7748766872050519959116362566647870),(1481,83566440816664),(1482,85765531050005),(1483,139100369068205),(1484,9335178529312349790386),(1485,1139547610292093109),(1486,76473192036146036128088223),(1487,1540284403371401241),(1488,77078356106902126760050848),(1489,9408893426018421047441),(1490,115457138711704186299146334),(1491,9335178524909135634567),(1492,38387896273766103390863382),(1493,136905708413159),(1494,16712081639),(1495,1121523316177813670),(1496,86444136377410172380987406),(1497,1139548159779528865),(1498,103064763441275221303656456),(1499,136905708282009),(1500,12147826821),(1501,17114562614),(1502,132504104575136),(1503,1144050652847792159),(1504,188572418899988),(1505,423388948413464596),(1506,12148162581),(1507,102767107283366575902031892),(1508,5050896929400698201173840856662047),(1509,33249297426088778719870998),(1510,99517748977817),(1511,1080994217999442085),(1512,9335065929974206242976),(1513,1909596065691525151),(1514,631423777607526361175199858847),(1515,1139546511518761141),(1516,257522661258156416915615301654),(1517,631423777865852868787929751714),(1518,13208422760010325221446),(1519,1144052852475240561),(1520,1035937873579024425),(1521,12581165904211053658180),(1522,812122821762932697843544236040),(1523,139105000104165),(1524,124806717800596),(1525,812120101089506725772176728081),(1526,1080989263015518249),(1527,257522661258169927714497413142),(1528,628933990897001848672553844758),(1529,131951999451159),(1530,123708011577497),(1531,76473192157743227073839266),(1532,13208364209916567396390),(1533,1108009767241400443),(1534,138553767559237),(1535,76473745650166571187503285),(1536,105564391800896),(1537,136347495243801),(1538,229254080528404),(1539,70730462351580472668340383),(1540,1148557009710989502),(1541,1139536064815734952),(1542,886403455692537632955302338601),(1543,123314603042287727034376258),(1544,139104060407987),(1545,108202919607636520111366185),(1546,42374274394700284085562802496362266777),(1547,63477776833346568509685999362420375614),(1548,269902968788186869195566759980),(1549,1117018059497611305),(1550,1531277205727543364),(1551,1603406820126031939),(1552,869299739899117598),(1553,194069977038868),(1554,38689205319407381657157652),(1555,16980345019),(1556,115457138711697588155244575),(1557,140204713132237),(1558,107598382910851810972770345),(1559,981897982156210240),(1560,14094388903002306756670),(1561,186931808501780),(1562,111229919737759704493654096),(1563,108203546837467972772839494),(1564,108203546837467972772864070),(1565,871548477452536442068228743200),(1566,1603406818918072355),(1567,9408979023552426025119),(1568,186923151458371),(1569,3800484191129942917140),(1570,33853944744784538091667500),(1571,17614096554156082120528953502209196036),(1572,1720445434923409502),(1573,14093884495993535733819),(1574,14764982379),(1575,990862844642467907),(1576,13208337187768912502791),(1577,139104999932013),(1578,1585336894332870685),(1579,16711999717),(1580,1135012667871666273),(1581,1603340298196131908),(1582,9408979023553701331151),(1583,140204713058477),(1584,70730572978000619885625506),(1585,9335169515514481582200),(1586,106393183302011025042898976),(1587,12953452607),(1588,9150670547930928717944),(1589,16980476091),(1590,74357830281905342680260774),(1591,76473782548158315616387234),(1592,70730204155725630730969234),(1593,9261373541367982907558),(1594,1878059875465732164),(1595,1878141249325301828),(1596,8154186043692512592004),(1597,596757829508585345113488949410),(1598,9335133490566760128677),(1599,125731864331660682236395552),(1600,1148539963522293935),(1601,1135039056150536257),(1603,13208945174268498190374),(1604,16980590685),(1605,564565947583156974830799093892),(1606,9408965512754818834591),(1607,1144046262788169902),(1608,12101964889459450839107),(1609,9408961004756541432034),(1610,3088737),(1611,871548476862227118710610665489),(1612,135801834021017),(1613,77077212210581484134981782),(1614,1860056471602659398),(1615,8855464068462723014696),(1616,8302034751047723458720),(1617,8302007724501753921695),(1618,7969898751338826858641),(1619,1139548160853319900),(1620,16980566236),(1621,1139547610023690393),(1622,8560194582591139020881),(1623,33853944744784538091667493),(1624,465523892125557326702786892617929470451716),(1625,1589841045326987352),(1626,3579091737045083799572),(1627,1860043277463175241),(1628,38689205319405181090373652),(1629,136903694655636),(1630,7969714103204348756103),(1631,21269940112270350741253668588879085585),(1632,12654961887705280823366),(1633,272378244514564324466952290326),(1634,810740295594737689),(1635,140204713058533),(1636,115457138711699237825658942),(1637,945824880326240156267999404063),(1638,1540297599322873887),(1639,8486403086198965608488),(1640,98964167221303),(1641,38689205310397979553931286),(1642,8560320682280187363476),(1643,38689205310397981164560413),(1645,83568856997955),(1646,83571004432439),(1647,8892344075504718184593),(1648,105561236987959),(1650,9408884439714182586569),(1651,125906229469332),(1652,1148555360108077278),(1655,711635267752583223),(1656,8634058124478225891395),(1657,9335137996365948010660),(1658,123709890863171),(1660,9408924951216282394777),(1661,1085473624411054233),(1662,671102871240491076),(1663,815244451219816515),(1664,140204712960173),(1665,76473118411324069437014148),(1666,977350944638074947),(1668,13134550210372281212969),(1671,9408979023553700946079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aaa060c2cf0d05 0x644bf41678216 0x203c19882bc8033 0x2e845c642738942) (w 0x1a8437589830d6a 0x25d446989770b92 0x29b405342bd8942 0xaf4053c1e5061a)) (q (w 0x9cc0f284c112ca 0x19444318ce112fe 0x444104273926a 0x218c0e888aa857b) (w 0xcc61c6821d1402 0x23fa1ebc1ff04a5 0x29c4bf448d861a 0xc24187894d10c6))) (q (q (w 0x79443140a7926a 0x137e184830f129a 0x31aa2a5c01119e1 0x25d415e45938c2a) (w 0x127a15ec41308d6 0xe3428d88ab0236 0x25d42a5475f89fa 0x152c3af85568a97)) (q (w 0x17bc24642bd857a 0x59c06f81488ebf 0x29144f784910662 0x20861c5880f101a) (w 0x84c0a7805504a5 0x1d7c18680b309be 0x1d7c1fa40b380e6 0x1d7c49a488988ce)))) (q (q (q (w 0x260c09e88aa8ebf 0x37434c85170216 0x120c2e5869309c2 0xe2447f80fb05ae) (w 0x86410984f10d6e 0xf1c2b0857b15be 0x25d42a5875f07e2 0x25dc05988890032)) (q (w 0x6649a8273014e 0xfb41fa85d5078d 0x2cc444801908de 0x123200cc273126a) (w 0x3ec16b82e90426 0x2cc00c83a90712 0x123200cc93504e6 0x6649a8019010e))) (q (q (w 0x218a059c5610af5 0x307a00cc0190ca2 0x1a843d686eb0fbe 0xe2c25388210922) (w 0x25b42de830f10c6 0x40c1c4807304e6 0x37c187886301f6 0x24d400c80a712ee)) (q (w 0x1b426f8b5e8033 0x641398935061a 0x54200cc93519ba 0x118402e883f03c6) (w 0x205c3ca8c9107b2 0x17241c5838d0d42 0x1cda036c9650972 0x1b437c894d03ca))))) (q (q (q (q (w 0x25dc13988d312fe 0x19444318019014e 0x17426f814e80db 0x27bc59f816707b2) (w 0x124443187a70f5a 0x1b406f84b9061e 0x25dc00c89650b92 0x24d41c5838d014e)) (q (w 0x2f9c4b6401984e6 0x1b62e485c312ee 0x6649a801919a1 0x14aa053ccf50aa1) (w 0xfec1fc855903a2 0x29e67a80a7156e 0x25da0b3cab71305 0x286c2f989651476))) (q (q (w 0x2adc47f85a71306 0x29c431830b0d5a 0x259406b8970814f 0x24d2139c5f10bb2) (w 0x29e00c897b014e 0x120e00c86a912f5 0x1a5c4c18c3712e1 0xe342d384830d2a)) (q (w 0x2abc00c897b071e 0x123600c897b0d5a 0x12e600c86ad12f5 0x59e00c816712f5) (w 0xaa423086f30cc9 0x78c0f2883f129a 0x46c28d88aa89bf 0x13f426b849f0a96)))) (q (q (q (w 0x218c26f85570ab2 0x23fc50d89651476 0x162c3f58af50092 0xe3c1c681670c52) (w 0x29c00c897b126a 0x12e42d3848d0ff6 0x59c3dd897082cf 0x336a0b3c01912f6)) (q (w 0xaf2198c33103a2 0xcc42ab85590a2e 0x2adc4c18bd31156 0x35c3f587e915ea) (w 0x28fc2f9896511fe 0x25dc4f589710d5a 0x25ec49a838d02ce 0x1aaa053c0a70032))) (q (q (w 0x129464841678bc2 0x16cc2c587eb0f2a 0x18a41c7838d0792 0x1a5c4b886951306) (w 0x286c2f9896512ee 0x12447f84830d5a 0x29c225801912f6 0x25c42d98c36814f)) (q (w 0xe3434a86971306 0x2c3405342bd871e 0x24d4296801912f6 0x643b589688033) (w 0x25c2053cb3f0b4e 0x17dc2ef88ff0836 0x24d43f480a712ca 0x1dc35440a78b4e)))))) (q (q (q (q (q (w 0x2e7c43184c50663 0x1f944f68d091236 0x25c44b6841b12fe 0x17dc2ef85eb11fe) (w 0x169c00c8969126a 0x25fa20dc0a70f72 0x1e3c572898318ee 0x1a5c35484a11922)) (q (w 0x19541c5838d0bf2 0x117405387b90b4e 0x644b4841b12ca 0x1e543b544838472) (w 0x174c4b880d70fd6 0x25942d389350906 0x120e00c89690836 0x260c3c686950469))) (q (q (w 0x25c42558ae51922 0x117424188ff0bc2 0x29c3dc841b12ca 0x25a41c7838d0b4e) (w 0xaf435340a78032 0x25c211ac0a7155e 0x1e3464885b31602 0x259422e84ab046a)) (q (w 0x8d6053801912d2 0x29146208c8912fd 0x24d45cf84af0f6a 0x1a9c00c89690d0a) (w 0x2ddc43142bd814e 0x29c11a82bd0837 0x8d62f886a6814f 0x296a15ec0a712ee)))) (q (q (q (w 0x1b0c17384e301be 0x1a14345890d1236 0x1ed4522897f057a 0x24d41c58b9f095e) (w 0x17c420d801912d2 0x276a15ec0a712ee 0x2bd455b89830a0e 0x23fc4b882730fd6)) (q (w 0x24d435685f30bb2 0x29c4bb801912d2 0x324220dc2bd12ca 0x276c58887950a5e) (w 0x25b43d687b90fd6 0x1794554827312e2 0x25a435385a70bb2 0x259405389770032))) (q (q (w 0x24d420d84a1057a 0x120e2f986a684e7 0x29c4bb827311fe 0x281c2718d0484e7) (w 0x23fc12085ad12da 0x2cfc3f480d712fe 0x260c4b88ae50f72 0x9cc34a86970d46)) (q (w 0x24d41c6841b0942 0x29c4bb801912d2 0x25ea053c2bd12ca 0x19e206bc0a70ca2) (w 0x10f433b424188d2 0xafc1bf42738cf6 0x234c18688ff0586 0x1bec4a6893512ea))))) (q (q (q (q (w 0x1bb44c186f712ee 0x25ec00c896912fe 0x73c67742bd814e 0x21c56089e70702) (w 0x25d4469806d12ca 0x1a842d380d710c6 0xc244a6830d11fe 0x203c15e83031236)) (q (w 0xe2c271848b148a 0x24d400c8969096e 0x2b92036c0a712f6 0x122c3d389ef071a) (w 0x25a425b838b09c6 0x260c053897b0032 0x5f4194406d80da 0xb9407d83890426))) (q (q (w 0x35c43182e71612 0x253418688ff0d42 0xaf4181891b0612 0x138c2458a45101e) (w 0x644b484b70716 0xaf6053897b126a 0x25fc15e868f00d9 0x764080818480db)) (q (w 0xca61188252857b 0x141c1c5838d19f9 0x25ec4bf8a191306 0x644b4806d014e) (w 0x1a840be82708713 0xe246738cff12da 0x260c57289ef101a 0x23fc4a6891b1432)))) (q (q (q (w 0xe3418683090606 0x1b406b8863126a 0x644b484ad12fe 0x25a462780a712f6) (w 0x1b4053897b0032 0x1b607d88348033 0x329a053c47707e9 0x138c62940d78d6a)) (q (w 0xb7c341417d8ace 0xb401a814c84e3 0x167422083c48713 0x21c0a7441b8b42) (w 0x3172257c4c1091b 0x12944c944b78a32 0x181c20c83ac8973 0xa3c24243eb87d6))) (q (q (w 0x84c16a82e489bf 0x14be1dc8a8e89c3 0x9522a5c2ad14d1 0x2daa303c22f0562) (w 0xd41d646518d2e 0x2bfc0d58b068d47 0x1a642cd475f89d6 0xed411d83d88ed7)) (q (w 0xd3c53b47bb94c2 0x1bc458748218696 0x218e06f8a66907f 0x1ed45228c330d85) (w 0x218c28388898936 0x1a1434a8b3b12c6 0x22ae25f89530942 0x162c2c782850451))))))) (q (q (q (q (q (q (w 0x23fe17e885e91a7 0x3d4386490d8626 0x543e8493581ce 0x2596438800b0022) (w 0x26d20b2c32b02c9 0xe1a195c5b70b92 0x1e824b4c2eb02fe 0x14e23d0c9bf0016)) (q (w 0x93a4b6c6fb095a 0x672014c0330052 0x6c429e416582ca 0x20c263419d88be) (w 0x8724b8c1470296 0x290424c497595ea 0x2f0a24cc3b514c2 0x27ae06f89bf89c6))) (q (q (w 0x178446a849911c1 0x163a500c1f10bee 0x28260fa81f1076a 0x163251dc4c3156d) (w 0xe742b54a5b8c52 0x23540f7c1f503de 0x40c2b14a6991ba 0x1854478456381f6)) (q (w 0x2a1e288849a94fb 0x1eba554c4ad11b1 0x29f461e4aab8a12 0x18541634a7d8c16) (w 0x16dc46e88e10426 0x23a2163c5a70b86 0x282431488d50be2 0x169c0fa81f10b1a)))) (q (q (q (w 0x17942f88a6895bf 0x1f944f68bff0b4e 0x1a5c47a88e115be 0x23943548ab70d5a) (w 0x232418688c095bf 0x2332581cadf11da 0x18843604b098612 0xcb42708b0d89ea)) (q (w 0x2e5c156854b17ee 0x7941c3838114da 0x7b45818309119a 0x2b7c47688c911ca) (w 0x20de2b1883695bf 0x2c0e109861513f5 0x94c2bd8231106d 0x2322587c561106f))) (q (q (w 0xb1c4744b17861a 0x13845c642c78b92 0x152c1c08a6d065a 0xc2446681e5070e) (w 0x23940f68b171182 0x2b7c26188ed1192 0xb1c2e788c0865b 0x215c18788c8858f)) (q (w 0xed457b4adf865a 0x44c1c088d5067e 0x2384250854d097e 0x1a1434b86ad0d86) (w 0x23240f981f10d4e 0x2b7c476832d10ae 0x2bdc18388cc95ef 0x2bde19688571192))))) (q (q (q (q (w 0xcb442b830b1191 0x12cc4ba87ea962f 0x23744708a61076a 0x17dc2f685e111aa) (w 0x23b457b8b171182 0x7c4196885715be 0x141c24c432d9192 0x1a5434b88f511c2)) (q (w 0xcfc17d449983e2 0x23d43f6835b0ee2 0x238427e850714c2 0x126435385e11402) (w 0x188a1adc1f303e2 0x44c1ad88dd0bda 0x12f41e4812b1192 0x23a21adc32d11b2))) (q (q (w 0x22ac19f862914fe 0x1fa417d83070b1a 0x126c3de87b90ee2 0x44c47a88e10a0e) (w 0x1a9c25086950d2e 0xd6c46a85f71436 0x23240fa81f303e2 0x188224cc32d11b2)) (q (w 0x10745cb82c30426 0x1b0c1bf86c105ca 0xbec18388ab067e 0x235424d87bd0ee2) (w 0x23d4283811306b6 0x1a1434586950942 0x12642d386a70d5a 0x236446481f303e2)))) (q (q (q (w 0x1e5459a435b865a 0x29841da845d0fd6 0x237447088e90956 0x17b42f085f311aa) (w 0xcb446c81f10bee 0x84c67988e88933 0x298450488dd0b66 0xed424b87b90fd2)) (q (w 0x23d447088d50a0e 0x1a5434b84a1098a 0x126435386ad0d0e 0x23640f8835b10ae) (w 0x2bd4547435b865a 0x16ec1da8a090fd6 0x131418588568933 0x23d4470849911aa))) (q (q (w 0x1ab435386950d2e 0x85e10b8b428933 0xcb446c84991191 0x230224cc35b1182) (w 0x188e464835b0616 0x2e723f6c1cf0701 0x22ae47281ed039e 0x2adc60a828f18c1)) (q (w 0x2e5c35a86950dc2 0xcfc1a8837f11ea 0x227c24c88e503da 0x232418288cd1156) (w 0x188c42b835b1182 0x13142f5833092eb 0xcc412288d48663 0x25d417d876f15ea)))))) (q (q (q (q (q (w 0x22ac44f811b0a12 0x188c42b8305119a 0x236446481f303e2 0x12641ad88c1065a) (w 0x18dc34c8b528663 0x16ac58188dc86b7 0xb0c63d44998b4e 0x23940f6837f17ce)) (q (w 0x1dbe1968aa88c47 0x23940f682bf0c45 0x23b447a8b090d6a 0xb9a311c8c90662) (w 0x2b042b1826505aa 0x7b404386530c0e 0x158e2ee82c311ca 0x158c46a82c70d41))) (q (q (w 0xc3446688571182 0x1bb44648309061e 0xcc447684ad0c46 0x1b024bac32d11b2) (w 0xd4436b86af14fa 0x2324455889f0a16 0xcb446c86230dda 0x203c4f6833111da)) (q (w 0x215a500c80d13fa 0x23341638a01061e 0x232419888ed0612 0x215c2b188c09413) (w 0x282446a830f061a 0x23b44ba8309119a 0x23822b1c8c90662 0xc3446085630932)))) (q (q (q (w 0x126619888ed1192 0x126450084ad0d41 0x1bb4464830f10ae 0x23b419688d90c46) (w 0x23b44648b090662 0x84c58744998662 0x230447088dd010e 0x172c2d885bd11aa)) (q (w 0xcc447685a7058e 0x20da163c49911d2 0x15842ea80870426 0xcc43b788ec895b) (w 0x23542568c3c8ac7 0x18a422e865911c2 0xd442858c29182e 0x22ac44f830d1182))) (q (q (w 0x20344fe880f13da 0x158c35088170f9e 0x236424c88e90dee 0xc3c42b82c7065a) (w 0x23b44648309119a 0x152c54444ad8662 0x182c61e84e11a02 0x27b425688f514ba)) (q (w 0xb1c2b186a1101e 0xc3446688571182 0x23a437b8309061e 0x7b419888ed0932) (w 0xcb446c88c911ca 0x84c2f789fa858f 0x8f611e858c865b 0x1a9a198c4190755))))) (q (q (q (q (w 0x7c452d44998d2a 0x1a6437144ad83ea 0x188e1178c6c8ac7 0x49a3b7c6370c49) (w 0xb1c4784127839e 0x90631e8240858f 0x20de16383011189 0x23845308ab103dd)) (q (w 0x17942ec88d511ba 0x22ae2d381f10be2 0x23224bac4bf0d59 0x27ee16388c50606) (w 0x2806210827b0c41 0x131a504c4c116bd 0x296e0a58147010e 0x30ea476c9fb11d9))) (q (q (w 0x174c53449fb89d2 0x1f6425688e10bbe 0x1a0c40388f50fca 0x7d40f986af0d6a) (w 0x2a5c58841f58b4e 0x17b417f88c0895b 0x2a7c6448b1094d3 0x23720f7c1ef0fc2)) (q (w 0x7d42d381ef14d2 0xb1c46288ab11d2 0x23120f7c8f111da 0x7d646082c705fe) (w 0x23b40f788d50bee 0x21f40e78aac83df 0xed45c38803113e 0x130c26288d911aa)))) (q (q (q (w 0x1a5434b88f511c2 0x7bc35386ad0d0a 0x23940f681f303e2 0x23c447682c7118a) (w 0x7b6464883710ae 0x233416382fd1189 0x7d20f6c8c903da 0x129446a88c91436)) (q (w 0x7b60f688ed0942 0x522054c2af0151 0x10ec2ac4149810e 0x7c6358868283df) (w 0xe1a0f9c2750c41 0xdc1d541f583c2 0x1864239867a858f 0x11ce1c7855e8877))) (q (q (w 0x1a8a1c7c38f0eb5 0x1a645d54559882e 0x1a8e2d58bf88abf 0x1b8a3adc5ab18a1) (w 0x177430348378d2a 0x19462ef86508c0f 0x3032311c5dd0c45 0x16a461c48578b6a)) (q (w 0x227e3798cca90fb 0x325a455c6b51855 0x129440544bd897a 0x23062fd8c189017) (w 0x29ea20ac6990829 0x3c404648c5894a 0x169634285a4811b 0x10da048c6f10121)))))))) (q (q (q (q (q (q (q (w 0x141c56444378a1e 0x4c625981309193 0x149e29384010a51 0x14a62cf86870b45) (w 0x304a2cfc6950649 0xff420a45a38b5e 0x10562538bc287fb 0x10da048c5070121)) (q (w 0x1bd44644437889e 0xfc401a8410889f 0x16e42e289a49193 0x244403a8a90919b) (w 0x140068c7891ab 0x139427483f6800b 0x23662ae8aee801b 0x333a46ec01518e1))) (q (q (w 0x9c424848e197c2 0x1b1c500818684e3 0x23a65da848a91cb 0x2f52476c4a5073a) (w 0x22a434a8c5f1a1e 0x13f4283850912c6 0x2f0a478c95b119e 0x23d649988610226)) (q (w 0x256e36186850d4d 0x23c447a8a0189c6 0x128426284bf12a6 0x130c65d4a698be2) (w 0x13dc4434a7d92a6 0x21840748b891513 0x29f606f895314fa 0x2aa635b84f30d85)))) (q (q (q (w 0x29d434284831815 0x88c5304aad8d86 0x1f944aa88fd1266 0x254458284b50e1e) (w 0x17642f285f112ae 0x23c447a4ab18be6 0x128453380df0202 0x254c55886a70d5a)) (q (w 0x23c655684e309ee 0x15aa47ac79314c1 0x2cfc3ef87bb8f76 0x2c443d387ad155e) (w 0x138c556c55d094a 0x17cc47e85a71563 0x2c142ec895712a2 0x2b262f289550be2))) (q (q (w 0x1ad44b186310b15 0x182c62286bf0766 0x1fa42b585670402 0x8062ae894d0fbe) (w 0x8043d684a5178d 0x139c27584ed14fa 0x19545828ac9155a 0x23f42d388f1110e)) (q (w 0x25542ec89570be6 0x8062f889510bca 0x2bb21d9c4190d8d 0x1ed45228bc70c2a) (w 0x255c4a883b5043a 0x1a1c34b84a114d2 0x80449986a70d5a 0x2184478888701d2))))) (q (q (q (q (w 0x105c163494d9802 0x185450385770af2 0x29145888955058f 0xed42758ae50f6a) (w 0x255c4b1895312a2 0x1a5425084c3098a 0x1a9c35686870d2e 0x23c44438201129a)) (q (w 0x124449a800c8403 0x1272478c1ed1622 0x12ce1da84b3021a 0x154c2aa84770999) (w 0x253608989f4899b 0x94c12b828b166d 0x162a534c21309c2 0x29f62ae858b876a))) (q (q (w 0x26c2564cbdf139d 0x158a56fc9970dda 0x186c3634aed8d6a 0x2bde2e2891495df) (w 0x2c0e3508c950a7d 0x125c08683b915b9 0x144a56ec1ed0936 0x1272289c7230f86)) (q (w 0x1c9407b47c3876a 0x22fa584c1ed0dfe 0x263a587c5090a0e 0x25e64bc89ab0b86) (w 0x1ba258bc6450a51 0x46c5634b378c8a 0x2a1e08d8a869677 0x1f525afc22d049d)))) (q (q (q (w 0x273a5b5c1230242 0x7bc2a94b7f8dee 0x45c08e8b0883df 0x9a44604b898226) (w 0x2e92460c65d0cca 0x29c436c4a2f945e 0x10343078a7694e3 0x10360f6856b0ad2)) (q (w 0x2e76358850d0da5 0x2223c5c78b0779 0x2e7e2608049091a 0x2eae29e84070a71) (w 0xf7a0aac1ed02a9 0x7b437f43df83da 0xe0f680028dff 0x1c1a386c1ed0e19))) (q (q (w 0x7b4384470783da 0x2ad60f68ab48e13 0x1d723b0c1ed0ec1 0x7b438b475d83da) (w 0x96e0f6825a8e2f 0x311a53bc1ed14ed 0x7b403e4bb583da 0x2f1e0f68cb080fb)) (q (w 0x24d2410c1ed1041 0x135c29241ed83da 0x11944ed8634926b 0x29dc3d287f30542) (w 0x2eac32d84290e46 0xa0400c85fd0a7a 0x1d84006853a88cb 0x1bd4151865b0c5a)))))) (q (q (q (q (q (w 0x269229dc2810bfa 0x24fa32dc5e10bda 0x11923d2c6ab0d2e 0x1f3c3be837b0946) (w 0x1d943b4876713de 0x1acc55986d90366 0xd2437a850b0dae 0x2434040883a88cb)) (q (w 0xc4404482fd0552 0x1d9e64e87c68ecb 0x18d4229842f0a7a 0x30923b4c50b0db2) (w 0x1da43188bd3801a 0x6cc12b87650556 0xa7418880890032 0x96c3f987630ec2))) (q (q (w 0x1acc36c85fd0502 0xd2437a850b0dae 0x18b431889b484b7 0x96c2f985e117a6) (w 0xa0413387610946 0x6435986d90bfa 0x22423282e103fe 0x1b5c5a281b30622)) (q (w 0x96e1a486f50a16 0x281c48684c51645 0xf2c54742ab85fa 0x21dc26289930ec3) (w 0x263a3b1c4a10922 0xaac43984c50ec2 0x14e424884e30ec6 0x27bc18984a114a6)))) (q (q (q (w 0x1f3c3be8a450ef6 0x1ab437a837b0efe 0x1e0c10383a48557 0x11745968a77004a) (w 0x12845298bab0922 0x1ecc317862d0f4a 0x2acc36c85fd0556 0x1b5c00c82fd0d66)) (q (w 0x1dfc3e7877d148a 0x262a155c6f506f6 0xf7a1d2c7b308ba 0xe944da89ab040e) (w 0x1dfc3e78a531756 0x262a103c6f506f6 0x81c25a898f0f66 0x17cc2f085ed0bee))) (q (q (w 0x2acc36c825b0556 0x119417080190d66 0x2d140d983110112 0xd2437a850b0dae) (w 0x81e18a82fd128e 0x96e49e85ab127d 0x6440c9803f0e19 0x38e077816b01c6)) (q (w 0x5640c8803f0325 0x39c077c1ed007f 0x10a41fb873f01c6 0x17f429c853d1756) (w 0x1dfc3e7877b0e8a 0x5ae3a9822881c7 0xaae06580430e12 0x33606580cd0321))))) (q (q (q (q (w 0x10a41fb873f01dd 0x1d243e3853d1756 0x3cc2fe87bd13de 0x1c1c3fa40ef81ce) (w 0x2b9421783b70c6a 0x3d4073828113b6 0x142c36c801901de 0x1e8c1508a76874b)) (q (w 0x64a232c53d1756 0x1d240ac82a10146 0x1f4c38d873b0eba 0x10bc02284650e0e) (w 0x17f41d28ae50936 0x3d407380f30502 0x1b5c359801901de 0x142c0d986d91566))) (q (q (w 0x1c22077c3490dea 0x2ad43a4873d007e 0x3bc29d82a30fa6 0x6cc07980e701ea) (w 0x1b5c3598ab30bfa 0xd2436c82810032 0x26d201fc6f50a16 0x17cc2f085f7138e)) (q (w 0x38c01f837a81df 0x2acc36c81b30032 0x1bd428586d70d66 0xfe25182070692) (w 0x38e2fb808704ad 0x25142f9895b1291 0xfca0c9c4e308ba 0x13142fb808716aa)))) (q (q (q (w 0x14f422581931272 0x2434251850b0a72 0x20ac3e7882709ba 0x6cc01f8b7105fa) (w 0xed443e403f8dea 0x264c22f884e8327 0x12440f683f6840f 0xe9617e89468503)) (q (w 0x273201fc315007e 0x17bc2f4899108ba 0x18a42d4823c8a17 0x1a544a5423d8aba) (w 0x143c36c453b8d4e 0x1cee22e8a708e37 0x309239ec45d0cc9 0x30923a2c5070946))) (q (q (w 0x53a3aec4ff09ca 0x15745be476180e2 0x1a5434b89ba8ec7 0x268c37e89d08ecb) (w 0x1bcc37a899c8ed3 0x11c433a47698ed2 0x1c341fb44718c32 0x32c02284250eff)) (q (w 0x126c29a80230742 0x1f3c247848b092e 0x209c4158a4509ba 0x25923c1c507104a) (w 0x1b0c3d9c4f909e6 0x11341d883d48feb 0x2ee416b87d0921b 0x29fc42d4a5385ca))))))) (q (q (q (q (q (q (w 0x135c221896494e3 0x10740298b5316ab 0x216415f8a5d1432 0x8e403b8c5f10e2) (w 0x216443882bf14e2 0x190c26b896480a7 0x107434c8b531812 0x3022538ca5d1432)) (q (w 0x286420e8b5316aa 0x117448e4b5594ba 0x2c0c24589dd08b2 0x15940d18a4513de) (w 0xe0c407880d01e2 0xa3c35081810c42 0x193c2d886f704ba 0x21b4437801910e6))) (q (q (w 0x14a22cc965099e 0x21a2029c6b517ce 0x1fd4278885308b2 0x129c20e84e312ca) (w 0x1bdc5e2818088b3 0xb22267c87309c6 0x9d45eb826509c2 0x216443881e706fe)) (q (w 0x1a2c26788690702 0x116432488730b62 0x14c50c8a5d0d6a 0x21b45aa869510ea) (w 0x46c3d7445994e2 0x148443488550dee 0x13f426b89650a32 0x217c2d884590dca)))) (q (q (q (w 0x2d54436869510ea 0x297450c841d14e2 0x2aaa22cc05310e6 0x14c43985bd0dee) (w 0x21644f38d0110d6 0x215442f811b10e2 0x2592267c45906be 0x2f5c2788adb0a32)) (q (w 0x286420e84cf10d2 0x279c680805314ba 0x1926438885908b2 0xe1c4b4854709f5) (w 0x1a5456d86a909ae 0x286420e864910ea 0x11644f3827904ea 0x151e52e887110b2))) (q (q (w 0x1aa44b48b8d09f5 0x294c1f688668c93 0x37c2ac8ba713ea 0x138c43882eb171a) (w 0x192443a84cf10d2 0x190c220843d10da 0x286420e86b512ca 0x297413c827500a6)) (q (w 0x21c442c89e71a02 0x217c08d85470dba 0x14e22c835f10aa 0x128c5e180df05d5) (w 0x14c27888690a12 0x217c50c84e30236 0xd7c42a8a5d04f2 0x21c442c845913ce))))) (q (q (q (q (w 0xece20b83b280a7 0x1b0436386b709f5 0x133e03f87d088b3 0xae12a802b04a1) (w 0x1672258c4b1092d 0x151e348868b0bc6 0x2c92324c27b030d 0x1fd629486dd83f2)) (q (w 0x12c2438c4a90935 0xe3a258c50f0762 0x29c61da83b703da 0x2c22001c0030e55) (w 0x13fc596472b8196 0x1be44b04aab8a0a 0x2d561cd877e964b 0x15da027c04f0789))) (q (q (w 0x17442ce43c587c6 0x2cb43c283bc87c7 0x53c06a81508f0b 0x2dc627189f481ab) (w 0x25d25bec4631605 0xebc65649758bd6 0x2e9e1da83d4971b 0x126a3c5c70d0f15)) (q (w 0x9241724bb9822e 0x2f4e02480888493 0x1aa23ffc0550ffd 0x13b45964bdf8942) (w 0x2f863838b0909ce 0x15a25fbc057078d 0xb92135c26b04de 0x47424e426f85ae)))) (q (q (q (w 0x196453e4bff8776 0x30362b38c01966a 0x1ee44f68b3f0fd2 0x1a2c1724c138f6a) (w 0xba434586a6982b 0x30662dd8aac982f 0x162a4f8c9f11669 0x28bc3e3867d155e)) (q (w 0x18a422e85b30a7a 0xe8c56e4a2f8a0e 0x234c3848752983f 0x12ac28385349857) (w 0x2ce41ea4c3388ba 0x28ba61cc567186f 0x42c38a4a2f8956 0x30ee3068a768e2b))) (q (q (w 0x2abc42b4c3d8c1e 0x2b5656a8ba4988f 0xe746024c4f876a 0x1c5c3f74c5181da) (w 0x8141d1856a8e2f 0x1ebc0968180840b 0x434088870c8fdf 0xd1c1a08ab498bb)) (q (w 0x18a45ee89f28683 0x318627b86c697bb 0x30ca636c7550451 0x40452d4c7189c6) (w 0x2e9433e858c98ef 0xa1c2c64c798c52 0xb41d54c7b8506 0x1c843e084ee990b)))))) (q (q (q (q (q (w 0x1f06273872289df 0x122a648c0450e55 0x2cb2207c3a1081e 0x2eac4b6842509ca) (w 0x1bec2538a37092e 0x13dc26688e4992b 0xd7c57644cd83be 0x325e191808895db)) (q (w 0x230264ec6af0da5 0x331c4a54cad8dd6 0x32ee49e8cb1928a 0x331e4a48a191295) (w 0x1e723bbc77706a9 0xc2665c0fb00e6 0xec43bf4ccf8202 0x88453b4cd1873e))) (q (q (w 0x408f4cd98772 0x64006891d0e62 0x2ad2000c4e50816 0xd3c33e860b185a) (w 0x1c6c36986c70696 0x1c34384800d085e 0x6443b885f022e 0x21e2616c04509c6)) (q (w 0x14e42e887700a6 0x226c667c1d9199d 0x226c50c889c99b7 0x7844184cdd999e) (w 0x333c4424ce183b2 0x138c2b28933185a 0xe8c3ed8c4909d6 0x27bc4fe8491092e)))) (q (q (q (w 0x203c4068a4513da 0x1a7437686a10f5e 0xc3449d8c97094e 0x14a616c04913b2) (w 0x33763ed893319ba 0x1a7427184eb185a 0x2764186893b192e 0x2512616c5650092)) (q (w 0x1d04304894b0f52 0x338e3db894900ee 0x1bb437b8ceb8fb6 0x1a742b28c2d0302) (w 0x30b6024830d1276 0x1efa667cccf1121 0x36c263821900e6 0x2f340a582eb028e))) (q (q (w 0x221408082bd03b2 0x1ebc085885f199e 0x138c64b869d0dda 0x30b44998cc709d6) (w 0x2764186893b09c6 0x2bf41c040db8092 0x36c3ed42bd8d86 0x32c467140db8d3a)) (q (w 0x1bb437b87db1292 0xc3449d80db0302 0x1dfa06dc69d0092 0x1f6e07884e709da) (w 0x2bf649d8abb1109 0x17fc4034c2d8d6a 0x10bc32e4cb18c02 0xe6c1fb4ccf884a))))) (q (q (q (q (w 0x7943a0873699c7 0x264a676c85f1276 0x33b44d04cef876a 0x1244ec830d12a6) (w 0x325c16d80db01be 0xd36359834c99db 0x10bc678c6b107ed 0x13ba67ac6d90dae)) (q (w 0x28e436c86b1085e 0x1ac44034a398dde 0xe741cd8cd114e2 0x29402d4a7181ce) (w 0x12418c892099ef 0x6ac0014ced99da 0x32c00c8b4b01e2 0x10940c5853c9697))) (q (q (w 0x3124274800d19ea 0x10bc398800c99fb 0x1acc1a686d3023e 0x33fe0228c490032) (w 0xd540e2827f0171 0x1c2c39687750e96 0x1094218811f0a7a 0x640068cfd19ea)) (q (w 0x33fc27480451892 0x217c4b8883a8173 0x9fc142824686ab 0x28c5d88354850b) (w 0xef42c482468147 0x2ad4051819d053e 0x312429686d9050a 0x217c67083548147)))) (q (q (q (w 0x2ad414f80b6833b 0x28c1a9818b031e 0x643ac87230f0e 0x28e0228c490216) (w 0x28c0d884250a79 0x1cc40ac811f033a 0x33fc05c871d0e7e 0x122c60e84e91266)) (q (w 0x6c011801f0042 0x2d2c06f80cb1612 0x276418c830d01b6 0x27f43e78497008a) (w 0x1d2438f8a4513de 0x203440b810b0eae 0x1a843d78819101e 0x1a74676852d0dda))) (q (q (w 0x7e64b8019094e 0x174431b85610ed5 0x2de23988068147 0x2e64c384f71119) (w 0x24ea0c5ca8912a5 0x338c245418f8092 0x268c50c89a0833b 0x138c1868cc6848f)) (q (w 0x2f9c4954285803e 0xd4e65d8948853f 0x122c24b80231921 0x203c4068a4513de) (w 0x6425386a10f5e 0xd4e37b835286ab 0x2f9c4a243bd86aa 0x2d2a385c93d0b13))))))))) (q (q (q (q (q (q (q (q (w 0x27bc3e78497008a 0x1a843d7880d102e 0xef41a9871d894e 0xc6406d8285061a) (w 0xa16676801f192e 0x33721a9c1b30005 0x33aa1dec4e309d6 0x1c741aa474b8aca)) (q (w 0xef43a586f70e3b 0x33b400f8c970d3a 0xc6406d82850aca 0x225200fc30d13b2) (w 0x334206dc99b09ee 0x6b2142c39b076e 0x74443d41ad8982 0x158431b83e2877b))) (q (q (w 0x88c2c843e38d32 0x54c08a87028e97 0x1b3c31480b68e07 0x1d5e0e788a6816f) (w 0x1f6a3b5c68d0aed 0x30843f6477581ca 0x141c3db885f114e 0x325c34e818f0a12)) (q (w 0xa143c5401f803e 0x6c1ee47878046 0x86e30f821a87bb 0x2b6c31b86430f41) (w 0x18244f349718d32 0x996304826493cf 0x2832544c6091571 0x18245454a0d8c12)))) (q (q (q (w 0x189630486249517 0x1f7255ac6091741 0x182453247dd8c12 0x74e30481d294cb) (w 0x2f5255cc609180d 0x18240054b4b8c12 0x2c663048b188017 0x2a325d0c6091745)) (q (w 0x18240084a8d8c12 0x5630480148023 0x2f6a411c6091045 0x18246374ba38c12) (w 0x1ea630487a89763 0xafa15ac6090569 0x182433842bf8c12 0x152e304854a8ce3))) (q (q (w 0x49a534c60914d1 0x182446e41278c12 0x1dbe304876e91bb 0x1b723fac6090fe9) (w 0x101c1ee46098c12 0x24c4576892487bb 0x14fa203c8a51232 0x1c340de83f7080a)) (q (w 0x101601180191612 0x7e11c830d003d 0x1b7600c80cb0005 0x23dc47583e311c5) (w 0x1e72576c1f911be 0x2f560a58b098242 0x1ca43e180cb01ed 0x8c00c83f7123a))))) (q (q (q (q (w 0x21a40ea88548e53 0x794447491d944e 0x42c3e14bdb83b2 0x101e203892e980f) (w 0x30ba637c7411631 0x13c427a81d11946 0x32ee3ba84909923 0x1efa66ec1c7114d)) (q (w 0x1e72670c00b002a 0x7c1f34ce3802a 0x2524187887687cf 0x215448e8a2499d7) (w 0x34a512c86110f2 0x189c33c40d382a6 0x29b2676c4770bea 0xc3c4a44cfd83be))) (q (q (w 0x34161b588b899ff 0x341e675836b1179 0x24bc684c3031291 0x229467c892a9a17) (w 0xe1416189449a1b 0x22468683031842 0x109c1ea4d11803e 0x341c4b04427885a)) (q (w 0xb0c5de8ab8885b 0x10b621689d69573 0xdfa5dec01f0111 0x279c1c04d0793ce) (w 0x34561c382b71a27 0x26840f28d1791e6 0x287c3e14d19977a 0x10b42848d189a37)))) (q (q (q (w 0x29a216c9d719d6 0xe6468cc0870bea 0x2c44245895114ae 0x15642a84d1d92a6) (w 0x29e2fa8477014e 0x3352216c42d12c1 0x252a68fc2130bd2 0x348e43c8d21861e)) (q (w 0x34960fd81f705d1 0x4c004800f0f7d 0x308458a88a69a4f 0x3a41878b15910a) (w 0xc0c42f4d2980a6 0x34a669480ed1a57 0xc3c6108a7f1289 0xc6c6954c2180a6))) (q (q (w 0x60437b8c211a5b 0x30861f385091a52 0x14c18780e91859 0x21a426688529a53) (w 0x37c69480ed01e6 0x13362b284fd0d3a 0xfb41cc8559066d 0xebc02e80651272)) (q (w 0x229c087849d0e6a 0x79c0ea854f1076 0x1d0468a81a30a9a 0xc3c48b893b198e) (w 0x27bc2b283e700a6 0x123c3d687df0f4e 0x30842668d2d094e 0x152c1be44cd885a)))))) (q (q (q (q (q (w 0xb540e48c21941a 0xbac173889d041a 0x34a647b80df01d2 0x14a266c4cd1a45) (w 0x30546044d2d9a56 0x84c3a08d2f93ce 0xc3c48b893d1a02 0x10b427e8d2d0636)) (q (w 0x133669184cd07ce 0xb9c54582d50a95 0x3452545c74105d6 0x231c4528d2d839e) (w 0x3cc1818b149a63 0x37c5de8a8b1a62 0x29fa58ac509099a 0x341453fc741057e))) (q (q (w 0x344418187569a0b 0x1bdc0448d051a1a 0x7c2848b150302 0x93a3abc42d099a) (w 0x834560864f0b2a 0x188436f825d056e 0x13ec2008a7f17ae 0x345420e81e50282)) (q (w 0x2a2c3a08a5d0202 0x34522cac6b51432 0x345258ac8c71542 0x349c49d8d1183ca) (w 0x298a699cb150606 0x152c6834a63839e 0x165427087411a02 0x1d5c5de8d330b2b)))) (q (q (q (w 0x1d5e266842d09fa 0xb5c09182110f3d 0x341e1738a5b05d6 0x60437b8a6d13a1) (w 0x245434e8d0701be 0x34ce0e7852d003e 0x24c469ac3031295 0x34e65878d331a6f)) (q (w 0x2a3427086b91619 0x29b41568b970a96 0x79469b8b0d870e 0x245447b8d391346) (w 0x10b400f84cd0eae 0x1d5e1878932899b 0x34e62668d3790c2 0x299c646cc8d1695))) (q (q (w 0x2df269dc6b518be 0x20f469d895d0dee 0x258c46781a3039a 0x48c4f1879896fb) (w 0x2df452d89e38242 0x24ca5bec52d0d3a 0x2df469ec9190606 0x7c47e84a701be)) (q (w 0x25542ae856896fb 0x30545f3860b03fe 0x32344ab86b514ba 0xc0c48c8c5f14ca) (w 0x1bdc3ef893312ba 0x2df424781810f5a 0x258c35a88cf094e 0xd8c1324b7d9152))))) (q (q (q (q (w 0x13f42848b7c9a7f 0x350669c84cd085a 0x350e34582d506c9 0x10743108d0f1695) (w 0x1b0c3458d43041a 0x339c17382eb14ba 0x23f427e8d0f8d6a 0x34f406f88cf003e)) (q (w 0xfb4582856e9a8b 0x84c1d789550ab2 0x46c172849d03fe 0x50c2a788a91a86) (w 0x1ad436184a703a2 0x24cc0388a5d0c16 0x343c08180fb0f32 0x351e00f88fd119e))) (q (q (w 0x48c05781650341 0x15bc0d68b04815f 0x84c10689550c42 0x2bc6a182e503fe) (w 0x182c61787991a8e 0x13c427a80fb0206 0x23f43618d0f14ba 0x1ad455d88cf003e)) (q (w 0x1e9c4f7895309fa 0x351424787ad0fbe 0x13344b18d391a82 0x133469e84a7085a) (w 0x245c076885e82cb 0x10e02188d2885b 0x2522266c303125d 0x34f60b28d398612)))) (q (q (q (w 0x335610985ef19a9 0x3506151860f0ccd 0x338a059c5d70165 0x522671c00b0022) (w 0x76c50441498982 0x21a407689209a8b 0x130404388409a8f 0x3526184885e9083)) (q (w 0x352e0b2832102ca 0x35362f486150afd 0x1efa6a7c2cd0d05 0x3244f28a5b0246) (w 0xb6c44280f719ba 0x354645380df0256 0xebc1dd89e9127d 0x2a9c69d89449aa7))) (q (q (w 0x24fc41d85e308c6 0x1274085875b01b2 0x2c0c202844b1aa6 0x21c6a881bd01ca) (w 0xb6c34e88a71272 0x27bc06f852d0256 0x205c3e7880d155e 0x60424580230732)) (q (w 0x1a844078a451622 0x592202c4a70df6 0x10144a5475b8612 0x2aac3938bbd0eb6) (w 0x6469e84fd0742 0x13fc28285091a96 0x1a844078a450916 0x101625381650df6))))))) (q (q (q (q (q (q (w 0x24f2393c3b70939 0x2ef4184875b99ce 0x1bec0c080df080a 0x1be4153440582ca) (w 0x17d424e894513de 0x42c1f683f5075e 0x282450c814d0a9e 0x252c59184c1010e)) (q (w 0xa9e1cc84a71276 0x34f40b280df0612 0x352c2b28bbd080a 0x2c0e2608d188a9f) (w 0xc2449d8b23128a 0x2ef42a781810df2 0x10146a581650732 0x1304053454f8aca))) (q (q (w 0x144c0a98706814f 0x31a269c4d3165a 0x134a063c1e308fa 0x31c41d808d011e) (w 0x1c40538939084e 0x5e43df808b0072 0x37c07d810302ee 0x24ec4a28c2d066e)) (q (w 0xddc1bc86f91296 0x203c35089d90612 0x29143a18b3f0fbe 0x153c24587b10f5a) (w 0x59427e84a70aca 0x10146a580191a7a 0x23611682528117 0x37c0c086f90b11)))) (q (q (q (w 0x23ec49e86b519ce 0x326a047c01f1296 0x187c36040a786c6 0x22c184808e818f) (w 0x2172045cd3d02ca 0x23e589885301e6 0x1b1404980950c41 0xd8c59b4093830e)) (q (w 0x243df40958d32 0x25c3df41778026 0x6140ae815b04ca 0x34fa04bc177030e) (w 0x1c9a0adc6e90d7a 0xef44474177823a 0x21940b24179954a 0x734418408b8116))) (q (q (w 0x75c4194165838e 0x29f20b2c16510f6 0x2445043778f26 0xc846a443798026) (w 0x138c50c8cea877b 0xc244b044058116 0x48c4f2879c88fb 0x4040e38a5b0242)) (q (w 0x286445e89131136 0x138c00f869d080a 0x22c27585090a5a 0x153e2718bba89a7) (w 0x296c48245898116 0xb142fa82548d7b 0x22c27182468dd3 0x84c059424789a6))))) (q (q (q (q (w 0x1c9e1cc8b0509a7 0x7943a1ca1912c1 0x20ce04584e30612 0x1d0c43dca191a2d) (w 0x16245de88330612 0x22c2718405048e 0x21c260814c848f 0x91c187885c880b)) (q (w 0x34c418489189067 0x20cc00f88f90a12 0x2462450c2471242 0x14b41848aa5962a) (w 0x7c47c88331142 0xedc3ba4833848e 0x29143ca849107aa 0x2286253880f102e))) (q (q (w 0x91e1238833122d 0x20ce15882bb04c9 0x22a258ac31b10bd 0x124259bca63038e) (w 0x77c68a4c2d83da 0x33ae0ea88a69937 0x23ec68bcd151265 0x12344a84d199196)) (q (w 0x232c68b4a5794ae 0x91c18185889a2f 0x12422c4c94b048f 0x84c0494ae995d2) (w 0x24e17382eb0d1e 0x1624123830f10f1 0x24c40808d069a63 0x13ac44e81c70606)))) (q (q (q (w 0x22c34e852d161e 0x1624123801f122a 0xc244b1408b9a62 0x268c698858903ca) (w 0x2aea683c2470116 0x258a698cbcd0d1e 0x34f64d188f7161a 0x275c00f89150612)) (q (w 0x341c0458589048e 0x22c18189308117 0x24ca045c2470b12 0x5fc44242479516) (w 0x252435a82470d86 0x16260298860848f 0x24cc683ca7f1289 0x252407481810dee))) (q (q (w 0x245c2c483e7048e 0x25b437d8cb2848f 0x91e25381a3048e 0x91e1238d1707cd) (w 0x8c02287ef06a5 0x122c620849712da 0x32c52289ef0f9e 0x604407880d102e)) (q (w 0x91c37d86a10f5e 0x217a123c54f094e 0x22c12343538642 0x3d436e4247962a) (w 0xc3c18185888fdf 0x25b40de83549883 0xd5637d84a7091e 0x91e12383091881)))))) (q (q (q (q (q (w 0x221238ec71d0301 0x3106499896d83b2 0x1bdc4a48d07122d 0x2ef4095871d1266) (w 0x349c6208d148e3b 0x13ac659c9331883 0xfba38ecbbd0e3a 0xf2c4a880870bea)) (q (w 0x341e2258399075e 0x105404480f31965 0x68c52d4cb3803e 0x37c3e785391a7f) (w 0x1a743508181102e 0xeb26a4c52d094e 0x19ec20c80370aea 0x21c2fa83ef04ae))) (q (q (w 0x20ec161845f1272 0x78429b844b128a 0xebc68b86f70346 0x29144f787c9092e) (w 0x129c6208aff0f4e 0x2d4c22185248aeb 0x13cc61745259812 0x35242ba89329883)) (q (w 0x15d6659810b177a 0x23ec693896d1a29 0x15d42758933003e 0x42c6a445758e3a) (w 0x16641e3471d8f5e 0xfbc2ccc67900b2 0x21c2fa8241159e 0x20e4225845f123e)))) (q (q (q (w 0xb0c0d181e10a6e 0x2a2c463892b1a2a 0x29143e3848b0732 0xc0c3da89ef01be) (w 0x1bdc253849b082a 0x33e4571496d8e3a 0xc0c6864cb396fe 0x25b408d8cb31a0a)) (q (w 0x34524b6c71d0dee 0x23cc44d8cb383b2 0x138c2758a1919f3 0x22c123857512da) (w 0x20cc1204d05977a 0x2f3454a82d5185e 0x17d446788871552 0x11c43138a109a1b))) (q (q (w 0x147c1ad8c2f12ae 0x233c69d81970a42 0x1ba41208598832f 0xfbc0cb81eb058a) (w 0x68c29b844b1a0e 0xe6468f89550a5a 0x34340b485f5010e 0x15c09482e6832f)) (q (w 0x14dc22583ef03d7 0x51c4f188a90356 0x21c2fa8d0d032e 0x122c1cc8d1f160a) (w 0x246452287e90f8e 0x1ed43dc89ef01be 0x129c24d84150606 0x1c7437b895d18b2))))) (q (q (q (q (w 0x221c59b8c76832f 0x147c2908c2e88e3 0x1c7462c88a916fa 0x22c2ba81970236) (w 0x65e1238bbd1a0a 0x15d635a86190d81 0x65a199c3610665 0x316437b895d0aea)) (q (w 0x22c1238bbd0e3a 0xc0c48c41979a0a 0x1ba627187428b33 0xd520cbcd05032e) (w 0x1f3c4078a45062a 0x1bec25386a1102e 0x1d0e0e38c7686ab 0x16e11680ad00b5))) (q (q (w 0xd5427183091775 0x22c123812b032e 0x1c1c0d98c94815b 0x6406580f50fde) (w 0x65e2538497008a 0x24ec49981df1a31 0x278e5ca885e848f 0x24cc1238a8b011d)) (q (w 0x22c00f841501be 0x33aa123c3e7015a 0x217c4998d15021e 0x2b4123893b1196) (w 0x138c663424787ce 0xc3c2c44247848e 0x34444994247848e 0x2ef449d83e79196)))) (q (q (q (w 0x347c68e8954966f 0x343a5bec48b0732 0x339c5828a091766 0x254c4678b5912c2) (w 0x37c522848b1516 0x129c24d84150f6a 0x14742ca88f2972b 0x345400788db06f2)) (q (w 0x1c9c4ff400f944e 0x27bc245849706f3 0x129c407880d148a 0x34ec4ae49ff8792) (w 0x2554476846112c2 0x1c441e879900da 0x51c06c805d00f6 0x2ece0e8851d119e))) (q (q (w 0xaec5cb8b2512b9 0x8c45a5820d049e 0x125c1da89570d32 0x1e643d3807113de) (w 0x37c07d8103091e 0x27fc35080a71766 0x22a428e81d114ae 0x46c0078953119e)) (q (w 0x3e2538b950216 0x268427181e510f5 0x3c37484e31432 0x2cdc5de808b015a) (w 0x2ef455280ad048e 0x34ea053c0ad048e 0xef405342478a3a 0x3f408287d08577)))))))) (q (q (q (q (q (q (w 0x1d41f7410590a6 0x211c03687d68dd3 0x21ee038808100f6 0x24ea4ffc4c11415) (w 0x347c1534aa58612 0xa9e1cc8949128a 0xe644a28d1f1645 0x2914153848a964b)) (q (w 0xc2437c87b501be 0x1ebc24d841513b2 0x7c47d42a7894e 0x2fa42eb857a966f) (w 0x2c8c1da8213127e 0x122c24b83991272 0x203c4068a4513de 0x33825a5c4a70d42))) (q (q (w 0x33a425b85151046 0xed42ba893f0d32 0x252449c89450d6a 0x1e9c4f78497096f) (w 0x129c37c8b250916 0x2d2e08584051696 0xebc4a28841096d 0x1e9c37c89ef092e)) (q (w 0x2d2c06f848f0302 0xa9e15384a7166e 0x12de692851d1a1d 0xaec5528309054d) (w 0xa9e04580ad014e 0x245a15dc3991605 0xa9e05382a70612 0x19e237cc3a30e0d)))) (q (q (q (w 0xa9a59bc4770bea 0x349412342a78a9e 0x29c18482a6848f 0xec41428cba814f) (w 0x34a153c4e7094e 0xc0c49d40d385a2 0x5b6230816c85a3 0x2b605380ad05a1)) (q (w 0x29c1818b15014d 0x15243278ada8a9f 0xfc41f685e308ce 0x7c1f388fa87db) (w 0x153c05680a70606 0xf9e2578992815b 0x2b22a7c01119c1 0x348c053c0a7062a))) (q (q (w 0x3c422d877e815b 0x28404f815702a6 0x6540c884150a6e 0x214445f833f09d6) (w 0x7840e7837f113a 0x29b416181a303b2 0x27bc4e887490f8e 0x1ebc24d86f70f7a)) (q (w 0x2b44c1808b094e 0x29c4b1801f122a 0x116e275889c8117 0x22fc0e78d3318ee) (w 0x22c085894b0236 0x2454056869d1346 0x29c4988963003e 0x79469e89d68117))))) (q (q (q (q (w 0x2b4498808b0a5a 0x29c4b1801f122a 0x2b61d1877e8117 0xc2404580a71a69) (w 0xfda045c0a71296 0x14045d58c5d084a 0x141c09680eb0a7a 0x28341bf40a7871a)) (q (w 0xb54106854b025b 0x333442a82e705d6 0x216442e886110be 0x1ebc5de80df014e) (w 0x2b9440b87cf0a0e 0x1bb4350880d13de 0x1682280c4a70116 0x1a4416a85e30c12))) (q (q (w 0xe8c56e82e7127e 0xbac533893d041a 0x217c49c84a719ce 0x24fc60f893c8b43) (w 0x1d41f885e30bde 0x22144f280fd0f7e 0x27bc1cc84a710be 0x24e425386a1101a)) (q (w 0x1a7429684cb0b42 0x2b9402283af071a 0x141c3d7880d13de 0x13ac27284910816) (w 0x203c5228501091e 0x129c04586ed0d42 0x2f1c42f45a1977a 0x141c2d084b1073e)))) (q (q (q (w 0x20344f78ae5071a 0x123c27284910816 0x1a844078a450a02 0x245c253808b0dda) (w 0x2643478a6e8b43 0x61c1738093041a 0x31e2049c9e505d6 0x72415e464f85f2)) (q (w 0x218443b885310aa 0x13ac2d0830f199a 0x27f4280848f09c6 0x203c4068a4513de) (w 0x129c28386ed0d42 0x57461045018116 0x2620c2c18502bb 0x60c1be841f0582))) (q (q (w 0x5760ae8a0d030a 0xc3c0c1cceb1275 0x2c3443b4185923a 0x252220fc86910b2) (w 0x24ec2d0c8cb161a 0x1444537c1851307 0xc3c5de85010116 0x14042888185083e)) (q (w 0x61669b808b177a 0x21745a5c30f122d 0x16820c2c185172b 0x24ec074888503be) (w 0x1d45674bb390be 0x1f4443388731636 0x8443a3813d04ca 0xb5416b886b041a)))))) (q (q (q (q (q (w 0xbac1a8811b10a6 0x24740ef82e719ce 0x21a442c841f0346 0x22c06f8bb3061e) (w 0x2ece5de81850a02 0x29be5de850114dd 0x2dea5ddca970ad1 0x2b3a5bdc4e30c16)) (q (w 0x2c8c132805d0522 0x2bbc35c813906fe 0x1b0c0d182c314ea 0x252449d85a1128a) (w 0x1ce452284911196 0x4f43de87b509c6 0x217c087849b1786 0x2ef404584a714de))) (q (q (w 0x16860c28bb30a02 0x28404f80ad10d5 0x6542488a7502a6 0x13b427388730322) (w 0x4f43a48a4509c6 0x46c3de87b51786 0x20bc4298ccd06a2 0x79c0ef81a3123a)) (q (w 0x644348877083e 0x129c5d985a1061e 0x6142808bbd0116 0x22c20c2cb951a6e) (w 0x1c3a20fc6bd16d6 0x213c40784611142 0x2b24160889b0d42 0x2ae4093815d139e)))) (q (q (q (w 0x2c344c981a717fa 0x834108841f1412 0x1a741758ce703ee 0x64364801f094e) (w 0x141c2888a270a1e 0x1c340ce441f8116 0x37c20f419d8eea 0x1a8c112840c8a03)) (q (w 0x9944cb83270aba 0x27b40ff820d0426 0xc9e4068aaf101e 0xcfc2d0c21f05f5) (w 0xb542a5837d049e 0x18a419382e5059a 0x12741d7878500b6 0x1444458850f0a1a))) (q (q (w 0x20643b880390a0e 0x95a193c80d13de 0x84c27085ef0a96 0x124408b86f88d47) (w 0x13b45228b2d064e 0x1bac3508181101e 0x1a8c4cb87dd133a 0x48c51484c70792)) (q (w 0x223c3ea803900e2 0x64253869d1162 0x1444513850f0a1a 0x404280808b0a0e) (w 0xc9e20f810301f6 0x127405b83cb1959 0xe74386811705a6 0x1d641fb8491073e))))) (q (q (q (w 0x264c52289ef165e 0x203c406881509da 0x28a435081810982 0x1c409189cf1592) (w 0x226c3ce8ab90072 0x1b242538b0d034e 0x289c287850d0032 0x140404585070a22)) (q (w 0x107c08180fb0202 0x289c4c18741064e 0x14442838185177a 0x48c0a340b78116) (w 0xb5c3cc41a780e2 0xb4e17582e70422 0x67607880e50339 0x22a40e881a705a5))) (q (w 0x22c28389530a22 0x255c08b87c2864f 0x12441cf87270e1a 0x13b452289ef07ee) (w 0x1a840c0880f101a 0x22c287850d094e 0x41f8792 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1182075624587667308012432321767702822859759622),(1,163424406791147737239764647940),(2,995384038536683655),(3,10604437637),(5,119860593524869),(6,15053020599040051101762),(7,347118091470867935697263574733458588041271),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,67),(15,8121024553),(19,66498889792906709446082693),(20,792726454291046533),(21,1044931881915957381),(23,66800826099900788803485832),(24,68916889100670197430460564),(31,4685909879624235917343),(33,7261830578286269596025549368918039),(35,128450951049373550557331463),(36,1843241),(37,972865490711117959),(39,113263121064073),(41,869278299422359576),(45,59848285192545700758487175),(52,103669226351078687398985736),(54,1031423831812808851),(59,1139546510713069736),(60,8560081976655388745861),(62,4605278129172223807062872598278588722674384940),(68,1376296),(69,69277353590888),(70,8560077473055761301639),(71,98966516727829),(72,4685981958111477964862),(73,626470203544961933733667250324),(74,9408965504507206557855),(75,544746211462394819574118793270),(77,918830541721149572),(81,1148550411634647238),(83,58488628277434375913352859499209351189),(84,62870599741582824055120008),(86,2150185509078721687470102641000454),(87,4503234736435614099234905578946695),(89,1040457421158686884),(90,5801001907481576369783034735730710),(91,477899563522083852660410679348),(92,9335047906772287815708),(96,1878068121399910453),(97,32644834507279763644121108),(99,139105000005805),(102,86441664369572614550757395),(105,130868175467782954218061843),(106,972865490711109768),(107,1148557009375502556),(108,6235715653377287422097),(109,1139532208941039644),(113,9187383869000824160409),(119,1121524411662204999),(130,6678405983748827086872),(146,10604445847),(147,7121235940555177058457),(148,815249949449183366),(150,869291496649801887),(151,38689205319407381657157657),(152,3837251568591855362068),(158,4686017992406524485654),(164,68009493705636830541693076),(170,2150128559605231334346751075393563),(173,631424986976139917555720798367),(174,3914930955961379907097711413985412),(175,1121531560635736217),(176,8560081976655523029127),(177,7969862720892540469396),(178,725163654659670032),(179,1121531562649387177),(181,14905212431228647825414),(182,911162558709727164256219570193),(187,1540279455971729415),(188,725163659088871452),(190,881489781753121847771413585988),(192,576527279736979476),(193,869283245211435038),(194,5608355192243711639604),(197,9335047902374241239068),(199,6442893353),(201,13208440776058035019849),(203,3925396681326061128581923743628768696166703125),(204,16712122473),(205,628941247145531512119742349454),(206,56494339979132717992897584351555002374),(210,13134590746619634556964),(211,6235720160275651002503),(214,8892344075503443116185),(229,8302034753247350349981),(233,106113745019025),(245,896315842253480084),(246,1842008535035191302),(247,1013430876934627488),(248,1878070870179274802),(249,1080994217999302833),(250,106114684493969),(256,9335174030108285902912),(258,13134550210374361489413),(259,1135017066924613713),(267,9335097462319832539309),(269,76473302878739515617616004),(270,1540279455770402841),(276,10846928735012546469894),(277,10847144907794660253702),(281,2596462900193347130604433499627528),(282,136905708413129),(283,126455515504774),(286,316951037621258201802096492582),(287,7969898751339095335045),(288,9408924972659309617328),(289,8855121781692070961176),(290,188022797180950),(291,77078356138425124323057812),(292,815249400968585383),(301,1035953266741813302),(305,125356876406952),(306,102266259734690),(309,13134550210374361653293),(311,12148048019),(312,1032544755960121347877407989797),(313,1085497268139319472),(315,1144045712428351662),(319,14093889002891697856559),(320,56494339979132717992911096252432031750),(322,32039854962522750940889106),(330,106390194929467784755159071),(335,9335178527110037635124),(339,56494644254892364997884182707214368774),(341,3991974965117418938032051443494425045818843140),(345,4685887374268536373268),(346,1085473625552068770),(349,8892344063956423483461),(350,945862662689557830448037486686),(351,9408979020801700782242),(355,76473745654669071571763400),(360,123153423269941),(361,7084364968755687637056),(364,14130692406402655993924),(399,16643530793),(402,136905708413157),(403,31905143433446222053878136035083018304),(404,8560329674634894049415),(405,1080990362527146057),(406,1062975419631181993),(407,9187491964736656031892),(408,130305551278212),(409,9408965480314997825690),(411,107603732813436196976631876),(414,125906229543081),(416,14905541226988472623148),(422,14093889002891697938463),(425,83571004416054),(426,36573843403010711197589528),(427,1878056576125435977),(428,1121526065091354820),(429,1148557009375518910),(434,77078356160941473930887326),(435,628940642424295230179183345806),(436,139650863194270),(437,140200685854873),(441,1121531562179494040),(443,12581174911410442641481),(444,495234050831976115316858593344),(452,972885831676248197),(455,224307217989731),(456,887298196832829572),(457,896305396087570564),(458,14631461010),(459,124804368744580),(466,136347495440437),(469,112163609419908),(470,125358017388676),(473,16980222149),(478,10201538625),(482,71335183677961896585732297),(483,126457663250566),(491,1044928033423687717),(494,6652887869636691537966286678171653),(495,314470321470415540720478142508),(497,1148550411634647206),(499,76170628431751115529437256),(501,71637415128356456089854150),(502,23295503724106609836852638488350337324554053230728),(507,15053020595190753755202),(510,77077913371520365246292130),(511,932334193106534532),(513,15436906723),(514,8301940149613401129108),(515,67102024383988087071866910),(518,3969686470582679748221268326546125840978395172),(519,107606942200102012205072461),(520,70126110225834137407783044),(522,544987238132531220),(525,74357498236005667636035718),(527,1177092031103275829369094292423930172093076319266062630918),(531,99135754559057272326660164),(534,98966247489557),(537,59490092536499556629272611392586375200),(539,15237582624165078884425),(541,9335137996365679403184),(546,7969898762884168753285),(551,38386973837475527985987606),(556,1139540463130869916),(557,1144000075715584093),(562,17677103208383849787221779917033385037924235356542763618648096),(568,41210611604507295248805200708881334300),(569,222108194734179),(572,9224480046622554079378),(573,72846340826363998915141768),(574,138551350992951),(575,39881383643391652943156546327947608200),(577,136905708413097),(578,1144046262788145326),(582,7969898756287098986646),(588,17114800360),(598,1607840598483206217),(599,8301940149613870915734),(600,1540300899669893193),(601,1540287702308691987),(603,631425892895534189308751896724),(604,16913072217),(606,106390194929471082819952657),(614,138550545686583),(615,60754758119759446761586712),(617,1040457421158785193),(618,15237560095721850101786),(622,3449175),(623,1144046262788145329),(624,125906632220841),(631,262472305979671133941301526556),(641,106390194929469434559201311),(645,74961998030262588937085009),(649,2555846082366163931527589801771038),(657,210562785673238),(658,77078356160942575187378334),(659,139653010940062),(660,1071984270166769830),(663,1540300898462081103),(669,136904767946806),(675,8781690621112601616550),(677,869296994543542434),(679,119860593524790),(684,125359158239381),(687,140204444623079),(689,1148555359436914878),(698,140204713058509),(708,684616416888258584),(709,13208364209916567371849),(713,139104396026043),(714,77078356052839139217055897),(715,136905171460325),(716,864790092622331959),(719,140204444623077),(720,11437733460926244732950),(721,13208364209366676987945),(722,945862058632498914051732004926),(769,76171182140357687318487176),(770,1144045712428294318),(771,1085494515534733448),(772,1040433780048076967),(776,1639371844329504812),(777,1639370194458083372),(782,74960780054225078959915028),(784,1080994217999302828),(785,9076883578782177681577),(786,76171219038349435975631020),(794,13503521126143398363182),(804,8744747577974843482260),(805,1144046262788341966),(806,1144046262788341934),(807,520010942204468247350732937179810580848663),(808,136904701452441),(809,1040442026653720711),(813,1121524411662123108),(824,9408924972108614082722),(833,229256362475570),(849,69218419633349396719222920),(878,16321605477540953281576964),(882,140203706269886),(883,126454441230359),(884,70125372288515545213771911),(895,1751936540138848260),(896,16911867929),(897,15827531612268540362771),(898,139650057355305),(899,1787965337157812228),(900,1823994134176776196),(901,1139548152195219510),(902,1842008532686258180),(903,229254349127748),(904,140202497867816),(905,3547445),(906,227059285344344),(907,1643872141999194156),(909,14093889002892771844158),(910,418469979413970268087508516956),(911,3547409),(912,14352044320389790793794),(913,14499618272979467206722),(916,31240779577656524346638988440122899203518472847381),(917,163423802254450953630540414980),(918,3252503),(919,16980476083),(920,3350807),(922,27808540622222377347088392),(923,9334921795541790883988),(924,3547417),(925,21270224078386015904499766872292966448),(926,911162558709727164257830248496),(927,3350811),(928,1482915),(929,614085966009929586025344213142),(930,4722938493354809491476),(931,250092300385911634847986851862),(932,3547423),(933,108202919607636518030991401),(934,3350817),(936,3252519),(938,3350823),(939,105561236963353),(940,14942340130748496445506),(941,815244451219537974),(942,4722803382067185057812),(943,38689205319405180285083677),(944,7969754636150751019143),(945,31435871794171488485277716),(946,136905774579814),(947,1589840493960429638),(948,1144046261780881473),(949,1130533264413204676),(950,21103725755664602793293956060455157782),(951,631425591254555267487008948396),(952,3547447),(953,9187586566722479194264),(954,32039965665502439871258630),(955,123615026522595933922115614),(956,3468402265405316653076),(959,262470492037476332790507159556),(960,3547457),(961,63639386761100925068469608393353134146),(962,2150187984958800258232302042628102),(963,17614339972782491530958064045432913926),(964,1026900988382969956),(965,252563344724350999821138575364),(968,38387896215216009163317279),(969,2941269),(970,3514697),(971,900800198816596040),(972,864771401797632064),(973,125356405981225),(974,138548264091780),(975,1143994578694602878),(976,1080983771162443888),(977,2271892346101135253292025345753104),(978,1121523865060425782),(980,9408979023553701093538),(981,631422266339602912440227274914),(983,576527279736995862),(985,9335047910074916995096),(987,16644571177),(989,487343506729484181095382454189089465335849),(991,80273342496822),(992,118780872905758594239578141),(993,1540287703315718166),(994,1035908187637710950),(999,3514721),(1000,684627416702812184),(1002,1008886589873487968),(1003,657604719426961424),(1005,262471398731795987425350795270),(1006,1085473623941316767),(1007,3481957),(1009,136904701649049),(1011,136347495342121),(1012,3481959),(1014,106115624067225),(1015,16322454054790491575328774),(1018,71939646596761015184359593),(1023,972869339471618183),(1024,7969754636151019479173),(1025,572010483688054813),(1027,227057339220018),(1028,4686017983608820858902),(1029,463926291855605782),(1032,977380635948884121),(1033,16643432489),(1037,107598382910851808959569961),(1038,1026930674324283433),(1039,1117012568181407864),(1040,2576128490155799620174094440783916),(1041,1148541615004549255),(1049,1085469776657326242),(1050,1031423831812767891),(1051,1148555360644874430),(1055,871548175221081539510446325777),(1056,8892344063958369771673),(1067,108203546837467422882455593),(1073,16577372181),(1074,12080586817),(1080,188022796787734),(1085,6678482547141717557264),(1086,13208440776058035019846),(1092,9335178452886828007444),(1093,1035937877538168884),(1103,115457101755155197662339103),(1105,136904768757913),(1109,17114833101),(1110,8892402610751847866504),(1120,500916914047738640329096488782097111679042),(1122,4685981958109867065366),(1124,70126110225834137407889544),(1126,1035953266741813289),(1128,9408924974859943280809),(1129,7261830578286269596025549368918022),(1130,74960817064825511073480744),(1132,107598235332395619655786537),(1134,981897982156251301),(1136,1035937876733272169),(1138,76473413554722347943174292),(1140,31435465907250673673076744),(1142,3837377681476855341064),(1144,462801633332184017381191570540257448730630),(1146,1535784104560762918),(1151,83567246221336),(1152,8855473082259450224692),(1158,99135754568064471581401156),(1166,869283245211238424),(1172,136904701681880),(1178,1008928926910234782),(1179,1144039663100477509),(1185,869296994542600208),(1190,3800443650485751324692),(1191,8855464075059792781364),(1197,139104932921564),(1202,981897982155882520),(1203,9372026978707803414633),(1204,8154330174825319137437),(1205,1080989263015518262),(1206,42373057289167677376839957879351640119),(1207,9371972920119112179817),(1208,77078356093387481265307760),(1209,8412616104406569263134),(1210,136904567431369),(1212,1080989268317249641),(1214,15235195044),(1216,1026930674324283446),(1218,1135039062794510441),(1236,8412584581410751021072),(1247,995347200601145364),(1249,188024609292310),(1251,1080973869248733255),(1253,1144034165945630846),(1260,11275280449),(1261,1540287703919870025),(1262,1540287703919820879),(1263,1080990362527146038),(1264,3579091737046694469654),(1265,85772107956245),(1266,99517144998021),(1267,1148524020670759074),(1268,69823140833611887920095368),(1269,995377437574103062),(1270,3416421),(1271,3383639),(1272,103669558451027056335069254),(1273,115457101795693092269465662),(1274,463921344053166100),(1275,99516809453721),(1276,7748766891393960289271083610914886),(1277,106390195001530327132381216),(1278,3383679),(1279,8301940144115842990216),(1280,139104932921437),(1281,1540271209433194527),(1282,1067452075250319412),(1283,1139547611097506012),(1284,8301940149613870915732),(1285,8302007698110253547656),(1286,869299742987010207),(1287,7969862721992052097160),(1288,13208364209916567396422),(1289,1121515614495309896),(1290,977365239832772680),(1291,977347096280104984),(1292,17114833116),(1293,136903694819497),(1294,54407307126829604659429416),(1295,2810197),(1296,9150310206077084893214),(1297,136905037119614),(1298,5608377704741605720088),(1299,869283249036984350),(1300,65287639638491247896166430),(1301,38690312137562603112677408),(1302,38690312137562053356797984),(1303,38690312209626245068562464),(1304,188572150300692),(1305,423386748182626324),(1306,544987236656513044),(1307,106389936675054051356319776),(1308,34894767853309693674704912139076398827576660312092),(1309,140204444491929),(1310,9408965512753543913631),(1311,136905372737737),(1312,2941271),(1313,972843495041974312),(1314,3416405),(1315,2892117),(1316,8597047495454515265576),(1317,8596867351469420511256),(1318,9335137996365948010692),(1319,103668968123693699798007840),(1320,38689205319407381657468960),(1321,6678460028593825169432),(1322,103064505213886385210654752),(1323,475420058105111980443754364992),(1324,9371923354684687646792),(1325,74961665718648338935627924),(1326,17114833132),(1327,115457138711704185023766583),(1328,1612345298226061350),(1329,869283249036443676),(1330,77077913371529709148717215),(1331,16577372308),(1332,70126146961678703267029128),(1333,8006697660043565269044),(1334,132504104542368),(1336,562167573797939605874769175981462533611526),(1337,13134635780416750518308),(1338,139104396026076),(1339,262470492037476332793191841836),(1340,12147916947),(1341,38387564200844279685627926),(1342,13208364209916567396425),(1343,9408979020801700700329),(1344,99517413531796),(1345,1148524019664019609),(1346,8560185559446818193543),(1347,1540300897455104031),(1348,8302007725051375820960),(1349,1148524019999645844),(1350,1139531663883485346),(1351,188025011970118),(1352,1116972980930379896),(1353,139104395952333),(1354,139104395829405),(1355,2924885),(1356,31435797993684394429415444),(1357,103065648925529754084966432),(1358,8855464059666629992472),(1359,3514709),(1360,6641553030194527731764),(1361,725165861937872960),(1362,123153423269953),(1363,127554691555464),(1364,16980336797),(1365,14610298741271156064322),(1366,31435871794173687508795433),(1367,3383655),(1368,66796988920401885345120297),(1369,14093889002891899527230),(1370,9408979014204630778016),(1371,17114800344),(1373,139104999973021),(1374,572010485164589076),(1375,1080990362527146085),(1376,8560158544446727987336),(1377,1085473625820438688),(1378,9335137996364538290345),(1379,38689205319407381657157654),(1380,1144052859924390009),(1381,8412616116501197168692),(1382,16711876787),(1383,8892235973167320187016),(1384,106114684526745),(1385,136904701681775),(1386,316951037953344632224653967430),(1387,3449161),(1388,21269757543346214365297005674463756296),(1389,1148557009711120606),(1390,465523892308108917260798054164442099269636),(1391,9371972933313453039716),(1392,129662016957052695440130080),(1393,16912728087),(1394,1540300898059354182),(1395,2793801),(1396,31435318297265438485676052),(1397,9335097462319832735908),(1398,734156016010969188),(1399,139104395952301),(1400,1135032463845695593),(1401,38690312137560402881421341),(1402,3514711),(1403,9371702663459204046949),(1404,12147990675),(1405,14094442946197835202622),(1406,1139548151121100828),(1407,1531277205525930013),(1408,16712007911),(1409,8892344063958235553945),(1410,1026930679088717888),(1411,103065648925530853865095200),(1412,9297875169613139984516),(1413,106114684543133),(1414,76472859994752709825937568),(1415,139648580722783),(1416,1531279404817907785),(1417,98966515687445),(1418,83571004325941),(1419,9408884439712303276198),(1420,76472970675217152016138400),(1421,12953444519),(1422,12544920962997009711124),(1423,1085498367919587409),(1424,1026930678283411508),(1425,125357747904566),(1426,60452969463275849995821110),(1427,812122821504678280811744927752),(1428,139646432976921),(1429,1080989261941514281),(1430,14610298737421724516418),(1431,3481969),(1432,3023201),(1433,21269940112270350741253668587738234897),(1434,99136086627472196929921094),(1435,8892402623947866505385),(1436,2924873),(1437,316941969976585270536979087391),(1438,864790088797052953),(1439,3481929),(1440,31435318265738591692029960),(1441,9335097462319832473764),(1442,14093889002891697963059),(1443,26598876928343399387545608),(1444,1531277205526126660),(1445,98964167098393),(1446,16911966233),(1447,186930197921880),(1448,12886278169),(1449,1148557009711120574),(1450,2150158270770895451292580360273924),(1451,85768417288246),(1452,16845807764),(1453,95668787273862),(1454,227055057289238),(1455,6494042136800291520647),(1456,38690312250150393229860886),(1457,139649252048961),(1458,812122821762973238486863740936),(1459,139102986346644),(1460,9187383865151929393300),(1462,77078245493997728710770894),(1463,72845455238512379174199438),(1464,995352147396837396),(1465,105557411668009),(1466,16911966261),(1467,136904768561305),(1468,186926976696408),(1469,586850375610181643340014190612),(1470,462824065900520160178963971342446780678208),(1471,1135039056150732897),(1472,98966247776308),(1473,693273021061213239480395399185),(1474,14093889002893577035807),(1475,38386641715003663019458591),(1476,19949305399692064763060228),(1477,1531362973674307652),(1478,8560194581487600410695),(1479,1531279404549349396),(1480,7748766872050519959116362566647870),(1481,83566440816664),(1483,139100369068205),(1484,9335178529312349790386),(1485,1139547610292093109),(1486,1720445434923434075),(1487,1013420427815624854),(1488,1148524018724503697),(1489,77078097884015240020369570),(1490,115457138711704186299146334),(1491,99135754595086069412732996),(1492,38387896273766103390863382),(1493,106390194929471083827011616),(1494,16712081639),(1495,1121523316177813670),(1496,9335178533707510562978),(1498,2150158270771006118223683948429316),(1499,136905708282009),(1500,1540282755513245715),(1501,12581165904211053658148),(1502,11275280488),(1503,1144050652847792159),(1504,188572418899988),(1505,423388948413464596),(1506,12148162581),(1508,5050896929400698201173840856662047),(1509,33249297426088778719870998),(1510,99517748977817),(1511,1080994217999442085),(1512,9335065929974206242976),(1513,1843368),(1514,623987067697765108574973902980),(1515,1139546511518761141),(1516,257522661258156416915615301654),(1517,869283249036984348),(1518,7748766872050630639580803213303870),(1519,16712122457),(1520,17614157401381870244437316511660556292),(1521,12581165904211053658180),(1522,812122821762932697843544236040),(1523,139105000104165),(1524,124806717800596),(1525,812120101089506725772176728081),(1526,1080989263015518249),(1527,257522661258169927714497413142),(1528,628933990897001848672553844758),(1529,131951999451159),(1530,123708011577497),(1531,126457663250583),(1532,13208364209916567396390),(1533,1108009767241400443),(1534,138553767559237),(1535,1540287703315570695),(1536,59489605721532379004811555042629328966),(1537,136347495243801),(1538,229254080528404),(1539,1540314092601540681),(1540,1148557009710989502),(1541,1139536064815734952),(1542,3992318007128116955696290581956912974882455620),(1543,123314603042287727034376258),(1544,139104060407987),(1545,56992942489086142427406511665404493892),(1546,16577372324),(1547,1121523862712123540),(1548,3800484193328966434857),(1549,1117018059497611305),(1550,1531277205727543364),(1553,194069977038868),(1554,38689205319407381657157652),(1555,16980345019),(1556,115457138711697588155244575),(1557,487301631484059930168359232224634370834436),(1558,123625209237920110642372614),(1559,981897982156210240),(1560,14094388903002306756670),(1561,106390195064589518612693065),(1562,111229919737759704493654096),(1563,107900466719733738002497604),(1564,2190757759251544668352068463411268),(1565,18777556485582551763053622968556306476),(1566,2292182188181463838263381710028846),(1567,9408979023552426025119),(1568,76472712479359561232523328),(1569,3800484191129942917140),(1570,33853944744784538091667500),(1571,124826276857168574034665513),(1572,1720445434923409502),(1573,14093884495993535733819),(1574,14764982379),(1575,316951037953344632224653967433),(1576,15385039469419541471257),(1577,139104999932013),(1578,1585336894332870685),(1579,16711999717),(1581,1603340298196131908),(1583,140204713058477),(1584,139104060448925),(1585,9335169515514481582200),(1586,106393183302011025042898976),(1587,12953452607),(1588,9150670547930928717944),(1589,16980476091),(1590,15089679871965743341574),(1591,9335079428127093751968),(1592,106393626163498525871841353),(1593,9261373541367982907558),(1594,1878059875465732164),(1595,614085966009929586575100027030),(1596,7748766872353378643851472991404070),(1597,13208337187768711503919),(1598,9335133490566760128677),(1599,125731864331660682236395552),(1600,1148539963522293935),(1601,1135039056150536257),(1602,112163609419913),(1603,13208945174268498190374),(1604,16980590685),(1605,564565947583156974830799093892),(1606,631424986976153428354602909855),(1607,1144046262788169902),(1608,5132006769542672470859552499376192),(1609,9408961004756541432034),(1610,65803926046321381885117773951621668896),(1611,11275280409),(1612,135801834021017),(1613,9408852893622244491421),(1614,14094442946197835333726),(1615,8855464068462723014696),(1616,8302034751047723458720),(1617,8302007724501753921695),(1618,7969898751338826858641),(1619,1139548160853319900),(1620,16980566236),(1621,1139547610023690393),(1622,4103510000078896115692321176743685211910930498),(1623,33853944744784538091667493),(1624,27716837426),(1625,9408708765239559299225),(1626,3579091737045083799572),(1627,1860043277463175241),(1628,38689205319405181090373652),(1630,7969714103204348756103),(1631,21269940112270350741253668588879085585),(1632,12654961887705280823366),(1633,272378244514564324466952290326),(1634,810740295594737689),(1636,115457138711699237825658942),(1637,76169743042074924440166532),(1638,1540297599322873887),(1639,111225898279994892218916935),(1640,2150158270166432550494117516427270),(1641,38689205310397979553931286),(1642,8449514117048363720852),(1643,38689205310397981164560413),(1644,17614360255191490719705165482711916583),(1645,623990696688986379089479933980),(1646,725165861937528862),(1647,8892344075504718184593),(1649,138553096519884),(1650,9408884439714182586569),(1651,125906229469332),(1652,1148555360108077278),(1654,8892344063956893376623),(1655,138551887716423),(1656,123315119627687931564097602),(1657,9335137996365948010660),(1658,67798375982450341819159346552366448702),(1659,59847953106111429574983815),(1660,9408974490812183420956),(1661,1085473624411054233),(1662,1085491218207809693),(1663,16912424985),(1664,140204712960173),(1665,76473118411324069437014148),(1668,16912425013),(1669,16912908409),(1671,631425892784853724866494611604),(1672,9408852893622244491417),(1673,1148524019395608736),(1674,1148524019194282144),(1677,1535784103688347670),(1679,8892362075606959333524),(1680,139646433435673),(1682,12148039828),(1684,628931877306252135945948307477),(1685,83571004317720),(1686,9408708765239559315609),(1687,631425892784858228466323325090),(1688,1139534412930850969),(1690,139646433435701),(1692,16912425025),(1693,631425893485965107655808901268),(1695,74961665718644490443587617),(1696,911162558709700141009657667629),(1697,77078356052838589461323934),(1698,8301940149613669589140),(1699,1008905282778824725),(1702,9335137994714465509540),(1703,229260187877474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6458282131a99 0x1b0435c82648a03 0x15bc4ab860b0c0e 0x834109895514fa) (w 0x2d7a2b7c8cf03fe 0x1a3c16a8bb11066 0x1f7c467856f05ca 0x12443d387ad155e)) (q (w 0x1bac366895d0a02 0x295c1e48933083e 0x1e6401c80710246 0x40407d8103110e) (w 0x7444b0832701be 0x129c05b89531152 0x141c0c28019177a 0x283205bc08b0a22))) (q (q (w 0x1fb41c38327856e 0x2a8448c88a5083f 0x141c28880b7118e 0x2de0c28bbd0116) (w 0x298c44289ef1999 0x1c7435084eb101a 0x15be0ec84a70dda 0x261c10f8071159d)) (q (w 0x1dc43a382fb0faa 0x265c16682d7133a 0xb9c09e87bd0422 0x33341a882eb19ce) (w 0x2f6c513893b0236 0x1af60f281a30ade 0x265c05081530159 0x2e2c53a81950322)))) (q (q (q (w 0x13b42738749148a 0x1ef43da899d09c6 0x33341a8813d082a 0x268401c893b0236) (w 0x2f6c51388450faa 0x37c07d81030ade 0x68c0f281e10d7a 0x645de808b094e)) (q (w 0x1b1a056c0b7030a 0x1c1c5968ccf0c16 0xaf444d456f8746 0x203408589fd18ee) (w 0x1a843d784e309d6 0x1a7429686ed0e3a 0xdf235ec08b094e 0x2682125c2eb0496))) (q (q (w 0x283412546cd8e6e 0x7dc0858ae3028e 0x2b22125c2eb041a 0x92c3d786f994da) (w 0xbac0fb86cd161a 0x2b435e808b0d92 0x92e5de8185016e 0x1a8c4ce856f132d)) (q (w 0x124424b84c70fba 0x27bc597814f1162 0x138c27684e7148a 0x2054085811b022e) (w 0x1ebc0c0880f101a 0x64253869d0d42 0x24ec0388039111e 0x15be35e88db0faa))))) (q (q (q (q (w 0x15bc3758a6d1339 0x15be35e808b1342 0x264c14281171291 0x139c038814f0982) (w 0x42c00c889b0f3a 0x1b363a08b0c8d7b 0x27bc24886bd092d 0x604407880d148a)) (q (w 0x1be425386a10f5e 0x22c364856f0d9a 0x37c08080fb0206 0x6145de80ad0496) (w 0x46c23840ad816e 0x1c743d784eb0216 0x92e34e89530dda 0x291436184e316f9))) (q (q (w 0x333409e87b512ba 0x14b40e888a90236 0xb9c499868f0496 0x13ac38e413d894e) (w 0x46c49944718dda 0x2c0c280456f8f5e 0x4f404545018732 0x27bc6668932827b)) (q (w 0x25742808b8b0f4e 0x28a4253856f0dd6 0x4ec443847112a6 0x4f408081430282) (w 0x6145de808b12c2 0x24ca09dc0ad016e 0x29145c5413d8496 0x22a4666824b8f6a)))) (q (q (q (w 0xb4c58281a71266 0x28244b084a719ce 0x2dc056813d0276 0xb4e0458bbd030a) (w 0x124424b83c906f1 0x42c52289ef14ae 0x1a843d7880f101a 0x19ac6354379894e)) (q (w 0x177429482551066 0x25441da89570462 0x140451a83af1082 0x1c41bc86eb12ba) (w 0x3ec081879912c2 0x4f429682d301be 0x22c05688cf0276 0x2b605b8185177a))) (q (q (w 0x2a840ec84711105 0x46c48b413b9232 0x231c3d7841f114a 0x61405b813b1232) (w 0x4f6056808b177a 0x4f43758a6d1255 0x2dc056813b1232 0x2b60458bbd030a)) (q (w 0x8aa05bc39f16a9 0x3ac386413b8eaa 0xef4056413d81c2 0x24ec5048938830b) (w 0x29145c5894885a7 0xde625386a1101e 0x24ec45381d105a5 0x1bbc244837888e3)))))) (q (q (q (q (q (w 0x2c92280c08b015a 0x201c1e586cf195a 0x3dc06580cf093a 0x1c8439484730e4a) (w 0xf241cd839d0eb2 0x2054597880d13de 0x645de850f0a1a 0x122c01181850256)) (q (w 0x1a844078a450a02 0x129c04580ad0dde 0x1444283817905a6 0x8e5de81850116) (w 0x2c9406c84611075 0x42c01d83db114e 0xf240ce8285093a 0x205c3ca880d13de))) (q (q (w 0x2ef4287850d0a22 0x140424581850032 0x1bbc350880f148a 0x394253808b015a) (w 0x144428384710046 0x8e5de81850116 0x175c0a38c07127d 0x2fa43df857b00f6)) (q (w 0x7440d3821300da 0xf2449d88a71646 0x8c24884710732 0x20344f7880f148a) (w 0x129c05686ef0d42 0x61404585110a0e 0x175c1294023977a 0xd1c11440cf8462)))) (q (q (q (w 0x18a433e859113e6 0x33c49f83b511a6 0xe40388d4d128a 0x2c8c4a487bf0426) (w 0x27f4557801f0792 0xe6408180fb101a 0x203c52280df0922 0x3de25386ef0d42)) (q (w 0x32f2238c08713fd 0x1efc0e880870982 0x3dc49d88a71272 0x124420587590ea6) (w 0x37c07d81030302 0x1a844078a450046 0x141c25380ad0dde 0x22c287850d0a22))) (q (q (w 0xc240c28019177a 0xe7c1bc4023815a 0x125c022838d0006 0x20344f787af0196) (w 0x22c25386ef0d42 0x61605680230256 0x122c39583dd1471 0xd2435880b7033a)) (q (w 0x203c5228185170a 0xe3440b879513fa 0x1ebc0658497008a 0x1a8440689ef0962) (w 0x4ac04584a70dde 0x21ea0c2c0ad0046 0x47c22f8b8514e6 0x68c00d802115b2))))) (q (q (q (q (w 0x1cac2448731029a 0xd5400684c714b6 0x32c0c2852d18aa 0x27f440789ed0d3a) (w 0xe3408588170f9e 0x8c3d78497008a 0x12c41e48bbd0256 0x1bbc350880d13de)) (q (w 0x61604584a7015a 0x51c0d3807b0f7d 0xc06488a703a2 0x28e2001c12b0216) (w 0xc1a48115054e 0xe022838d1276 0xc2968d3f146d 0x1244205839f0796))) (q (q (w 0x291434e81850302 0x205c3e789fd101e 0x1a8440689ef092e 0x8c3d7810b094e) (w 0x2ef404580ad0dde 0x22143e0874e8007 0x20344f784b101ee 0x12440c0840b0202)) (q (w 0x1a844078a4501be 0xe34253808b0dde 0x1a8440689ef092e 0x3de04586ef094e) (w 0xa0c2cc551109 0x2ef4056802301ee 0x24ec20289388007 0xc0858bbd01ef)))) (q (q (q (w 0x2b437780230f5e 0x15ac3ad42a78116 0x1cb408f8b850cfa 0x12240d18021192a) (w 0x31541aa8a5b0e56 0x1a7406582a70a5a 0x205c3e7880f13da 0x1141c6810b13fa)) (q (w 0x1a8440689ef092e 0x1bbc01187af094e 0x2ef4095808b015a 0x3de08580f6854f) (w 0xf7c232826b06f5 0x9ae2ae86d90c66 0xd1c368822917f1 0xd1c664826a868f))) (q (q (w 0x4068855d0d06 0x139420589ed023e 0xd24135875a8003 0x1d443c28001113e) (w 0x28dc64a84250e5a 0x14b42728a5b0346 0x604248840b01ee 0x1e0400f869d054e)) (q (w 0x203c4f68a451032 0x312c40b87cf155e 0x1141c6810b13fa 0x1a8440689ef092e) (w 0x1bbc01187af094e 0x2ef4095808b015a 0x12bc49c40018006 0x34649d88a703a2))))))) (q (q (q (q (q (q (w 0xf9c4e38ca71311 0x212a07bc14f0982 0x3dc0f188431082 0xa8449d887b075e) (w 0x33241ef833b06f6 0x6a438687850746 0x1b6451c8cf5085e 0xd2408a86af0d62)) (q (w 0x20643c080d1170a 0xe3408589fd1896 0x20344f78497008a 0x1bbc3d784a70d42) (w 0x61420584e30116 0x37c08081810922 0x203c52280030002 0x8c5de88170f9e))) (q (q (w 0x22c05686ef0d42 0xe3c0f84001894e 0x41a980ac8007 0x29142ae840e8003) (w 0x1ac4277402393da 0x2068c3b9174a 0xc2448b80ad0612 0x107c4994001815a)) (q (w 0x3de0e8841e815b 0x37c0798179028d 0x47e2358554822b 0x2b20c2c3150001) (w 0x24ec0c281d11196 0x22c2888507114e 0x7c0448001162a 0xed40348496815b)))) (q (q (q (w 0x223c18a8aa283c7 0x1084324809883e3 0x1ec0408c61030e 0x22140ed84e3028e) (w 0x291424880df01e6 0x1a843d7880f0216 0x25240568001094e 0x61e0f28a6c8133)) (q (w 0x1bbc3758933128a 0x296a04cc08b0132 0x65c06f893303b2 0x29144f787cf0922) (w 0x203c40688170216 0x13ac35087af110a 0x4ac04c893b0dda 0x404584a70d3a))) (q (q (w 0x2660008b15015a 0x329c2f486150ed5 0x263c67d888c832f 0x1c43cb42a192a2) (w 0x27f40f282bc854f 0x1a840c2880d1266 0x138c056808b094e 0x65c4a243479292)) (q (w 0x1d843df43538dd6 0x221406481d9004e 0x13942758497050a 0x24cc49d84c713de) (w 0x6141a3880d0216 0x2c8c1a986a10f5e 0x22c253869d0792 0xe2c1cc84e3015a))))) (q (q (q (q (w 0x2cb2013c9490132 0x139c63d82290ea2 0x3446648c790aba 0x17bc49f893d0772) (w 0xebc02283f10bc6 0x27bc55789fd092e 0x1bac35087af101a 0x14b42608b03128a)) (q (w 0x2b4045801f094e 0x264205838b0732 0x3460138939010e 0x6164998cfb1289) (w 0x8c421184df0a51 0x24fc3c285e30ca6 0x31b2114c3af1272 0x332463c800d0506))) (q (q (w 0x61432a82290772 0x296c07f80f90f7e 0x11418a893303b2 0x27bc55789fd092e) (w 0x1ebc442880d0216 0x1bb427284eb0d42 0x1a7401380d11276 0x22c364801f094e)) (q (w 0x102c1c580ad0002 0x9e0008b150132 0x33d433f818d09a9 0xe6c2588a71016e) (w 0x7b44fe80e70916 0x123c4f78497008a 0x7c452d4099894e 0x1c7408580df01e6)))) (q (q (q (w 0x434e87af0302 0x3440ed814881a3 0x1143f780991272 0x29144f78885092e) (w 0x203408580df01e6 0x1a843d78181101e 0x217c00c80ad0116 0x129c00080270636)) (q (w 0x25140c3893a804f 0x1bbc37586ed1266 0x22c18d885f004e 0x9e00f80890002) (w 0xe7405b870d0005 0xc0c0134003873e 0x2c344e240018002 0xd144cd895903aa))) (q (q (w 0x1b4c36a88b70a0e 0x20344f789fd150e 0x17f430088e70d42 0x22e187886e804f) (w 0x27144cd8b0d03ca 0x9c37786ed12b2 0x448588e7094e 0x44938941003e)) (q (w 0x2664a08000804f 0x262056c1011a89 0x165404540d18612 0x242c4e280d112b2) (w 0x9c4e48927003e 0x22e27e80990002 0x3134271896d001d 0xc3c43780d112b2)))))) (q (q (q (q (q (w 0x9c4e480990116 0x7c000890b124e 0x3c1818940801f 0x290453040018002) (w 0x178420d400f8f86 0x17dc25f86aa803f 0x22640748874804f 0x284452087c28117)) (q (w 0x2661e489251116 0x1262068c4bf1435 0x2cc433241498bda 0x63628488ba8303) (w 0x7c644e80e910f1 0x8a64d78bfd0ad5 0xa0e44780e910d1 0x1f3c24d80a7092d))) (q (q (w 0x13ac61140a795ea 0x834172428598aa 0x18bc316840c862b 0x12421a3c67d0d62) (w 0x20ac63c4353816e 0xd563dc8af50fd2 0xde624e8b8d0a7d 0x12321a9ca4506a5)) (q (w 0x1e4c43e438b898a 0xe7e50e8b80871f 0x24921e5c5e11601 0xf765d286d315a6) (w 0x2a42107c20f1685 0x2a621f3c1210246 0xb9417381ff01be 0x2794540815c87e3)))) (q (q (q (w 0x106e31d859c82bb 0x31ca210c05d07b1 0x1a642f180950c8a 0xac412b4425845e) (w 0x14240d98ac688cb 0x1236116825488e7 0x46c23944b18562 0x74422283e688e7)) (q (w 0x26442968875142e 0x2134160837c89ab 0xc1c43a450188c6 0x15be4e98d310aab) (w 0x2a4c40f45918002 0x175e66f851b0a2e 0x1694172820d0c11 0x8aa2d2c68f0d72))) (q (q (w 0x19f417d86d50c5e 0x1b1430585670d02 0x2cb41a287510b4a 0x109c1d789b70a26) (w 0x5dc24e849b0f86 0x27bc4fe8b3f0fbe 0x1ec43d387ad0ee2 0x62411c839d0922)) (q (w 0x135423841898002 0x62426ac9910457 0x213443a85d7139a 0x13b427381b9036a) (w 0x68c2c8889902de 0x138c000899f13a6 0x144e28d881e836b 0x47a2b7c56f133d))))) (q (q (q (q (w 0x1adc30c881f0a36 0x74408fc6c30d8e 0x5dc0ce84908b23 0x1df44f78437148a) (w 0x6761a2837b0ef6 0x2ec53b828902d9 0x1eb438f8437165e 0x5d424887b10f4e)) (q (w 0x6740b9833b066a 0x139c27684610552 0xbac10883e68177 0x6220bac0d902e7) (w 0x2ec426817501be 0x139c2768991073a 0x28644ea89cd1132 0x44cf84e30b22))) (q (q (w 0x6241e4822a8313 0x1554000899f0256 0x44e981b50ade 0x6761578a8c8313) (w 0x151423a809b06cd 0x2940ce80c5017e 0x286407d81031522 0x23bc04080d91416)) (q (w 0x274a04dc1d11a62 0x275205fc1d1023e 0x2fc4e68a190176 0xe7404d884d0372) (w 0x34c423888991322 0x624085811310ea 0x274c4a3801909c6 0x2ee000899f06de)))) (q (q (q (w 0x19e429482d50491 0x177431c8ac50fea 0x12743e183af136e 0x264458887a713de) (w 0x207c28d846b035a 0x7442c884f109ea 0xf9c0818174823f 0x18bc61d41898136)) (q (w 0x199c19d83350a1a 0x2cbc1bd849b02da 0x1eb43c089ef086e 0x2c4423087b10f4e) (w 0x13520cec2a90372 0xd140ce41ad8256 0x22644ea884d033b 0x646988a190312))) (q (q (w 0x27340d6836f128e 0x27520c4c001023e 0x199c305819d14ba 0x1eb459782a908c2) (w 0x5d20cec0011622 0x20423680ab005e 0x226440f819d109a 0x62427b84f109ea)) (q (w 0x251c00c811f139a 0x2ae00081ad03a2 0x3ec08180af1521 0x207c28d83370313) (w 0x34c405f84f109ea 0x1b120cec9d303a2 0x182c1d789b70b4a 0x5b433383d50c52)))))))) (q (q (q (q (q (q (q (w 0x21341a282a908c2 0x251c50c809b13aa 0x26e4e681ad06de 0x51c426805d17c9) (w 0x207c28d818901b2 0x273404d84f109ea 0x2ac0858d31033a 0x27f459f87df165e)) (q (w 0xe7458887a70f5a 0x267c4e981d1035a 0x251c2aa80bb0002 0x27941f3409b8002) (w 0x17d41bc40ab8e86 0x1c44c889ef0f92 0x2a444fa87a7148a 0x40c2ac89b7091e))) (q (q (w 0x34ec67480df01f6 0x1ad427e88ef1432 0x13ac563850713aa 0x2ee29680ab1132) (w 0x5b6588845d1535 0x112c13282b90189 0x68429f836306c2 0xf9c52280a50f92)) (q (w 0x3ec081848f1522 0x32fc426817501be 0x1ad447786c50c16 0x27340b68991010e) (w 0x21346298cbe82eb 0x273435a8175039a 0x5ce0b98a5a82eb 0x118c42680a5005d)))) (q (q (q (w 0x29143e4853f0896 0x3ec081848f1522 0xbe296817301be 0xbac533820d02b5) (w 0x123c33280df0c4e 0x1f243e68a45165e 0x213423182a90a7e 0x21c0ba802f039a)) (q (w 0x2ec4e6816d1322 0x13f428389d50d6a 0x13ac2b288ef158e 0x14b40558899037a) (w 0x1c454840a58002 0x56e28f881e8177 0x29144f6840f19e9 0x3c43e4867d0e1a))) (q (q (w 0x141c3c18a2b0dae 0xd141428c55145a 0x2eea0d0c1bd09d6 0x26dc0ff848f0aba) (w 0x343c6748c1501be 0x13ec305851f191a 0x317c2ba8a1914ba 0x1ad4275836f11de)) (q (w 0x45c08e81a113aa 0x14b40558899014a 0x13f40ba41b58002 0x123c52287c90a72) (w 0x21c0b9802f01be 0x6f44e6816d1322 0x14b4055889909d6 0xebc02d402f8002))))) (q (q (q (q (w 0xb5c52882651522 0x2aac106821105aa 0x37c38382eb05ce 0x2914387848f0746) (w 0x32fc29f860d0f92 0xbc0e6884d08c6 0x27340b68991010e 0x4740d089d5036a)) (q (w 0x6f4052810b022e 0x23bc055889909d6 0x26c2aa852d0002 0x44e989470032) (w 0x27543578b60805f 0x1c3a04dca190d86 0x1d1c3da89910576 0x1872052c0010936))) (q (q (w 0x37c2ac89b71606 0x14444ea8d0f12e2 0x22640d480a509fa 0x138c27b84f109ea) (w 0x159400088ef0136 0x42aa865506de 0x55204dc3430236 0x64436c82a3086a)) (q (w 0x1d24415837b032a 0x126c3de8af50f02 0x2c42052c1a90a22 0xcec05241559a36) (w 0x18bc2078a7709de 0x1b6433e84d10c5a 0x27b44158b85069a 0x126c3da8af5148a)))) (q (q (q (w 0x138c50c89d50a22 0xd1a052c00113a6 0x2e141a686d903fe 0x37c4f6882b05d6) (w 0x126c5e187b515ea 0x97c1b241758a22 0x13d440f86210a32 0x286452e8bd709e2)) (q (w 0x64052817513aa 0x46c1b789d30aca 0x267c4a388bb0686 0x267c04d8001139a) (w 0x251c01788bb13a6 0x2e3c135409b8002 0xa240ac8635019a 0x28644ea8c29069a))) (q (q (w 0x1fdc0d983430caa 0x75c04940a58eb2 0x118c42685550202 0x3439f80a5139a) (w 0x6540c882950856 0x27b43e3882b1132 0x13943c08749148a 0x2bd427184eb09d2)) (q (w 0x2b1c3de87b513de 0x26c28481b30936 0xbc45d811b0686 0x44e989470032) (w 0x20ac6188b36805f 0x126c3a38af51322 0xb0c4ea83510a22 0x77c44c81a314fe)))))) (q (q (q (q (q (w 0x26e08d88ef161a 0xd4428885230dad 0x1b0c50c86af13aa 0xd741f640a58236) (w 0x2a2c60483af0ab2 0x27bc4ea8991093a 0x1e9c288805d00ca 0x150c2478bc30e6a)) (q (w 0x2f5c05284e30a9a 0x46c43a884d0136 0x28840f281e70116 0x267c58681a303be) (w 0x26e4af856511de 0x2bd4644882b15f5 0xcfc0d1849b158e 0x27541bf8a6d0a0e))) (q (q (w 0x24a052ca7f0586 0x32049c10103b2 0x18b431782fb0276 0x33636c8b451992) (w 0x14f416081bf1099 0x33419f850106fa 0x57407e8a910072 0x279447782390392)) (q (w 0xbea09dc4eb1132 0x2d1406681950082 0x4ec45d8351035e 0x1f1c415809310ea) (w 0x27bc57a87710e92 0x2754283849b0f7a 0x138c2758a191132 0x10605289cd0472)))) (q (q (q (w 0x1c402880c51099 0x4a422584630a96 0x5cc52d853505aa 0x37c0d187c705ce) (w 0x126c5e18ac713de 0x2752049c52d11de 0x24c27e85070b2a 0x22ea049c0a5139a)) (q (w 0x22c0d181af02ba 0x23bc5e18ac701be 0x2f5c51e40c590ea 0x14244ea88bb0d6a) (w 0x24c06284fd0a0e 0x257c2b280a50082 0x107a020c9d30136 0x22ec43a8093839e))) (q (q (w 0x257c020811b0226 0x23bc4a38019005e 0x1ec548402f8002 0x1a8a04dc1a7028e) (w 0x2794477823911aa 0x29610982eb01fa 0x13dc172868f0d85 0x56667389ac8277)) (q (w 0x20ac5ee415d8002 0x1ee457a89cd0fd2 0x6b43e183b5017e 0xe646a689cc82e7) (w 0x291441584911992 0x144424d87b515ea 0x33c4db81731176 0x37c0818a9100e2))))) (q (q (q (q (w 0x274c10984e302ba 0xd1400089ad00da 0x18542f4857882bb 0x6b43e189b682e7) (w 0x1c445d89ef019e 0x123c54885110f4e 0x56406f81031786 0x26b4036821302ba)) (q (w 0x17bc1f941598002 0x264450a84670782 0x13c427a89f5103e 0x33c4db8a1909c6) (w 0x37c0818a9100e2 0x251c0ac89d519ce 0x1b429689d30426 0x2fd20acc001135a))) (q (q (w 0x5644af84e10a96 0x56600089ad11de 0x187c014829104c9 0x1a3c16b86c1020e) (w 0x152c17582e506fe 0x5642aa895f09c2 0x84c47789470276 0xa600089d3135a)) (q (w 0xcb4270861f04c9 0xebc1da805b1322 0x27bc067849d136e 0x2a441f387a700e2) (w 0x23bc06f8103091e 0x22ec673806d0426 0x27dc44c84eb19a6 0x42aa41078426)))) (q (q (q (w 0x93c037884c8277 0x2644548822d097a 0x187c05289e504ca 0x13ac3e386c51132) (w 0x126c06289ef09c6 0x1384477854b10ea 0x84c17282d70d1e 0x275461f88ba80df)) (q (w 0x1bc27e85070a12 0x41c09d895f182a 0x84c4a38029133e 0xa600089d3135a) (w 0x1504037c189103d 0x1a3c36184f109ea 0x2a440388a0b05ca 0x1b40e8809b0206))) (q (q (w 0x2d3a04dc21313ee 0x182c3e4857d148a 0x27342318cbf0a7e 0x2fa406c8173109a) (w 0x27dc44c81bd09d6 0x2d0c13240a58426 0x163c2ad84e1018b 0x142c129821f045a)) (q (w 0x14e429f89b7092a 0x1c455787c9019e 0x123c54887a7148a 0x6f405280df0206) (w 0x267c275806d11de 0x27dc44c810b0136 0xeaa052c0010426 0x1b142be8107882e))))))) (q (q (q (q (q (q (w 0x1a3c5a1861f0bde 0x25f417281270206 0x257c270854b05d6 0x44c45d8875014a) (w 0x84c4e980290236 0x23bc4a3802f135a 0x17d454240298002 0x3322017c0871082)) (q (w 0xca2052c55d05b2 0x182c60841278bc6 0x26dc28880a505ca 0x28644ea40a5824e) (w 0x22ec2718487014a 0x40c548802f139a 0x267c0d682eb01f6 0x12a443a80870946))) (q (q (w 0x29600084a51322 0xe841d184310efd 0x65424986b1093e 0x291434184dd0e06) (w 0x209c41582cd0e92 0x3324172882d104a 0x157401c81a90a22 0x350a093c127136e)) (q (w 0x286417284f51046 0x29406f812713aa 0x40c548802f139a 0xdbc1a182eb01f6) (w 0x2b444c80870032 0x6b445d811b1322 0x21d425284a3133e 0x44e989470952)))) (q (q (q (w 0x2b60f28b0c814b 0xeb421f83fb0a55 0x2c0c42084770aa2 0x49c27a83ac824f) (w 0xfe464541279606 0x178c14d864b087a 0x15c0288411049a 0xb54094826500aa)) (q (w 0x21c477840505ce 0x1463648211041a 0x209435782ef0d05 0x157411e8cc90d86) (w 0x178c1e188c88253 0x1a0c1ca8bfa8277 0x4a441284f105de 0x1a6c2ae823d1992))) (q (q (w 0x2a4409d89b70806 0x273402880fb05c6 0x1b242888369024e 0x257c4a38343010e) (w 0x159445d88ef015a 0x15d41d641298422 0x13d431041599606 0x27540ac8a1914ba)) (q (w 0x29410682110252 0x257c4c884a10aca 0x6b447789d3015a 0x21d425284a3133e) (w 0xb2a052c0010952 0xbc4be8a691686 0x95c081828b1522 0x1b42f782eb04a6))))) (q (q (q (q (w 0x2b405289ad0426 0x267c4c8808713a6 0x12a425184a510ea 0xa600088ef0052) (w 0x312017c3e70135 0x95c14584e112fa 0x21c2f7809b84a6 0x45c05b40a58426)) (q (w 0x99446a808c818b 0x2d0c16b80350722 0xbac4be82e50af6 0x84c477823909c2) (w 0x4843df408d8bde 0x4a62f989448243 0x1c40aec1231415 0x6862f986ac82eb))) (q (q (w 0x27bc543815d1179 0x12443ce87a700e2 0x57606f80fb0206 0x12440bb871b0ee9) (w 0x291457a88291622 0x21f43f287eb0fd2 0x6d61a283b50c52 0x275c0ae8acd05d1)) (q (w 0x130c51d856517fa 0x73650687ec8373 0x8ae0e881a717a9 0x202c116c3cb1371) (w 0x5741158ae30493 0x8444c98bfd13ae 0x28ec4a481b903fe 0x5762b280290986)))) (q (q (q (w 0x324a0dcc5f308c9 0x1c32115c5e10c8a 0x9364ee83f717fe 0x93e03d80710f39) (w 0x1d8c0f1801b1711 0x27dc0ff822d1016 0x2ff44c980190a0e 0x9ae0b489a10aca)) (q (w 0x15ac3e180211711 0x29144f689ef0922 0xed41ea878f0f1a 0xb545e640218aba) (w 0xebc61b428984ca 0x8bc2ad8b170452 0x7fc10682890456 0x844dc85e105d6))) (q (q (w 0x1a5424189cf08ba 0x5a4080826b13ae 0x2ff44c988f30032 0x26e2114c9a10aca) (w 0x30cc4ed80ef1602 0x8ae275850715ca 0x258442781d31179 0x5b40de81bb0356)) (q (w 0x275c34a8483139e 0x29144f787c90456 0x226c2758b110f4e 0x23cc4c989a10452) (w 0x576014815d1292 0x305a114c1a71165 0x15e2115c2130bda 0x17b4451426b8662)))))) (q (q (q (q (q (w 0xa6e24c89d68523 0xa444d084eb157a 0x1e7406789b9076a 0x226c11580df0206) (w 0x84c036824f13ee 0x5744c989af0bda 0xeb41fa415d8052 0x232402c82368457)) (q (w 0x38c12982e90516 0x1a2c26280870bee 0x8aa071c15f0d2e 0x8ae20883f90872) (w 0x574145c5f716ed 0x6f4517415d8052 0x24fc49d8933128a 0x6d2151c939110a))) (q (q (w 0x26644a9899d073a 0x5b20dac987111e 0x255c0b6c4eb037a 0x32ba157c9b51126) (w 0x15ac2b3890d10fa 0x8c59f87e9183a 0x1ed43dc8a4513da 0xabc2ae83b513b6)) (q (w 0x332215cc507073a 0x6f41a28a2d0f06 0x25444c7898b09d6 0x6d428382b9111a) (w 0x25120dac0190546 0x221449d893302da 0xe3c24842a39272 0x24fc5918945076a)))) (q (q (q (w 0x5d445a42b99272 0x17450542bb8f8a 0x21f41ec810b1172 0xb2e1ce83b50f86) (w 0xb2c3cb8175115d 0x5d615c8a870576 0x24dc2ae83b51819 0x5d43b2899513a2)) (q (w 0x27bc5578b3f0fbe 0x138c24787a70f5a 0x2edc34286970d86 0x5d62618a3b0342) (w 0x50c16a854b070d 0xaee354874105ca 0xffc1cb84df0b35 0x95c12982310726))) (q (q (w 0x17843558145154e 0x27dc24182bb036a 0x3054364810301f6 0xabe157899885b3) (w 0x13f432c8adb13a1 0x159c24b83d50c4e 0xabc2ae83b514fa 0x27bc5578b3f0fbe)) (q (w 0xe7424887a70f5a 0x22bc20080ae855f 0x14e427e850916da 0x123c0a18a450f92) (w 0x13ac0de8ab70d6a 0x25444c389950f2e 0x2be06f82af111a 0x2bc157c5e10d4d))))) (q (q (q (q (w 0x3ec4fb84830576 0x5d416c8c150206 0xbac06f80fb0206 0xf5427f80c4815f) (w 0xed44ed89dd0f86 0x2f5c5db40c582ee 0x269216cc4c30342 0x312171c65b0652)) (q (w 0x1f1c3e589ef15ae 0x255422e81bd0a7e 0x13ac24182bb1356 0x27dc44882d9132e) (w 0x40c3c4807105c6 0x24f41758c1501f6 0x2be00c80af1312 0xed42b58b391669))) (q (q (w 0xa3c0b042d98aba 0x8bc348859d003e 0x24fa00fc289179a 0x251422e82d9055e) (w 0x2edc49c8b231276 0x2a5c5c542d98906 0xca61ce82ef866e 0x2c44213801b17c1)) (q (w 0x1e5454f849707b2 0x4743ec87e113de 0x1d8c405856b022e 0x6e1ce855d076a) (w 0x1032196c32902b9 0x137435986b113ba 0x2094413868313da 0x2f3436c827d059a)))) (q (q (q (w 0x141c31483450512 0x7fc0fb8019036a 0x29720dac55d041a 0x265419ac8ab0c42) (w 0x83416c8951036a 0x2edc4c380af03fe 0x6d64c58483131e 0x73c4468cd7115d)) (q (w 0x2d9c39b84e303b2 0x2edc1968987036a 0x2bc0fb81ff05b2 0x7a0dac02902ba) (w 0x7e2f0820d03ee 0x3154196ca471621 0x225c4ae833789d6 0x1f43fe8d408677))) (q (q (w 0x30ca1a3c7d913da 0xde65888365948e 0x299c01482af0369 0x26d42758c32836b) (w 0xabc4dd88931332 0x1d8c2488a450f92 0x22ba157c483073a 0xa1466b8951039a)) (q (w 0x2654446898709d6 0xb6419a82af039b 0x1fb2157c1750906 0x255c36b88b5067e) (w 0xa1428389fd19ae 0x266433e87a709d6 0x124449f87651126 0x1a5c1ce87631532))))))))) (q (q (q (q (q (q (q (w 0xb640e6893885b3 0x3ec0ba82af0d2a 0x7dc0da80df0202 0x2bc108820d03fe) (w 0x8a20bac02902ba 0x24451783510346 0xb5c4d289b10f12 0x8345e6801f066a)) (q (w 0x2edc4cb89890422 0x30ca0dac4831356 0xcd44d841cd8ece 0x1a9a114c9ab039a) (w 0x13ac11483b50cb6 0x4040da42298906 0x2edc4cb82291122 0x2f5a0dac989041a))) (q (q (w 0xabe26182298342 0x6ec45989a912a9 0x13ac5288cd7037a 0x224415789970a0e) (w 0x26941da8a670202 0x6d434a86971362 0x7dc0ba8989127a 0x2be0ae8029015e)) (q (w 0x26e1098aa70135 0x340a0bacaeb0755 0x26c03d8071072e 0x2bc2f6821300da) (w 0xa4145815d0052 0x57603d82a6815f 0xa9e2508a1b0971 0x2edc35685ed17ad)))) (q (q (q (w 0x286c16cc9870342 0x128425184a5054e 0x21da057c029015e 0x21f43f58af5043a) (w 0x26e4677837b939e 0x87443e887286fb 0x12443d389ef155e 0x25221c7c39d076a)) (q (w 0xa435385f306fa 0x94a1bec9af015e 0xf2c1be43fb843e 0x194424437d8052) (w 0x44c0d181e70272 0xffe471886d1a2a 0xed410e8a031449 0x1e9c39c89ef07fe))) (q (q (w 0xbac06f84910f62 0x1f0a201c52d06de 0x44c2ae83b51826 0xe7443b89b9139e) (w 0x103e4a489930906 0x26bc20785e10535 0xdf6057802906fa 0x29f41ea8627163d)) (q (w 0xed410e440f876a 0x27bc4a488771372 0x1a5c1ce84910f4e 0x1a2c17480df1326) (w 0x26bc014837d015e 0x105e00d886c86fb 0x252443b81130491 0xdf40ff80af0052))))) (q (q (q (q (w 0x163417b86d48493 0x1f6455789fd100e 0x6962ae8629034a 0x9264d782491325) (w 0x1a1455d89e30261 0xed442f839d0906 0xbba098c3cb127e 0x2cfc60042f781be)) (q (w 0x12443d387ad155e 0x4c44a282f70186 0xf2c49f855d076a 0x17843d24131873a) (w 0x4cc15c437d927e 0xdf42c08a2f03c6 0x252c28381a1128a 0x4c4264893b156e))) (q (q (w 0x1b32099c39d10be 0x22d4183895703aa 0x109e3d389ef150e 0x26ec1ff830712ad) (w 0x12443d88739084e 0xf2c1ce886d05ee 0x109e1ce82f687ff 0x196438487f10c21)) (q (w 0xf5408b801d0812 0x5dc3e18a7d07b2 0x9b44f78aaf167e 0x124406187a70f5a) (w 0x15741ce801b084e 0xa405783ff076a 0x3044174426d8032 0x12442b380df0c16)))) (q (q (q (w 0x7fc2718a4513da 0x87440581550f6a 0x15741da826d0226 0xe74057802907fe) (w 0x59e34b816684db 0x13a407583b71769 0x307424883d5121a 0x1ee45228b3f1622)) (q (w 0x141c22e849b0f6a 0x21b44dd89b50226 0x821ffc39d1332 0x28bc0e6845d02de) (w 0x21a443c8873071e 0x26720b7c3b5073a 0x4f42148659001a 0x12442b383d514fa))) (q (q (w 0x29144f68b3f0fd2 0x3c3da87b9044e 0x5bc089821d02aa 0x59c1ff855d076a) (w 0x9b42648ab70342 0xa400c839d0266 0x2aea099c249015e 0x3a4446816f96b2)) (q (w 0x153436141cd81be 0x1a1418389510d9a 0x692136c1a10906 0x1b1c172860b03fe) (w 0x138c361868f0d5e 0x75445785111786 0x44c18389510d9a 0x263c0e683cb1316)))))) (q (q (q (q (q (w 0x153450c41a584da 0xc1c4a883ff8d9a 0x24e40d28995156e 0x183c133865e834b) (w 0x8941a58821081a 0x20ac2c68cc9173a 0x27b401187e9165e 0x1ed43dc8af50772)) (q (w 0x18a42ae849b1986 0x26544c7898b0a0e 0x261c55b81a102ce 0x219c08981a50992) (w 0xa400c81331272 0x2242099c249015e 0x5be06f80e902de 0x18a40d2c2f10da9))) (q (q (w 0x1abc24189ab14f6 0x2bd441586c30d0a 0x44c1e589a50f86 0x99c50c89b084cf) (w 0xf2c4d2894d09c6 0x19f4661426782de 0x141c31483b5189e 0x59c4d889ab134a)) (q (w 0x13244cb8ab70342 0x24f4435811304ce 0xa412481331312 0xd41984133815e) (w 0xba401ac57b0af2 0x1a9c124c6870d16 0x4cc133c5ed0426 0x89c5ec41338052)))) (q (q (q (w 0x34409942f18776 0x2bc43b43318052 0xfe41d689e88813 0x14a414784df191e) (w 0x1d411886530786 0x1f440828a78851f 0xfe642989e5051e 0x15ac35884890f05)) (q (w 0x332441289ed0d06 0x120c0ff82cd10e6 0x37c53382eb05ce 0x109e1a2855d0a0e) (w 0x4141e084690dd1 0x2aa453383ad12ca 0x27942fb8483152a 0x45c12643c190a6))) (q (q (w 0x124424d84e50746 0x291401184dd091e 0x21cc6648825104e 0xd1421382850782) (w 0xf2c436850710d6 0x138c0d18c24849b 0x2f5c36180df14da 0x2184353868514ce)) (q (w 0x9362fb8507049a 0x1024126849910f1 0x2bc00c885f10d2 0xcc401481330bee) (w 0xb541068264849b 0x1232204c2e705d6 0xb5c156879d00ea 0x226c17389e50812))))) (q (q (q (q (w 0xb5e06f80e91a4a 0x189410f8c871371 0x17dc1618acf0796 0xf5c2064427935e) (w 0x330c63c83b9043e 0xd3c1a5855d0c52 0x273c14780cd1372 0xe403a8ac1084e)) (q (w 0x226c4f28af90f3a 0xb5c5e184eb09ca 0x1fa441589af12c2 0x1ee457a877113da) (w 0x141c43887bd0f6a 0x252408983071342 0x17dc00c82390d92 0x93419880290266))) (q (q (w 0x6be0d78ac6819b 0x258c6948b0f117e 0x17dc066829a8697 0x24ea066c0290266) (w 0x5ac63c434f860e 0xa3c4a28709127e 0x1efc13e84830072 0x279457c840914ce)) (q (w 0x17dc00c823913c6 0xc1c06f8d250d92 0x141c053882b0fd6 0x29e07080eb069e) (w 0x279457c828f0fa9 0x1a5c241828e81c3 0xebc46940eb8bee 0x112c00683ef0eaa)))) (q (q (q (w 0x124429e84330732 0x27bc52287e90f8e 0x1f20b5c7b50f72 0x1e9c1048c450682) (w 0xe8c2488a990186 0x5ac2978add0eb2 0x7043ae850709d2 0x3ac49f8c250aba)) (q (w 0x2be43df803900ea 0x24f4142888513ca 0x1b242fb80190472 0xd3c18381c10a0e) (w 0x17dc24c8b29014e 0x7fc06f8b7a80fb 0x299c2ae86c10d86 0x1a9c4cc8685182a))) (q (q (w 0x1a9a053c9970796 0x5ae2fb80df14ce 0x29b427181a30e89 0x1a9c3428bd70d86) (w 0x17dc50042099266 0x9f45e0887084fb 0x141c0b582090226 0x4b4587416b8bee)) (q (w 0xd2c5e182c3041a 0x1a9c2718bd7182a 0x23dc4b1811312b6 0x1f4053816b1296) (w 0xcc412680cd0932 0xa409985f7015e 0x84c60a802680fb 0x18ac112858c804f))))))) (q (q (q (q (q (q (w 0x5ae042884e819b 0x1e72104cb4d10ed 0x1a8c4f28af900ea 0x13ac47989611136) (w 0x1a8c0df816a844b 0x141c4798961158e 0x8944a4829b0226 0x9c10488771342)) (q (w 0xa409985f7015e 0x84c529402780fa 0x84c13787d482d7 0x335441a83908413) (w 0x3f444242259a4a 0x1efa126c3070f7e 0x2be43eb427d84de 0xcc60db81bf1062))) (q (q (w 0x2b1c283826f0f3d 0x280413e81130662 0x214068816b0412 0x26c24c807500fe) (w 0x17dc03e8213004e 0x9e05780290266 0x21a4099c0d110cd 0x12a425184a50413)) (q (w 0xa4057802704df 0x222c03487c2804f 0xfea014c91f124a 0x1a6405800f03fe) (w 0x20da057cbe30915 0x6ba13ec8a506be 0x9c49741af8a12 0x138c3c9848a8683)))) (q (q (q (w 0x1b0c4918b2110fa 0x1a1449885ed1256 0x2edc51d86ad0342 0xf2c44589250986) (w 0x17cc495434b81a2 0x87c02e865904a6 0xa41ea856703fe 0x15744058099001e)) (q (w 0x449689231642 0x3e4458925123e 0x44c01481370921 0x217410e87b5148a) (w 0x19f40d241379116 0x281446286290b16 0x159408983990aee 0x1a9c4988687026e))) (q (q (w 0x20ac00785ed0292 0x2bd44f68b3f0fd2 0x44c10e87b50f72 0x2494445834b10ba) (w 0x245c068891f0796 0x4013892d0682 0x2cfc1e5800e826f 0x126c3da87b913da)) (q (w 0x24842838001125a 0x32007c027026e 0x291459f8b11121a 0x743da87b90e1a) (w 0x7600d89db03c6 0x69621b878d1219 0x47400e83cb1249 0x64283800f022e))))) (q (q (q (q (w 0x2484000892d122e 0x2c8448f8923026e 0x13ac1ab4253804e 0x117459a80210f1e) (w 0xf2c49589251116 0x94c49886950906 0x245c00c891f1642 0x4dc4908001125a)) (q (w 0x24b414580271246 0x86013885d0002 0x5cc2bb8215020d 0x281450383250d0e) (w 0x41e2f685651256 0x13942cb86271181 0xf54619888b09d2 0x27bc59f8b2f0f8e))) (q (q (w 0x1594000892d0f72 0x94e48f81a508ba 0x24b454783cb1115 0x162a1a7c9310002) (w 0x30d21ebc9251202 0xf5c2cb83590c4e 0x20ac1cc83dd0cfa 0x2bd412987e9165e)) (q (w 0x24c4283834f0f72 0x41c22e86550032 0x2ddc48f8001125a 0x217401085ed0932) (w 0x24841a08001125a 0x24c2010c027026e 0x24b4264800f156e 0x44c09581370002)))) (q (q (q (w 0x3e01389170042 0x20e20bec17d0915 0x7040df891903a6 0x32240d78ac7114a) (w 0x24b446384830d0a 0x94e08985070002 0x32241fb813d1785 0x21f45ce83b90776)) (q (w 0x249448086850046 0x94c49583cb0d4e 0x1ee457a87e91056 0x24c428388710f6a) (w 0x248c00785f70932 0x449683410032 0x8408981371242 0xa7a007c027122e))) (q (q (w 0x4f460742538caa 0x89c64485351786 0x24ac4808c79173a 0x20ac492868504a6) (w 0xf2c35387e90f8e 0x21c43dc89ef15ea 0x17b424c89310a0e 0x24840108113001e)) (q (w 0x24b400c8341026e 0x3e01389170002 0x3c25184a5073d 0x3e11c8001004e) (w 0x99440f8641166d 0x1ae435b86191066 0x2b1447786c30d8e 0x5da010c5f508ee)))))) (q (q (q (q (q (w 0x1a92013cb11143e 0x13dc0e541378d2a 0x1fa44158b908397 0x18c424b87b915ea) (w 0x682129c3b90a1e 0xd064a2829f8986 0x1bcc4a5434f9276 0xf5e51d893a873f)) (q (w 0x24ec49980ad1291 0xd3c1eb839f1196 0x3c000894710be 0xe7e0008946869f) (w 0xf5e557865714f9 0x24e409882671279 0xe7c49d894901a2 0x290a098c34f0256))) (q (q (w 0x409884a1094a 0xb0c4e641318472 0x1bd4094853a869f 0x43c5e141298dfa) (w 0x83442f8a0d114e 0x305427180df0286 0x29b44ad837f14ce 0x17cc16181a10906)) (q (w 0x128c3788507128a 0x252409489331196 0x2a2c0a184c887bb 0x252c2fb8ab71a2a) (w 0x4a449983dd0a76 0x4c4296839f1196 0x182c0574131801e 0x2abc1ce855d081e)))) (q (q (q (w 0x2c443d68b3f0f4e 0x79423b8a8887bb 0x47a1fdcb031082 0x126a08fc59109c6) (w 0x47c45d85110496 0x67427184ac881b 0x103408d88bb017e 0x67600089d3073a)) (q (w 0x5cc03d8071072d 0x84c03685e90136 0x13f467489b6872f 0x138c3a381550853) (w 0x22ec50c83430352 0x22641cb89ad023e 0x1ba08fc6b51576 0x147405f824709e2))) (q (q (w 0x47c08d88bb03a2 0x275435a85751576 0x274c1cb89ad033a 0x44c885550002) (w 0x842ac82ee833b 0x2c0c1cb8399135a 0x267c0ce85550002 0xe220cec00113a6)) (q (w 0x5640934247800e 0x2c0c1cb81ad048e 0x12a425288751322 0x274c4cf819d0942) (w 0x1a6456d419d8002 0xe2640f89b70c86 0x138c27884f502aa 0x26b428e84339432))))) (q (q (q (q (w 0x1d1c27e8432886b 0x10d445d83430352 0x267c35a8abb1132 0x13d403741a9935a) (w 0x147425b8a1909e2 0x6a408d88bb03a2 0x267c35a8abb06de 0x28645b889b680df)) (q (w 0x22ec03880cf0236 0x37c081802f1522 0x1bc109806d19ce 0x1882017c001133e) (w 0x350c52e82e5041a 0x13c427a881f0a32 0x26440d680a51432 0xdbc477802f00df))) (q (q (w 0x6744e686f313aa 0x155400089d3133e 0x1bc43a402f8002 0x275401784a9094a) (w 0xdbc0ce89cd0de6 0x44e9899f11de 0x13d4321881e805f 0x286435a86df09e2)) (q (w 0x14444db89d50d32 0x27bc24d87c309fa 0x12a403281390e66 0x1c627182b280df) (w 0x12a453f802113aa 0x2c340ef808b10ea 0x1dfa010c8ef015a 0x18402f81530142)))) (q (q (q (w 0x1d2409c8191032a 0x1ef427384ed0e72 0xd44288849b1786 0x17e08984a90032) (w 0xd7402e844107d9 0x156439a881f0dbe 0x13d42a685430dc6 0x1ad454584e309e2)) (q (w 0x2f5c02f89d51432 0x1bc4c8808d0042 0x44c44c808b109a 0x28840ef81e70952) (w 0x2b458688750346 0x3c4e9802f12be 0x44cf88ef0262 0x1862b08172805f))) (q (q (w 0x126a037c10105dd 0x1e9c4f781550852 0x14840ad40a19622 0x31629880c4819f) (w 0x33c53289b7003a 0x28408d81171176 0x1e9c3d689ef167e 0x641ce8b11004e)) (w 0x54e251800111de 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,567612091668746423928229493552451414016006),(2,995384038536683655),(3,10604437637),(5,119860593524869),(6,15053020599040051101762),(7,761178712884183092),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,67),(13,144297005627761392077937836949368775933976),(14,649855940775864581857919561033973741429198345164808142854),(15,5050929127631439938276886960119961),(16,344406966280476905670369808126827542339606),(17,15385052988466640126029),(19,3726656682438458531847),(20,4665449439261097551397625987776520),(21,1044931881915957381),(23,74960079298628309811462196),(24,68916889100670197430460564),(26,8560320698774136848533),(31,4685909879624235917343),(32,2765538797133985885521241467281076417150246934),(33,7261830578286269596025549368918039),(35,128450951049373550557331463),(36,1843241),(37,972865490711117959),(39,113263121064073),(40,1520415186689064428679636126422221036425023599162462036088),(41,869278299422359576),(45,59848285192545700758487175),(47,2576128479576001395408981136146449),(48,9335137995816191729828),(52,574455260362273479977685557270),(54,1031423831812808851),(55,626452369564706728138282565700),(56,8154032886112890044436),(59,1139546510713069736),(60,8560081976655388745861),(62,564555368043046983271384285236),(68,1376296),(69,1116978479696379925),(70,76473708707120682972291192),(71,98966516727829),(72,4685981958111477964862),(73,869287647687991449),(74,9408965504507206557855),(75,544746211462394819574118793270),(76,4665399900503324351488411147075606),(77,9335097462316812542088),(80,42374213582136208060268726453097013270),(81,1148550411634647238),(82,76473007604734096521314457),(83,42041886261162369011609532033233846360),(84,62870599741582824055120008),(85,614085966009929586025344213112),(86,76472859994752709825937561),(87,32644834507279763912720452),(89,1040457421158686884),(90,5801001907481576369783034735730710),(91,262470492037462823644113813510),(92,9335047906772287815708),(93,74959636504734939191738488),(95,74962293160181409944641656),(96,1878068121399910453),(97,32644834507279763644121108),(98,3813873900850088453439088890057062081003798583),(99,139105000005805),(102,108203030288100962167349295),(103,9408956492908697215096),(104,136904298799273),(105,130868175467782954218061843),(106,972865490711109768),(107,1148557009375502556),(108,6235715653377287422097),(109,1139532208941039644),(112,345766766337638051617349864107177690767456),(113,75264044891631319927521433),(117,628948804112666883595994980484),(119,1121524411662204999),(123,8301904120816986218649),(130,6678405983748827086872),(131,626472923960183034416919871540),(138,46246947236024008235532309),(143,190836766530183454110785157814061992641523012283588630),(144,5866753749204746666038),(146,10604445847),(147,345768926515665459991283141704777471303812),(148,9187239727969392402486),(150,869291496649801887),(151,38689205319407381657157657),(152,6678482521300979335220),(153,9187491951542448750616),(155,140204444549336),(157,571997214891462477152714293383),(158,1842008533156143110),(164,140204444524713),(169,12806820221327342692134540391924109191126686128605424781787160),(170,3800484193329973108758),(172,5172640919437247721025095785980036),(174,7379458821943284801608),(175,1121531560635736217),(176,8560081976655523029127),(177,7969862720892540469396),(178,725163654659670032),(179,136904701575337),(181,69217681655484112213950488),(182,316946805938140664084956717085),(183,76472970819332335527469077),(185,9335137994716478775460),(186,626467786025566776830234755204),(187,1540279455971729415),(188,725163659088871452),(190,7221379694600490660604196099391556),(192,106692426456441132325404720),(193,869283245211435038),(194,6235706646175481856054),(195,1085491218207809689),(196,337596998484531842653266002896216002830456),(197,9335047902374241239068),(198,1116979577060335711),(199,6442893353),(201,13208440776058035019849),(203,9335137994716076343465),(204,16712122473),(205,628941247145531512119742349454),(208,136905372663977),(210,314470925970250367977818497092),(211,6235720160275651002503),(214,614086268241384489682369183816),(215,38689205310397979553898518),(218,23112771417947855561690311872348928015883804803127),(220,9187564012436163166344),(229,9335065933273478979741),(230,76472860026277900706848789),(233,106113745019025),(241,31435871762646291093946376),(245,896315842253480084),(246,1842008535035191302),(247,1013430876934627488),(248,1144000077460652053),(249,1080994217999302833),(250,106114684493969),(256,9335174030108285902912),(258,13134550210374361489413),(259,1135017066924613713),(260,9187239740613709070360),(263,9335097462319832473769),(267,9335097462319832539309),(269,76473302878739515617616004),(270,1540279455770402841),(274,69218419579299602711494788),(276,76473745681688469439946921),(277,70126110225837436143992964),(278,138555176591462),(281,2596462900193347130604433499627528),(282,136905708413129),(283,126455515504774),(286,316951037621258201802096492582),(287,7969898751339095335045),(288,9408924972659309617328),(289,8855121781692070961176),(290,188022797180950),(291,972885832011817093),(292,9113736533433573089444),(293,1544873772556419140),(294,54709391070850857799221273),(295,1135000025098764425),(297,4685941425714227699774),(301,1035953266741813302),(305,125356876406952),(306,102266259734690),(307,1121522214719889577),(309,70126147164357731277897860),(310,42041886283444382138937950469330755609),(311,136900540301401),(312,1032544755960121347877407989797),(313,1085497268139319472),(315,1144045712428351662),(318,631424987086748308461557547038),(319,14093889002891697856559),(320,56494339979132717992911096252432031750),(321,1008892088639291413),(322,4685909892268954984468),(324,6678505075586893062297),(325,136902687924377),(327,5152326320672602230556326653649028),(328,1121522216397512857),(330,106390194929467784755159071),(333,138555177107582),(335,1121528813467279513),(336,60452526669340693034958876),(337,4868332962467375985198175712116790),(339,138555176591449),(341,3991974965117418938032051443494425045818843140),(343,626472924624391946599847501977),(345,4685887374268536373268),(346,1085473625552068770),(348,4868347826210623164349824603963412),(349,616568495623284133498188931221),(350,945862662689557830448037486686),(351,9408979020801700782242),(355,76473745654669071571763400),(357,267918647371352050365124275770832698974833137959903262),(360,123153423269941),(361,51083019525953782979035190),(363,623991904913829718917757739029),(364,5132066189152810508699465149055048),(369,616563054571575572791290544228),(375,76471236478569904392044612),(376,31435871735610398470225927),(379,76471236280409870647722005),(394,99517749108905),(399,16643530793),(402,136905708413157),(403,7121303497298836471967),(404,76471236478569904392044617),(405,1080990362527146057),(406,1589826199973724233),(407,9187491964736656031892),(408,54709206603410122851229721),(409,9408965480314997825690),(410,1148557009308385452),(411,38387121451964912892387357),(413,4868253721004279430196851724976201),(414,125906229543081),(416,9187491951542516187190),(419,2188499424929722790504131432088325851400312707709527400510),(421,626472923812519003786308157492),(422,14093889002891697938463),(423,9150454352606141546608),(425,69288159438562533269596727306149314566),(426,849265557261980495376026419238),(427,1878056576125435977),(428,1121526065091354820),(429,1148557009375518910),(434,103065649060649288382251081),(435,628940642424295230179183345806),(436,139650863194270),(437,140200685854873),(441,1121531562179494040),(443,12581174911410442641481),(444,316951037621249192403684491337),(445,5111761477282945011643582631166007),(446,1121515065813286966),(452,631425893744219545031525990502),(453,9187383865151929393302),(455,4868154677035538914306515882401812),(456,887298196832829572),(457,896305396087570564),(458,14631461010),(459,9335137994713458876569),(463,16643850294),(466,136347495440437),(469,112163609419908),(470,125358017388676),(473,16980222149),(478,10201538625),(480,42041886283445288870196149593999376408),(482,71335183677961896585732297),(483,126457663250566),(485,16711999657),(491,1022577464476861789056820617289),(494,596757220470477634618228670537),(495,314470321470415540720478142508),(497,1148550411634647206),(499,9150301217023463555192),(501,71637415128356456089854150),(504,54710460846882103916953668),(507,15053020595190753755202),(508,345766766337638051616501223801196292309016),(509,72846082639502610458288281),(510,77077913371520365246292130),(511,77078356066363133044105385),(513,23295247236945297806310043407285853388768979484727),(514,8301940149613401129108),(515,67102024383988087071866910),(516,815247201408401556),(518,23112760260769110112066054624339993792074188619798),(519,487338852667256153530471689934920101732420),(520,70126110225834137407783044),(522,544987238132531220),(523,2564792607124490156701795420015654099635961880),(525,74357830281905344559308966),(527,7121204409860093108377),(528,99136972084698533400723524),(530,77077544396104293640642719),(531,487326225163567851853938575060849480761448),(534,98966247489557),(541,9335137996365679403184),(546,7969898762884168753285),(551,38386973837475527985987606),(556,1139540463130869916),(557,1144000075715584093),(569,38689205310397981835845663),(572,9224480046622554079378),(573,72846340826363998915141768),(574,138551350992951),(575,39881383643391652943156546327947608200),(577,136905708413097),(578,1144046262788145326),(588,17114800360),(598,1607840598483206217),(599,8301940149613870915734),(600,8892375574860163776647),(601,1540287702308691987),(604,16913072217),(614,138550545686583),(615,60754758119759446761586712),(617,1040457421158785193),(622,3449175),(624,125906632220841),(631,262472305979671133941301526556),(641,106390194929469434559201311),(649,74961702855362755492569208),(657,210562785673238),(658,77078356160942575187378334),(659,139653010940062),(660,1071984270166769830),(669,136904767946806),(675,8781690621112601616550),(677,869296994543542434),(679,119860593524790),(682,1116976278525190199),(684,125359158239381),(687,140204444623079),(689,1148555359436914878),(698,140204713058509),(708,684616416888258584),(709,13208364209916567371849),(713,139104396026043),(714,77078356052839139217055897),(715,136905171460325),(716,864790092622331959),(719,140204444623077),(720,11437733460926244732950),(721,13208364209366676987945),(769,76171182140357687318487176),(770,1144045712428294318),(771,1085494515534733448),(772,1040433780048076967),(777,1639370194458083372),(784,1080994217999302828),(785,9076883578782177681577),(786,76171219038349435975631020),(794,13503521126143398363182),(806,1144046262788341934),(807,520010942204468247350732937179810580848663),(808,136904701452441),(809,1040442026653720711),(824,9408924972108614082722),(833,229256362475570),(849,69218419633349396719222920),(870,9335065917328211648672),(878,16321605477540953281576964),(882,140203706269886),(883,126454441230359),(895,1751936540138848260),(896,16911867929),(898,139650057355305),(900,1823994134176776196),(901,1139548152195219510),(902,1842008532686258180),(904,140202497867816),(905,3547445),(906,227059285344344),(907,1643872141999194156),(911,3547409),(913,14499618272979467206722),(919,16980476083),(922,27808540622222377347088392),(923,9334921795541790883988),(924,3547417),(925,21270224078386015904499766872292966448),(926,911162558709727164257830248496),(928,1482915),(930,4722938493354809491476),(931,250092300385911634847986851862),(932,3547423),(933,108202919607636518030991401),(934,3350817),(936,3252519),(939,105561236963353),(942,4722803382067185057812),(943,38689205319405180285083677),(945,31435871794171488485277716),(946,136905774579814),(948,1144046261780881473),(950,21103725755664602793293956060455157782),(951,631425591254555267487008948396),(952,3547447),(953,9187586566722479194264),(954,32039965665502439871258630),(955,123615026522595933922115614),(956,3468402265405316653076),(959,262470492037476332790507159556),(962,2150187984958800258232302042628102),(963,17614339972782491530958064045432913926),(964,1026900988382969956),(965,252563344724350999821138575364),(968,38387896215216009163317279),(969,2941269),(970,3514697),(972,864771401797632064),(973,125356405981225),(974,138548264091780),(975,1143994578694602878),(976,1080983771162443888),(977,2271892346101135253292025345753104),(978,1121523865060425782),(980,9408979023553701093538),(981,631422266339602912440227274914),(985,9335047910074916995096),(987,16644571177),(989,487343506729484181095382454189089465335849),(991,80273342496822),(993,1540287703315718166),(999,3514721),(1000,684627416702812184),(1002,1008886589873487968),(1005,262471398731795987425350795270),(1007,3481957),(1009,136904701649049),(1011,136347495342121),(1012,3481959),(1018,71939646596761015184359593),(1023,972869339471618183),(1024,7969754636151019479173),(1025,572010483688054813),(1027,227057339220018),(1028,4686017983608820858902),(1029,463926291855605782),(1032,977380635948884121),(1033,16643432489),(1037,107598382910851808959569961),(1038,1026930674324283433),(1039,1117012568181407864),(1049,1085469776657326242),(1050,1031423831812767891),(1055,871548175221081539510446325777),(1056,8892344063958369771673),(1067,108203546837467422882455593),(1073,16577372181),(1074,12080586817),(1080,188022796787734),(1092,9335178452886828007444),(1093,1035937877538168884),(1105,136904768757913),(1109,17114833101),(1110,8892402610751847866504),(1120,500916914047738640329096488782097111679042),(1124,70126110225834137407889544),(1126,1035953266741813289),(1128,9408924974859943280809),(1130,74960817064825511073480744),(1132,107598235332395619655786537),(1134,981897982156251301),(1136,1035937876733272169),(1138,76473413554722347943174292),(1140,31435465907250673673076744),(1142,3837377681476855341064),(1144,462801633332184017381191570540257448730630),(1146,1535784104560762918),(1151,83567246221336),(1152,8855473082259450224692),(1166,869283245211238424),(1172,136904701681880),(1178,1008928926910234782),(1179,1144039663100477509),(1185,869296994542600208),(1191,8855464075059792781364),(1197,139104932921564),(1202,981897982155882520),(1203,9372026978707803414633),(1204,8154330174825319137437),(1205,1080989263015518262),(1207,9371972920119112179817),(1209,8412616104406569263134),(1210,136904567431369),(1212,1080989268317249641),(1214,15235195044),(1216,1026930674324283446),(1218,1135039062794510441),(1247,995347200601145364),(1249,188024609292310),(1253,1144034165945630846),(1260,11275280449),(1261,1540287703919870025),(1263,1080990362527146038),(1264,3579091737046694469654),(1265,85772107956245),(1266,99517144998021),(1267,1148524020670759074),(1268,69823140833611887920095368),(1269,995377437574103062),(1270,3416421),(1271,3383639),(1272,103669558451027056335069254),(1274,463921344053166100),(1275,99516809453721),(1276,7748766891393960289271083610914886),(1277,106390195001530327132381216),(1278,3383679),(1281,1540271209433194527),(1282,1067452075250319412),(1283,1139547611097506012),(1284,8301940149613870915732),(1285,8302007698110253547656),(1286,869299742987010207),(1287,7969862721992052097160),(1288,13208364209916567396422),(1289,1121515614495309896),(1290,977365239832772680),(1291,977347096280104984),(1292,17114833116),(1293,136903694819497),(1294,54407307126829604659429416),(1296,9150310206077084893214),(1297,136905037119614),(1301,38690312137562603112677408),(1302,38690312137562053356797984),(1304,188572150300692),(1305,423386748182626324),(1309,140204444491929),(1311,136905372737737),(1314,3416405),(1316,8597047495454515265576),(1317,8596867351469420511256),(1318,9335137996365948010692),(1319,103668968123693699798007840),(1320,38689205319407381657468960),(1322,103064505213886385210654752),(1324,9371923354684687646792),(1325,74961665718648338935627924),(1326,17114833132),(1327,115457138711704185023766583),(1328,1612345298226061350),(1330,77077913371529709148717215),(1331,16577372308),(1333,8006697660043565269044),(1334,132504104542368),(1337,13134635780416750518308),(1338,139104396026076),(1341,38387564200844279685627926),(1342,13208364209916567396425),(1343,9408979020801700700329),(1345,1148524019664019609),(1347,1540300897455104031),(1348,8302007725051375820960),(1349,1148524019999645844),(1350,1139531663883485346),(1351,188025011970118),(1352,1116972980930379896),(1354,139104395829405),(1356,31435797993684394429415444),(1358,8855464059666629992472),(1360,6641553030194527731764),(1362,123153423269953),(1363,127554691555464),(1364,16980336797),(1365,14610298741271156064322),(1366,31435871794173687508795433),(1367,3383655),(1368,66796988920401885345120297),(1369,14093889002891899527230),(1370,9408979014204630778016),(1371,17114800344),(1373,139104999973021),(1374,572010485164589076),(1375,1080990362527146085),(1376,8560158544446727987336),(1377,1085473625820438688),(1378,9335137996364538290345),(1379,38689205319407381657157654),(1381,8412616116501197168692),(1383,8892235973167320187016),(1384,106114684526745),(1386,316951037953344632224653967430),(1389,1148557009711120606),(1391,9371972933313453039716),(1392,129662016957052695440130080),(1393,16912728087),(1394,1540300898059354182),(1395,2793801),(1396,31435318297265438485676052),(1397,9335097462319832735908),(1398,734156016010969188),(1399,139104395952301),(1400,1135032463845695593),(1401,38690312137560402881421341),(1402,3514711),(1403,9371702663459204046949),(1404,12147990675),(1406,1139548151121100828),(1407,1531277205525930013),(1408,16712007911),(1409,8892344063958235553945),(1410,1026930679088717888),(1411,103065648925530853865095200),(1412,9297875169613139984516),(1413,106114684543133),(1414,76472859994752709825937568),(1415,139648580722783),(1416,1531279404817907785),(1417,98966515687445),(1420,76472970675217152016138400),(1421,12953444519),(1422,12544920962997009711124),(1424,1026930678283411508),(1425,125357747904566),(1427,812122821504678280811744927752),(1429,1080989261941514281),(1431,3481969),(1433,21269940112270350741253668587738234897),(1434,99136086627472196929921094),(1435,8892402623947866505385),(1437,316941969976585270536979087391),(1438,864790088797052953),(1439,3481929),(1440,31435318265738591692029960),(1443,26598876928343399387545608),(1444,1531277205526126660),(1445,98964167098393),(1446,16911966233),(1448,12886278169),(1449,1148557009711120574),(1451,85768417288246),(1453,95668787273862),(1454,227055057289238),(1457,139649252048961),(1458,812122821762973238486863740936),(1459,139102986346644),(1460,9187383865151929393300),(1462,77078245493997728710770894),(1463,72845455238512379174199438),(1464,995352147396837396),(1465,105557411668009),(1466,16911966261),(1467,136904768561305),(1468,186926976696408),(1471,1135039056150732897),(1473,693273021061213239480395399185),(1475,38386641715003663019458591),(1477,1531362973674307652),(1479,1531279404549349396),(1480,7748766872050519959116362566647870),(1481,83566440816664),(1483,139100369068205),(1484,9335178529312349790386),(1485,1139547610292093109),(1486,1720445434923434075),(1487,1013420427815624854),(1488,1148524018724503697),(1489,77078097884015240020369570),(1490,115457138711704186299146334),(1491,99135754595086069412732996),(1492,38387896273766103390863382),(1493,106390194929471083827011616),(1494,16712081639),(1495,1121523316177813670),(1496,9335178533707510562978),(1499,136905708282009),(1500,1540282755513245715),(1503,1144050652847792159),(1505,423388948413464596),(1506,12148162581),(1508,5050896929400698201173840856662047),(1509,33249297426088778719870998),(1510,99517748977817),(1511,1080994217999442085),(1512,9335065929974206242976),(1513,1843368),(1515,1139546511518761141),(1516,257522661258156416915615301654),(1519,16712122457),(1523,139105000104165),(1525,812120101089506725772176728081),(1526,1080989263015518249),(1527,257522661258169927714497413142),(1528,628933990897001848672553844758),(1529,131951999451159),(1530,123708011577497),(1531,126457663250583),(1534,138553767559237),(1536,59489605721532379004811555042629328966),(1537,136347495243801),(1538,229254080528404),(1540,1148557009710989502),(1541,1139536064815734952),(1543,123314603042287727034376258),(1546,16577372324),(1548,3800484193328966434857),(1549,1117018059497611305),(1554,38689205319407381657157652),(1555,16980345019),(1556,115457138711697588155244575),(1557,487301631484059930168359232224634370834436),(1558,123625209237920110642372614),(1559,981897982156210240),(1561,106390195064589518612693065),(1564,2190757759251544668352068463411268),(1566,2292182188181463838263381710028846),(1568,76472712479359561232523328),(1569,3800484191129942917140),(1570,33853944744784538091667500),(1571,124826276857168574034665513),(1572,1720445434923409502),(1575,316951037953344632224653967433),(1576,15385039469419541471257),(1577,139104999932013),(1578,1585336894332870685),(1579,16711999717),(1581,1603340298196131908),(1583,140204713058477),(1585,9335169515514481582200),(1586,106393183302011025042898976),(1587,12953452607),(1588,9150670547930928717944),(1591,9335079428127093751968),(1592,106393626163498525871841353),(1594,1878059875465732164),(1596,7748766872353378643851472991404070),(1598,9335133490566760128677),(1599,125731864331660682236395552),(1600,1148539963522293935),(1601,1135039056150536257),(1602,112163609419913),(1604,16980590685),(1606,631424986976153428354602909855),(1608,5132006769542672470859552499376192),(1611,11275280409),(1612,135801834021017),(1613,9408852893622244491421),(1614,14094442946197835333726),(1615,8855464068462723014696),(1616,8302034751047723458720),(1617,8302007724501753921695),(1618,7969898751338826858641),(1619,1139548160853319900),(1620,16980566236),(1621,1139547610023690393),(1624,27716837426),(1625,9408708765239559299225),(1626,3579091737045083799572),(1627,1860043277463175241),(1628,38689205319405181090373652),(1632,12654961887705280823366),(1634,810740295594737689),(1636,115457138711699237825658942),(1637,76169743042074924440166532),(1638,1540297599322873887),(1640,2150158270166432550494117516427270),(1641,38689205310397979553931286),(1642,8449514117048363720852),(1643,38689205310397981164560413),(1644,17614360255191490719705165482711916583),(1645,623990696688986379089479933980),(1646,725165861937528862),(1649,138553096519884),(1650,9408884439714182586569),(1651,125906229469332),(1652,1148555360108077278),(1654,8892344063956893376623),(1656,123315119627687931564097602),(1657,9335137996365948010660),(1658,67798375982450341819159346552366448702),(1659,59847953106111429574983815),(1660,9408974490812183420956),(1661,1085473624411054233),(1662,1085491218207809693),(1663,16912424985),(1664,140204712960173),(1668,16912425013),(1669,16912908409),(1671,631425892784853724866494611604),(1672,9408852893622244491417),(1673,1148524019395608736),(1674,1148524019194282144),(1679,8892362075606959333524),(1680,139646433435673),(1682,12148039828),(1685,83571004317720),(1686,9408708765239559315609),(1687,631425892784858228466323325090),(1688,1139534412930850969),(1690,139646433435701),(1692,16912425025),(1693,631425893485965107655808901268),(1699,1008905282778824725),(1703,229260187877474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc0adc2b10cf1 0x23bc554828918d2 0x1c320cec5f518be 0xe843d183f7013e) (w 0x122c29b81570856 0x29143e38191032a 0x1ed44f783430e92 0x33c24d88bb0f7a)) (q (w 0x3940788d0f09fa 0xdbc251801901be 0x1ad464488ef0aea 0x67a0abc1bd139a) (w 0x16c0a18bb106c2 0x13ec1d784db1192 0x286424e83e71522 0x22ec4f7810301f6))) (q (q (w 0x13f428487a71a1e 0x14b40ab8bc3091e 0x23bc2ba836f0946 0x21c4d686b51912) (w 0x22644e689910bea 0x55e1b0883280b7 0x189c10f86e504aa 0x6462ae8a110b1e)) (q (w 0xebc24a8c6507dd 0x291455787c90322 0x26dc2ac848f0f4e 0x34ec5328a1901be) (w 0x16c08d88bb019e 0x17d40ce8899037a 0x26b40a98991010e 0x15d4251812b072e)))) (q (q (q (w 0x1bf44e68c5f11de 0x1bd44ea86b51912 0x3c098802f13a6 0x409885550002) (w 0xb342d08ace82a7 0x26441738771010e 0x126c3a380df0f7a 0x22ec275811b1786)) (q (w 0x73c4d68899067e 0xe5c568837f0346 0x141c4e682c314da 0x13ea0c8c4a30de2) (w 0x7640cfc41d09ae 0x286468a8a5d0b2a 0x14b4477819113aa 0x6a61ce8b8a8323))) (q (q (w 0xa26673897d0069 0x6a44d682130bd2 0x23541fa43439322 0x2aa44f28af918d2) (w 0x32d21f3c5f50472 0xe641f388990116 0x1ed452283431716 0x1bc428389cd10e2)) (q (w 0x14b426588750946 0x2f0c1af818c87db 0x138c2518bd71812 0x3404697418d9432) (w 0x13ec26b818d0426 0x297406f817f083a 0x286468a8a7f1516 0x21d408983ed13aa))))) (q (q (q (q (w 0x274c0a9895f0322 0x4477802f0a5a 0x273a017c131001e 0x54e37989a1053e) (w 0x1ab434a84c31345 0x28ec4e8435f8d4e 0x28ec4eb4429933a 0x54e0a9842b9342)) (q (w 0x26bc5fe842100d1 0x1f0c3dc8b3f076a 0x1a544eb44339326 0x54c1838876886b) (w 0xe742ae83f082a7 0x130c3458999132e 0x120c1cb84a11426 0xfc601783cb0342))) (q (q (w 0x27bc5578b3f0595 0x2c4408d87a70f5a 0x1b0c4d584e302aa 0x1ab434284a50bda) (w 0x3442618bb7131e 0xf2c1f88769136a 0x1b24098802f02a6 0x301221bc00f0de6)) (q (w 0x1f0c17887b50eea 0x21b4429825307ba 0xd14183839d0032 0x138c62980c28873) (w 0x94c2ae83dd0fb6 0x45c08e886d10a6 0x641ce84390226 0x9b44334439868a)))) (q (q (q (w 0x12842f983cb0872 0x1a140d084c91576 0xc1c435426d8906 0x285a136c26d0873) (w 0x413683c9060e 0x84c0b9426d8342 0x9b6241868704da 0x9b4220c30710e5)) (q (w 0xbc0a986f3086e 0x21e2136c00f0262 0x17cc1f88499060e 0x3c098802f02a6) (w 0xf5c3d343f184da 0x1b0c2718b11015e 0x157421bc4a507af 0x26c449b89950d0a))) (q (q (w 0x119651d8bb71376 0x1ad42ae839d086d 0x26643b48997130e 0xd7c2f685f708ca) (w 0x21b21afc3cb0852 0x1ad41eb4437860e 0x15741ce887310f2 0xf2c21c8437060e)) (q (w 0x344133815306be 0x11b6183886687af 0x9b41f8835f07ae 0xbc068813102a6) (w 0x2adc43c43d7801e 0x1322238c4a10952 0x2adc24c84758bee 0xd7c23883d70ed2)))))) (q (q (q (q (q (w 0x3c0a9826d07e2 0x26820a9c02f0262 0x9b62f986ad0986 0x26e443b81130865) (w 0x12841e580d104ce 0x9b44d085f30d5a 0x2cfc50182ca84db 0x1e9c3d689ef155e)) (q (w 0x7fc17480df0922 0x641da839d0036 0x1a2c4c989af0256 0x34426182670d52) (w 0xbc1e589b90262 0x9b44d080d10972 0xbc2158131005e 0xed4252837a8597))) (q (q (w 0x3441338993135e 0x9b41e589b91342 0x9b61658131005e 0x218420b81ff0805) (w 0xbc1e581310032 0x100c4b0435f873a 0xd7c089880b03fe 0xbc1e58131073a)) (q (w 0xf2c4eb89b91326 0x2ada1afc9af005e 0xd7a1bdc9a30992 0x17b42fb837b08e2) (w 0xbc165826d0536 0x1534053426d82a6 0x1a144ad8a6d17ce 0x68424182010942)))) (q (q (q (w 0x99c15742cb8be6 0xbc13680d1176e 0x265c1bb81a8855f 0xf2c4cc8267130e) (w 0x26644ce862906bf 0x9b416583cb055e 0xabe017828b02a6 0xabc25084a505b1)) (q (w 0xabe136802f0516 0x22d428883510e8d 0x68c0ef81d51126 0x255c4718113161a) (w 0xdde4c5886d134a 0xbde1ce82f7071d 0x2d7442387331705 0x2c3408981a303ce))) (q (q (w 0x255446f886b02de 0x99c1bb83b505ee 0x210a1ebc3cb01a2 0x79c44688af00be) (w 0x1b340d181df03aa 0xf5c4338951039a 0x84c60a43d781a2 0x17dc35380a707e3)) (q (w 0x26644ce862906be 0x9bc16583cb07ae 0x54c0178131055e 0x50c54540a784da) (w 0x268c4a98d15156e 0x10a4133846511b6 0xabe16583cb0516 0x255435a8c8902a9))))) (q (q (q (q (w 0x2d1a1afc96312ae 0x227445f885100ca 0x1aa42a68a19126e 0x2f5c0ef81d503ce) (w 0x99c1e5835f0d9a 0x26541ff8ab680cb 0xb2c1bd806512a2 0x12644d1406588e2)) (q (w 0x44c03285f701a2 0x9b405382af0b12 0xbc098800f02a6 0x45c08e801c80cb) (w 0x10cc4d78bfd014f 0x4ac14582671326 0x141c25181310032 0x273c2f983cb1372))) (q (q (w 0xbc032800f0de2 0x174560842684db 0x128c5e185330272 0x1bc44e785f305ae) (w 0x1ef439c86f512c2 0x141c43887b90fd2 0x15ec1f286a2855f 0x132408982af0426)) (q (w 0x1ab4343826d10ee 0x23cc4b085f30d4e 0x3c37a86f1139e 0x194296802f0262) (w 0xabe34a848284db 0x552165cc8313ae 0x33e40e784eb15c6 0x26e44eb89af1a2a)))) (q (q (q (w 0x25844c984a311e6 0xb2c1e5828b04ce 0x132421a86a88597 0xb5c2fb829a85af) (w 0xbc007826d0596 0x299a136c0650a5a 0x120c1008a6d0286 0xe74125429b8342)) (q (w 0x26d44c789ab13b6 0xf2c14582670536 0x21423d424b8946 0x283420081e9078e) (w 0x186c002855909f6 0x299c5f3817f083a 0xe1c1bf86c10e82 0xb0c4ad84c90d0a))) (q (q (w 0x17cc0d084830402 0xbdc4d540058796 0xf2c4da8267131e 0xb2e1f88bd683d3) (w 0x140f485f70d4e 0x1bd437885070496 0xf720f4c4a30a5a 0x26c449b806f08b6)) (q (w 0x120c24c8765132a 0xa2c13384a30be6 0x27bc59f80c485af 0x45c3d387ad003a) (w 0x32240aa8b11004e 0x263c4d586b5073a 0x6437e8769136a 0x7609584a30a5a))))))) (q (q (q (q (q (q (w 0x322459a8ae71621 0x25541da86b508ba 0x25444b1895712ba 0x7fc15d40278946) (w 0x265449b801b05de 0x4ac25180191376 0xf2c00e802717ae 0x4c403281e905ae)) (q (w 0x9b4017828b04ce 0x50c68a401b801e 0x6c4d840c59516 0x1d045eb86a9018a) (w 0x99c16b801d004e 0x9b40f483cb0516 0x3c098802f00ca 0x132411486a88037))) (q (q (w 0xc1c002401d84ce 0x126416588790a5a 0x6c00e85f70d4e 0x194296826d03d2) (w 0x6e0078131005e 0x2494014805d00d1 0x765908923123e 0x9e27e850904f9)) (q (w 0x72014c01b125d 0x217408380658226 0x1bd4490834b01a2 0x68424c84a11262) (w 0x245c2f986550796 0xa40078001125a 0x19442e40698036 0x4496834b01a2)))) (q (q (q (w 0x2c8409580a680cb 0x246c48f84c9003a 0x24842838923124a 0xf2c0d084a100ca) (w 0xa424c8931122e 0x6c000892d0be6 0x29e58d8236803b 0x7fc1288257009a)) (q (w 0x27b4360860b0ad2 0x217408988710f6a 0x2484283801d098a 0x245c491855d00ca) (w 0x1a141e589250586 0x24c40d084a10d4e 0xa403489190932 0x6c000892d0be6))) (q (q (w 0x1361e2867a803b 0x1a1c00e81070c2a 0x246416186a70342 0xa432a85f300d2) (w 0x76000801b125a 0x554032c113122d 0x249442e86c309c6 0x449683cb0696)) (q (w 0x24c435a89211246 0x4da034c91f094a 0x248403485f7097e 0x24b437986fd1262) (w 0x217209bc92b0002 0x24041a5809900ca 0x34448f8069094a 0x24b41e589230a5a))))) (q (q (q (q (w 0x27c44ed40658002 0x17dc48f888b08ba 0x24c435a8499004e 0x19449084a30de2) (w 0x4dc48c83cb124a 0x24ac000892d1246 0x1bcc0a48930804f 0x2832032c001125a)) (q (w 0x1a636083810c3e 0xd445c8409983aa 0x20ac04c88a50a22 0x8743dc8af50fd2) (w 0x25d4451888b10ba 0x128448086f11242 0x1ab449289310d0a 0x24641e584990d4e))) (q (q (w 0x9c2f6891700ca 0x231c014801d1256 0x4007801b125a 0x1ed45228270803b) (w 0xe7425287c31016 0xb7c2b540278aba 0x29144f686830922 0x19600089d28053)) (q (w 0x7209bc0df0185 0x48c584415596ea 0x8541d4857e83d3 0x20043ce421d8bde) (w 0xea4343857a8453 0x48c0904237842a 0x48e07982848243 0x276a136c2fd0039)))) (q (q (q (w 0x2ba2138c39d1462 0x9f61ce845d076a 0xf6215dc0df14b5 0x2582165c05d016e) (w 0xf4478415582aa 0x26bc0d28b6507aa 0x2cfc3da8a4517fa 0xf622e83c90f72)) (q (w 0x276c0d2c67d1981 0x18a42838c4f076a 0x184c359871685af 0x1974369826904fe) (w 0x30cc31384e90e7a 0x1f1c41585650b2e 0x27bc57a803d165e 0x26e422e85070f72))) (q (q (w 0x18c0e2403d85ae 0x2cfc3e48b650a7a 0x1c3424887ad148a 0x34668874d03da) (w 0x6427584e909ca 0x122a031c3b108ba 0x14d43e48a450006 0x45c08d83b100c6)) (q (w 0xf424d849702ee 0x141c00c845d05ae 0x6dc5834003859e 0x2c0a01ecaff09d6) (w 0x18e23b88411512 0x29520bbc46b009d 0x22644268aff08be 0x7160d181d903c2)))))) (q (q (q (q (q (w 0x21d44cf8a1707f5 0x42c5e142699322 0xb7e28a881e84ff 0x103a17bc62914f9) (w 0x17b4353435f8be6 0x37c02e8b4086f7 0x130c0f2832f029e 0xf5e3a88aaa878b)) (q (w 0xf660fb81f904a1 0xf96435828b1311 0xfc64cb88a310d5 0x24ec1fdc0d11271) (w 0x42c57a87c287ff 0xed417b83c50fd6 0x17b44dc89af17fa 0xa7c45189cf0bc2))) (q (q (w 0x1bc400144039326 0x200c568889a8007 0xb0c1e589b9076a 0x26844a48003139e) (w 0x21dc14589930806 0x1940aa836f003a 0x26e2001c01d0e02 0xf762f9855f07ba)) (q (w 0xf744e7827d0459 0x13ac079828b1326 0x26844798cb31136 0x1c0443b427d9476) (w 0x1a541bd89af04fa 0x1940aa800313ae 0xee43bf4003803a 0xa9c00141558776)))) (q (q (q (w 0xe9400e400380ca 0xe944af40658002 0xebc1cc8a3284fb 0xe841d18154854f) (w 0xe8e2ae8c3d0186 0x207a1ddc301128d 0x22ea1eec4f109ea 0x79420f8d15177e)) (q (w 0x100e43a88ef12be 0x154c65184f1103d 0x103e4c88a1717a2 0x44cf80650805) (w 0x23bc696895e882f 0x22ec4ea806510ea 0x420b85090a0e 0x264450b8bd0882f))) (q (q (w 0xb0c4724427933e 0x3cc44c8ad109ee 0x1b0a215c1e501be 0x109c0f7881f0d6e) (w 0x1244271839d142e 0x1ed4522842b1786 0x1944af81e50936 0x159443a8003003a)) (q (w 0x10ae000899f082e 0x10ce6518517103d 0x22ec21ac11b128d 0x257c0f2841f08b7) (w 0x23bc4cf842b00ca 0x20fa215c00110ea 0x273445d84658362 0xb04161841f109a))))) (q (q (q (q (w 0x2bfc44c81d915a2 0x1ed44f78a450f8e 0x11c647789d50936 0x11c465989e11131) (w 0x23bc00e806512be 0x10ac20b800110ea 0x19141b18b52882f 0x24c45d43638d32)) (q (w 0x1944af839f0236 0x443a88ef082e 0x21d40e8840e873f 0x3cc4df440f933e) (w 0x10ae0798898882f 0x285c20784270865 0x267c43a81d11322 0x2b441568a8c881f))) (q (q (w 0x2d60b880b48867 0x26dc31481551721 0xb840ff80250166 0xe640cb89cd016a) (w 0x2f0c248840b09ce 0x10cc44c80f301a6 0xb3c1cf89ad12f6 0x1d244ea8351003a)) (q (w 0x1ed452287bd0e26 0x2bd441587b90fd2 0x22ec4a3811b0936 0x21d40f28d15083e) (w 0x194201895f11de 0x960008003133e 0x138c27b842b1785 0x22ec4a3811b004a)))) (q (q (q (w 0x257c20181e5083e 0xc00e899f00ca 0x96000887511de 0x18542c9883304e5) (w 0x46c23841718bd2 0x107c28381979176 0x23bc0ec8cb313aa 0xe7e284877884e7)) (q (w 0x3cc27580931176 0x257c4a382731132 0x7443a802500ca 0xc4c012c00111de) (w 0xeec0124065803a 0x2da012c001003a 0x70c41f40b78d62 0xce41ef8b908387))) (q (q (w 0xd24281834d1756 0x70a01fc1b3007e 0x60623182a90302 0x9ce49d834110bd) (w 0xf2c35684c31331 0xd0617e82728673 0x9400e850701da 0x214c0e58854869b)) (q (w 0x115c27741cb9a8e 0x1e9c3c683d50916 0x24ec261855687bf 0xf7c1cd88c10896) (w 0x1ee43fd87e905ee 0x13f400c87c316ba 0x5e4379850d0a1e 0x18a400e80f30a22)))))))) (q (q (q (q (q (q (q (w 0xf2c49f83b5069a 0x8ca17bc0250a0e 0x130c04088450552 0x1b740a581150076) (w 0xf2c49f82f70216 0x3b406f802502f2 0x141c00e80f501e6 0x10b41a686f30a22)) (q (w 0x7417e801d05b6 0x261c05c85528077 0x285c0e5828b02f2 0x13f428385110076) (w 0x9400182db0002 0xee00e80f301da 0x7407683410049 0x2b540d28496822b))) (q (q (w 0x24fa0bcc629076a 0x9b40bc81a58796 0x454379803b004a 0x1aa405c8ca8822b) (w 0x351a0e5ca170516 0x408a81cb0266 0x3cc001802505b6 0x20ea08ac01d01da)) (q (w 0x112c22f80970152 0x122c1ea805d09c6 0x1ed452283b503c6 0x25e4ed87b9167e) (w 0x25c1cc8a4d1645 0x229c34381c7034e 0x25142f98483110a 0x1f1c415803f0792)))) (q (q (q (w 0x1ee44f78af50fd2 0x6449f83b513b6 0x9417e83cb0dea 0x7407980df0006) (w 0x68201dc1150076 0xf2401d88730992 0x14b400e80ed004a 0xbf449c403b822a)) (q (w 0x74012828b007f 0x7407688ff0076 0xb5c0d280248077 0xec08a86f5012f) (w 0xa2c01f801d05fa 0x3b447f801d004a 0x9b4139403b803a 0xfe00e8313004a))) (q (q (w 0x2af449e84e3194d 0x24fc34283b504e2 0x17cc28383cb0d4e 0xc012803b128a) (w 0xfe00e82fd007e 0x2a649c828b10bd 0x9401f81158626 0xa2c4c5403f803a)) (q (w 0x9b401f413390da 0x17b415c893c807f 0x195449d84c30d5a 0x69442f85810792) (w 0x9401d803f0626 0xfc3798097003a 0x9408a801c8077 0x2a4012403b8076))))) (q (q (q (q (w 0x7417e803a807f 0x29144f6817c8077 0x1f0c01387b50d5e 0x5f2013c55d073a) (w 0x29144f680290d5e 0x284431582aa8053 0x9c01487e514c2 0x3d41da839d0aba)) (q (w 0x1e3c3f28c00812f 0xe742ae80c30052 0x1f943a9804281eb 0xa408681110e12) (w 0xe742ae80270416 0x4361da80ed0ec6 0x251449e809701e9 0x252c34a848306f6))) (q (q (w 0x6941da82390032 0xc012801d022b 0x74189803f0076 0x268c5db88788007) (w 0x28ec1e589988077 0x13dc079889c807f 0xed44d886c301ea 0x1a1435689950bda)) (q (w 0xa7c261828b0852 0xee4d188790076 0x29f427e862715b5 0xa43da87e5092e) (w 0xed434a855d073a 0x28ec1bd899682fb 0x285c35441a78d2a 0x9b61e589ba8467)))) (q (q (q (w 0x42c3c78421028d 0x15741ce80270052 0x13e44e542ab876a 0x23dc653817109e6) (w 0x1f94305835e8573 0xbf400142f78f1e 0xa4449d4341803a 0x8e404b834d927a)) (q (w 0xdec5db899686bf 0xd7c07a834c87bf 0x6941da82730032 0xa2139c85f0152) (w 0xb5a014c55d073a 0x22140c282d78de2 0xf2c49f83b51006 0x10c22a83d6830b))) (q (q (w 0x1ed43f283d513b6 0x9c1ce80290f1e 0xed400e82390aba 0x14ec2f6893f127a) (w 0xf2c00c885f030a 0x10e054801d04e6 0xb0c1a880911355 0x22440498ad11166)) (q (w 0x122a0c2c8df12aa 0x161c0068683016e 0x89c5c8825303da 0x141c1678b8706a2) (w 0x1ee43f487b5148a 0xed45728af51056 0x2f9c45c400d81ce 0x5c427c8c4084e7)))))) (q (q (q (q (q (w 0xd36049895d140e 0xd7e0fb817311d5 0x138c503843312b9 0x9cc08d800d1786) (w 0x1a142838019069a 0xdec34382d706be 0x2b943da8029030a 0x10c1da801d1006)) (q (w 0x345f38896801b 0x6141bd868505ae 0x200c57287b50052 0x361da801d0086) (w 0x117442881b10a6d 0x10cc4e882c109c6 0x2bfc44e82b915a2 0x1ed44f78a450f8e))) (q (q (w 0x24c45f8b0f1406 0x1a1434a896311ee 0x32cc4aa427386f6 0x22fa15cc9b111be) (w 0x46c4b188f70126 0x2f0a1a6c02702fa 0x3cc1cf43d58a12 0x24c44888b309d6)) (q (w 0xd3446f89550572 0x741da800d04e6 0x11944da400d8086 0x26ec16082c31092) (w 0x2bfc4498cb315a2 0x1ed44f78a450f8e 0x1b9c45a85090936 0x344ab88e30126)))) (q (q (q (w 0x21ca006c3cb003a 0x2adc0d0887905ae 0xf24006886d0992 0x3322006c52d0796) (w 0x32cc4ca83510de2 0x20ac57f888d0542 0x126c3da8af5148a 0x24c457811b0a12)) (q (w 0x9ce145895111ae 0x141c08d85231851 0xe7e50683808573 0x1bc415c88550392) (w 0x21645f388730c52 0x102e3428be687af 0x18a4378864f0db1 0x2abc4fe840b10e6))) (q (q (w 0x13ac57f8bc30f4e 0x83c1eb8853011e 0x141c343868505b6 0x10860d183868817) (w 0xbd42c64429984a 0xbd616184290d96 0xbd443980cd0745 0x2abc40386b10d66)) (q (w 0x2f0c3d383b9022e 0x23c2758aff1006 0xb3c00c82db10a6 0x3362ae8507003a) (w 0x3741f78075099d 0xa5c0bd817f0c0a 0xdfc1c38679024a 0x37616184691616))))) (q (q (q (q (w 0xadc15c8b0b10a9 0x21cc31086290de2 0x182c057839901ba 0x1b0427187b309f2) (w 0xf942ae80cd0d86 0x1a14344868b0816 0x17dc24c86a710f2 0x4cc139886110ce)) (q (w 0x10c1e5801d001a 0x22bc08d82b2801b 0x1b0c04980f309c6 0x254446b89950396) (w 0x286c55b868510ce 0x2be34e8a170466 0xa41c782f70185 0xd4a066c55d073a))) (q (q (w 0x1ef43da84e701a6 0x280c4fa82f104a6 0x2154069c11b06a2 0x21ac1bd86850132) (w 0xb6c429808f019a 0xed442c8019003a 0x152a047c3cb10da 0x77c55d83870d72)) (q (w 0x5240be886a8133 0x21b404c808f10f2 0xf2c42c886110d2 0x74021800d015e) (w 0x46c1e288b0811f 0xed4013839d0216 0x46c5b886c2804f 0x2244459868501e6)))) (q (q (q (w 0xaaa013c02707be 0x4c00488df0212 0xb6c01381cf0126 0x3cc06988b08013) (w 0x228c46d888f0126 0x6400e80090bda 0x3d45244009876a 0x130c079895d0d5a)) (q (w 0x244a98887053e 0xed4047869d0472 0x74021800d015e 0x182c59786608013) (w 0x118431486c10f72 0x21144ce86b91406 0x24c04c854b1162 0xb0c160829d076a))) (q (q (w 0x1a1455d402795a2 0x9e01388db176e 0x9c4a9818b1955 0x34057800902d2) (w 0x26047801d0086 0x224c3618511082d 0x26434286e7116a 0x238c0f28bb7083e)) (q (w 0x7400489571332 0x26047800d0796 0x2bc1a681a70075 0x9c01f89ba804f) (w 0x10c006808f0012 0xe02004c01d0796 0x724585800d864e 0x2b14161812c804f))))))) (q (q (q (q (q (q (w 0x112c4658945114e 0x43c3e480ef0a6e 0x6dc5e18a450de2 0x13ac57f8803007a) (w 0x9a01dc50701da 0xf608788a71196 0x1a1435484750d4d 0xf45e184e30d86)) (q (w 0x3b4095803b110a 0xc0449985070a5a 0x132455b894a8077 0xc0401d853b0bee) (w 0xe1a01ec52d0256 0x22006c1d5001a 0x27e201fc01d0602 0x152c4d5837f0c52))) (q (q (w 0x1a1435c848306f6 0x123c27188cb0d86 0x291401487e91056 0x125c3da87b915ea) (w 0x32021c3b501da 0x10c28888a71196 0xf401f893b07fe 0xfc4998009003a)) (q (w 0x14ec2f6893c8087 0x43407a8976811f 0x8e41ff83b5011e 0x17cc01e81a501da) (w 0xfc0d280430a76 0xf5a004c01d0012 0x292c3538685018e 0x22201fc69d10d6)))) (q (q (q (w 0x23e004804385fe 0x242442d87e31209 0x266462b8996815f 0x1a5c55d8892818f) (w 0x2242066cbb70d0a 0x224a069c89318ae 0x2c02077c88d0ca2 0x3d6433886d0bbe)) (q (w 0x191c221844706cd 0xa640cd8bae821b 0x4962428293052e 0x24fa096c04910d1) (w 0x194449c41339602 0xcb429a4149927e 0x2394378845d09c6 0x22142ec81d9128a))) (q (q (w 0x37c2b28133127e 0x5ee07981490a0e 0x5f649f85d31279 0x23c42f813302f6) (w 0x217c07980cd1276 0x117c5f540cd811e 0x20ec4a181f482f7 0x182c36086b902f6)) (q (w 0x1eb43ef8b3f1036 0xaf20c5c39d0922 0x30cc29e84e30346 0x176448786f108ba) (w 0x27f43e4818b1212 0xe7424887a7148a 0x62e0a485070266 0x66e3788365091d))))) (q (q (q (q (w 0x26920bec17d0265 0x5f20d2c5d90bca 0x2edc49d417d8316 0x5f449f86970317) (w 0x24047885f019a 0x1ab42628938819b 0x149c224801482fb 0x2c427984f90c9a)) (q (w 0xf841f480830f7e 0x12c472828d0242 0xe040b1823f02a2 0x2b440ec84c50be2) (w 0x12e0be88851272 0x12c4ed80290f69 0x3cc06f85810aca 0x17ac49c40298a5a))) (q (q (w 0x1604364817d0096 0x1a14385404b8a5a 0x24f42f289448163 0xb5c058c0b10d4e) (w 0x1b2428380290096 0x37c066808f10be 0x1a1457e402981e6 0x217c07980290316)) (q (w 0x138c13f4029811e 0xa340398a8d029e 0x3e41c084c50f7e 0x24e456881d901fe) (w 0x141c02588cb110a 0x1b4c3598cd88097 0x18a43788c79173a 0x15a41d089450c1e)))) (q (q (q (w 0x24e410188d90be2 0x1f7c2ae850711f6 0x1e9c3d68aaf13fa 0x240258aff1006) (w 0x17ac49e404b82fa 0x5f402580739272 0xb5c13880b08097 0x217c00c85070096)) (q (w 0xa601480cd011e 0x24014818f11f5 0xa60478933011e 0x216a025cd0113cd) (w 0x2972047c0091726 0x235c4ca89e704ea 0x2b440ec84c50702 0x2c63b280ef0d52))) (q (q (w 0x17e4568866d1745 0x131446b8995111a 0x2c42c086a90d4e 0x3360ec8d128163) (w 0x235c4ca888d1a02 0x2c635480b1098a 0x9d42f584f90c41 0x288c35686c30ce6)) (q (w 0x265444e84c515a2 0x2c605886850d2a 0x3be48a82ff1295 0x182c27184ad1035) (w 0x3e61ce8a5d1432 0x3fe56882750669 0x297448488810abe 0x69407f80d2829f)))))) (q (q (q (q (q (w 0x3fe52e814f01f2 0x174c06988e30199 0x297407f861f0aca 0x19cc56840cd8d4e) (w 0x11e2069c5f91122 0xe044f3801303f6 0x286435a81d909e6 0x279c26b8c0881ff)) (q (w 0x15c407f887f09f6 0x22ac50c80d31a02 0x34e5db86a714ba 0x245207fc067164d) (w 0x5220a7c6950e0a 0x19a45b6414985fe 0x13ec20084d70dbe 0x1ad452e88ab1432))) (q (q (w 0x26540a4858102c7 0x1a9c5db84c51206 0x53c05881690d52 0x3e43cd414985b6) (w 0x58c2e9808905b6 0x2edc35380cd02d2 0x19cc2b285f8819b 0x58c0b48ad101a6)) (q (w 0x34e5db86a714ba 0xf2407780cd0b02 0x23c0a780090292 0xa601482db0012) (w 0x1ad437084431811 0x3be5b988fc811f 0x3ba07cc5d30931 0x2f3a014c0090052)))) (q (q (q (w 0x1a9c36085eb0be2 0xbac1738a670d1e 0x3be42e886716ce 0x1dc44c5822305f5) (w 0x126c31087bd0bb2 0x46c2b9841d04f2 0x1a3c45786c106a2 0xb9c0e78939059a)) (q (w 0x1cdc5b382eb0a0e 0x285448188d7132a 0x1aa435384c514d6 0x73c1b641498d3a) (w 0x97c13a838706fe 0x17ac2f8862104ba 0x247c535841d0d5a 0x1a7417386c30d82))) (q (q (w 0x2b945ce8154829f 0x1a2c0a741558de2 0x37c07781490d0a 0x30920c5c0290012) (w 0x21cc0d184e30de2 0x17c42838b191816 0x1aa43538a170bd6 0x69e43388590d3a)) (q (w 0x20bc12181a31665 0xae442a81d300d2 0x285c43986290de2 0x2e6c5f384e30c16) (w 0x1dc36186c110be 0x217407a81a70d0a 0x1a7442c805310b6 0x69e15c88ae81eb))))) (q (q (q (q (w 0x283403986290de2 0x174c5cb898f1316 0xe041c38565064a 0x50c46b89951632) (w 0x5242628a6b142a 0x52634e86a90d4e 0x17c43d38c471255 0x247c53586ad091e)) (q (w 0x248c47c8917124a 0x138c34b869d00ee 0x2e6a0dbc6850d86 0x262c49281f5898a) (w 0x13142f586ac8407 0x1bc403481a68467 0x2e6c3148a150286 0x247c46b8939131e))) (q (q (w 0x6dc5f382030466 0x69e34b86850d3a 0x24c44ca81f500ed 0x1a2c342814f034e) (w 0x240c580f50292 0x153426440f58052 0x1cdc5b38a670d52 0xde20a4c85910ba)) (q (w 0x764472414f8de2 0x53c27184eb1106 0x62e49089231256 0x2d9c1758c7d05cd) (w 0xca4492418b8316 0x1eea0d2c5d9034a 0x1ee44f68b3f0fd2 0x2c84572855d0f6a)))) (q (q (q (w 0xf2447c89211246 0x88c48341a7876a 0xca449e88b3170e 0xb9c58c82cd039e) (w 0x6941da81a71a4a 0x62e5db86a70316 0xbac17385730e5d 0x248416b892a834b)) (q (w 0x174c0d281b7924a 0x2edc353818b064a 0xca40d289b08317 0x62e353818b1262) (w 0x53c49285d91255 0x69e4908923034e 0xf244918b211559 0x2484085832e83eb))) (q (q (w 0x159450282d714f6 0x245c271822303ea 0x1b0c47c8931124a 0x1a5c3428a670d82) (w 0x5261e481490316 0x62e58c854d1815 0xe1c1c08b971419 0x14b442c8855123a)) (q (w 0x1fa43a5885e83eb 0x7d428884970f72 0x21cc4368629076a 0x13240c583250ba6) (w 0x21641e486a90d4e 0x46c0fa418b90b6 0x88c43984c914f6 0x21b442f8be71736))))))))) (q (q (q (q (q (q (q (q (w 0x62c342869700ee 0xf24029885b10ba 0x69c2718a8c80a7 0xa346378931118e) (w 0x2e620c5c3870702 0x2e5c13286b905aa 0x6dc49841a78e82 0x62c19285d3034e)) (q (w 0x1a9c1c08387051a 0x62e3548bb70286 0x2c8447c8aad1249 0x69e1e480771246) (w 0x29ec034811b1149 0x28140db822303ca 0x24c44638925122e 0x2f9c2b286c111f2))) (q (q (w 0x7d63788cd6836f 0x26d4449893f116a 0x88c5ec40c7818e 0x80e487894517e6) (w 0x22c4111811b14f5 0x80c16b893b120a 0x2fc2063c0c7076a 0x252c45f82230236)) (q (w 0xcfc06389150eca 0x130c0a180690702 0x6dc3a081011736 0x138c0d3856517ce) (w 0x1a5c34283c90d86 0x3d40a480530316 0x2042029c0290012 0x174c19a8c6f04f2)))) (q (q (q (w 0x5a43d4816314ba 0x1a740588a6b11ae 0x1aa426284c30d92 0x1d1a034c4990d2a) (w 0x248c44185090236 0xbac48b84071242 0x68c0a1833f09ae 0x2b441c3837f09f6)) (q (w 0x157c19a827504f2 0x286406985810ba6 0x130c3648a5d1156 0x126434a86a9098a) (w 0x1b242c4806980d2 0x14e014800900a6 0x18a42838bb902a9 0x254c64886c28163))) (q (q (w 0x20a445482050162 0x2f244f6802315ea 0x88c3f287eb0fd2 0x157431489330b46) (w 0x255c4aa89630d0a 0x8cc55b86a90d5a 0x2447e84c50ca2 0x13ac44340c792ba)) (q (w 0x2554582814f00de 0x257416b89570ba6 0x254c35389510402 0x100423f40d3976e) (w 0x13ec0a1827504f6 0x22ac3618329066a 0x20f407ac6b514ba 0x13ac474805d00ce))))) (q (q (q (q (w 0x2554582806f110e 0x254c22e86a911fa 0x8044ae8951176e 0x2db20a4c0d312c6) (w 0x40427d840109ae 0x1ad445586c3034a 0x258c0a481558ba6 0x8043538bb701a6)) (q (w 0x143c28682ca81a7 0x2bd445484971416 0x46c08e81170f2a 0x2f2c26187eb0216) (w 0x18a411189530e96 0x255c49983b505ae 0x34c34a869712c6 0x8044ae80c712a2))) (q (q (w 0x14c43088fd1232 0xa600c80090052 0x66a029c10d0249 0x2c2063c0f309d6) (w 0x8c57a8829040a 0x1f943f587e913da 0x1b0a011c55d10ae 0x2bd4271882b193a)) (q (w 0x303a058c49b1786 0x14d411086b30eee 0x31e45d28cc9173a 0x291455789fd0f92) (w 0x18a4283848f0f4e 0x43618b808881a7 0x1a9a08bc0290012 0x138c09741258ee6)))) (q (q (q (w 0x31bc60586f10346 0x245c2f885eb128a 0x1aa4353830b0992 0x141c296812b0112) (w 0x4be0148009022e 0x5265e9830b1275 0xa4004812f0112 0x1bc400c80d2825f)) (q (w 0x6ba069cbe7128a 0x251437880d3021e 0x1b0c03b84e317ce 0xc2c48b8863127e) (w 0x1a5c34280290012 0x240448117025e 0xa4004814881a7 0x2404480d3025f))) (q (q (w 0x52626b854e81a7 0x58a0b4c5eb0991 0x9e413a85df12d2 0x5a45cd418b8992) (w 0x5fc17541698d4e 0x297419a816304f2 0x1d0458c8c0b1296 0x177c2f585f1122e)) (q (w 0xc2c35386a90992 0x34c014812b0012 0x18820b1c1170a5a 0x297435481690316) (w 0x1c4435381251156 0x45c0b188f9122a 0x34c014812b0012 0xc2c4a541178a5a)))))) (q (q (q (q (q (w 0x2408b8695122a 0x22409780d30052 0x2d4401440d38012 0x279a004c0d30012) (w 0x2b4452e838104ea 0x314034402983b2 0x26cc16b89bc80d3 0x34e2e98325018b)) (q (w 0x269c061c39d0185 0xca41ce8136822f 0x17fc2fd80d3134e 0xdec2c580cc824b) (w 0x1e9c55780c3134e 0x263444a80f315fe 0x17ec35484c50052 0x25642ff85fd11ce))) (q (q (w 0xf408640298012 0xb7465887d8807b 0x269c1ce80c318b6 0xa44c689c901a6) (w 0x17ec01e886f098a 0x2435386a90bfe 0x49403489c88053 0x1aa447384c5131a)) (q (w 0x256401489270d4e 0xc2c4a040298012 0x21bc26485f71216 0x1a9c354852d0052) (w 0x3a406140298012 0x21bc4c68895134e 0x2edc25f809906f6 0x1aa4014899b17a6)))) (q (q (q (w 0x25642ff88e70bf6 0xbe436d40298012 0x1f94412849b0b1a 0x2de4533403d8f6a) (w 0x30449386c309c6 0x1804283803d148a 0x272434285ff0bfa 0x250434b89b30d2a)) (q (w 0x12fc0ea855280d3 0x123c4c688b709c6 0x1e9c2c584fd0a22 0x3cc65887e5007a) (w 0x17f430082cf0182 0x2e6c637403d8bfe 0x2660f284c3015a 0x2ea2066c1d5073d))) (q (q (w 0x33445b851106a2 0x9e404c886f0226 0xf44938c150d82 0x1a44cd8abb112a) (w 0x1a5c4e489b31282 0x256401486850d2a 0x2447386010bfa 0xa630d89e68013)) (q (w 0x24e201ec1990011 0x240a034c93b097e 0x16bc2d68905097e 0x224c0d587468133) (w 0x22d43738ad106a2 0x24244da80930586 0x13144c585c70b7e 0x21b447185070d5a))))) (q (q (q (q (w 0x1a5c2d38765127e 0x216c262890281a7 0x122c1cc80dc821b 0x214c36184e30f66) (w 0x186c50640dd95fe 0x46c42a86c106fe 0x3743d389ef0936 0x132443985070586)) (q (w 0x1a14139885910f2 0x1a5c34a868b0d12 0x43405485a90a5a 0x16b42d785a70d5a) (w 0x37601e800901a6 0x496439800510b9 0x494535829b17ad 0x16a4356810d01ba))) (q (q (w 0x14b406985ad0b5e 0xf400485a70d3a 0x228c43640d38aca 0x285c35640dd9332) (w 0x34c06e85ad024b 0x1a5c00485a70d3a 0x1f1c63840d3807a 0x126c44989ef0866)) (q (w 0x24c49286e7018e 0x1bc42e6890904ce 0x8cc4c582c7136a 0x21b447189a50a0e) (w 0x1a5c34385a70eca 0x21ac5f38872825f 0xb1c4c441378d0a 0x16ec09b84c5131e)))) (q (q (q (w 0x169c35686870b6a 0x16cc163890e826f 0x216c0868907098a 0xb0c02641638b4e) (w 0xb04417404d8c2a 0x5a60d181bb070a 0x309457f80df01dd 0x5a429c87c9148a)) (q (w 0x1bc466b8855141a 0x214c275804d10e6 0x141c1e4820f007e 0x217c43c84c910d6) (w 0x14b434a868710b2 0x200c491403f8d5a 0x16cc1da85070496 0x262449e89b1030a))) (q (q (w 0x169c35684c50d2a 0x2a41398a6a81df 0x242d386ad0d3a 0x30407380b682d3) (w 0x160c55e848b0846 0x2e1c27187a1044e 0x291421984f909e6 0x24c3da88971172)) (q (w 0x251457282cf1006 0xed4083835f13a2 0x99c16381690b66 0x58c01f84c501de) (w 0x169c09786ad026e 0x6434a86870012 0x267201fc0d3007a 0x16cc16388730986))))))) (q (q (q (q (q (q (w 0xfc43568a170792 0x1a74069803f01ba 0x1a5c34380090b4e 0x145eb403f807a) (w 0xc044928077016f 0x1a5c49f812b0a5a 0xddc180892481a7 0x12fc4c585c71212)) (q (w 0x24fc06989990d5a 0x1a5c00485a70eca 0x159401f812b007a 0x23ec03b8cc481a7) (w 0xec180894a81bb 0x1ac436d403b8d2a 0x19e409e862707ee 0xe842258453013e))) (q (q (w 0x122c29b81951072 0x2294271833f03ba 0x2c2c361837f070e 0xb0c44481351626) (w 0x1d242d485a71256 0x1f1c3da8a450f7a 0x126c57a882b13de 0x24c448b81130a0e)) (q (w 0x14b406e803b016e 0x4ac00c86950d0a 0xfc06985af0aca 0x247a04fc009007a) (w 0x376490892b147e 0x2f5c536854d016d 0xc0406e80b792b6 0x1ab404f809900d2)))) (q (q (q (w 0x159406985ad0b52 0x4ac01e80090b4e 0xc2c4844099807e 0xc0449282e50426) (w 0x269434b893f0d16 0xc2c385409f8d2e 0x34e04f86850b6a 0x136356804d058d)) (q (w 0x25142d9803b00d1 0xc0447d893d009a 0x169c356809f0d0e 0xf401f809901a6) (w 0x2dc491403b8012 0x9c58940698d5a 0x1bc415c88a50162 0x247c25f89210a0e))) (q (q (w 0x231c49889010b66 0x1ab434b86951256 0x13419e81130b4e 0x242d3808900d2) (w 0x9e095868b0d0e 0x23ec48b833d1279 0x27c069803b004e 0x1a2c004803f0132)) (q (w 0x13140d0403b807a 0x16a44a888fd12ba 0xfe43085ad0b5e 0x254416385b312b9) (w 0x2554119804d8b4e 0x1a1c0048861007e 0xf401d869712ae 0xec1858932807f))))) (q (q (q (q (w 0x80459e4069807e 0x255c00485a912ba 0xfc01e89330d2e 0xcc409c40998076) (w 0x174042807501be 0x2464109809b05d2 0x126c3de87390602 0x34411b89530a0e)) (q (w 0x23f404c8955009a 0x24cc01f811300d2 0x1a5c01d896312ae 0xf4343868b0d2a) (w 0x26f201dc0090b4e 0x16b42d989a7058e 0x1a1c4d984c5131a 0x169c3538b010d5a))) (q (q (w 0x141808926807b 0x263448589bd01a2 0x21bc2d685af0b52 0x26f2002c941007a) (w 0xc0401385b517ce 0x1a144a08005134e 0x21bc58089b30d4e 0x169c01d8959007a)) (q (w 0x18e433c40058012 0x1ae440f8c69056a 0x207a004c8ef0d6e 0x297450c841d09ae) (w 0x34044f38c09011e 0xecc1d5402791de 0x15dc2bc80370077 0xde2b086150ba2)))) (q (q (q (w 0xf601287e71221 0x136002803f8002 0x2ec41bf82970cf1 0x118c4e685db056a) (w 0xb9c29b868f0896 0x2f0c4f780df0f8e 0x1424477811b0936 0x138c45d884d128e)) (q (w 0x302c0d181cf03c2 0x24b458c806984c6 0x21d40128991009a 0x1400089b711de) (w 0x13ac44c40998aca 0x5ea04fc1c503b2 0x7843d6884d167e 0xfc4968b190352))) (q (q (w 0x23bc43a8099073a 0x1400080251222 0x1244cf403f8aca 0x94488803f0133) (w 0x9a01fc0050002 0x40439b40278d32 0x7d44e640b783b2 0x99450685931176)) (q (w 0xe041c3828d172e 0xe9c22c40d391de 0x73c45d40dd8aee 0x2dc44c80d319ae) (w 0x3be4a380e791de 0x37430a89cd0de2 0x24b405b889909d6 0x21d44c885d5009a)))))) (q (q (q (q (q (w 0x9c4ea856111de 0x144db803f135a 0x52a026c52d0002 0x14d406f87c70e2a) (w 0xa3454684e30336 0x1bc444c8ad10702 0xdc4e680c708ba 0x275428388ef013e)) (q (w 0x14b41e484c7004e 0x117c527849a818f 0x78445d884d0236 0x141c06981a3039e) (w 0x23bc05b889909d6 0x31c4968107928e 0x9c4ea8875009a 0x44db803f135a))) (q (q (w 0x944888099000a 0x251a01fc0050002 0x86c2bd404d99ae 0x24c0cb40998aee) (w 0x23bc43a82ff1222 0x251c28386c9000a 0x116c238412f800a 0x9a45e941358126)) (q (w 0x2f4c4cf4137933e 0x58e27b8432827b 0x12bc06a80070212 0x21c0b4ca09000f) (w 0x285c0f2840f027a 0x23bc43a812f133e 0x4be002899105b6 0x18dc1ad80290ced)))) (q (q (q (w 0x118c63f40298ce2 0x13ac4268509148a 0x68c0f088bb15fe 0x32cc68a80931132) (w 0x273460d891110ea 0x9c2d388ef0052 0x7944cf417f800a 0x24440bf8d15030b)) (q (w 0x9c01489cd1836 0xfc2d3812f13aa 0x144db88ef10ea 0x5fe2e389ac825f) (w 0x141c09a8911018e 0x5fa063c6c911de 0x29b41e48911006e 0x4d6002887503ca))) (q (q (w 0xe6417081ff0165 0x3cc5e18491016a 0x1c4c52281631132 0x126c3de87b50e92) (w 0x251c08d8351059e 0x26b404984031176 0x27342e685bf1222 0x21d4063899f026a)) (q (w 0x2732059c00511de 0x9c01489ad0b7e 0x169c09780b313aa 0x144db88ef007e) (w 0x2c6406989468167 0x185406e40b591de 0x1a405a40c78ac2 0x14b4063889909d6))))) (q (q (q (q (w 0x335a034c8ef016e 0x22ec05ac9470322 0x226427580690126 0x21d409b88ef016e) (w 0x13ac07740699322 0x34e47780b71132 0x2444049804d1175 0x13ac37880d31836)) (q (w 0x13647780b71132 0x1344cf80ad0279 0x23bc2d38069139a 0x21c560406990ea) (w 0x306c20e89110c42 0x1ea40138a5d139a 0x1a44ea86991432 0x264443a88ef0b4e))) (q (q (w 0xea410c857a804f 0x34e1478a9080d3 0xfa06ec10301f6 0x2cc49689b7004e) (w 0x86401d4027800a 0x18542bc857701df 0x17344d689cd0ac2 0x4be1e485a70b8e)) (q (w 0x1f24426845f0a6d 0xd0c5368a4503c2 0x13427581ab139a 0x24c4cf88bb161e) (w 0x22640978911015a 0x1b241e488ef016e 0x339c1098034809b 0x16fc48889ad0ac2)))) (q (q (q (w 0xd61e485a70b9a 0x2734014804d13a9 0x2cc4968027006a 0x1443a88ef136e) (w 0x34ac013c03f0b4e 0x2374234867a809b 0x15dc35b82b5074e 0xdc40e40b38af2)) (q (w 0x17144cb412f9206 0xc640444135920a 0x7940638134826f 0x31e2d3838715a2) (w 0x230c2e28cf311bd 0x4d62d381f703fa 0x225a0b1cbed193d 0x9a0bfc8810b96))) (q (q (w 0x1d7c4534137826e 0x1bb4181818b910a 0xe1c0f282d10a0e 0xb0c1ec809315a2) (w 0x1d1408582ba8323 0x118c0d884e31012 0xb04156883b151a 0x14b41c38945114e)) (q (w 0x62a0cac0930dda 0x2a9c049819503b2 0x65637685070b4e 0xc0c0ca80871271) (w 0xb4c2608006832f 0x24c16d83031276 0x1e2d38087154e 0x1e00381e505a1)))))))) (q (q (q (q (w 0x65c00383031271 0x13409b8191000a 0x4de01f85a7004e 0x646553854b04a9) (w 0x2f9c2c9868d0165 0x2bdc4d840b38c2a 0x4bc09a80b30052 0x172c4e8412f8b4e)) (q (w 0x172c5764197922a 0xe4404c419b9186 0x135c00880150016 0x66c0258c09011e) (w 0x1a6450c8a5d083a 0x58c2b28561032e 0x34d2005c5a7025e 0x4616183d90052))) (q (q (w 0x142400acbf30829 0x225c45c80f309d6 0x2244284875e8133 0x2642de86f71166) (w 0x26742de89968133 0x34540f28099025f 0x26604989671966 0x286460484d70a49)) (q (w 0x34d40cdc6990096 0x26720d3c0930a5a 0x5a20d4c9d11a22 0x268c52c81b783ca) (w 0x66a0e2c0870126 0x66e0498d1503ca 0x69c0cd81c51329 0x169c00882db0132)))) (w 0x23 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,6235476935654840475702),(2,139104931741760),(3,42040912608924236391622295713405796405),(4,42041926865599586876369400678011379832),(5,42041521081215671041163803367295467592),(6,1013416030373167263),(7,761178712884183092),(8,2821358720592212301217439875921245592298782773),(10,72541378893002176572653588),(11,702641815212294172),(12,67),(13,815244448400998452),(14,92915846938676),(15,5050929127631439938276886960119961),(16,344406966280476905670369808126827542339606),(17,172882219891470142024914025162789739749417),(18,1116985623434821720),(19,626455994976894840288429211672),(20,77078356138428975969476770),(21,1044931881915957381),(23,9150400305008338599988),(24,68916889100670197430460564),(26,74961924027086573480517705),(27,1139543212379906248),(29,139101644300420),(30,9150125550796318375989),(31,626455994460376999025307025432),(32,2765538797133985885521241467281076417150246934),(33,11274739765),(35,128450951049373550557331463),(36,1843241),(37,9408979014204631015586),(38,5131927520522129088559845499904024),(39,113263121064073),(40,1520415186689064428679636126422221036425023599162462036088),(41,345768261881412394424427746106644018487446),(45,12806838611272645356257860649059975754556821703070234085613590),(47,2576128479576001395408981136146449),(48,9335137995816191729828),(49,72846082639502608847601817),(50,9150346227178059530305),(52,8560320698774204096645),(54,1031423831812808851),(55,626452369564706728138282565700),(56,8154032886112890044436),(57,1121524407031365686),(59,1139546510713069736),(60,8560081976655388745861),(62,564555368043046983271384285236),(68,1376296),(69,1116978479696379925),(70,76473708707120682972291192),(71,1148557009710866622),(72,4685981958111477964862),(73,869287647687991449),(74,9408965504507206557855),(75,2821198092526025375073323273815974639103705109),(77,9335097462316812542088),(79,41209982773048835322558027308739403829),(80,42374213582136208060268726453097013270),(81,1148550411634647238),(82,76473007604734096521314457),(83,126456790573190),(84,1121489220780081176),(85,614085966009929586025344213112),(86,76472859994752709825937561),(87,9187235209526290743320),(88,626436350190598529596736585748),(89,76473450466229844425842850),(90,2821381859793406331279359533965939745742905373),(91,9334921795541790859417),(92,9335047906772287815708),(93,74959636504734939191738488),(95,74962293160181409944641656),(96,1878068121399910453),(97,32644834507279763644162068),(98,594280736777565310192594911305),(99,344405803003097074292099727719626470924384),(102,1013416030574493855),(103,9408956492908697215096),(104,136904298799273),(105,345768095727895590149356640723328723615864),(106,972865490711109768),(107,1148557009375502556),(108,6235715653377287422097),(109,1139532208941039644),(110,2832532240202920674503529600859564745182847096),(112,345766766337638051617349864107177690767456),(113,75264044891631319927521433),(115,23112760244430239587838247077562892644680324546615),(117,628948804112666883595994980484),(119,9335083935576085668005),(122,12806838605286335129281845590276873837769142204061032035057737),(123,8301904120816986218649),(124,140204444541157),(127,812122821504678280811744927761),(130,6678405983748827086872),(131,344406966037008756217930417881504889372745),(134,9187455922190305001496),(138,5132066174945201663282956435111989),(139,564533302859334660358784229396),(143,190836766530183454110785157814061992641523012283588630),(144,716156463525953590),(145,4685909892268955181085),(146,9187523449798047367192),(147,345768926515665459991283141704777471303812),(148,9187239727969392402486),(150,83569326497816),(151,8855464099249048592480),(152,6678482521300979335220),(153,136904767750198),(154,9335137961177145876585),(155,42040750186220279529213244989042499608),(157,571997214891462477152714293383),(158,136350717116512),(164,1004424226764587062),(167,38387564191842029508689993),(169,54710128814497625532801076),(170,5172640921855542118156317037600921),(171,77077913191360984840945823),(172,5172640919437247721025095785980036),(173,8892402627796626956457),(174,7379458821943284801608),(175,1121531560635736217),(176,8560081976655523029127),(177,1080989266169765993),(178,725163654659670032),(179,136904701575337),(180,2821350557637585800443711014563322795895496840),(181,69217681655484112213950488),(182,316946805938140664084956717085),(183,76472970819332335527469077),(184,9335137994715203707042),(185,9335137994716478775460),(186,626467786025566776830234755204),(187,8892344068356550746249),(188,316951037621262706501235703881),(189,812120101421584147895967621137),(190,1121523860832321590),(191,8855193845888011018268),(192,21270224078386015904499766873299623953),(193,869283245211435038),(194,9150454343808974782560),(195,1085491218207809689),(196,337596998484531842653266002896216002830456),(197,391236205243948521122389475381),(198,2843689419778914652475857894165600485287051284),(199,6442893353),(200,8560158547195238596744),(201,13208440776058035019849),(202,189339732045026619301647373467508523184680708151361589),(203,9372026945722454581353),(204,16712122473),(205,631425893117061757976549015705),(206,42374274429365022004012868541816709240),(207,1067476271956205724),(208,136905372663977),(210,1139538814198784148),(212,594269555763508101983817826400),(214,614086268241384489682369183816),(215,38689205310397979553898518),(218,23112771417947855561690311872348928015883804803127),(219,344403144242869360405726442207436730474632),(220,9187564012436163166344),(225,871548175221081539510446596113),(229,5132066174946197859524928768016408),(230,76472860026277900706848789),(233,106113745019025),(241,31435871762646291093946376),(244,1134994527540666500),(245,896315842253480084),(246,1842008535035191302),(247,1013430876934627488),(248,1144000077460652053),(249,1080994217999302833),(259,1135017066924613713),(260,9187239740613709070360),(263,9335097462319832473769),(267,9335097462319832539309),(270,1062975419631083653),(274,69218419579299602711494788),(276,623987068029811007700732100742),(277,70126110225837436143992964),(278,138555176591462),(281,136904567234713),(282,136905708413129),(286,316951037621258201802096492582),(287,7969898751339095335045),(288,9408924972659309617328),(290,188022797180950),(291,972885832011817093),(292,9113736533433573089444),(294,54709391070850857799221273),(295,1135000025098764425),(301,1035953266741813302),(305,125356876406952),(306,102266259734690),(307,1121522214719889577),(308,614091104387384784523794907160),(309,70126147164357731277897860),(310,1144051205892194406),(311,136900540301401),(315,1144045712428351662),(318,136352327729205),(320,56494339979132717992911096252432031750),(321,1008892088639291413),(322,4685909892268954984468),(324,8560320684479210660004),(325,136902687924377),(327,5152326320672602230556326653649028),(328,1121522216397512857),(330,106390194929467784755159071),(335,1121528813467279513),(336,60452526669340693034958876),(337,4868332962467375985198175712116790),(339,896324634051018772),(343,140204444623017),(346,1085473625552068770),(348,38690312196112147047440415),(351,9408979020801700782242),(355,76473745654669071571763400),(363,38387564205356127261229129),(364,5132066189152810508699465149055048),(367,77078171598925695356076152),(369,616563054571575572791290544228),(375,76471236478569904392044612),(394,99517749108905),(399,16643530793),(402,136905708413157),(405,1080990362527146057),(407,9187491964736656031892),(409,9408965480314997825690),(410,1148557009308385452),(411,38387121451964912892387357),(412,9187523476739907698784),(413,4868253721004279430196851724976201),(416,761166618121928769),(419,2188499424929722790504131432088325851400312707709527400510),(421,626472923812519003786308157492),(423,9150454352606141546608),(426,849265557261980495376026419238),(427,1878056576125435977),(428,1121526065091354820),(429,1148557009375518910),(431,9335083949867857633392),(433,1148557008703971487),(436,139650863194270),(437,140200685854873),(441,1121531562179494040),(445,136905708314793),(446,1121515065813286966),(452,631425893744219545031525990502),(453,9187383865151929393302),(456,887298196832829572),(457,896305396087570564),(458,14631461010),(459,9335137994713458876569),(466,136347495440437),(469,112163609419908),(470,125358017388676),(477,136347495342105),(478,10201538625),(480,42041886283445288870196149593999376408),(483,126457663250566),(485,16711999657),(490,3579082729845963276308),(492,127555161366691),(494,9335169517714511872120),(497,1148550411634647206),(499,42041866001032058441134442351846203512),(501,71637415128356456089854150),(502,42041865852465047040425647382475841558),(507,15053020595190753755202),(508,345766766337638051616501223801196292309016),(509,1121520013615366198),(510,77077913371520365246292130),(514,8301940149613401129108),(516,815247201408401556),(518,23112760260769110112066054624339993792074188619798),(519,76473708391824173130383384),(520,70126110225834137407783044),(522,544987238132531220),(525,74357830281905344559308966),(528,12953452577),(530,77077544396104293640642719),(531,626472620843104238246224789528),(534,98966247489557),(538,136347495161879),(539,1035911484024561719),(540,1026904284635602999),(541,9335137996365679403184),(544,1080947480969355319),(546,7969898762884168753285),(551,38386973837475527985987606),(556,1139540463130869916),(566,900803493190180919),(568,345768094774466334754739725262383628066838),(569,38689205310397981835845663),(574,138551350992951),(577,136905708413097),(578,1144046262788145326),(588,17114800360),(600,8892375574860163776647),(601,1540287702308691987),(604,16913072217),(614,138550545686583),(617,1040457421158785193),(622,3449175),(624,125906632220841),(649,74961702855362755492569208),(660,1071984270166769830),(669,136904767946806),(675,8781690621112601616550),(677,869296994543542434),(679,119860593524790),(682,1116976278525190199),(684,125359158239381),(687,140204444623079),(689,1148555359436914878),(698,140204713058509),(708,684616416888258584),(713,139104396026043),(714,77078356052839139217055897),(715,136905171460325),(716,864790092622331959),(719,140204444623077),(769,76171182140357687318487176),(770,1144045712428294318),(771,1085494515534733448),(772,1040433780048076967),(784,1080994217999302828),(785,9076883578782177681577),(786,76171219038349435975631020),(794,13503521126143398363182),(808,136904701452441),(809,1040442026653720711),(849,69218419633349396719222920),(882,140203706269886),(883,126454441230359),(895,1751936540138848260),(896,16911867929),(902,1842008532686258180),(911,3547409),(913,14499618272979467206722),(922,27808540622222377347088392),(923,9334921795541790883988),(924,3547417),(925,21270224078386015904499766872292966448),(926,911162558709727164257830248496),(928,1482915),(931,250092300385911634847986851862),(939,105561236963353),(942,4722803382067185057812),(948,1144046261780881473),(950,21103725755664602793293956060455157782),(951,631425591254555267487008948396),(962,2150187984958800258232302042628102),(963,17614339972782491530958064045432913926),(964,1026900988382969956),(965,252563344724350999821138575364),(968,38387896215216009163317279),(969,2941269),(972,864771401797632064),(974,138548264091780),(975,1143994578694602878),(978,1121523865060425782),(980,9408979023553701093538),(981,631422266339602912440227274914),(987,16644571177),(991,80273342496822),(993,1540287703315718166),(999,3514721),(1000,684627416702812184),(1002,1008886589873487968),(1007,3481957),(1012,3481959),(1018,71939646596761015184359593),(1023,972869339471618183),(1029,463926291855605782),(1033,16643432489),(1039,1117012568181407864),(1050,1031423831812767891),(1055,871548175221081539510446325777),(1056,8892344063958369771673),(1074,12080586817),(1080,188022796787734),(1092,9335178452886828007444),(1105,136904768757913),(1110,8892402610751847866504),(1124,70126110225834137407889544),(1126,1035953266741813289),(1128,9408924974859943280809),(1136,1035937876733272169),(1142,3837377681476855341064),(1146,1535784104560762918),(1152,8855473082259450224692),(1172,136904701681880),(1178,1008928926910234782),(1191,8855464075059792781364),(1202,981897982155882520),(1203,9372026978707803414633),(1205,1080989263015518262),(1207,9371972920119112179817),(1209,8412616104406569263134),(1212,1080989268317249641),(1216,1026930674324283446),(1218,1135039062794510441),(1249,188024609292310),(1260,11275280449),(1261,1540287703919870025),(1263,1080990362527146038),(1264,3579091737046694469654),(1265,85772107956245),(1266,99517144998021),(1267,1148524020670759074),(1268,69823140833611887920095368),(1269,995377437574103062),(1271,3383639),(1275,99516809453721),(1277,106390195001530327132381216),(1278,3383679),(1284,8301940149613870915732),(1286,869299742987010207),(1287,7969862721992052097160),(1290,977365239832772680),(1291,977347096280104984),(1292,17114833116),(1293,136903694819497),(1294,54407307126829604659429416),(1296,9150310206077084893214),(1301,38690312137562603112677408),(1302,38690312137562053356797984),(1309,140204444491929),(1314,3416405),(1319,103668968123693699798007840),(1320,38689205319407381657468960),(1325,74961665718648338935627924),(1326,17114833132),(1327,115457138711704185023766583),(1331,16577372308),(1333,8006697660043565269044),(1334,132504104542368),(1337,13134635780416750518308),(1338,139104396026076),(1342,13208364209916567396425),(1343,9408979020801700700329),(1345,1148524019664019609),(1347,1540300897455104031),(1349,1148524019999645844),(1350,1139531663883485346),(1351,188025011970118),(1352,1116972980930379896),(1354,139104395829405),(1356,31435797993684394429415444),(1358,8855464059666629992472),(1360,6641553030194527731764),(1362,123153423269953),(1363,127554691555464),(1364,16980336797),(1368,66796988920401885345120297),(1369,14093889002891899527230),(1370,9408979014204630778016),(1371,17114800344),(1373,139104999973021),(1375,1080990362527146085),(1376,8560158544446727987336),(1377,1085473625820438688),(1378,9335137996364538290345),(1379,38689205319407381657157654),(1381,8412616116501197168692),(1383,8892235973167320187016),(1384,106114684526745),(1391,9371972933313453039716),(1392,129662016957052695440130080),(1393,16912728087),(1394,1540300898059354182),(1395,2793801),(1397,9335097462319832735908),(1398,734156016010969188),(1399,139104395952301),(1400,1135032463845695593),(1401,38690312137560402881421341),(1402,3514711),(1404,12147990675),(1407,1531277205525930013),(1408,16712007911),(1409,8892344063958235553945),(1414,76472859994752709825937568),(1415,139648580722783),(1416,1531279404817907785),(1421,12953444519),(1422,12544920962997009711124),(1425,125357747904566),(1427,812122821504678280811744927752),(1429,1080989261941514281),(1431,3481969),(1435,8892402623947866505385),(1437,316941969976585270536979087391),(1439,3481929),(1444,1531277205526126660),(1445,98964167098393),(1446,16911966233),(1451,85768417288246),(1453,95668787273862),(1457,139649252048961),(1459,139102986346644),(1460,9187383865151929393300),(1463,72845455238512379174199438),(1466,16911966261),(1467,136904768561305),(1471,1135039056150732897),(1475,38386641715003663019458591),(1477,1531362973674307652),(1479,1531279404549349396),(1487,1013420427815624854),(1488,1148524018724503697),(1491,99135754595086069412732996),(1494,16712081639),(1496,9335178533707510562978),(1505,423388948413464596),(1506,12148162581),(1510,99517748977817),(1513,1843368),(1515,1139546511518761141),(1519,16712122457),(1523,139105000104165),(1527,257522661258169927714497413142),(1529,131951999451159),(1530,123708011577497),(1531,126457663250583),(1534,138553767559237),(1537,136347495243801),(1540,1148557009710989502),(1541,1139536064815734952),(1548,3800484193328966434857),(1554,38689205319407381657157652),(1555,16980345019),(1557,487301631484059930168359232224634370834436),(1558,123625209237920110642372614),(1559,981897982156210240),(1561,106390195064589518612693065),(1564,2190757759251544668352068463411268),(1566,2292182188181463838263381710028846),(1569,3800484191129942917140),(1570,33853944744784538091667500),(1572,1720445434923409502),(1576,15385039469419541471257),(1578,1585336894332870685),(1579,16711999717),(1581,1603340298196131908),(1583,140204713058477),(1585,9335169515514481582200),(1586,106393183302011025042898976),(1587,12953452607),(1588,9150670547930928717944),(1591,9335079428127093751968),(1594,1878059875465732164),(1600,1148539963522293935),(1602,112163609419913),(1604,16980590685),(1606,631424986976153428354602909855),(1611,11275280409),(1612,135801834021017),(1613,9408852893622244491421),(1616,8302034751047723458720),(1618,7969898751338826858641),(1625,9408708765239559299225),(1626,3579091737045083799572),(1627,1860043277463175241),(1628,38689205319405181090373652),(1636,115457138711699237825658942),(1637,76169743042074924440166532),(1638,1540297599322873887),(1641,38689205310397979553931286),(1642,8449514117048363720852),(1643,38689205310397981164560413),(1645,623990696688986379089479933980),(1646,725165861937528862),(1649,138553096519884),(1650,9408884439714182586569),(1651,125906229469332),(1652,1148555360108077278),(1654,8892344063956893376623),(1656,123315119627687931564097602),(1658,67798375982450341819159346552366448702),(1659,59847953106111429574983815),(1661,1085473624411054233),(1662,1085491218207809693),(1663,16912424985),(1664,140204712960173),(1668,16912425013),(1669,16912908409),(1671,631425892784853724866494611604),(1674,1148524019194282144),(1679,8892362075606959333524),(1680,139646433435673),(1682,12148039828),(1688,1139534412930850969),(1692,16912425025),(1703,229260187877474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26646b8087154d 0x420d3c6450b39 0xb6c2d3800b0132 0x172c5f389b48023) (w 0x10520e2c6b5119a 0x266427585090dce 0x224c0f288b501e6 0x24246598d150126)) (q (w 0x444dd88e3038a 0x9c01f804d026e 0x2cc2e2886a8023 0x4d42d3886710b6) (w 0x248c2e288f8809b 0x2e2c2178786826f 0x29144fe86d9145a 0x1f243e380450196))) (q (q (w 0x2b1c29c8a2b184a 0x261a065c5070dda 0xcfc06581e5018e 0x68c15a84e306fe) (w 0x4dc63782631816 0x3bc48f40c7826a 0x185405985790aee 0x4d402680c70ac2)) (q (w 0x9c01f85a70032 0x172c439404d8022 0x172c47c40c790b6 0x2fcc5e140ef9256) (w 0x1cdc1c080df141a 0x2b1a09ac561042e 0x4d40d181cf17e6 0x172c04441358a0e)))) (q (q (q (w 0x1bb42758135026f 0x2dc0bf81630b4e 0x2fcc0388a8c826b 0xe0414688b901be) (w 0x7945fa80cd0e6e 0x4dc2b08217133a 0x1d040b185a7026a 0xfc02680c701de)) (q (w 0x245a026c011004e 0x1bb4038c4eb19ae 0xe1c45288831542 0xb0c42e809315a2) (w 0x13ac0828b66818f 0x33600c80cb09c6 0x259435c84f10d85 0x2b1431c863b04ca))) (q (q (w 0x21a423b843b166e 0x68c4338653019a 0xb0c1bf833f14da 0x50409d8016819b) (w 0xa8408180fb0286 0x32c27184eb16ce 0x3ec17340178346 0xdb410882d50faa)) (q (w 0x21c329860704ae 0x24c05b8017130e 0xdfc19f80cd17ea 0x169c00c80c714da) (w 0x1b240088027007e 0x5e02682c30caa 0x31c00b821300c1 0xfc2d382c307b2))))) (q (q (q (q (w 0x5e0268011004e 0x6c448b84e31675 0xb041568839151a 0x2b44038888280c3) (w 0x18604988a500c2 0x248455084c102d1 0x1bac452851100c2 0x247c4958093010e)) (q (w 0x1824128406190ba 0x1384109820f0a96 0x335c4a240718ac2 0x31e45c889709d6) (w 0x3362758cd71279 0x31c2de88b31122 0x2dc09780c78dda 0x1c454e80ad0126))) (q (q (w 0x2162030c5a700c2 0x5c03040ef8132 0x1340778011004e 0x26d200bc03f0b4e) (w 0x169c46685cb0166 0x319c065404d91c6 0x31c27581ab0586 0x24c0528999116a)) (q (w 0x224c0268909015a 0x238c4c58925016e 0xfc00c801710da 0x26c200bc011004e) (w 0x265448a80b30b8a 0x24d2026c5a70052 0x302404781e5039e 0x12c34c8a19156a)))) (q (q (q (w 0x1d040268163032e 0x714484400b8016 0x2e00580619376 0x99420a82d51789) (w 0x181c28484eb0236 0x21c4d1894b1582 0x24c444e88bf03ca 0xa45688387132a)) (q (w 0x253a063c0930586 0x2972082c9310336 0x259c50c8595033e 0x41405680b700e2) (w 0x2692063c5a7018e 0x24940528a7f157e 0x3bc06389bb1316 0x4400b85890016))) (q (q (w 0x2e013803f0b4e 0x23844878037120d 0x85401d85768023 0x5e2b081730c2a) (w 0xc0c56f818b132d 0xe1c4b981e50a22 0x5c435809315a2 0x1b242d382c307b2)) (q (w 0xee1818944806f 0x13ac0654037806e 0x265c44881a3067e 0x2b405b8a6d06fe) (w 0x5c1ec892310d6 0x1c2063c0190586 0x31c495897911d6 0x25ba01bc5a7006e)))))) (q (q (q (q (q (w 0x31e2d38029002e 0x25e4439819b13a1 0xde01b8aed018e 0x784209843d0901) (w 0xe1c33d867703ca 0x2694161861514ea 0x169c01b832b10da 0x173c2e485c30022)) (q (w 0xec49540378792 0xfc01b800a8077 0x172c4da400b804e 0xc0c4b540279212) (w 0x269c05989bc806f 0x169c47385c50b96 0x266c37682b8807f 0xe1c4e481e51282))) (q (q (w 0x22dc2fe82c30052 0x652063c8e70126 0x272449380070606 0x16f44d3819b00e2) (w 0x242c04380c7137a 0x26cc43788e7007e 0x144e080010b4e 0x269a003c00b131a)) (q (w 0x170c48589bd002e 0x1c1e485cf0b92 0x27044d980010b4e 0xf2003c0050016) (w 0x1f1c632400b9382 0x126c14b89ef0cf2 0x141c4a3811b06da 0x138c1bf899f1176)))) (q (q (q (w 0xad40d181e5039e 0x24b41318c6f1816 0x9443a86c90016 0x264447780b31382) (w 0x24b403b87a8807b 0xf44ea894705fe 0x24444c888ef0166 0xb9a01ec9c1004a)) (q (w 0x1b2c06f87b51a9e 0x46c3b68bc30936 0xcfc4a3822319ae 0x267c45d8b0f13aa) (w 0x73c3d484e306fe 0x302c15a889903ca 0x98c05b8c6f00ee 0x26b42ae800b125a))) (q (q (w 0x23bc43a803d0bce 0x270401289111322 0x31bc0118184807b 0x27040128911135a) (w 0x1bc427580e68047 0x4f447780b71132 0x9443a80190046 0x2734005892d1382)) (q (w 0x37c0c64023807a 0x22ec17584d70236 0x73c13c899f09f6 0x2dc637862103ca) (w 0x286452e841d11de 0xb2426b8c80807f 0x7940f0837f09f6 0x2ad4680804b00ef))))) (q (q (q (q (w 0x297450c841d007e 0x2dc4a3802313aa 0x9401e800b125a 0x2e47788751382) (w 0x16bc4e680b31359 0x8e2d388ef0b6a 0xf627580b51259 0xf407984351785)) (q (w 0x1424568889909d6 0x24c45d82690586 0x6da01ec8ef10ea 0x1444238899f142e) (w 0x24b44c880870d92 0x21d404988bb0236 0x3cc1ea403f91de 0x79444c84e3133e))) (q (q (w 0x275468a8cb31432 0x24c45d811b007e 0x251c49688ef10ea 0x27342d489ad014a) (w 0x2c0118911007a 0x26444778875000e 0x2cc435400b800a 0x8e42c886710e6)) (q (w 0x230c48780b3120d 0x2cc459403d9206 0x104c33d403f915e 0x2d630a8a7508b2) (w 0x22444cb8adf0199 0xe1c0f2803f016a 0x42d382c315a2 0xea01fc6c90126)))) (q (q (q (w 0xfc4c789ab014a 0x2d415f89b08077 0x2b441c3837f03ca 0x3cc00a403f8586) (w 0x142444b892b09d6 0x22e40d48cb3014a 0xfc4c789d11356 0xf407780930076)) (q (w 0x16ac00085a70046 0x2c00085b90b62 0x103c45d400b800e 0x22ec284809e802b) (w 0x8e0f281cf133e 0x941c385b3069d 0x1c01188131222 0x1443a89c10016))) (q (q (w 0xe745588c0a8047 0xee2dd82390aca 0xad45fa8107133d 0x4f201fc8ef0b26) (w 0x8e401f89cd05ae 0xfe01d89ad0b76 0x12c5f3841d00ed 0x297450c8ab51a02)) (q (w 0x26b401f89d50d6a 0x23bc05b82390076 0x26b41cb89cc8077 0x244400e85ad0b66) (w 0x1c011892d0076 0x1443a89c10016 0xee2d982d68047 0x2c01185b70001))))))) (q (q (q (q (q (q (w 0x176c0144007800e 0x1c00283ba8017 0xfe1dd80068047 0x2aec1df84cb07d5) (w 0x31a4004881f0d82 0x2655485db152a 0x1de0028c03000d 0x2be44f2800901a5)) (q (w 0x2132004c08d0bc6 0x79c0d18a2100be 0x1041f6899f161a 0x2704003812b0226) (w 0x27e00288ef12f6 0x1b2400488990116 0x2344d680070256 0x2b02004c005128e))) (q (q (w 0x37c39a862100ba 0x2a2c271841d0346 0x28640058a5d1a2a 0x251c089800913aa) (w 0x1dc48885e3011a 0x23bc0038023125a 0x2600289b71322 0x2ca05ac3bb1259)) (q (w 0x8451040b38bce 0x44c02083ed133e 0x16a44e68a6d128e 0x8c496808d135a) (w 0x944bd80070256 0x144e080771222 0x26b42d489cc8043 0xc04496808d14fe)))) (q (q (q (w 0x9401089d5128e 0x270400380771222 0x240028991000a 0x8601f892c8013) (w 0x24e44a280b31279 0xc6c5a540239196 0x11dc5628a0c807f 0x60c49d88a70706)) (q (w 0x43c45b408d8586 0x83456380cb141a 0x1bb45b382eb09c6 0x1b9c4e140b7867e) (w 0x209c58d84dd0836 0x1ae450686d706da 0x2bbc342868d0d5e 0x37c61284e30d86))) (q (q (w 0x1b2400085a7016e 0xcfc53681a30dda 0x8a05bc2c306fe 0x2dc2d580c7861e) (w 0x2de00c80010112 0x2de05b830f1289 0xa5c20d8b371331 0x1a4416a82651636)) (q (w 0xbac17380b9041a 0x37c0748b6714ce 0x60a05cc2c306fe 0x2c2065c113021e) (w 0x1a7c4c0893b19da 0x15942d580b9061e 0xb0c06580010b4e 0x2dc64b80c714da))))) (q (q (q (q (w 0x2512058c323007e 0x212c44b80e900be 0x79c0ef81a31172 0x243c4ce8b0d001a) (w 0xfc05b80b1137a 0xb0c1ec405f8646 0x169c02f88c311d6 0x25aa02fc3230002)) (q (w 0x1c62d389df00e2 0x195401f80b191f6 0xc3c465830f0002 0x18202fc32300be) (w 0x230c01e804d0b56 0xa4498404d8b4e 0x2c49f4029924a 0xa2005c94b1272))) (q (q (w 0x42d385ab0636 0x26c405989948053 0xa601480c680c3 0xf640148a7f1a41) (w 0x42d3804d0586 0x28644f58a8a8053 0x251408983011256 0xa6014890f13a2)) (q (w 0x1b8c047841d0291 0x1a640258a1914ba 0x252c4ef896b0d6a 0xa432a830f009b) (w 0xc3c058408f8002 0x1a4c26c83948163 0x238c35a86990d86 0x4c0fd81fd11ee)))) (q (q (q (w 0x17c01485b1011e 0x24e2009c3230002 0x169c1878089011a 0x141c28883230002) (w 0x3445c40298026 0xc8c014890f133a 0x3600985070a22 0x3432a80b1007d)) (q (w 0x231a006c3230002 0x343a080298636 0x241878006801b 0x2e005896a807f) (w 0x42b285ab007e 0x17e0038009001a 0xfc01186550099 0x24006800100be))) (q (q (w 0x1c0048029000e 0x16ac187800a8047 0x9a005c0010aca 0x19542d8804b0ac6) (w 0x245401e89070d6a 0x29fc03040278b4e 0xa418780708053 0x13f4000800b004e)) (q (w 0x4c00680230e82 0x2600380090646 0x2e4d585b11349 0x2492006c0050041) (w 0x169c565892b002e 0x170c2db80110636 0x3400085cf0b92 0x3600483c9000e)))))) (q (q (q (q (q (w 0x267c08983ed035d 0x77c4a384e31176 0x22c39b8b670392 0x4e477812b01be) (w 0x267a00bc2130511 0x10444c83ed19fa 0x25ec0958113013e 0x16fc4e680070026)) (q (w 0x342d38017135a 0x244401280090792 0x251c00289c100ee 0x16cc4db4013800a) (w 0xc3c49e4021806a 0x173c1e48011002e 0x42d385c30b92 0x24003800d0026))) (q (q (w 0x8453f89cc8027 0x251c1858911004a 0x144e089d5016a 0x1e0098009000e) (w 0x5c4d88a7f1355 0x170c2d38011001a 0x1c00085cf0b92 0x1e00483c90026)) (q (w 0x14003859912bd 0x69a004c0071266 0x3634c82650c12 0x19bc546855913d1) (w 0xf0c11886530a52 0x102408180fb0f32 0x233c43080870c0e 0x255c2b2875711fa)))) (q (q (q (w 0x242d385c50b56 0x257c00085c312a2 0x19d2008c007000a 0x994617863b08d2) (w 0x233c5f385930d6e 0x85c2bb83a70c2a 0x16e44a889570ac2 0x4e30a85a70b9e)) (q (w 0x15e4010c68d17cd 0x185400988fd0426 0x42d3801112aa 0x24002800712be) (w 0x233c05288608023 0x25544a8875711fa 0x25742e585bd0b92 0x257c00080090022))) (q (q (w 0x4ea002c005000e 0xc14002400780ea 0x4618880048013 0x140088305122d) (w 0x75c65240118112 0x8e02985968027 0x165c49f40278242 0x2b82014c6270c52)) (q (w 0x1cf439d880506e2 0x154a01ac45d0de6 0x7f41af403d85be 0x1063788c32807f) (w 0x1022025c38d0f15 0x1304031404d9a4a 0x17e0d9844e80a7 0x3142030c38d0f09))))) (q (q (q (q (w 0x128c14240638976 0x1de2fd8c3c80e3 0x5e2046c5e5058d 0x1bd40c0408f8b66) (w 0x2c61c68cf4813f 0x49a059c4010311 0x16b453e40b58982 0x2e61ce8c18816f)) (q (w 0x2c2063c4a30eb9 0x40405940b19892 0x14182894a8167 0x297413c83348197) (w 0xc1449c40cd93ee 0x1458085df01cf 0x1a5c1b940ef8112 0x3d2082c3c90092))) (q (q (w 0x5ec42582ef028a 0xe7424887ad167e 0x2cac06689ab133a 0x4145d68ab71476) (w 0x1bf415140f58792 0x19541b7893d1276 0x28ec0668009020f 0x1407a8655020a)) (q (w 0x3bc06580f90792 0x3d618380048197 0x2bc44086fd02d9 0x16fc07a885b00de) (w 0x141ce855f121e 0x3e448340af8b02 0x32c47d8915015e 0x12057c01101de)))) (q (q (q (w 0x1a1c04640cb863a 0x2d8c002408d864a 0x3e618e885e81df 0x2240048105800a) (w 0x4861b08bb0821f 0x2adc26280e70219 0x3bc002810f0256 0x24f42cf815481cf)) (q (w 0x28ec24c8c890172 0x1ad449f80cb10be 0x2e3a086c005060a 0x434077412791ea) (w 0x4405780e70112 0x39e038888c815f 0x24e4002865101f1 0x27c009883a81f3))) (q (q (w 0x326411a89450c52 0x16bc03888850202 0x4e2628507000a 0x1aac64c8cb91109) (w 0x217c262801300e6 0x1428386f50196 0x63c07c893f1272 0x266403888928027)) (q (w 0x3e6038889680e7 0x4400283050025 0x17c45bb4013815e 0x4e0098088821b) (w 0x49e621823b024d 0x265c44886f515e5 0x171c09381e2825f 0x24f4591893f0a0e)))))))) (q (q (q (q (q (q (q (w 0xf240468bad1276 0x4d619d899c824f 0x24f401884e3029d 0xc410c80268063) (w 0xdbc66e810113ee 0x24ec283808f127e 0x143648769128a 0x4d44d54027914e)) (q (w 0x1ac403b80c28063 0x1b6436b862f0cfa 0x1de5c787a713fa 0xc2061c3c91645) (w 0x2a6403b81ff13ee 0x1b5c1d8867d0d66 0x1e9c4f789fd092e 0x1b243b4836f171e))) (q (q (w 0x1de061893d000a 0xa8a061c5071275 0x1da41e4836f004e 0x2f4c3648305024e) (w 0x217c49e80050692 0x1dc00283050196 0x32c00c885f0186 0xc145e981271656)) (q (w 0xa401a4077800a 0x25142e682a51276 0xc145e981270186 0x4c0448077000a) (w 0x14ea009c011015e 0x17dc49c40778be6 0x26341a040af8a76 0x32e09580a88187)))) (q (q (q (w 0x30a057c0af0025 0x24c2061c5a70bee 0x2bc093c49905fa 0x2be00280130186) (w 0x4d648b83130009 0xebc41384dd151d 0x4c09a80a8826f 0x4d417e8004826b)) (q (w 0x42c0b2838a8277 0x1f3c24d8c550386 0xae4413882b09ba 0x141c49589010db2) (w 0x29ac32881a10ed2 0x217448f834b143a 0x4d41a280f50276 0x8e400280af0d92))) (q (q (w 0x30c29d40af8026 0x32246124135800a 0x1bd428384830d0a 0x5064a2813b800a) (w 0x1efc03a809b051d 0x22120a1caf913ca 0x1424c814300e2 0x934112413b8276)) (q (w 0x13ac04d807500fe 0x742d48c25127a 0x50409d8941127e 0x70437a850705b6) (w 0x4d449c893b000a 0x4d600280c307f6 0x25044a285a90039 0x1314052837d127a))))) (q (q (q (q (w 0xb6c42f810d0132 0x1406181351272 0xc1c09ac013015e 0x2ddc43c413b800a) (w 0x30c24c89950276 0xf0209dc013000a 0x3e20a0c10d00e2 0x504439815f1932)) (q (w 0x50603a816a81f3 0x3e404d803f014a 0x21b201fc0050186 0x742d4807107f2) (w 0x195416d886f10d6 0x104409b8cc881f3 0x38c64c821100e6 0x19440af84c5010e))) (q (q (w 0x141c296849901f2 0x21c0a040f98dea 0x30c01f80f90136 0x16a44c7403f800a) (w 0x326400f84831316 0x74073898913ee 0x572073c2db131a 0x219c073809b00da)) (q (w 0xfe00280c3007e 0x492073c5a9132d 0x4ec1a280f5007e 0x1406180af026a) (w 0x17fc08b403f8026 0xd02057c3410bf6 0x16fc1a040f598b6 0x3d207cc9c913a2)))) (q (q (q (w 0x3e424c81178b4e 0xe745c787ad0fbe 0x269c1a040f9800a 0x12641bd85a7024b) (w 0x1dc07c894b0d2a 0xbf442e4077800a 0x16b41a040f9800a 0x126409ac9c904da)) (q (w 0x45c009803f000a 0xe745c787ad0fbe 0x45e01f8013000a 0xfc03b81270009) (w 0x17b409240778026 0x1408b80770b4e 0x16b409940778026 0x4960028341022f))) (q (q (w 0x6843d285b31289 0x16cc0468944824f 0xd040928133127a 0x4964a083c9000a) (w 0x2be2d385ed015d 0x1405783070249 0x140578116824b 0x59401188a6822f)) (q (w 0x9140e182950216 0x1e9c52289ef0f92 0x141c364876906de 0x4de4a2893b08ba) (w 0x198c29e83750db1 0x2bd459787c71056 0x2a3c30587b913de 0x12441cc83cd06b2)))))) (q (q (q (q (q (w 0x141c22e893f026e 0x24ec09185b30052 0x2343b48917128a 0x1b241e484c9127a) (w 0x45c00280af024e 0x48c261885e8247 0x49400280af024e 0x48c4a083408247)) (q (w 0x2eb44954123800a 0x16fc17e8127924a 0x3d400281230b5a 0xe745c787ad0fbe) (w 0x16cc4394137800a 0x13240b381a110da 0xbf4491413b8792 0x526002808d0283))) (q (q (w 0xf240a482fd1255 0x52609b80050246 0x8a0aac2e30f11 0x70c62a810b02ca) (w 0x20ac26e87cf048a 0xae436c88a5104e 0x2494011c5970c4e 0xdbc283814105fa)) (q (w 0x1bcc32a83450d92 0x50417e89208283 0x49409d81490b66 0x1dc09b80050246) (w 0x312209bc013007e 0x30428386f5104a 0x18042ff89271336 0x48c00281370682)))) (q (q (q (w 0x306009803f00ee 0x48c06088a301f1 0xfc0578077024a 0x1203bc0050026) (w 0x1ca060c9b1026a 0x7fc4fb8897175a 0x18d412c8c450ada 0x14d427487230fe6)) (q (w 0x1b641d883cf0cfa 0x2b945598c4914be 0xe7428386f500e2 0x1f243d687df13fa) (w 0xd142df85ad148a 0x1e9c4f78019000a 0x2eb44ce4073971e 0xc1c09d80731332))) (q (q (w 0x30408b85ad0b7e 0x2bc24c83c904ce 0x1eb43ef80f5000a 0x1ce002839d171e) (w 0x40c07d814502a9 0x1a5c0b381b505d6 0x326424140f9934a 0xed42d9812f1356)) (q (w 0x24f4183813b01f2 0x265c4d386f50682 0xf2413380c100e6 0x1ce00280af0932) (w 0x1408b85ad086d 0x2e3c3d687df01ea 0x24f207ac005073a 0x228c1e580f50872))))) (q (q (q (q (w 0x2bc03b826700e6 0x14009803f0792 0x248417f893a8027 0x7cc1c3403f920a) (w 0x2f4c01f40738d82 0x4b203bc0130946 0x216c00984a90946 0x24ea057c0130952)) (q (w 0x2f5c35440f5860a 0x261c08686ad0bd6 0x45e25184a50942 0x4c03b80af17a6) (w 0x1dc137801280ef 0x128450d8986815f 0x4c25184a500ee 0x25440f280728247))) (q (q (w 0x17b436184f505fa 0x228c06880a90d0a 0x28740d081230d52 0x128c25284a1015e) (w 0x1dc11c80130952 0x26c073801a80e7 0x21c4cd8999133a 0xb6416d80d10bee)) (q (w 0x6e0b381a10412 0x12a4251807700e6 0x4e00984a1094a 0x1b92039c5170a25) (w 0x1de31e824102ae 0x23bc06b817118c5 0x2be1d2892c8153 0x39e00980d7800a)))) (q (q (q (w 0x48e42082a71605 0x12a092c3a50009 0x26da096c62d0c52 0x4c4a3412f81ba) (w 0x4d42aa8004826b 0x1edc48841378026 0x4c002836f0277 0x6b428888ba8283)) (q (w 0x48e1e489d50246 0x2be402684b11521 0x2264080814593ca 0x21c091899f00e2) (w 0x144e681410bea 0x4dc00989d501ce 0x279457c80d28247 0xda402882ea81a7))) (q (q (w 0x267c50a81ad00a3 0x374069889900e2 0x1942d385a9136e 0x159409186550282) (w 0x14073836f1382 0x4dc1e4801313aa 0x26b4052813a81bb 0xdbc477813701ba)) (q (w 0x376009800501ce 0x27bc0558a871175 0x2e3c03887a71132 0xc144888397135a) (w 0x3744c8813501ce 0x27544cf8137000a 0x2bac64241238026 0x158410984d30136))))))) (q (q (q (q (q (q (w 0x169c2df89ad026f 0x26dc182891100ca 0x267c09189cd0122 0x4d41a280e71382) (w 0x3744c889d5000a 0x56c02641238026 0x207c23586390166 0x2fc27a84f100e6)) (q (w 0x46c4db88bb03a2 0x26b41ce85ad081a 0x1403285a7072e 0x1ec0ba40739382) (w 0x84c04d856109a6 0x16fc2d989ad136e 0x1942d38073139a 0x48c1838bd310ea))) (q (q (w 0x275409a80dd1322 0x39c00280131382 0x2ce1998bb080f7 0x5608d81130029) (w 0x1ad41b1812106b5 0x136c25880b2817f 0x40c40f868b1522 0x1dc50c8c8d01f6)) (q (w 0x21d406780871a1e 0x1ad408d81131176 0x24442ba894718be 0x16b44d6407791de) (w 0x21d405f8397136e 0x23bc08d81131176 0x13ac66940b3928e 0x8c41e18cf6819f)))) (q (q (q (w 0x40c2318a91109a 0x1f24026853f01f6 0x123c27e8a45084a 0x6f427589b7184a) (w 0x2ac4d688990b52 0x14b437e8087014a 0x44c00a88bb10ea 0x2644477810b0236)) (q (w 0x27040028065128e 0x5600980e700f6 0x27ec548803900c1 0x1f2407d8103093a) (w 0x1e9c522804d13de 0x13d41c44039812a 0x26b450c85a909e2 0x1864cf88ef014a))) (q (q (w 0x542d380771399 0x27040a0823900ca 0x1ec073800506de 0x2c0a00ac0131322) (w 0x285c055c159048e 0xe5c02d899f081e 0x251c1838875033a 0x3764c889c1139a)) (q (w 0x83434882d50019 0xe2006c9f7179a 0x123c45d84fd0a0a 0x13ac0638473158e) (w 0x226435a86fd037a 0x26b42d489b7001a 0xc1c43a8991014a 0x169c00a80dd128e))))) (q (q (q (q (w 0x5044e0800500ca 0x4c47780e700f6 0x1afc20c83f4801b 0x207c271846f0073) (w 0x13f428c85151786 0x344cf8a1700c2 0x251c1838875010e 0x39c4c8801501ba)) (q (w 0x1942d3807b0d6a 0x4c4e080050282 0x26b409b89b6801b 0xf242d385bf0b66) (w 0x26b464480a0802b 0x251c1838875072e 0x3400a89cd0166 0x1ec35a814100ca))) (q (q (w 0x4c4e0800501ce 0xf60f7803c801b 0xf41ee85191941 0xf64cf8991084e) (w 0x4c00684a30279 0x1ee0f2827c80cb 0x5a2057c013015d 0x23bc057895f01ee)) (q (w 0x21c251899f0942 0x21d4252899100ca 0x1ec009800d0952 0x21d4251899f125a) (w 0x1ee009800d0952 0x2be58182470169 0x264405281ad00a2 0x1ec05684a1094a)))) (q (q (q (w 0x128c4cf84a910ea 0x275403288ef001a 0x16a409740518026 0x128405789cd00a2) (w 0x26b4251899f035a 0x23bc2548875014a 0x169c00684a51322 0x270403282db005e)) (q (w 0x2aa028c07b0026 0xe440f40ab814a 0x146428a85430a92 0x169c05589cd00c2) (w 0x257c03d82db02a6 0x1ad401e840f03ca 0x2644032808700a2 0x128c2528875133e))) (q (q (w 0x23bc00684a10952 0x21a2006c0131382 0x4e08784a90946 0x68c0eb8b57158d) (w 0x20c0a681510216 0x16d4314809f1076 0x141c47d893f128a 0xe418280888073)) (q (w 0x194426280df01de 0xe6002810d0ed2 0xe401ec0f51209 0xe6009800d000a) (w 0xe42518117007d 0x12944c340398026 0x146077803f8946 0x16ec05c806f16ad)))))) (q (q (q (q (q (w 0x24e449f893d1646 0x2240028061860a 0x19601f8bad011a 0xd243c8834714e5) (w 0x9c27284e903fe 0xa8c0a7845d13ee 0x24f459189451656 0xdbc00c89391282)) (q (w 0xfc00286f50a0e 0x224032803f0012 0x173415280348013 0x141c49c89450052) (w 0x14182803f000a 0x1940048089007e 0x14008803d00a2 0x260098039007e))) (q (q (w 0x4e251831f0009 0x260048911133e 0x1418284a30209 0xd5c4d240278946) (w 0x294429c83b50f92 0x2eb403040298946 0x2adc26284a3000a 0xc140838944806b)) (q (w 0x128c0028035019a 0x1a9c0d28ab7098a 0x4400680df004e 0x22400486950946) (w 0x4400989108023 0x2f7c002803d0023 0x24008899f0d2a 0x460b7886a8013)))) (q (q (q (w 0x4e11185bb17dd 0x2172004cbd30011 0x3421682fd060e 0x9e004826f000a) (w 0x45201ac0090516 0xe629d80cb0b4e 0x1406184991329 0x9c17e8038807b)) (q (w 0x5f201cc0050012 0x23449e403f8186 0xd0404785ad128a 0x24ec4a085070252) (w 0x26ca028c0050266 0xc49e89bd012e 0x1442d385ed0be6 0x6411c800d007e))) (q (q (w 0xbf400483cb000a 0xe401a8005004e 0x49c2d689228007 0x6648f8655011a) (w 0x16fc49280231245 0xd1400c892b0b66 0x24c428386f5122e 0x7448f85a70932)) (q (w 0xd40018921124e 0x141b78009004e 0xd0406d86c28007 0xd2c2d3868501e6) (w 0x14b426188a30d52 0x9c00680050006 0x3cc0e540038012 0xc25184a5143a))))) (q (q (q (q (w 0x8e400680270256 0x299c11a40038012 0x16a4098401981be 0xbac49f8213127a) (w 0x25144f189410286 0x3406f89390032 0x14061849905b6 0x32011c0090006)) (q (w 0x26ea00cc0030032 0x84c14789b10b52 0x3c4f282eb0f3e 0x7c44e489d115f2) (w 0x126416d800d01be 0x1b62013c0090006 0x28ac4fe811d025a 0x6f427587c7158e))) (q (q (w 0x214c078803598aa 0x141c1a280c915f2 0x1f4201cc005060e 0x84401c821301d6) (w 0x37c183886d05d6 0x140618499001a 0x38201cc0090006 0xe4141899919ce)) (q (w 0x9c220800d01be 0x30c00184990ed2 0x1401180190012 0xea403a8390804f) (w 0xe666a88350136 0x16a403e830710dd 0x110401380390872 0x349416d80190ed2)))) (q (q (q (w 0x30c24c800d01be 0x8c0048003000a 0x66002802308da 0x3406f8a670d55) (w 0xc00c83c90992 0x304062899a8047 0x8c2d385ed00fa 0x2adc0b381a10ed2)) (q (w 0xb6c00c83c90992 0x6600280090006 0x8441158bf70821 0x21c052814d01c6) (w 0x8e69284c50ca2 0x28ac4fe85850db1 0x223462a81bd0f8e 0x262c3428c991912))) (q (q (w 0x1437a8bad0d4e 0x39401a40278a0e 0xbac00f888d01e2 0x263c2d4898b0d2e) (w 0x262449c8345004e 0x99c37a800f0a0e 0x8c4c3898d007a 0x37c00482db0186)) (q (w 0x640028003001a 0x99c02880c08047 0xc24c80230792 0x13ac01440278012) (w 0x16b40074029837a 0x22544498891006b 0xa637a85070052 0xce44cb85ad02a5))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c64c80291336 0xf2413382db175a 0x27dc64c801e8053 0xa41b78031136a) (w 0x12641e482670182 0x7c1754031800a 0x1f44d988950d2e 0x3e401885bf02da)) (q (w 0x9c00680df05b6 0x99c06080290ed2 0x1400c80230792 0x7e00480030932) (w 0x2444de80351355 0x9c1a282db003e 0x99c06080290ed2 0x1400c80230792))) (q (q (w 0x7e00480030932 0x26744cb85bf001d 0xa43b4801f1336 0xb6c24c82670182) (w 0x6400280090006 0x30e2007c0230792 0x269c22e83b5073a 0x17fc4cd89bd1366)) (q (w 0x17b42f983410bf6 0x8c00785a70bc2 0x822007c0050012 0x3406181cd1146) (w 0xc068852d000a 0x224a00cc009001e 0x21ba00fc86d01d2 0x16b440583410226)))) (q (q (q (w 0x278c0ff801f0022 0x1a143458abb05d2 0x3406f88a30d4e 0xf2c0688267000a) (w 0x640048003001e 0xe7463a87e48023 0x17f44d989a7016e 0x6400885a70682)) (q (w 0x3c06882670796 0x3e0048003000a 0x12a425184a50035 0x24001800f0942) (w 0x35a007c1250007 0x27941d640118006 0x15d404584cb07ce 0x640ce805a8033))) (q (q (w 0xdbc11c8077128e 0xe432a899f000a 0x23bc4e080250b4e 0x2400880031322) (w 0x251a00cc00d01be 0xc00dc875060e 0x1c341d080b0803f 0x29144fe811d0916)) (q (w 0x1f243e38a2b158e 0x39462a81bd09d6 0xd140a2889901e2 0x141c00f8087128e) (w 0x26b400c89d50dea 0x25ec00680df0072 0x942d3800511de 0x26444cf89c10012))))) (q (q (q (q (w 0xb9a00cc0110006 0x34c11786450a8e 0x8e4778039009a 0x4b44a383450db1) (w 0x2b1c3e3804513fa 0x27542838c551456 0x9e27581bd0dfa 0x10c4154806b0179)) (q (w 0x1c7c426871908a2 0x1f4c06c86ff0096 0x14e4528810b008a 0x1bf44bd8239158e) (w 0x13f404a804c8053 0x251c66b88bb0052 0x6f427580270d6a 0x22c07480f101ca))) (q (q (w 0x16a44db80231132 0x273437e8039135a 0x37c4c880110032 0x169c00288ef001a) (w 0x267c4e08009004a 0x279405d40198006 0x2262011c14515f2 0xe5c4d68023066e)) (q (w 0x1400680df003e 0x270400480250b4e 0x3c4968019133e 0x2a4045401f8006) (w 0x322405089ad072e 0x7c4ea86b50166 0x94006800f125a 0x6400189c10012)))) (q (q (q (w 0x273400a8010801f 0x240128019001e 0x6a007c0031382 0x3c00280031a62) (w 0x2ac05740198022 0x26440d68a170037 0x7e1cb852d11de 0x7c4ea8073128d)) (q (w 0x24007889901d2 0x4400680190116 0x47c4a340238006 0x1400f80230166) (w 0x3c4e08009004a 0x2264074808b0022 0x7e00680030032 0x8e10881eb0821))) (q (q (w 0x101404380a505d6 0x544c881ad142e 0x22c074801f139a 0x14b400880191132) (w 0x37c01285a7001e 0x23bc4e08009001a 0x169c011400f8006 0x24b401780a505d6)) (q (w 0x76c0e8889901e6 0x26440438a09080a 0x128c2528875133e 0x23bc00784a10952) (w 0x37c00480031382 0x27640024003801a 0x14a004c003094e 0x2194002400d83a2)))))) (q (q (q (q (q (w 0x132007c003094e 0x252a008c6070202 0xef400240158612 0x309200cc003094e) (w 0x24ec4538c890366 0x46c444401f8612 0x7c37d893b1162 0xc2538005017e)) (q (w 0x7e35a8ce909fa 0x7c0fc81fd0b39 0x169c00a86370d32 0xc2538001000a) (w 0x129c00a8004803f 0x10fc02740158006 0x1343038623010e 0x37c00780090032))) (q (q (w 0x5434c86b519d2 0xc2412d4015803e 0x140008015003f 0x4200ac003094e) (w 0xc244c08885010e 0x2a940008071077a 0x1400a800f0012 0x2602008c003094e)) (q (w 0x13430380870612 0x3c0048001077a 0x37c00184a7000a 0x14000801f0022) (w 0xef2008c003094e 0x129c0028011072e 0x4600780090006 0x262a00acc2704c9)))) (q (q (q (w 0x269200fc5c30b56 0x7e00f89890b6e 0x26042a783bf1081 0x8e27884f50612) (w 0x169c46f85c30131 0x19e459b8176804b 0xac431d86070fea 0x8c577801504c2)) (q (w 0x442d384a7000a 0x40048019004a 0x3400d40158006 0x5400f400d8982) (w 0x400c8025001a 0x4400780090006 0x84c0108172801b 0x36004800f001a))) (q (q (w 0x25aa005cabf0015 0x425380050612 0xef2008c003001a 0x26c01683ab010e) (w 0x142b084d315d6 0xc00085a7094e 0x24008800f0426 0x21cc043898e802b)) (q (w 0x262c043886c8033 0x26c19080190b62 0x242d384a7000a 0x4195800f0022) (w 0xe00a8003001a 0x952002c087159d 0x7940294009858a 0x1b4c1438634801b))))) (q (q (q (q (w 0x25142e48938801f 0xed42598c2a8023 0x662d98ba6802b 0x6e051805907c5) (w 0x180a00fc4ab0075 0xc4794021805a 0x96001879c8047 0x12942458ae70031)) (q (w 0xfd42378602804f 0x24ba014c3a9043a 0xb0403c402d8006 0x15ec20c8020805f) (w 0x1b82010c2150af2 0x24aa018c35d0d76 0x20fa01ac91f0b92 0xe6c5a44039837e))) (q (q (w 0x3e00786d68077 0x296a01ec4850a51 0x204004403f839e 0x11601189e68013) (w 0x74a004c5f30011 0x12d401d404b83ee 0xa603f80288077 0x13e04384c107e5)) (q (w 0x1464c985b71371 0x34e2029c00310ed 0x16ac4d740598006 0xc4b0405b9372) (w 0xc3c001894880c3 0x164030405380a6 0x111401b894e80b3 0x35400388c90726)))) (q (q (q (w 0x21c2608a090016 0x169c01181e5001a 0x29b44bc400797a6 0x1e5e981e5000e) (w 0x42005c18717a5 0x5c00580350606 0x2e0038bd30b4e 0x277c13084670079)) (q (w 0x15c1818191009e 0x9464d802d0ffe 0xa435180d50212 0x21c2608a09173e) (w 0x8c003800b001a 0x2f4c029805903ca 0x1e00085a70006 0x2e48985cb139d))) (q (q (w 0x364e785b11371 0x464d785c51225 0x5e4c985c9139d 0x1584269821304d5) (w 0x264c2e789128047 0xfdc286800e8053 0x310a007ccf10ff2 0x2e3a01ac4bb01da)) (q (w 0x8ac1e34037894a 0x21dc0898948807b 0x1f9400a404f9146 0xd4031820b0f6a) (w 0x25fc43b81130222 0x244c4e2801d0aba 0x64c3c98036802b 0x28ec19789d701be))))))) (q (q (q (q (q (q (w 0x27141a08961002a 0x12e44d789931226 0x17b42f989b9139e 0x13c2d385f70bc2) (w 0x2dc4d740159226 0x1f0c3dc82910fd2 0xd40688992806b 0x273c4eb89b90c52)) (q (w 0x130c14f8a3b02ce 0x244a00ac0151226 0x1c0400e403781a2 0x8b44c989c50b66) (w 0x5401b88771226 0x99c180892e809f 0x264c43b85ad135e 0x14c180801c80a7))) (q (q (w 0x2eb44a489b900a7 0x21dc01b804f139e 0x5648989c5002a 0x244c00a80d10971) (w 0x12e43148034802b 0xa7c51d89cf13ae 0x3444c980150216 0x5648983cb1372)) (q (w 0x26e44e280531291 0x34400a88770796 0x226a00ac0491226 0x1c4e94035996a) (w 0x33fc4e94007802a 0x23cc3518d0a802b 0x2c00b8087130a 0x5443b89d30002)))) (q (q (q (w 0xdc69c8960806f 0x34e44e9403793a6 0x21c35184cc8093 0x22f457180ce809f) (w 0xb0c56880931136 0x23cc4a4830d1226 0x1bb400a88770946 0x258400389a113a6)) (q (w 0xde4eb80370092 0x95c118821300b5 0x40c07d824f0f3a 0x1262d38d09125e) (w 0xac3ce80fb0999 0x42d3804902c2 0x252400a887713a6 0x12618189d28057))) (q (q (w 0xb0c2a584e11309 0x124497830912c2 0x447989490056 0x11f44e9402b93a6) (w 0x15405340499292 0x16028800d000a 0x23443d586170089 0x13c00b400d8586)) (q (w 0x144a488f3001a 0x5443b80370092 0x1dba006c9d30002 0xb0c31b8087115a) (w 0x14006898515e2 0x21dc4e980010b4e 0x160248037002a 0x347c33c863700b5))))) (q (q (q (q (w 0x122c29b83990896 0x29143e382c3125e 0x1ed44f78b7f01e6 0x13ac6668cd71786) (w 0x22f4571889b0a12 0x296c01f81a303b2 0xac0248949000a 0x169c00389a10946)) (q (w 0x5443b89d30002 0xc46714005806e 0x1a6447983fd16b6 0x27644b0400d8c6e) (w 0x6c1f18ce5001a 0xa42dc89b90ac2 0x14489800b0022 0x274c00085a7006e))) (q (q (w 0x1618289608003 0x16bc4dc86970331 0x24ba005c0011226 0xc2c43b400d8086) (w 0x16ec4c9810d0023 0x2c4d78c571372 0x25244898001139e 0x24a426280108017)) (q (w 0x264c4d789b90002 0x2c2e685c10b6a 0x2005c9131292 0x244a008c9b9175a) (w 0x13ac66d4015860a 0x2e844eb401789c6 0x1f24427804103c2 0x2c444768a4500ce)))) (q (q (q (w 0x26bc4c9845d002e 0x1aa462b85df0992 0x23cc00a89610d4e 0x244c00389a10946) (w 0x26e434b800d0016 0x6e00889cf0002 0x2c72014c30b1225 0x126a015c0df0202)) (q (w 0x1bc41aa823d05e6 0x43455b89cf13ae 0x5c05c8993098a 0x128c4d7830512c2) (w 0x88c00580071342 0xa443b89130036 0x52a00bc00d0002 0xc60e78a0f1996))) (q (q (w 0x37c08080711135 0x1201bc0071342 0x1aac34380690062 0x21dc48984c50bd6) (w 0x5c00680010052 0x81a002cae30216 0x51c02e83db03a6 0xc144b08031839e)) (q (w 0x32dc3c687a70056 0x2b8c0028993076a 0x268425188f30216 0x244c00d800b000e) (w 0x16006802910ee 0xc64c988f30061 0x17442781e1028d 0x167c4e78b2701fe)))))) (q (q (q (q (q (w 0xc445e835113ae 0x4fc1c040319326 0xfe4b089d7156e 0xc940f482190491) (w 0x2e1c4e788bd0bca 0xbb4018803f003e 0x264c1da8013067e 0x21dc48982230016)) (q (w 0x5c00680010052 0x1424d87b9167e 0x1c4d084a30036 0x21dc119802b12c2) (w 0x5c00680010052 0x1424d87b5148a 0xc1400389a10946 0xdac4b040059226))) (q (q (w 0x141c45e89d7002a 0xa443b80050a12 0x26e2002c0071342 0x144a4400b975a) (w 0x141e58000800b 0x2ff42758026801b 0x1a54659837b1136 0x2584479801f13ae)) (q (w 0xa2c4c9845d0682 0x443b89c50946 0x4e00389a1000a 0x36009800d1371) (w 0x16fc4dc8c57135d 0x21dc14589930b66 0x5606a82288027 0x400280130019)))) (q (q (q (w 0xf34616800e801b 0xec54789db0762 0x1f1c52289ef13fa 0x128c22f853d0f92) (w 0x29b44b0400f8a0e 0x128c4e28341002f 0x6e00389a1000a 0x1f2454783cf0a6d)) (q (w 0x128c3d38a4513de 0x293c547401f8a0e 0x7c24583cd07a2 0x5a00fc5070946) (w 0x27bc3e3853d0dea 0x87c08e8046802f 0x1244004809d03da 0xf441038b6f07ee))) (q (q (w 0x5c225844d07a6 0x1394251897f138a 0x252400d801f09d2 0x1408689930a0e) (w 0x21dc00689cf0002 0x29143dc80071342 0xf3414040098f6a 0x291400483b70762)) (q (w 0x128c4bf89c50f6a 0x6c00f84e909ca 0x273c000810d1326 0x1c4d08877001a) (w 0x244ed800a8013 0x264c00389a10a0e 0x344e78001021a 0x14243a3400990ee))))) (q (q (q (q (w 0xcfc44d88bd15c6 0xb0c5618cb31506 0x26e42d6834112c2 0x275c2cf855f135e) (w 0x271408689930012 0x1c4d084a311e6 0x273c000800510ee 0xabc0024009801a)) (q (w 0x2e00689cf0002 0x73c44d8ae313c1 0x27141a0896103b2 0x2400288770946) (w 0x268400589d70a0e 0x4640074017800e 0x81c45e86f500be 0x75c0e38961109e))) (q (q (w 0x7c275889b03b2 0x128c4bf89c51326 0x5c08680071342 0x273c004800b13ae) (w 0x2643b8001001a 0x6c44b082c1109d 0x15445e82550366 0x68c11f801503d2)) (q (w 0xbc427400b810e 0x6f40dd803312c2 0x354005889b0212 0x17dc2628b690716) (w 0x62005c1a3010e 0x273c4dc8bfd08ba 0x128c2f985e10bda 0x1400080071342)))) (q (q (q (w 0x12c12b400d9326 0x2cfc04082c1001a 0x25843d688bd109e 0x6f457f81ab0376) (w 0x21dc004800b0946 0x2684000800505b6 0xb04568400b800e 0x23cc049400d800a)) (q (w 0x34427400f800a 0x268400788bd0362 0x4c1a0400d800e 0x27144e7800d12c2) (w 0x400288770946 0x2582006c0071342 0x21dc0068b7519f6 0x2c44d8009000a))) (q (q (w 0x11a41f740098e02 0x124413b86050732 0x2b3c35186250526 0xb0c479813900ba) (w 0x1ce45228421178a 0x132443887bd0f6a 0x2524251812b0226 0x268424c89d70a0e)) (q (w 0x1ab434b82c3000e 0xc544e2801d0b4e 0xb400284830d16 0x26ba005c0010012) (w 0x2ddc4c982670b5a 0x1a5c4dc800b10ee 0x169c000802d0906 0x27140028009003a)))))))) (q (q (q (q (w 0x158401080228017 0x16cc2df89b9135e 0x364e785a71326 0x1a8c4dc85a9135d) (w 0x3e47980870ca2 0x13407e80df0069 0x26e4329822f004a 0x95c4d782110b52)) (q (w 0x21416086a304aa 0x27bc3e38039109e 0x3c43b811310e2 0x141c00589cf001a) (w 0x23cc24c89d71292 0xb400389a10946 0x2400e85a70002 0x4a003c9c5000a))) (q (q (w 0x2400e8001169a 0x1c4b089c5000a 0x16b4008400b939e 0x93c4c9806d135e) (w 0x741838877010e 0x2c0038961138a 0x25240048005005a 0xc1c01b8876801b)) (q (w 0x2c15789d71292 0x40048005005a 0x1042007c00712c2 0x16b44c984c5007a) (w 0x84c10889b9135e 0x169c25881b90c0e 0xc1c43b800f009a 0x2584005800d1292)))) (w 0x24016801d000e 0xc4e28001000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h91 h94 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z184,Z3943,Z184,Z184⟩,(R u21 Z1133 21),Z2059,(R u57 Z2927 57)⟩,⟨⟨Z497,Z4021,Z497,Z497⟩,(R u28 Z1397 28),Z2385,Z3318⟩,⟨⟨Z715,(R Z4100 u62 62),Z715,Z715⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2594,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,(R u101 Z1941 101),Z2802⟩,⟨⟨Z309,Z3962,Z309,Z309⟩,Z1196,Z2223,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z539,Z4041,Z539,Z539⟩,(R u28 Z1413 28),Z2428,Z3408⟩,⟨⟨Z775,(R Z4139 u62 62),Z775,Z775⟩,(R u42 Z1729 42),Z2644,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3905,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u28 Z1000 28),(R u101 Z1996 101),Z2842⟩,⟨⟨Z401,Z3981,Z401,Z401⟩,Z1225,Z2267,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z602,(R Z4059 u91 91),Z602,Z602⟩,Z1557,Z2462,Z3454⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,Z1798,Z2660,Z3742⟩⟩,⟨⟨⟨Z152,Z3925,Z152,Z152⟩,(R u85 Z1066 85),Z2030,Z2882⟩,⟨⟨(R u42 Z463 42),Z4003,(R u42 Z463 42),(R u42 Z463 42)⟩,(R Z1313 u58 58),Z2325,(R Z3259 u128 128)⟩,⟨⟨(R Z666 u69 69),(R Z4077 u62 62),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1595,(R u121 Z2516 121),Z3525⟩,⟨Z820,Z1854,Z2682,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z191,Z3947,Z191,Z191⟩,(R u21 Z1145 21),(R u42 Z2135 42),(R u121 Z2937 121)⟩,⟨⟨(R Z510 u106 106),Z4027,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u28 Z1401 28),(R u43 Z2389 43),Z3325⟩,⟨⟨Z724,Z4106,Z724,Z724⟩,Z1659,Z2613,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,(R u37 Z1961 37),Z2811⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z1202,(R u43 (R u42 Z2227 42) 43),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4045,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u85 Z1484 85),(R Z2433 u107 107),Z3420⟩,⟨⟨Z780,Z4143,Z780,Z780⟩,Z1754,Z2648,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3911,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,Z2009,Z2852⟩,⟨⟨Z406,(R Z3985 u91 91),Z406,Z406⟩,Z1231,(R (R Z2271 u106 106) u107 107),Z3211⟩,⟨⟨Z613,(R (R Z4063 u62 62) u91 91),Z613,Z613⟩,Z1563,Z2470,Z3467⟩,⟨⟨Z806,Z4160,Z806,Z806⟩,Z1818,Z2664,Z3759⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,(R u21 Z1080 21),Z2043,Z2886⟩,⟨⟨(R u42 Z472 42),Z4009,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1338 u92 92) u122 122),(R u42 Z2340 42),Z3263⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,(R Z1602 u91 91),(R Z2563 u58 58),Z3569⟩,⟨Z825,Z1863,Z2686,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,Z923,(R u101 Z1932 101),(R Z2777 u62 62)⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,(R u85 Z1166 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u43 Z521 43),Z4031,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u28 Z1405 28),(R u43 Z2401 43),Z3331⟩,⟨⟨Z747,Z4111,Z747,Z747⟩,(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59),Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u37 Z1971 37),Z2823⟩,⟨⟨(R Z347 u69 69),Z3972,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1215,(R u43 Z2231 43),(R u57 Z3117 57)⟩,⟨⟨(R u28 Z573 28),Z4049,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u85 Z1493 85),Z2443,Z3430⟩,⟨⟨Z786,Z4147,Z786,Z786⟩,(R u43 Z1770 43),Z2652,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3917,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1037 u92 92),Z2019,Z2856⟩,⟨⟨(R u1 Z420 1),Z3990,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3226⟩,⟨⟨(R Z617 u92 92),Z4067,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1572,(R Z2482 u128 128),Z3501⟩,⟨⟨Z810,Z4164,Z810,Z810⟩,Z1830,Z2674,Z3763⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R u85 Z1103 85),Z2049,Z2897⟩,⟨⟨(R u42 Z477 42),(R Z4013 u62 62),(R u42 Z477 42),(R u42 Z477 42)⟩,(R u28 Z1346 28),Z2358,Z3272⟩,⟨⟨Z687,Z4089,Z687,Z687⟩,(R u28 Z1612 28),Z2568,Z3579⟩,⟨(R u21 (R u1 Z842 1) 21),Z1868,Z2690,Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,Z929,(R u101 Z1937 101),Z2793⟩,⟨⟨(R Z296 u69 69),Z3958,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R u43 (R Z2192 u41 41) 43),(R u121 Z3036 121)⟩,⟨⟨(R u43 Z530 43),Z4035,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u28 Z1409 28),Z2416,Z3351⟩,⟨⟨Z764,Z4134,Z764,Z764⟩,Z1712,Z2639,Z3663⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,Z989,(R u101 Z1985 101),Z2838⟩,⟨⟨Z376,Z3977,Z376,Z376⟩,Z1220,(R u42 Z2237 42),(R u121 Z3138 121)⟩,⟨⟨Z587,(R Z4053 u91 91),Z587,Z587⟩,Z1511,Z2458,Z3439⟩,⟨⟨Z791,(R Z4152 u62 62),Z791,Z791⟩,(R u43 Z1782 43),Z2656,Z3721⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3921,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z2025,Z2862⟩,⟨⟨(R u65 Z443 65),Z3999,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u91 91),(R u101 Z2307 101),(R Z3236 u59 59)⟩,⟨⟨(R Z643 u5 5),Z4073,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1583,(R Z2487 u128 128),Z3517⟩,⟨Z815,Z1842,Z2678,Z3775⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,(R u85 Z1109 85),Z2055,(R Z2910 u128 128)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,Z1358,Z2375,Z3282⟩,⟨⟨Z697,Z4096,Z697,Z697⟩,(R u28 Z1625 28),(R Z2589 u122 122),Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2696,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z185,Z3944,Z185,Z185⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,(R u28 Z1398 28),Z2386,Z3319⟩,⟨⟨(R Z718 u94 94),Z4101,(R Z718 u94 94),(R Z718 u94 94)⟩,(R (R Z1656 u94 94) u128 128),Z2598,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,Z1958,Z2803⟩,⟨⟨(R Z323 u5 5),Z3963,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1197,(R u43 (R u42 Z2224 42) 43),Z3086⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,(R u28 Z1414 28),(R Z2429 u107 107),Z3410⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,(R u42 Z1732 42),Z2645,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1006 28),(R u101 Z1998 101),Z2849⟩,⟨⟨Z402,Z3982,Z402,Z402⟩,Z1226,Z2268,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z604,(R Z4060 u91 91),Z604,Z604⟩,Z1559,Z2465,Z3458⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,Z1801,Z2661,Z3752⟩⟩,⟨⟨⟨Z154,Z3926,Z154,Z154⟩,(R u85 Z1069 85),Z2031,Z2883⟩,⟨⟨Z465,Z4004,Z465,Z465⟩,Z1322,Z2329,(R Z3260 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4078,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1599,Z2537,Z3546⟩,⟨Z821,Z1855,Z2683,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R u37 Z1910 37),Z2753⟩,⟨⟨Z247,Z3948,Z247,Z247⟩,(R u85 Z1156 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u121 Z2938 121)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,(R u28 Z1402 28),Z2392,Z3326⟩,⟨⟨Z730,Z4107,Z730,Z730⟩,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u37 Z1962 37),Z2813⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,Z1205,(R u43 Z2228 43),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,(R u85 Z1487 85),(R Z2434 u107 107),Z3424⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,(R Z1760 u106 106),Z2649,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,Z2011,Z2853⟩,⟨⟨(R u1 Z408 1),(R Z3986 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1232,(R (R Z2272 u106 106) u107 107),Z3213⟩,⟨⟨(R Z614 u92 92),(R Z4064 u91 91),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1566,Z2472,Z3471⟩,⟨⟨Z807,Z4161,Z807,Z807⟩,Z1819,Z2665,Z3760⟩⟩,⟨⟨⟨Z165,Z3932,Z165,Z165⟩,(R u21 Z1081 21),Z2045,Z2889⟩,⟨⟨(R u42 Z474 42),Z4010,(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u42 Z2342 42),Z3269⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,(R Z1604 u91 91),(R Z2565 u58 58),Z3570⟩,⟨Z827,Z1865,Z2687,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R u101 Z1933 101),(R Z2778 u62 62)⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,(R u85 Z1168 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u43 Z522 43),(R Z4032 u62 62),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u28 Z1406 28),Z2406,Z3339⟩,⟨⟨Z748,(R Z4112 u62 62),Z748,Z748⟩,(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z983 u91 91),(R u37 Z1972 37),Z2824⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,(R u43 Z2232 43),(R u57 Z3118 57)⟩,⟨⟨Z576,(R Z4050 u91 91),Z576,Z576⟩,(R Z1496 u94 94),Z2451,Z3432⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,Z1771,Z2653,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),Z2020,Z2858⟩,⟨⟨(R Z429 u41 41),Z3991,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R Z3232 u59 59)⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1573,(R Z2484 u128 128),Z3505⟩,⟨⟨Z811,(R Z4165 u62 62),Z811,Z811⟩,Z1837,Z2675,Z3764⟩⟩,⟨⟨⟨Z176,Z3936,Z176,Z176⟩,(R u85 Z1105 85),Z2051,Z2898⟩,⟨⟨(R u42 Z478 42),(R Z4014 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u28 Z1347 28),Z2365,Z3273⟩,⟨⟨Z690,Z4090,Z690,Z690⟩,(R u28 Z1613 28),Z2580,Z3582⟩,⟨(R u21 (R u1 Z847 1) 21),Z1869,Z2691,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z930,(R u101 Z1938 101),Z2794⟩,⟨⟨(R Z298 u69 69),(R Z3959 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨(R u43 Z531 43),Z4036,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u28 Z1410 28),Z2417,Z3385⟩,⟨⟨Z771,Z4135,Z771,Z771⟩,(R u42 Z1723 42),Z2641,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3902 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,Z992,(R u101 Z1986 101),Z2839⟩,⟨⟨Z377,Z3978,Z377,Z377⟩,Z1221,(R u42 Z2238 42),(R u121 Z3143 121)⟩,⟨⟨Z592,(R Z4056 u91 91),Z592,Z592⟩,Z1514,Z2459,Z3445⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,(R u43 Z1785 43),Z2657,Z3722⟩⟩,⟨⟨⟨Z139,Z3922,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),Z2026,Z2869⟩,⟨⟨(R u65 Z449 65),Z4000,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R u101 Z2311 101),(R Z3237 u59 59)⟩,⟨⟨Z645,Z4074,Z645,Z645⟩,Z1587,Z2488,Z3519⟩,⟨Z816,Z1843,Z2679,Z3776⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,(R u85 Z1112 85),Z2056,(R Z2911 u128 128)⟩,⟨⟨Z488,(R Z4018 u91 91),Z488,Z488⟩,(R Z1367 u59 59),(R Z2377 u106 106),Z3283⟩,⟨⟨Z701,Z4097,Z701,Z701⟩,Z1630,(R Z2591 u122 122),Z3614⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z186,(R Z3945 u91 91),Z186,Z186⟩,(R u21 Z1142 21),(R (R Z2112 u106 106) u107 107),(R u121 Z2935 121)⟩,⟨⟨Z502,Z4025,Z502,Z502⟩,(R u28 Z1399 28),(R u43 Z2387 43),Z3321⟩,⟨⟨(R Z720 u94 94),Z4102,(R Z720 u94 94),(R Z720 u94 94)⟩,(R (R Z1657 u92 92) u128 128),Z2600,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u37 Z1959 37),Z2804⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,Z1200,(R u43 (R u42 Z2225 42) 43),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z4043,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R u28 Z1415 28),(R Z2430 u107 107),Z3412⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,Z1735,Z2646,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1007 28),(R u101 Z1999 101),Z2850⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,Z1227,Z2269,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z606,(R Z4061 u91 91),Z606,Z606⟩,Z1560,Z2466,Z3460⟩,⟨⟨Z798,(R Z4158 u62 62),Z798,Z798⟩,(R Z1813 u107 107),Z2662,Z3756⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),Z2034,Z2884⟩,⟨⟨(R u42 Z466 42),Z4006,(R u42 Z466 42),(R u42 Z466 42)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u42 Z2330 42),(R Z3261 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4079,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1600 u91 91),Z2541,Z3563⟩,⟨Z822,Z1859,Z2684,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,(R u37 Z1911 37),Z2765⟩,⟨⟨Z258,Z3949,Z258,Z258⟩,(R u85 Z1157 85),(R u42 (R Z2139 u41 41) 42),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z516 43),Z4029,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u28 Z1403 28),(R u43 Z2394 43),Z3327⟩,⟨⟨Z736,Z4108,Z736,Z736⟩,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u37 Z1969 37),Z2814⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,Z1213,(R u43 Z2229 43),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z566,Z4047,Z566,Z566⟩,(R u85 Z1488 85),Z2435,Z3425⟩,⟨⟨Z782,Z4145,Z782,Z782⟩,(R Z1763 u106 106),Z2650,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1028,Z2016,Z2854⟩,⟨⟨(R u1 Z411 1),Z3987,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R (R Z2273 u106 106) u107 107),Z3219⟩,⟨⟨(R Z615 u92 92),Z4065,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1569,Z2474,Z3475⟩,⟨⟨Z808,Z4162,Z808,Z808⟩,Z1821,Z2666,Z3761⟩⟩,⟨⟨⟨Z172,Z3933,Z172,Z172⟩,(R u21 Z1083 21),Z2046,Z2892⟩,⟨⟨(R u42 Z475 42),Z4011,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u28 Z1342 28),(R u42 Z2347 42),Z3270⟩,⟨⟨Z681,Z4087,Z681,Z681⟩,(R Z1605 u91 91),(R Z2566 u58 58),Z3577⟩,⟨Z830,Z1866,Z2688,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,(R u101 Z1934 101),Z2790⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,(R u85 Z1169 85),(R u43 Z2188 43),(R u121 Z3026 121)⟩,⟨⟨(R u43 Z525 43),Z4033,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u28 Z1407 28),Z2411,Z3341⟩,⟨⟨Z749,Z4113,Z749,Z749⟩,(R u101 (R u65 Z1703 65) 101),Z2627,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z984 u91 91),(R u37 Z1974 37),Z2829⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1217,(R u42 Z2234 42),(R u121 Z3132 121)⟩,⟨⟨(R u28 Z577 28),(R Z4051 u91 91),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1503,Z2456,Z3433⟩,⟨⟨Z789,Z4150,Z789,Z789⟩,(R u43 Z1773 43),Z2654,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3919,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),Z2022,Z2859⟩,⟨⟨(R u65 Z434 65),Z3993,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R Z2299 u41 41),(R Z3233 u59 59)⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,Z1574,(R Z2485 u128 128),Z3506⟩,⟨⟨Z813,Z4166,Z813,Z813⟩,Z1839,Z2676,Z3773⟩⟩,⟨⟨⟨Z177,Z3937,Z177,Z177⟩,(R u85 Z1106 85),Z2052,(R Z2906 u128 128)⟩,⟨⟨(R u42 Z479 42),Z4015,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u28 Z1349 28),Z2369,Z3274⟩,⟨⟨Z691,Z4092,Z691,Z691⟩,Z1614,Z2586,Z3611⟩,⟨(R u21 (R u1 Z849 1) 21),Z1870,Z2692,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u101 Z1939 101),Z2796⟩,⟨⟨Z300,Z3960,Z300,Z300⟩,Z1182,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3052⟩,⟨⟨(R u43 Z532 43),Z4037,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u28 Z1411 28),Z2418,Z3390⟩,⟨⟨Z772,Z4137,Z772,Z772⟩,(R u42 Z1726 42),Z2642,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z994 28),(R u101 Z1987 101),Z2840⟩,⟨⟨Z378,(R Z3979 u62 62),Z378,Z378⟩,Z1222,Z2241,(R u121 Z3144 121)⟩,⟨⟨Z593,(R Z4057 u91 91),Z593,Z593⟩,Z1517,Z2460,Z3447⟩,⟨⟨Z793,Z4154,Z793,Z793⟩,Z1788,Z2658,Z3724⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,(R u85 Z1060 85),Z2028,Z2880⟩,⟨⟨Z455,Z4001,Z455,Z455⟩,(R u28 Z1291 28),(R u101 Z2317 101),Z3255⟩,⟨⟨Z647,Z4075,Z647,Z647⟩,Z1588,(R u57 Z2490 57),Z3521⟩,⟨Z817,Z1844,Z2680,Z3778⟩⟩,⟨⟨⟨Z182,Z3941,Z182,Z182⟩,Z1129,Z2057,(R u57 Z2923 57)⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,(R u28 Z1395 28),Z2382,Z3284⟩,⟨⟨Z704,Z4098,Z704,Z704⟩,(R (R Z1653 u92 92) u94 94),(R Z2592 u122 122),Z3615⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z187,Z3946,Z187,Z187⟩,(R u21 Z1144 21),(R u42 Z2128 42),(R u121 Z2936 121)⟩,⟨⟨(R Z507 u106 106),Z4026,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u28 Z1400 28),(R u43 Z2388 43),Z3322⟩,⟨⟨(R Z723 u94 94),Z4105,(R Z723 u94 94),(R Z723 u94 94)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2607,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u37 Z1960 37),Z2806⟩,⟨⟨Z333,(R Z3965 u91 91),Z333,Z333⟩,Z1201,(R u43 (R u42 Z2226 42) 43),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4044,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1447,(R Z2431 u107 107),Z3415⟩,⟨⟨Z779,Z4142,Z779,Z779⟩,Z1750,Z2647,Z3707⟩⟩,⟨⟨⟨Z113,Z3910,Z113,Z113⟩,Z1012,(R u101 Z2000 101),Z2851⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,Z1228,(R (R Z2270 u106 106) u107 107),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z4062 u91 91),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1562,Z2468,Z3463⟩,⟨⟨Z804,(R Z4159 u62 62),Z804,Z804⟩,(R Z1817 u107 107),Z2663,Z3758⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,(R u21 Z1077 21),Z2042,Z2885⟩,⟨⟨(R u42 Z469 42),Z4007,(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u42 Z2336 42),(R Z3262 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4080,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1601 u91 91),(R Z2562 u58 58),Z3564⟩,⟨Z823,Z1861,Z2685,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u37 Z1913 37),Z2766⟩,⟨⟨Z262,Z3952,Z262,Z262⟩,(R u85 Z1159 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u43 Z519 43),Z4030,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u28 Z1404 28),(R u43 Z2399 43),Z3328⟩,⟨⟨Z741,Z4110,Z741,Z741⟩,(R u37 (R u1 Z1678 1) 37),(R Z2618 u59 59),Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u37 Z1970 37),Z2815⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,Z1214,(R u43 Z2230 43),Z3105⟩,⟨⟨(R u28 Z568 28),(R Z4048 u62 62),(R u28 Z568 28),(R u28 Z568 28)⟩,(R u85 Z1490 85),Z2437,Z3428⟩,⟨⟨Z784,(R Z4146 u62 62),Z784,Z784⟩,Z1765,Z2651,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3916 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),Z2017,Z2855⟩,⟨⟨(R u1 Z414 1),Z3988,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),Z2276,Z3225⟩,⟨⟨(R Z616 u92 92),Z4066,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1571,Z2476,Z3500⟩,⟨⟨Z809,(R Z4163 u62 62),Z809,Z809⟩,Z1824,Z2667,Z3762⟩⟩,⟨⟨⟨Z173,Z3934,Z173,Z173⟩,(R u21 Z1085 21),Z2048,Z2895⟩,⟨⟨Z476,Z4012,Z476,Z476⟩,(R u28 Z1343 28),(R Z2353 u62 62),Z3271⟩,⟨⟨Z684,Z4088,Z684,Z684⟩,Z1606,(R Z2567 u58 58),Z3578⟩,⟨(R u21 (R u1 Z836 1) 21),Z1867,Z2689,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,(R u101 Z1936 101),Z2792⟩,⟨⟨Z290,Z3957,Z290,Z290⟩,(R u85 Z1170 85),(R (R u43 (R Z2191 u41 41) 43) u59 59),(R u121 Z3027 121)⟩,⟨⟨(R u43 Z528 43),(R Z4034 u91 91),(R u43 Z528 43),(R u43 Z528 43)⟩,(R u28 Z1408 28),Z2412,Z3345⟩,⟨⟨Z760,Z4133,Z760,Z760⟩,(R u101 (R u65 Z1704 65) 101),Z2630,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u91 91),Z1983,Z2837⟩,⟨⟨Z374,Z3975,Z374,Z374⟩,Z1219,(R u42 Z2235 42),(R u121 Z3137 121)⟩,⟨⟨(R u28 Z579 28),(R Z4052 u91 91),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1506,Z2457,Z3436⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,(R u43 Z1774 43),Z2655,Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3920,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),Z2023,Z2861⟩,⟨⟨(R u65 Z437 65),Z3994,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3234 u59 59)⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1582,(R Z2486 u128 128),Z3515⟩,⟨⟨Z814,(R Z4167 u62 62),Z814,Z814⟩,Z1840,Z2677,Z3774⟩⟩,⟨⟨⟨Z178,(R Z3938 u62 62),Z178,Z178⟩,(R u85 Z1108 85),Z2054,(R Z2907 u128 128)⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,Z1352,Z2371,Z3281⟩,⟨⟨Z694,Z4095,Z694,Z694⟩,(R u28 Z1619 28),(R Z2588 u122 122),Z3612⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),Z2693,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,Z936,(R u101 Z1940 101),Z2797⟩,⟨⟨Z305,Z3961,Z305,Z305⟩,Z1194,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R u28 Z3070 28)⟩,⟨⟨Z533,Z4038,Z533,Z533⟩,(R u28 Z1412 28),Z2424,Z3399⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,(R u42 Z1727 42),Z2643,Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3904,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u28 Z997 28),(R u101 Z1995 101),Z2841⟩,⟨⟨Z400,Z3980,Z400,Z400⟩,Z1223,Z2266,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z598,(R Z4058 u91 91),Z598,Z598⟩,Z1553,Z2461,Z3449⟩,⟨⟨Z795,Z4155,Z795,Z795⟩,Z1797,Z2659,Z3733⟩⟩,⟨⟨⟨Z146,(R Z3924 u91 91),Z146,Z146⟩,(R u85 Z1062 85),Z2029,Z2881⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1296,(R u101 Z2322 101),(R Z3258 u128 128)⟩,⟨⟨Z650,Z4076,Z650,Z650⟩,Z1589,Z2511,Z3524⟩,⟨Z819,Z1852,Z2681,Z3780⟩⟩,⟨⟨⟨Z183,Z3942,Z183,Z183⟩,(R u21 Z1131 21),Z2058,(R u57 Z2925 57)⟩,⟨⟨Z496,Z4020,Z496,Z496⟩,(R u28 Z1396 28),(R u43 Z2383 43),Z3317⟩,⟨⟨Z710,(R Z4099 u62 62),Z710,Z710⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2593 u122 122),Z3618⟩,⟨Z883,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
