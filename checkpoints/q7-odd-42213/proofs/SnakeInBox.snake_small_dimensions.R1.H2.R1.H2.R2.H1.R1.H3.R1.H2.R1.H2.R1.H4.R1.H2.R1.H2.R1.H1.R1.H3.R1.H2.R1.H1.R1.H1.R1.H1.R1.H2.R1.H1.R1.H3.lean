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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912711708) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 1777753) (lf 3383707)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 11511056562061215858712) (lf 15101206689) (lf 3195211)) (node (lf 105014032031895) (lf 565315) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 7449731087) (lf 17114816699)) (node (node (lf 96217938911367) (lf 876598) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833321) (lf 136903761928345) (lf 3293467)) (node (node (lf 18143619751945) (lf 139653412798566) (lf 18143619751945) (lf 18143619751945)) (lf 139100906021045) (lf 1044961022799544484) (lf 3473751)) (node (lf 53328528777233) (lf 918844288368394372) (lf 62129722662957) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 53331750395977) (lf 17114833137)) (node (node (lf 1543675923) (lf 16913006656) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 139103322218715) (lf 3244331)) (node (lf 50029859676187) (lf 35738356211743) (lf 9076870067985174806694) (lf 3342691)) (node (lf 123705863938201) (lf 44535120453701) (lf 110620845065368920025317422) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14698569875) (lf 16711950529)) (node (node (lf 1677893637) (lf 2064579) (lf 1677893637) (lf 1677893637)) (lf 8120623157) (lf 8523603999) (lf 3375425)) (node (lf 103914386186381) (lf 140200551768223) (lf 66528037642313) (lf 3309935)) (node (lf 55528894341157) (lf 745549) (lf 13577312605488510795824) (lf 86871887822876)))) (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 14832738445) (lf 139654621749478)) (node (node (lf 42333143965709) (lf 15772057652) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 729113) (lf 3522833)) (node (node (lf 2080563219) (lf 126459138850916) (lf 2080563219) (lf 2080563219)) (lf 16845856923) (lf 15504023779) (lf 3359055)) (node (lf 8191210140627843104910) (lf 1630403) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1335350) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 16040730831) (lf 1139548160517701820)) (node (node (lf 1187857) (lf 2064438) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 8255152219) (lf 3359007)) (node (node (lf 119307817394327) (lf 16644923512) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472885) (lf 61029808136231) (lf 3178845)) (node (lf 53330676293649) (lf 6912811079) (lf 139104127590605) (lf 109960827043856))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 90673421238059478307602444) (lf 62127843385361) (lf 17114800353)) (node (node (lf 10109040946669330530323) (lf 15033172035) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366241173668) (lf 139103053652125) (lf 3506477)) (node (lf 120407194837147) (lf 69823216705591) (lf 57731273498697) (lf 3506533)) (node (lf 1335331) (lf 99135754527527676485877828) (lf 140203773452463) (lf 10201096216))) (node (node (node (lf 110510650499207) (lf 126455112319016) (lf 110510650499207) (lf 110510650499207)) (lf 7449468943) (lf 186923151458372) (lf 1144052859925168320)) (node (node (lf 3557007381) (lf 125357748158536) (lf 3557007381) (lf 3557007381)) (lf 3691323417) (lf 1144037465621479630) (lf 3547567)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 136904835916005) (lf 3482023)) (node (lf 125905692598437) (lf 1925325) (lf 16175177905) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 125354929586206) (lf 1597575) (lf 1597575)) (lf 1035923583015338118) (lf 5436465223) (lf 16712016089)) (node (node (lf 95118293049477) (lf 139650057355316) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446929) (lf 5973286937) (lf 3326229)) (node (node (lf 3691175943) (lf 136354743648356) (lf 3691175943) (lf 3691175943)) (lf 35738222026781) (lf 13134568226422340206628) (lf 3391829)) (node (lf 53328528793629) (lf 5167980613) (lf 876643) (lf 3506559))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 16040845519) (lf 1720444884832075870)) (node (node (lf 82209907429036952849072140) (lf 109964048269376) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691421747) (lf 9224371956933029675162) (lf 3326241)) (node (node (lf 720660063086346376) (lf 17047576702) (lf 720660063086346376) (lf 720660063086346376)) (lf 103915996946589) (lf 13208364209916567142438) (lf 3408225)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 9298240007368015970476) (lf 15771762704))) (node (node (node (lf 10134610055) (lf 2064419) (lf 10134610055) (lf 10134610055)) (lf 12684992677) (lf 132505178595529) (lf 16980582641)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 3691405351) (lf 6510338139) (lf 3391797)) (node (lf 981886983818403986) (lf 69823216607263) (lf 62129454243881) (lf 3457383)) (node (lf 811043) (lf 114912455614601) (lf 1974385) (lf 125354526933016))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 186923151294484) (lf 3227907)) (node (node (lf 99516071190675) (lf 131954818023496) (lf 99516071190675) (lf 99516071190675)) (lf 4362510361) (lf 106389051217826615441096736) (lf 3227975)) (node (lf 34636831121431) (lf 11806208975238779502624) (lf 132506789404841) (lf 3506547)) (node (lf 99517413499013) (lf 1925339) (lf 811059) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 136350046027806) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 6375989319) (lf 8523833403)) (node (node (lf 9961593105863934074886) (lf 13422362678) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030849705) (lf 53332287234073) (lf 3293463)) (node (node (lf 83573018345606) (lf 15772467302) (lf 83573018345606) (lf 83573018345606)) (lf 106115557187765) (lf 130307766132901) (lf 3539285)) (node (lf 53330676293663) (lf 6778560517) (lf 1925347) (lf 86871082516496))) (node (node (node (lf 7231862348606289805445) (lf 15033720928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 53331750412361) (lf 17114718431)) (node (node (lf 7674638256168252850316) (lf 12885778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 6510321741) (lf 3326247)) (node (node (lf 972865490711134344) (lf 16913465464) (lf 972865490711134344) (lf 972865490711134344)) (lf 9298023808194401632412) (lf 9076870068535266394278) (lf 3514795)) (node (lf 123705863954585) (lf 1035941177416278210) (lf 69826572574799) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 114912724066449) (lf 16980517057)) (node (node (lf 29139004465171) (lf 16107724912) (lf 29139004465171) (lf 29139004465171)) (lf 11437260579116744491030) (lf 6510338079) (lf 3211577)) (node (lf 51131384569877) (lf 106115691307167) (lf 62129454227529) (lf 3211631)) (node (lf 1859747) (lf 8560226109437932765320) (lf 62129856913457) (lf 131951596797976))) (node (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 12819226767) (lf 1540282755513368598) (lf 3326211)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 4362412057) (lf 12986944727638820388896) (lf 3424585)) (node (lf 86441664369572614550798350) (lf 12953559201) (lf 136905372803301) (lf 3449251)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 2023603) (lf 10469859356))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 14832738501) (lf 17114800375)) (node (node (lf 110512261243017) (lf 125356405981236) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 794713) (lf 3178761)) (node (node (lf 1677910035) (lf 136354475212896) (lf 1677910035) (lf 1677910035)) (lf 1531963) (lf 1859683) (lf 3244363)) (node (lf 7010483411371519295630) (lf 581699) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 9372081034554964132026)) (node (node (lf 113810124955783) (lf 1925174) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766673) (lf 136354476007624) (lf 3326235)) (node (node (lf 84628054144109948558278664) (lf 16107044971) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100906021021) (lf 1062975421309026468) (lf 3490135)) (node (lf 53330676293661) (lf 1026932878448541828) (lf 13429734148749316948012) (lf 9664118800))) (node (node (node (lf 1543626759) (lf 1925155) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 62128917192781) (lf 17114833121)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3260715)) (node (lf 10404369013426366930962) (lf 69823350956087) (lf 1908841) (lf 3375461)) (node (lf 106113677861009) (lf 57729259987013) (lf 140203907735783) (lf 98966247473176))) (node (node (node (lf 79791760605869319544422404) (lf 109962437656616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3154436111) (lf 119860928987282) (lf 16175079617)) (node (node (lf 3556974613) (lf 17046683715) (lf 3556974613) (lf 3556974613)) (lf 4362526761) (lf 105785658228184424664121374) (lf 3408193)) (node (lf 121506572181645) (lf 1144019871287689390) (lf 66528037642281) (lf 3375473)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 10469269532)))) (node (node (node (node (lf 1335429) (lf 10603642910) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 15906480269) (lf 2039929)) (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 6510288969) (lf 3490067)) (node (node (lf 3691175955) (lf 15301697636) (lf 3691175955) (lf 3691175955)) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3178833)) (node (lf 8191210140627843072142) (lf 1728707) (lf 9150666052579048063176) (lf 3408255))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 14966972615) (lf 2089087)) (node (node (lf 44533509398543) (lf 17046683702) (lf 44533509398543) (lf 44533509398543)) (lf 8855234388183685070992) (lf 12765696389844770185242) (lf 3440927)) (node (node (lf 119307280507017) (lf 2064491) (lf 119307280507017) (lf 119307280507017)) (lf 106115557073053) (lf 13208364209916567371846) (lf 3211615)) (node (lf 87045020344130017658339344) (lf 4899528711) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 62128917192721) (lf 17114800321)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 103366241173652) (lf 1135030266232520908) (lf 3211569)) (node (lf 102814874558611) (lf 69823216705567) (lf 57731273498665) (lf 3359079)) (node (lf 303139) (lf 99135754527523827993837576) (lf 131407143362735) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 11275165736) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 1531274456746983444) (lf 3162371)) (node (node (lf 3556941829) (lf 126457259802696) (lf 3556941829) (lf 3556941829)) (lf 8120623145) (lf 1843297) (lf 3178821)) (node (lf 8117414157133615939724) (lf 1581121) (lf 128108608659657) (lf 3506545)) (node (lf 99517145063557) (lf 1695939) (lf 8892402629997261095088) (lf 10469425180)))) (node (node (node (node (lf 1335443) (lf 126454441230366) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 6376005711) (lf 136905708339416)) (node (node (lf 918828891648401540) (lf 12885426230) (lf 918828891648401540) (lf 918828891648401540)) (lf 91882494582086001678942224) (lf 6510288969) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 16913301604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221977645) (lf 13134550210374361710628) (lf 3424597)) (node (lf 53328528793625) (lf 6778593349) (lf 1007723) (lf 3539327))) (node (node (node (lf 11074183301) (lf 13422362659) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 14966972559) (lf 1720444884832075838)) (node (node (lf 82209907429036952849072136) (lf 123158187999296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691405331) (lf 1810525) (lf 3211559)) (node (node (lf 7969714099905612644488) (lf 136355548954736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 128108608413863) (lf 3440993)) (node (lf 123705863954589) (lf 127007486189767) (lf 1957999) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 2064547) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 114912858284177) (lf 16980582625)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 4228309015) (lf 69825498701915) (lf 3506485)) (node (lf 1286173) (lf 96111964126363120197550110) (lf 66527500755017) (lf 3506535)) (node (lf 1351843) (lf 119310502109321) (lf 62129856946281) (lf 126454038577176))) (node (node (node (lf 92918464454789) (lf 16912810024) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 1531274456746983444) (lf 3252619)) (node (node (lf 99516339626131) (lf 136352864600136) (lf 99516339626131) (lf 99516339626131)) (lf 8120705077) (lf 12986944728738600517664) (lf 3342663)) (node (lf 34636696870935) (lf 12953575613) (lf 136904835915977) (lf 3252619)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 203417839222834) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 16912728094) (lf 1409359877) (lf 1409359877)) (lf 128104984289445) (lf 7449731143) (lf 17114833147)) (node (node (lf 87420906365063) (lf 15033172022) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 136904298930377) (lf 3326231)) (node (node (lf 86871553228934) (lf 131956831289446) (lf 86871553228934) (lf 86871553228934)) (lf 106115557187741) (lf 130307497435301) (lf 3359063)) (node (lf 35736342732825) (lf 97926681079912863791333380) (lf 2056427) (lf 9663963152))) (node (node (node (lf 1105927) (lf 15301640227) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 62127843434569) (lf 17114587327)) (node (node (lf 7674638256168252850312) (lf 15772155968) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 837768498751226002) (lf 6510321693) (lf 3522857)) (node (node (lf 972865490711117960) (lf 139654620758136) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 8781695141208057757862) (lf 3539297)) (node (lf 106113677910161) (lf 927851487757353094) (lf 69826572574767) (lf 86871619387416))) (node (node (node (lf 7305658333200028598407) (lf 11274731560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 123709085556881) (lf 16980385985)) (node (node (lf 1946329107) (lf 16643981379) (lf 1946329107) (lf 1946329107)) (lf 4362526773) (lf 69825498701855) (lf 3277117)) (node (lf 51131384569869) (lf 140200686117039) (lf 62129454227497) (lf 3244399)) (node (lf 1351717) (lf 8560262138234951729288) (lf 62129856716849) (lf 136349643374616))) (node (node (node (lf 110512261111941) (lf 12080144436) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 188022797303830) (lf 3350935)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 8120705065) (lf 123710025212121) (lf 3457353)) (node (lf 86441664369572614550765582) (lf 12953460897) (lf 132506789388457) (lf 3473785)) (node (lf 1368103) (lf 7315497029) (lf 2056419) (lf 15771861020))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10603487262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 15906480325) (lf 16712130791)) (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 729161) (lf 3244303)) (node (node (lf 1677910023) (lf 16913268832) (lf 1677910023) (lf 1677910023)) (lf 12819325083) (lf 6913040483) (lf 3293515)) (node (lf 8191075032088930599054) (lf 811075) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 14027448519) (lf 16980484317)) (node (node (lf 113811198828687) (lf 16107044918) (lf 113811198828687) (lf 113811198828687)) (lf 106114751733905) (lf 123159866572952) (lf 3440925)) (node (node (lf 84122774184073) (lf 16108052592) (lf 84122774184073) (lf 84122774184073)) (lf 106115557138605) (lf 1062977070777794724) (lf 3539287)) (node (lf 53328528744465) (lf 1630279) (lf 13429720636300764741676) (lf 105562780467216))) (node (node (node (lf 2617368583) (lf 1335403) (lf 2617368583) (lf 2617368583)) (lf 7315234853) (lf 62128917192777) (lf 17114833089)) (node (node (lf 3422724115) (lf 13422362691) (lf 3422724115) (lf 3422724115)) (lf 99517816152213) (lf 139103322218701) (lf 3309867)) (node (lf 87421711769747) (lf 69823350956079) (lf 62129454243941) (lf 3391845)) (node (lf 123705863905425) (lf 57729796874311) (lf 132507192058031) (lf 10200989720))) (node (node (node (lf 84122371432583) (lf 123156577386536) (lf 84122371432583) (lf 84122371432583)) (lf 7449468967) (lf 6241853509) (lf 1144052860462170336)) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (lf 4362526745) (lf 123710025097375) (lf 3506497)) (node (lf 6936696433977169445004) (lf 1144019871287689374) (lf 62129453998121) (lf 3408241)) (node (lf 99517413531813) (lf 1695949) (lf 13577312604388730732592) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 105563719991326) (lf 1597573) (lf 1597573)) (lf 127005338427527) (lf 8707854109071898083468) (lf 206716307046488)) (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 8120967257) (lf 3178773)) (node (node (lf 2080563207) (lf 15772450916) (lf 2080563207) (lf 2080563207)) (lf 1548349) (lf 1876069) (lf 3211601)) (node (lf 1318945) (lf 1859779) (lf 893035) (lf 3441023))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 16040714439) (lf 69827243663455)) (node (node (lf 82208726765350394861289480) (lf 12885450816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8855301943827497320592) (lf 14967070875) (lf 3522847)) (node (node (lf 119307817394325) (lf 2064619) (lf 119307817394325) (lf 119307817394325)) (lf 139101174472877) (lf 13208364209916567371814) (lf 3318163)) (node (lf 88521357631641) (lf 6912860231) (lf 139104127393965) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 101553901283135817486237712) (lf 17114734785)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 99517749035156) (lf 1008927827197264028) (lf 3195187)) (node (lf 120407060603027) (lf 69823216672815) (lf 66528037642343) (lf 3408231)) (node (lf 319523) (lf 99135754527527676485877768) (lf 9372026984762366017742) (lf 109961363914776))) (node (node (node (lf 110511187370119) (lf 15771959336) (lf 110511187370119) (lf 110511187370119)) (lf 12819243183) (lf 186923151458324) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 13422649416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120623129) (lf 53332689952801) (lf 3227973)) (node (lf 8117414157133615890572) (lf 4362592289) (lf 128108608659625) (lf 3359091)) (node (lf 125906229469349) (lf 1794255) (lf 1007715) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 15771877406) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 7449747535) (lf 2056315)) (node (node (lf 918828892453732493) (lf 548918) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 8120967257) (lf 3227927)) (node (node (lf 87421443301523) (lf 139653278580836) (lf 87421443301523) (lf 87421443301523)) (lf 35738221912093) (lf 13134568224772871192612) (lf 3473749)) (node (lf 35736342749201) (lf 4899512325) (lf 1941739) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 16040714383) (lf 1720444884831944766)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 6510321755) (lf 3227943)) (node (node (lf 972865490711134356) (lf 16913399920) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905971869) (lf 127008828350631) (lf 3473761)) (node (lf 88521357598865) (lf 127007083520135) (lf 69826572574823) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 17046683683) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 123709085573265) (lf 16980582593)) (node (node (lf 1220629) (lf 1925315) (lf 1220629) (lf 1220629)) (lf 3691307031) (lf 6510338127) (lf 3506487)) (node (lf 51129237069845) (lf 106115691405471) (lf 66527500754985) (lf 3178861)) (node (lf 1368227) (lf 128107668971721) (lf 62129856946257) (lf 10201423896))) (node (node (node (lf 110510650499205) (lf 139649252048936) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 6375923735) (lf 3293443)) (node (node (lf 86321931657349) (lf 16913072200) (lf 86321931657349) (lf 86321931657349)) (lf 8120606761) (lf 12986944728738600452128) (lf 3375433)) (node (lf 34636696838159) (lf 12953575601) (lf 136904835915945) (lf 3375481)) (node (lf 125906229436549) (lf 5436448837) (lf 2056439) (lf 125354795368476)))) (node (node (node (node (lf 1409392645) (lf 139648580960286) (lf 1409392645) (lf 1409392645)) (lf 128104447385737) (lf 5302181903) (lf 16980599003)) (node (node (lf 96217938927759) (lf 15301640246) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 123709622395033) (lf 3522841)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 1062977070778040516) (lf 3408215)) (node (lf 53328528777241) (lf 125907840344261) (lf 1941613) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 15302156388) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 62128917192783) (lf 9408965512754617893054)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6241755165) (lf 3162411)) (node (node (lf 17044376608787) (lf 17047715966) (lf 17044376608787) (lf 17044376608787)) (lf 35738356244535) (lf 9076843046387410583718) (lf 3228003)) (node (lf 88521223381137) (lf 1035941177349128326) (lf 69826438291535) (lf 10200834072))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 132506252353737) (lf 16712081633)) (node (node (lf 3556941843) (lf 16644595832) (lf 3556941843) (lf 3556941843)) (lf 3691421737) (lf 8523604059) (lf 3309887)) (node (lf 85837127663781805736230924) (lf 140200686117023) (lf 66527500738633) (lf 3260783)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 13577312605488510992464) (lf 16912678936))) (node (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 188022394503190) (lf 3416479)) (node (node (lf 702645114753925252) (lf 15033262176) (lf 702645114753925252) (lf 702645114753925252)) (lf 8120705049) (lf 123710025179345) (lf 3490121)) (node (lf 86441664369572064459407374) (lf 869299194305052832) (lf 136904835899593) (lf 3506553)) (node (lf 56628540153895) (lf 7315628109) (lf 2056371) (lf 131951865233436))))) (node (node (node (node (node (lf 1106053) (lf 92369580261406) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 13758931085) (lf 17114783975)) (node (node (lf 15944059559941) (lf 12080472116) (lf 15944059559941) (lf 15944059559941)) (lf 35737416605713) (lf 991321) (lf 3326223)) (node (node (lf 3691192343) (lf 139653010145376) (lf 3691192343) (lf 3691192343)) (lf 12550824091) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 8191210140627843104918) (lf 1614019) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 10000343173) (lf 442403) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 14966989007) (lf 16980484285)) (node (node (lf 927837190414786694) (lf 16643981366) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607913) (lf 136354476007576) (lf 3522845)) (node (node (lf 119307280507029) (lf 16643981419) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138589) (lf 1892455) (lf 3359067)) (node (lf 53330676293657) (lf 5302198343) (lf 139104396091621) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 1925283) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 53331750363153) (lf 17114800369)) (node (node (lf 3422740499) (lf 13423370312) (lf 3422740499) (lf 3422740499)) (lf 103915996881045) (lf 139103322218653) (lf 3326251)) (node (lf 102815008792731) (lf 69823350956063) (lf 66527500755045) (lf 3457381)) (node (lf 123708011454617) (lf 57729796874309) (lf 140203773452495) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 6241689621) (lf 1144052860462039232)) (node (node (lf 1946329093) (lf 123158724870216) (lf 1946329093) (lf 1946329093)) (lf 8120705079) (lf 140202699612319) (lf 3522881)) (node (lf 8117288054694580748428) (lf 1144019871287591070) (lf 66527500509225) (lf 3457393)) (node (lf 95119098552453) (lf 1794253) (lf 16175194289) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 1695823) (lf 16712130777)) (node (node (lf 112710479126669) (lf 16912908340) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 8120901705) (lf 3227925)) (node (node (lf 3691241495) (lf 131956697071716) (lf 3691241495) (lf 3691241495)) (lf 35738222026805) (lf 13134568226422340206660) (lf 3375445)) (node (lf 35736342749213) (lf 1613893) (lf 909419) (lf 3473791))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 13893165199) (lf 69827243663423)) (node (node (lf 82209907429028706310520840) (lf 13087801408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1466419) (lf 14698569883) (lf 3244321)) (node (node (lf 119307280490633) (lf 17046683755) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472861) (lf 13208337187768711561254) (lf 3375457)) (node (lf 88521357631633) (lf 6912794631) (lf 8855504637150434525356) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 123709085573321) (lf 17114603713)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 103366241058964) (lf 1826911) (lf 3375413)) (node (lf 120409073901723) (lf 69823216672799) (lf 62129454243913) (lf 3424615)) (node (lf 417827) (lf 99135754527527676485861384) (lf 9372026984762365821102) (lf 123155503644696))) (node (node (node (lf 110512261111943) (lf 131952670539816) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 186922882859028) (lf 3195139)) (node (node (lf 86321931657363) (lf 15772221512) (lf 86321931657363) (lf 86321931657363)) (lf 4362510377) (lf 12986944728738600517712) (lf 3211591)) (node (lf 1302559) (lf 35738356162593) (lf 136905372803303) (lf 3391859)) (node (lf 125905424130181) (lf 1925327) (lf 1007667) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 131951999451166) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 5436465167) (lf 8523833435)) (node (node (lf 918828892453707908) (lf 1597494) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318524493969) (lf 6510288921) (lf 3277079)) (node (node (lf 87421443301511) (lf 15435915366) (lf 87421443301511) (lf 87421443301511)) (lf 11658617006051033448476) (lf 13134568226422339960868) (lf 3490133)) (node (lf 53328528793617) (lf 6778626117) (lf 1958123) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 15033172003) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 1712209) (lf 1720444884026638398)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 6241869853) (lf 3309863)) (node (node (lf 972861642219094152) (lf 139654083887216) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905906333) (lf 9076870068535266394310) (lf 3490145)) (node (lf 106113677910169) (lf 127007486173319) (lf 62129856897071) (lf 16912613392))) (node (node (node (lf 13355901063) (lf 17046986878) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 123709085556937) (lf 16980517089)) (node (node (lf 1677893651) (lf 16107044931) (lf 1677893651) (lf 1677893651)) (lf 34638307581975) (lf 8523620447) (lf 3522871)) (node (lf 51129505521685) (lf 140200686117051) (lf 66528037642341) (lf 3309933)) (node (lf 1466531) (lf 7969930299079227113608) (lf 62129856913489) (lf 15771828248))) (node (node (node (lf 92919001325701) (lf 12080037940) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 188022797303878) (lf 3318163)) (node (node (lf 99516339658901) (lf 139651399532616) (lf 99516339658901) (lf 99516339658901)) (lf 8120606745) (lf 12986944728738332016672) (lf 3408201)) (node (lf 86441664369572614550798358) (lf 12953559217) (lf 128108608430249) (lf 3408249)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 2023651) (lf 126454307012636)))) (node (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 7449862223) (lf 16980598971)) (node (node (lf 113810124972175) (lf 15435874358) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 136904298930329) (lf 3244315)) (node (node (lf 18143619768341) (lf 16913317990) (lf 18143619768341) (lf 18143619768341)) (lf 103916399665309) (lf 1062977070778040484) (lf 3424599)) (node (lf 35736342732817) (lf 125907571875973) (lf 62129722662989) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 53331750412305) (lf 17114833145)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 4094074901) (lf 12839366271999406604316) (lf 3195179)) (node (lf 32437673631771) (lf 69823350956091) (lf 9076870068535266164902) (lf 3309923)) (node (lf 106113677893785) (lf 1646665) (lf 69826438291503) (lf 10939990040))) (node (node (node (lf 40133315338245) (lf 11274838056) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 8855446076609906966728) (lf 16712081601)) (node (node (lf 1946361877) (lf 2064451) (lf 1946361877) (lf 1946361877)) (lf 3691421721) (lf 8523604047) (lf 3350935)) (node (lf 86322065875085) (lf 140200551866527) (lf 57731139051561) (lf 3285391)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 13577312605488510992432) (lf 139648178307096))) (node (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715618958) (lf 188022797156374) (lf 3547567)) (node (node (lf 810733704834072708) (lf 15772418144) (lf 810733704834072708) (lf 810733704834072708)) (lf 8120508441) (lf 15101321433) (lf 3162443)) (node (lf 87421577519247) (lf 1597507) (lf 136904835899561) (lf 3539321)) (node (lf 56628540203047) (lf 14027432133) (lf 1859763) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a1eac3d508bd 0x11da49fc2fb05ce 0x11da4a0c3a90916 0x22924a1c3ad09aa) (w 0xb3a4a2c89f0a9a 0x7c607d81f10662 0x251e07d81eb059d 0xd5e1ab835b0475)) (q (w 0x1d121adc57707b1 0xc9c16547458f0a 0x252e3c4871a9293 0x17fc29c494d8dea) (w 0x16d4319494f8bf2 0x3c407c801692a3 0x25563c4878692a7 0x255e08a8117002d))) (q (q (w 0x194c45949598116 0x1984460495b8caa 0x4e24aec95b120a 0xd6411d495f8372) (w 0x6dc09c435586aa 0x128424f88e686b3 0x240c24e88f292c3 0x126c3e7496192c2)) (q (w 0x258e4b087db0f9a 0x22344408653111d 0x259e3c4870e92cb 0x18fc46049698e36) (w 0x1954461496b8c96 0x203a4b6c96b127a 0x4e44b7c1c7036e 0x25ce3c4872e92e3)))) (q (q (q (w 0x25de27b89758f0e 0x25e623b896908dd 0x1db42f9497b890e 0x123427b476d8d02) (w 0x25c64b888b292fb 0x25c40e381b91019 0x191445f49718272 0x25fe4b689391276)) (q (w 0x26063a887690e41 0x1cc44c1c7850e21 0x25ce4b9871a930b 0x25cc23b498789e2) (w 0x1cde39c87369313 0x262e1b884f70dca 0x11c435287790e25 0x127445946a582ba))) (q (q (w 0x243411d47139162 0x26360e981e503da 0x1b824c7c3430c69 0x6b43f649918f12) (w 0x1f824c9c13906b2 0x1a4c0894995837e 0x26660d68182932f 0x8ea4cdc5f90595)) (q (w 0x1284446499d853a 0x6b40c2499f90fe 0x268e20586289343 0x2696259859d0c51) (w 0x160c2c485e310dd 0x1e243b145838a86 0x26a62f68512934f 0x89a33bc6770d31))))) (q (q (q (q (w 0x1cb4382469983da 0x26ae11683e30d8a 0x11da4d6c2b90595 0x162430949af883a) (w 0x26ce0f282ce9363 0x1b1e116867b0d8d 0x4ca4dac0590445 0x1dcc34a49b7835a)) (q (w 0xf6c1ff83dc8d2b 0x1a6e33d869a9373 0x5a368c7850da1 0x1c5246ec84f11ba) (w 0x11bc4ddc7470ed2 0x261427c49bd8a26 0x1f642ab87d0937f 0x270e19a82ca9383))) (q (q (w 0x11ca4c8c9910f0d 0x1ce438b4473937e 0x22040e388788e2f 0x7040df88b2938b) (w 0x7040d6880e938f 0x74c0ea82229393 0x27364c187769397 0x18d23a5c7890e95)) (q (w 0x130c1f949cf8c2e 0x1b16362822c93a3 0x8924d3c9a70f0d 0x27562bb89d38416) (w 0x536230814d0961 0x118614e81e5044d 0x12c6340871b08f5 0x276627b89d78e5e)))) (q (q (q (w 0x4ea4edc2950449 0x8924eec1bf01ee 0xdf24efc587054e 0x5a4f0c27304d6) (w 0x218a4f1c0f501de 0x3d409d49e58926 0x27a620285b093cf 0x60c21584ad09d1)) (q (w 0x1de438f49eb8316 0x11dc4f7c78d13db 0x1be63bc86f893e3 0x27d61e689f38e66) (w 0x1dcc33849f789ee 0x148412a85b093f3 0x95411349fb8a3a 0x8ea12ac5b1049e))) (q (q (w 0x1c0a4fec3210666 0x27e61f1800513f2 0x1c0a4ffc73709ed 0x135c23b4a018ee6) (w 0x1c443c286f69407 0x18142528612940b 0x281e1df853309d6 0x8ea039c073044d)) (q (w 0x16a428f4a09856e 0xc8c19b823a9417 0xcde26489d08647 0x5c2d680350819) (w 0x51c06683f30476 0xc8c0b6816b0292 0x18740a6440d866e 0x23c04583f3002e)))))) (q (q (q (q (q (w 0x18d20a6c337081a 0xd1c26d84f712ea 0x6141828362866f 0x19ec33c440d8316) (w 0x93c2f489e88993 0x7b428f82270a42 0x19f43888468849f 0x11a41c7851c8b5b)) (q (w 0x187632a87dc8bd3 0x46233cc7390e45 0x9cc4f58189019e 0x1ee43dd814d04ea) (w 0x6340d181990f2a 0x13bc27984370896 0x1640ea84eb0712 0x4663ef84d70fae))) (q (q (w 0x5c0a6c0f31359 0x1f0c19a867b928e 0xe2417182db0f82 0x27a63dc89d18f8a) (w 0x1a0439781190976 0x1f7c26b84770e36 0x18743e387dd0c7e 0xecc02c81d50fb2)) (q (w 0xe942418a070f9a 0x46432887dc8233 0x13cc0d189e88233 0x11dc38d86810e5e) (w 0x464267805903aa 0xe94241861d0f8e 0x27443e341198fba 0x12ec3dc87dd0caa)))) (q (q (q (w 0x46602c81d50232 0xece25d80e908d9 0x22c230ec98909e5 0x13ca4c4c8b50726) (w 0x2ec3d249d1930a 0x281e4b984f293d3 0x1a7237ec7390df9 0x112c27b469d8cfe)) (q (w 0x283e1c98468941b 0x19c633986710009 0x19ce23689691405 0x220a508c71108d9) (w 0x2262509c87f0726 0x1aea50ac89d0726 0x19fc36b46bb8cfe 0x1b5e15c80168cff))) (q (q (w 0xf3250bc2090475 0xe8250cc4450aca 0x147c290802b080a 0x8b250dc1ed049e) (w 0xb9445546c18d82 0x157e2af890e943b 0x19ea50fc70307c5 0xc6411d4a21864e)) (q (w 0xcc418f823a9447 0xb2c0f586d6863f 0xc7c3f64331859e 0x1da43b346d79176) (w 0x1794512c7350ecf 0x27cc1e44a2789f2 0x11141c9855909f2 0xe4c2ac83c89453))))) (q (q (q (q (w 0x28b631f89149457 0x191c49a4a2f9226 0x194449b4a318c7e 0x8ea518ca31127a) (w 0x1d1437b4a33853e 0x94612882ca946b 0x28de17882e510ed 0x28dc44982df10f1)) (q (w 0x1bee3b486fa946f 0x11ba15dc0d10575 0x16ac28f4a39940a 0x69c0ce87ec9477) (w 0x28fe2f78634947b 0x19ae336866b0009 0x2842336c2df1151 0x12ec236467d8cfa))) (q (q (w 0x83a520c8011423 0x20041938a2113c2 0x6340d3819d1182 0x12ec2794a4383aa) (w 0x288426b8801148b 0x290c17288c112da 0x19b444781d51152 0x12ec0ce84f29443)) (q (w 0x21cc17488a89487 0xb944544a219442 0x1c6c501896d148f 0xe24510872f0d02) (w 0x4642418059074a 0x29261c784689443 0x216a525c1bb06f9 0x2172526c89305f2)))) (q (q (q (w 0x293652682e505d2 0x19ea527ca1d12d9 0x13cc25d87eb0646 0x280c38d86810e5e) (w 0x69c17288a309ae 0x19ea528c3a50712 0x1cbc52187ed0dae 0x135c501871b0d02)) (q (w 0x28dc526820914a2 0xe2432a863f149e 0x120c02c81d5074a 0x135c5038a028d03) (w 0x120c1d28a028daf 0x290e25d87ea940f 0x46608c86811441 0xcc2340c43707bd))) (q (q (w 0xcc60ea820913fa 0x19ea510c1d5041d 0x19ee0ea8209063e 0x11e44b9c97309ed) (w 0x294626b8874949f 0x27a2529c35f0c79 0x13dc02e8061031a 0x1e2437a872f1432)) (q (w 0x280c26b84450e36 0x25b442e88b1117a 0x83c19389e093d3 0x12ec0c68a1b1002) (w 0x28ac27784f71226 0x1c6c3c486f50e5e 0x25b446084d71406 0x83e47a844503aa))))))) (q (q (q (q (q (q (w 0x216408082090819 0x7ec43b82e305b2 0x202431a85ef10f2 0x13dc0c6819906da) (w 0x1ce4397878d0daa 0x1c7c39187890ef2 0x111426b8a030e36 0x18fc44588791122)) (q (w 0x267c44786510caa 0x10ac24183a50c16 0x12841c483bb085e 0x46429986050c26) (w 0xb8c403499f80b2 0x6644f589e19016 0x293a52ac4eb031a 0x43c431886f088a))) (q (q (w 0x253450c4a5785c6 0x2264452885b1406 0x4c402e89e114ae 0x135c27583a513d6) (w 0x11144b94a5994aa 0x135c44c88a51406 0x296e25d87e692e7 0x295c40381ad0dae)) (q (w 0x295452c897305c6 0x1e8a52ac4d7074a 0x13cc0d4836d05b2 0xbc157816d0966) (w 0x54419a82cf0596 0x7ec0c48957022a 0x25ca4abc10103aa 0x255c4f0819914ae)))) (q (q (q (w 0x1e2439c872f0daa 0x11e405d871b0e46 0x295408081290256 0x10ac1f683a509ae) (w 0x9ac119842f084a 0x254c1dd8a2104e6 0x4a602c838903aa 0x9ce45582e310e9)) (q (w 0x10941d289e90252 0x18fc32a8651085e 0x12841dd8a2104d6 0x120c19880590712) (w 0x184c25083bb07de 0x267c4a985330c0a 0xe2408c805903aa 0x28a436b8a308253))) (q (q (w 0x200448984bb0346 0xb8c439867b1436 0xfbc2418535074a 0x267c02c83890776) (w 0x184c09484a111ea 0xcc608c85330c0a 0x83c33dc65f1269 0xe9445483311182)) (q (w 0xeec1f784830a6a 0x267c02c84a10712 0x14cc30286130252 0x12ec33941298232) (w 0x12ec36b420f81d2 0x1b5603880b68663 0x184a4a9c4630c01 0xb6c42d49578942))))) (q (q (q (q (w 0x1f44ac80b6933f 0x202c3f587a3081a 0x6340cc81a30352 0xe940ea82db12e6) (w 0xeec21784250856 0xdac31580590712 0x46424182090ca2 0xbbc4cf442f8252)) (q (w 0x10be094842f12b3 0x19544b9c2dd1125 0xc1c0a5895293c3 0x185431485ab0476) (w 0x1dcc39e85070be6 0x278c0b483e30e06 0x12d425c818d0646 0x13dc45a87ed0966))) (q (q (w 0x1dc451583b309de 0x1ce437a870f0e5e 0x280c38d87230f12 0x135c10484450562) (w 0x22b445c8893117a 0x195442e88b11056 0x75421789e10ca2 0x14d41d286050a4e)) (q (w 0xfbc09481190906 0xe241dd840f07da 0xb6c455414b80b2 0x52c094863f12da) (w 0x464299860512ae 0x5b412b85b08297 0xe8401b80310a3e 0x20040c689fb13c6)))) (q (q (q (w 0x28ac1d984f71226 0x1e2437a870f0e5e 0x280c22284cb0e36 0x23d41f283ed09ae) (w 0x184c49a84a10776 0x13ac1c483a50cbe 0xb6c46043ed925a 0x1640ea83ed085f)) (q (w 0xb6c4b643ed9152 0x120c08c83ed0997 0x22a430285330a6a 0xeca08cc14b0252) (w 0x22a2094c4bb137e 0xc1c300414b85b6 0x22c36a43098612 0x14ce3108a5287db))) (q (q (w 0x4ea053c275014d 0x188625085358106 0x288a36ac29106e1 0x194c49e4703864a) (w 0x184a391c119120e 0x1e243a1473d893e 0x254e0d686208ee3 0x278631f86491209)) (q (w 0x18d2391c1190e46 0x23024f1c4e1068e 0x37c3f549e992b6 0x288e05281889437) (w 0x18c2514c09d0175 0x5044d54a538b6a 0x1dc43c3413f827e 0x29564d385e28283)))))) (q (q (q (q (q (w 0x14f252bc7790f19 0x296630285690a12 0x11ba502ca05079d 0x25a42364a5d8726) (w 0x1c0a530c47b14bf 0x8ea381c329125a 0x11ba18dc31b0656 0x260423e4a639312)) (q (w 0x7dc1644a658a62 0x1d32118c231056e 0x10b42e74a678f0a 0x16f42df89aa94d3) (w 0x29b64a683ca94d7 0x29be24d85730c25 0x27a2026c04d0271 0x17b429549e989d6))) (q (q (w 0x26ee4dd850e94e3 0x1e1a3a7ca570e9d 0x1c8423b478792ce 0x1d463b4875092cf) (w 0x11ba388ca670e21 0x295e1df8a13090a 0x11a2533c07913cd 0x19844f44a7392d2)) (q (w 0x24f4270881a94eb 0x1d1e3b4874694ef 0x1da609c80270269 0x29e630285690c25) (w 0x1dd253dc0f7059d 0x29f6306847b1296 0x27bc23d4a7f890e 0x9c01482ce9503)))) (q (q (q (w 0x2a0e2d98536804f 0x273630689cd08d9 0x24e4542c2eb1151 0x2a2632d88a8950f) (w 0x1c6a545c3a911e1 0xe4c23e85130ee2 0x228a3b8c5050752 0x2a1a546c92905d6)) (q (w 0x29d61b58a750cb6 0xb22543c4e114fd 0x2a4628f8a8f8bfe 0xb32549c449079d) (w 0x13240024a958bfe 0x2a5e04d80ba8993 0x11bc234815502ed 0x1e243bc870f0d56))) (q (q (w 0xe4c23d871b0e3e 0x264431b46ab890a 0x229a38dc5b506e2 0x1414296471f85c6) (w 0x94612882cc8ef3 0x46a4c8c2eb1125 0x11fa54cc009000e 0x1c6a54dc7910cf2)) (q (w 0x22fa54ec4e1068e 0xbec38f49919322 0x22da38fc99105f7 0x27a438f49918752) (w 0x1ba437349e994ea 0x27a417188a88dcf 0x27a653a871f0ca6 0x29d61d485050a5d))))) (q (q (q (q (w 0x29962da83a914c9 0x229a54fc6150c01 0x1c07e4aa185d2 0x1d3c31b400f801e) (w 0x2a8e242847a8e9f 0x75c164832910a5 0xc7411d4aa583a6 0xe945414aa7865a)) (q (w 0x2aa614788bc9507 0x21da356c6e90d59 0x229a555c88d05d6 0x2aac17a8aad85ba) (w 0xf8c50086ec9557 0x43c4544a018736 0x43c44f4aaf9036 0xe4c48948139026))) (q (q (w 0xae408d4ab191ea 0xbc12981f69567 0x14e02980a6956b 0x188a053c1d31569) (w 0x165c2e646238b36 0xef61c483bc8b9b 0x142a1dcc3890771 0xe241dd450b871a)) (q (w 0xe2e1c584628777 0xe821d1c3870745 0x75410843a1870e 0x118e2cb85ce8423) (w 0x16c22d7c5950b5d 0x74c0fb45b18b2a 0x7e60e981f883ef 0x29a215dc3070575)))) (q (q (q (w 0x3dc4a443078b2e 0x16962c685a48b9f 0x80a2d1c58d0b45 0x7341024203839a) (w 0x73e0e782b4840b 0xec215ac3810735 0x163c2e0439b8706 0x141e2c885068763)) (q (w 0x280a2e0c06f13a9 0x6f41f649498906 0x27563028a6e87db 0x19ca534c54914e9) (w 0x165412a46738906 0x8c611b823084ab 0x26ba094c4830251 0x153c532423789be))) (q (q (w 0x29962c78a6a935f 0x1233ac6750009 0x1a2c06440058cde 0x19be35e822c8193) (w 0x8b2345c6bf0459 0x1b24124422d8d86 0x73e36681ce8493 0xf8a35ec6ff07c5)) (q (w 0x1c141f146bf8e02 0xf8e38383e28d87 0x12aa211c7090845 0x1d0428344ab8e4e) (w 0x141e39f85068d93 0x1aa22f9c76f0be5 0x1e2421146a98f12 0x12ae3c484aa8847)))))))) (q (q (q (q (q (q (q (w 0x3222f9c7850be5 0x1ba435340c98e72 0x1a2637486888d4f 0x1af2337c7810cdd) (w 0x1e0c00246bd8f02 0x1a2e3c1868a800b 0x1afa0e7c783039d 0x1dcc34746bf8f06)) (q (w 0x1ad63b986b48d1f 0x1bc2366c7730dd9 0x1d7c3ae46e98ee6 0x8b63af822c8ddb) (w 0x19d2350c72d0d41 0x1cb436146758e5a 0x1a1e36f86868d87 0x1ae2351c6df0d45))) (q (q (w 0x1b7c34846b98dbe 0x1ac636f86b08d23 0x5a36fc8d5002d 0xe1c00b43eb87d6) (w 0x1bc64178016870f 0x5a1bfc37f002d 0xe3400b43898712 0x1bfe4308016871b)) (q (w 0x5a380c8cf002d 0x22bc00b4705918e 0x1c2647080168e0f 0x5a393c8e5002d) (w 0x225c00b472d91b2 0x1cfe46980168e73 0x5a3a0c7cb002d 0x21f400b475d9196)))) (q (q (q (w 0x1dbe3d380168ebf 0xfca00bc7ef002d 0x341f94015802a 0x4600883f2801b) (w 0x142a1f9c8470dbd 0x75c15d450b83b2 0x1b7e0e486f08577 0xe321bfc83106fd)) (q (w 0x74436441d983b2 0x141e0e88506871b 0x1c02364c8210dfd 0x20d438246f1907a) (w 0x1c0641687068dff 0x1c9a382c8530e11 0x212c396470790ae 0x1c9e41487388e13))) (q (q (w 0x1d02396c8410e7d 0x20e43ae47398f7e 0x1d06412875e8e7f 0x5a3aec79d0edd) (w 0x120c10740178fca 0xcde0cc8336841f 0x1dc2127c57f049d 0xa40fb475f8a92)) (q (w 0x23720fbc2cd04a2 0x24a40068011002a 0x88c12581f8801b 0x4610585770b82) (w 0x560f682b90599 0x94622e858707b9 0x1dbe17382f310ed 0x1dc643f83a91109))))) (q (q (q (q (w 0x1dce44585b51109 0x1e0644585571105 0x1e0e44e85571149 0x1e162ab856111d1) (w 0x1e2644e855d1131 0x1e7648985571269 0x246a3d3c48708f5 0x23d23e5c5470aae)) (q (w 0x1a923f7c9130aba 0x18ca352c399010e 0x17ec30a85410b66 0x20c621b80bc905f) (w 0x9e613682790169 0xadc420c0330591 0x29c0b642318462 0x11141e74847859e))) (q (q (w 0x12ec06f847290c3 0xadc11882ca88e7 0xa8c14d823a8463 0x16d40fe852c90fb) (w 0x134c4e748978a0a 0x10f422183e2915f 0x232e2fe8628918f 0x233e27c89a50bc9)) (q (w 0x213c494887d0f69 0x1b0c3ab85a490fb 0x22bc4ba84f28eaf 0x2442469c4b509a6) (w 0x11a246ac5630ab6 0x134c27948d9896a 0x19f439844d3896a 0x1b6a470c4f30cfb)))) (q (q (q (w 0x25a116c317045a 0x25a18bc4070546 0x16d43bc4407880e 0x23960fe852e8db7) (w 0x25d61a784db0c6d 0x2f20eec1dd0a21 0x2a5a03ac08b00ea 0x16742ee406980d2)) (q (w 0x14142da852a934b 0x29ae22184f8939f 0x23721a5c34b0c69 0x18da034c07500d2) (w 0x168a03ac25d04be 0x9762c686bd0eaa 0x168e22686bd0e15 0x7542cb827713f9))) (q (q (w 0x29be024852e8e17 0x107e20c841f0a55 0x29d619483271001 0x2292023c04714dd) (w 0x29be45488930cb2 0x2ad650f80d70ce1 0x2ade2c9858f0c61 0x2ae619f86190c69)) (q (w 0x2aee32086451179 0x2aec4618659126d 0x2304326893c9577 0x143a55dcabb126a) (w 0x214c38143fd87fa 0x16442874abd8652 0x1d443bd4abf8b1a 0x13dc4f983ce9583)))))) (q (q (q (q (q (w 0x1a60d7806893e7 0x18a24fac9f509f1 0x16cc3184ac38c3e 0x17ee2fd8538958b) (w 0xb222afc5650abd 0x13c2563c1d703a6 0xe3c3404ac98e62 0x26e41d183da8d03)) (q (w 0x14dc13b8a209373 0x16642854a218a7a 0xa2e1458aa88a17 0xf5a420c8410595) (w 0x10a42314aa98746 0x107e20f84f69597 0x2b363a4871708d1 0x107c20a84110a55))) (q (q (w 0x2b3e1d283c8883f 0x18ac29b87230a71 0x1cdc3be47238c06 0x69422384f695a3) (w 0x270e07b89c295a7 0x12545224ad58bf2 0x2b5e07b82ca948b 0x217256cc65310e5)) (q (w 0x1fc09d4adb933e 0x267e4cf885895bb 0xd961b2823306cd 0x25a1b3c32910e5) (w 0x934016840902c6 0x2732016c0b70176 0xb8442d4163890e 0x196c42e424d90b2)))) (q (q (q (w 0x273656c8871127e 0x2b6603c80f90275 0x18da4e6c9cd10e5 0x275c2794adf8f22) (w 0x2b8e568860c95c3 0x2982572c9830765 0x1c409d4ae78976 0x29442418ae095d3)) (q (w 0x2bb632a887295d7 0x2382577c0650d91 0x252c4a04af18976 0x12ec0d188e095e7) (w 0x2bde576885c95eb 0x216c170887105b6 0x1b2415c85ce95f3 0xc9c09a804b004e))) (q (q (w 0x2bee07b81bf13ba 0x1b4431839313e5 0x9c43786c90896 0x136443983350ca2) (w 0x21c430985430906 0x1e7c2fc82b9127e 0x6f402e81f7100e 0x4d409b818d035a)) (q (w 0x217407b89cd10ca 0x219c57c885915f6 0x12c01386c895fb 0x98c2d0822c95ff) (w 0x1d1416c817b0a22 0x1cec398867f0d5a 0x17b430c898b09ee 0x160a116c343066e))))) (q (q (q (q (w 0x21a42da8975134e 0x279411642638ae6 0x112c0c6826309b6 0x6f4403879f0522) (w 0x21d457f813b035a 0x19442a1863f10de 0x17e415782b90c26 0x216c16782cb03b6)) (q (w 0x21ac40f8873066a 0x2bec42e80f702a6 0x289a116c10110b2 0x21c2131c2910896) (w 0x2bf41168583927e 0x21744e6886510ce 0x8b657c885915f6 0x21ca575c60315d5))) (q (q (w 0xea45274afd866a 0x201c2228aff89b2 0x45c43189e510de 0x184c364857d0af2) (w 0xb2c0fa85f90572 0x21740d48afd059e 0x29e4434810115f6 0x219449f887101ee)) (q (w 0x216457d885d139a 0xb2a580c22d15f2 0x3dc2fc8afd95fa 0x218c0878afe9607) (w 0x2794437844510b6 0x184c2be857910c6 0x6a453c88691606 0x6b44038afb10ba)))) (q (q (q (w 0x2c042c180f7026a 0x2bec42e89cd10ca 0x8b657c8859045a 0x1c436482b915f9) (w 0x6f409a813b0096 0x216407b822d0f3e 0x1c4364422d95f2 0x4d409d8115022e)) (q (w 0x45c09c4579836a 0x2bee03281b513cb 0x1364570810f10b5 0x16d431b4afd8906) (w 0x2c061a384db15ff 0x1f9c0d184bb15f9 0x2bf64e68865045a 0x15e407c80f10d91))) (q (q (w 0x2bf4403857995f6 0x2bf657c88590f3e 0x21ba581c65110e5 0x13cc2258a510c8e) (w 0x11b44c1873109f2 0x68c25d80d50906 0x1740808136960b 0x218c1d489f508fa)) (q (w 0x252c53c857d10d2 0x27d62a184f90e5e 0x15cc43a85b510d1 0xe4c43988630c7e) (w 0x260c23489f510ce 0x1d9c2a185e30e62 0x112c14884f90e6a 0x29441698afe93eb))))))) (q (q (q (q (q (q (w 0x2bac42d886910ea 0x27d430986050c06 0x120c27c872f12aa 0x2c14581886f0896) (w 0x273443281a30976 0x160c57e822d0fce 0x201c2bc879e93eb 0x1e9a2bcc1910342)) (q (w 0x1e9a575c80709b2 0x45c5754afd821e 0x19144394aeb8202 0x2c164fa8b0390ba) (w 0x2c1e07c8027026d 0x2c1c36480f11359 0x2bf442d4b0786ce 0x136c27c872f1296))) (q (q (w 0x1e7c4318807088e 0x4d4032806d036e 0x2382584c495026e 0x2c1c58480d5092a) (w 0x21d452884bb0af2 0x4045288ae0960f 0x12ec24a8b05160e 0x1f9c2bc89f510ba)) (q (w 0x219457c8859045a 0x2bb4438422d939a 0x27d442e822d0af3 0x4d4025813a845b) (w 0x27d649f885c8097 0x2194528893f1605 0x8b42508871139a 0x21bc32c887295db)))) (q (q (q (w 0x2be64338a7f0aae 0x160e11684a10b05 0x7d4581ca950a41 0xe3c53f854315f2) (w 0x11ec38e898308d2 0x404576858310ba 0x128443884810262 0x201a03cc079045a)) (q (w 0xdac0db830115fa 0x8b42508871023a 0x30400286d913ea 0x1244c1894b08da) (w 0x13cc30e87310e5e 0x120442f881f15c2 0x8b42508871057a 0x63400c89cd10ca))) (q (q (w 0x6dc4fa401980f2 0x1e400c84d9100e 0x128443889cd10ca 0x6fc4234019845a) (w 0x24fc167885d03ea 0x12ec43987e7066a 0x273443280190966 0x6611684a110e2)) (q (w 0x29fc29e854d10d1 0x40402a80570a32 0x4c44238a5110de 0x6fc322865900da) (w 0xae442e86290d92 0xb3c2fc85fd0bfe 0x1f9c19a82cb127e 0x21c425984bb10e6))))) (q (q (q (q (w 0x2734432822d0942 0x10dc1ec40798032 0x11a42778543071e 0x13644c1872f14fe) (w 0x2bac403871d1296 0x4c4080811700ae 0x1bac15a451980da 0xd9c16546eb8cd6)) (q (w 0x21c428c86c90572 0x1e443284810942 0x6600c89cd045a 0x11a423680210009) (w 0x1cc418089830db2 0x13cc0878109021a 0x6dc40384d915c2 0x207c1b58019031a))) (q (q (w 0xaf4240811d10be 0x1e44e68865045a 0x8b4250887113ea 0x2ec18b80b68033) (w 0x1e7c40383d90136 0xe940d08191086e 0x1f9c23b84f309de 0x1934225886e80f3)) (q (w 0x26c3cf81a109f2 0x1364403835d0316 0x217403c84cf14a2 0x260c4a587310b06) (w 0x58c23685430e1e 0x3c43f386c90976 0x49c09780f901ee 0x219400c80d5025a)))) (q (q (q (w 0x12844388481139a 0x18644d54019845a 0x18dc31a841b0b76 0x1e64a5895508ee) (w 0x128443880190499 0x182c2514019845a 0x4b600c822d139a 0x4b6096864b10e1)) (q (w 0x6340df8a5b09f1 0x21940968a50849b 0x25c05c412d939a 0x5441f284270012) (w 0x62c0c184ad09d2 0x2614d8355013a 0x2e604e84370175 0x1e7c22381a109e1))) (q (q (w 0x43c39888070012 0xecc53089830202 0xcbc3f384bb01d2 0x21cc1968aa7063a) (w 0x216417088710c96 0x2194410886d06ce 0x218c1168481139a 0x26096885b0032)) (q (w 0x43c25d80e914c1 0x8b424089cd10ca 0x6fc3f3812d10b6 0x216214dc1b7100e) (w 0x26004829b06ce 0x11142b08ae309dd 0x196432a886f10e2 0x218c24089cd10ca)))))) (q (q (q (q (q (w 0x21cc116812d0032 0x102c0328092825b 0x7cc3648aeb0262 0xb3c423816d03ea) (w 0xae4314824d01ee 0x173c4a587370bfa 0x18343f387750efa 0x21c422285610976)) (q (w 0x21cc32c865510de 0x4b425988630902 0x8b400c89cd10ca 0xb842bc40098012) (w 0x2642d800910b2 0x6411689cd0945 0x4c4038879e825b 0x144a038c18d0352))) (q (q (w 0x14e2126c46f0582 0x4c214dc5370232 0x1e7c07b807115de 0x6340d181a90fce) (w 0x18dc541886880e3 0x252c4aa894108ee 0xae403884f70e5e 0x2bc2180c3430bfe)) (q (w 0x3dc07887e700e2 0x219418082cb01aa 0x218c1168481139a 0x217416d88590032) (w 0x14e443440718012 0x18dc0fd85b30b6a 0x17fc33f879105b2 0xb2c3928679055e)))) (q (q (q (w 0x1c4080812708f6 0x120416d834310b2 0x1114004885d045a 0x2734432801910c6) (w 0x16d433c8ade80e3 0x1d1412643019282 0x1c442d424d9306 0x194443a8a5110de)) (q (w 0x4b431f86110c1e 0x1c611689cd10ca 0x4b60cc84d909ed 0x216a18bc00915b5) (w 0x153c23e852f05aa 0x219c28488690752 0x260c4a5874b141e 0x68c27c87310e5e))) (q (q (w 0x216419a87e70976 0x8b42408503062e 0x1114004885d00e2 0x2734432801910c6) (w 0xd7631f8a50862f 0x9dc29e8a0710e9 0x18142b4829b0b92 0x252c1ae894110d2)) (q (w 0x216427c89fd0e5e 0x21b425d83b30346 0xcd44cf43679042 0x12041b384ad8fce) (w 0x217411684a300e2 0x6443184450012 0xc5e18b89cd10ca 0x283c1b3c4bb0959))))) (q (q (q (q (w 0x12044c1831710ce 0x2442e822d00e2 0x2734432801910c6 0x1c41b384ee862f) (w 0x218c22283170e62 0x1204004885d0032 0xd744e68865045a 0x273400c84a310ca)) (q (w 0x19444374009845a 0x8b44e684a30012 0x142428e40098032 0x2443940198ad2) (w 0x1f041b58a4c8013 0xbb442d40718012 0x2643880090f82 0x18142b485090535))) (q (q (w 0x916122825c845b 0x11ec08181050991 0x8dc211431787c6 0x8de4a585b9074e) (w 0x11e41aec9810a55 0x240388af686cf 0x1c64d385dc8013 0x178a211c3931379)) (q (w 0x1bd41e64479886e 0x14664dd846e895b 0x11f22bcc2910bc5 0x155c46b4583820e) (w 0x1b6617688948d93 0x22b23cfc07713cd 0x1f0646f865505ca 0x25723f3c65311bd)))) (q (q (q (w 0x239442f480785ca 0x235c2b7858511a2 0xe0c2a183c9088a 0x1d4437d83850702) (w 0x216631f88de9043 0x8b2431c7e71191 0x21a646688678b66 0x239625d81a30dad)) (q (w 0x135c25d81a309e5 0x195446f499f8906 0x252c50149a7915a 0x13640c88ae09377) (w 0x22b24f3c10f139b 0x7b416749f585ce 0x8be117809694a3 0xdfa4bdc0d512f5))) (q (q (w 0xb2c16782b903d6 0x5b4012813286ff 0x5042874a5b81ea 0x6d403e81309507) (w 0x2b7e0c6817895b7 0x2b8e50583a10a41 0x2314245882112cd 0x184a410c3830ae6)) (q (w 0x218c26b88210c0a 0x208644a885911c6 0xf2431b855910d1 0x235c45684450686) (w 0x1e4446f86510caa 0x280c39086790df6 0xe0c42c88e309ae 0x225441084810702))))))))) (q (q (q (q (q (q (q (q (w 0x259e32888de90d3 0x231425087c10f91 0x218c44a882110d2 0x18dc1a189a68f83) (w 0x26c2410c4d70b6a 0x27bc41048698942 0x235c42c88e31406 0x218c241838312ce)) (q (w 0x1f0644a87c111a2 0xdf2410c06b0449 0x11441ef485986aa 0x151c46644518746) (w 0x89c10581ed11a2 0x21ec03582a7044a 0xbac170854310be 0xac42f948638c1a))) (q (q (w 0x27d432d88de918b 0x76c11148d1912a 0x259e284852091af 0x236a4d3c2570b61) (w 0x184a3f3c8d10fce 0x20c0fb48d18aea 0x1f0436c88da83ef 0x6fc07b81688db3)) (q (w 0x27be10582229363 0x135c1c0838312f5 0xb9c456864511c6 0x1f0446d889511be) (w 0x1b224bdc7e71192 0xdfc466860d10c6 0x252c3ba897b14a2 0x191419488e31406)))) (q (q (q (w 0xb8442f88ad10f6 0x22541c182eb05ce 0x123446f86d90f92 0x1f0446d87e71192) (w 0x1b26078801486ff 0x18a222ec45d07bd 0x10b41dd46d98966 0x4e23e0c53d0a72)) (q (w 0x1f9e24e87c98106 0x23d20fbc1f7026d 0x9c4231485f890a 0x7b415b82c890c7) (w 0x22561d6894890f7 0x892456c2951339 0x255a464c2090532 0x6444e848e38c0a))) (q (q (w 0x14fa4abc4bb0766 0x26aa2e1c5c30c0e 0x1fb24bdc349069a 0x994101499d866a) (w 0x1f124e8c52b0a5e 0x2b0a4fac2f105b6 0x1322561c23b0646 0x542575c0dd01d6)) (q (w 0x158448d4305860a 0x12342794aed8aa6 0xbc012821e891b 0x26de08b89b6804b) (w 0x13da182c3050309 0x128a577c447032e 0x2bc6098813500fe 0xa343cd807d103d))))) (q (q (q (q (w 0xe4c2894af78522 0x20cc0e5c1d10396 0x14b2582c83b15f3 0x3e436f4ac19582) (w 0x2b0430646df81e2 0x138423d4ac18b6a 0x18f42678a7c960f 0x2c26175881e94fb)) (q (w 0x213432d82e71055 0x882585c8270ca6 0x21ec11d88ad0412 0x153440f883f03da) (w 0x169c2d588490ac6 0x150c19488430392 0x2c3e0f98a3a961b 0x2a460f685811521))) (q (q (w 0xb3c16581e51411 0x2132504c8430392 0x191431f882b05ce 0x2b044264b11904e) (w 0x73432c86551092 0x135c31b4ac183a2 0x1d4458ac78f1627 0x194442485b50a5a)) (q (w 0x20ac1a182e7109a 0x7360e881cd1582 0x1a620e8c3431629 0x178c41d828115ee) (w 0x21a441984450396 0xb8c3de881f0aea 0x2c2c41b882705ca 0x212432a882b0c0a)))) (q (q (q (w 0x7443a387670ca2 0x19544158b0b106e 0x21a457c41cb904e 0xb9417187bd103e) (w 0x19544158605104e 0x72c2d9822d1076 0x1f8a0e8cb0b106e 0xa6c2ff899f1386)) (q (w 0xb8c3de881f0aea 0x7443a4873705ca 0x181441581cb0b66 0x2c2c41b88270caa) (w 0x82c36f8a088397 0x281c29f41d18412 0x2c1234ccb0b106e 0x14ea36fc5770ada))) (q (q (w 0x1b7c34c85f7140e 0xbac3de881f03a2 0x2c2c41b882705da 0x252c3bb87450b66) (w 0xb9c41583290eea 0x20fc0e5884d0c1a 0x21545858837039a 0x1e6a34cc8271622)) (q (w 0xa0415285e30896 0x6ec506879a8fc7 0x1f8c58441bb831a 0x1b7c0f282208f37) (w 0xbac3de881f03a2 0x210c0e4835505da 0x201419487770e8a 0x1e6c3ba895512ea)))))) (q (q (q (q (q (w 0x20ac32c88490d32 0x18343bd876705ce 0x73441f81cb109a 0x2c2c41b8b1110aa) (w 0x135c0dd41c9904e 0x20143cd81c906fa 0x1964424869912ea 0x1d9c173882b0652)) (q (w 0x1df43bd89550e6e 0x72c426860d0eea 0x2c4442a81cd107e 0x6ee5858837104e) (w 0x189c1d080f9059d 0x7b428f85211416 0x156441d81c98a12 0x21242a188e31066))) (q (q (w 0x189c16441cb8ca2 0x7b42fb85f90a3e 0x1514419883b10d2 0x21240e5883f0a9e) (w 0x21343de881f0ca2 0x209c17382e505c6 0x2a420e5c1bb0a86 0x207c419883b161a)) (q (w 0x21342b185610aae 0xca432c86551092 0x7340e5882a839b 0x120c41b41bb8376) (w 0x14b20ddc1bb1616 0x10141d041cb8e9e 0x14842028254839b 0x6dc42c41d18a3e)))) (q (q (q (w 0x1b7e18c887a8d33 0x17720ddc1bb10a1 0xb84413474f8b66 0x14d23cdc1bb1046) (w 0x20c2514535893a 0x21323dec1350262 0x12e4535479b8f36 0x20ac16d88268fc7)) (q (w 0x1e6c0dd88230caa 0xa5c51441bb90a2 0x4ce04181328f37 0x62402c6170be5) (w 0xdc1d0481f871e 0x5243118600806f 0x141a0a4c3090576 0xe141c642bb870a))) (q (q (w 0xe162a387788613 0x232214dc6050535 0xc9c4d8438d8ae2 0x15c62b988e28a0f) (w 0x273a300c551112d 0x126456946238a8a 0x1d7e242875e8933 0x1d5a008c0070021)) (q (w 0x12144d747578b1a 0x1a9607386a49047 0x20ba239c19d08e5 0x137c11b48278bea) (w 0x20ae26b89d8846f 0x14ee29d85f70a7d 0x11ca008c06f0021 0x135c1804473892e))))) (q (q (q (q (w 0x8de21d82368603 0x10ee1ed80351371 0x125e438806f11b9 0x14fe25a84b907c5) (w 0x1baa417ca0508d1 0x2bac29f46eb8376 0x20ce0dd8a0f08de 0x88c113826b1465)) (q (w 0x14aa41bc1ed10f6 0x20ee282852b8752 0x20fe3068ad109f1 0x11dc08183ad13f1) (w 0x138a421c1bb08f6 0x11f2271c6bf0e56 0x1a34076472b8752 0x2ba2424c1bb0cd6))) (q (q (w 0x135c40e484d81f2 0x1574478485189b2 0x14ea3c2c785121e 0x172431e48558b92) (w 0x225e0878b0690b3 0x4c2464c207043d 0x45439f48e3842e 0x44442449af822e)) (q (w 0x1d5a4d8c1070216 0x270e2ee85e30482 0x288a4bbc97714a5 0x295431b49cf86c2) (w 0xfec2d089aa93f3 0xfee0dd85130a22 0x281630b84dd0c61 0x22379c6f30735)))) (q (q (q (w 0x282624e89e90f92 0x288e27b83f709e5 0x299209fc1bb027d 0x6ec3354a298376) (w 0x160dd80048cd7 0x19c2264c1bb0991 0x6ec33a46718376 0x1b160dd86c48ceb)) (q (w 0x1b02363c1bb0d8d 0x6ec33746c18376 0x1a2e0dd868a8cdf 0x2ad24d5c1bb1355) (w 0x6ec03c4a338376 0xc5e0dd831680f3 0x2baa4bdc1bb12f5 0x25041d841bb8376))) (q (q (w 0x1c343ac8287089a 0x176c20a86bf1356 0xdfc2c784f71446 0x14fc27a4a5584be) (w 0xa242ed85b90d8e 0x237227ac25f0b1e 0x15fc48445db81de 0x181444f4a658aea)) (q (w 0x120c52a4a6b8c26 0x252c39b86e306e2 0x66436786d30da2 0x18d430c88af0c6e) (w 0x1e8a367c34709b6 0xb6c14889f500fa 0x1cba368c2ef0012 0x106c27b86d39376))))))) (q (q (q (q (q (q (w 0x136c31b83b1087e 0x26ee29f88e0887f 0x1b44149843f0b7a 0x241bf8199044e) (w 0x1b2c363828105de 0x163c12f868b0eb2 0x136c31a86190c6e 0x16f448d4293868e)) (q (w 0x16142ba89bb0b72 0x8fc36384830526 0x186431b858f04be 0x1b3c16181db06fe) (w 0x28fc0cc82ef0012 0xa4e1a384db0c6a 0x10fe45286511151 0x78415a45bd85b6))) (q (q (w 0x287c4d580230d9a 0x262c511846f088a 0x16ec2dc8a6b0902 0x18dc2c785bd0e36) (w 0xdfc16d8619115e 0x1cdc37189830c6a 0x23aa011c3710dca 0x28a215ac71b088a)) (q (w 0xad448d890f03c2 0x1b9439b898b1446 0x1c6c47542b586e2 0x162415a849311e2) (w 0x8c2c285750afe 0x186445786370526 0x2436782c306fe 0x18d451f819905de)))) (q (q (q (w 0xb6c453834709b6 0x151c44f402385e6 0x10c2644293913a 0x55406c817702f2) (w 0x10c0bc40d981ca 0x6ec021c14302ee 0x1a8c06c80dd01cb 0x13dc511841507c6)) (q (w 0x1b84354858f09e6 0x80a06cc6e50e6e 0x11c33a81558d6e 0x30c0bb40478182) (w 0x1a8c07240c38182 0x13dc511841507c6 0x1c944a586ad0e5e 0x39606e80e90b1e))) (q (q (w 0xeac1d886710eb5 0x97c4a08a030836 0xdfc07280eb01ba 0x26aa15ac4db0c6e) (w 0x13dc51185a3050e 0xa1c04c81788587 0x1a7c36086ad0286 0xb0c338873b0d0a)) (q (w 0x280c23d841b0092 0x3a412f858f056a 0xdfc07280eb01ba 0x18dc45786350c32) (w 0x3961a384db0332 0x1ab435080430ce9 0x13d4144873b0d8a 0x3a406e80eb01ca))))) (q (q (q (q (w 0x1864457858f0332 0x18dc12f837f0c6a 0x3641b884db068e 0x22bc31b819906fe) (w 0xd1c26d86350c32 0x89a011c4830046 0x10fa021c5890106 0x281c1ee40d9888a)) (q (w 0x226425085890106 0x136c27b843701b2 0x1e344f689f50906 0x256416d87910e6e) (w 0x1eda011c1990046 0x229a06cc8f5088e 0xbcc01180e585b6 0x23cc22289328047))) (q (q (w 0x1b6a12fc5810af6 0x247410f893303f6 0x150c2bb80830b0e 0x16d42a281ca856b) (w 0x137c31b41cb8a0a 0x124e22289f8887f 0x238226dc4450bc5 0x4e227ac4d1096a)) (q (w 0x141421145a380d6 0x180c30289208847 0x1a1626483e28b7b 0xe5c06080490822) (w 0x11dc23d84ef0042 0x27b439b846d08d2 0x1e2c3c687911306 0xe9c1e4468b89ae)))) (q (q (q (w 0xae439c44398872 0x2802013c2c9004e 0x43c53f469f888a 0x89403d87388d43) (w 0x11da354c5770b82 0x15dc29c448f891e 0x5b2360c5ff0bf2 0x285a12cc25904ae)) (q (w 0x1b2e29d81d583aa 0x123a366c48908f5 0xc22247c4df074e 0x1b3e1d483ab0376) (w 0x2122002c005132d 0x134450f46d18182 0xe4434246db89aa 0x1d6e32a892c8dcb))) (q (q (w 0x147a4acc2e11145 0x16541f4851d006e 0x13c1dd40378b32 0x287c374839a809f) (w 0x4e4065813a8dd3 0x26ee225883e932f 0x2a324fac6591259 0x256449449f98eb6)) (q (w 0x285e322892c940f 0x228a4acc9591111 0x1bca52ac92905da 0x3d409846f38992) (w 0x2b06085847a956b 0x18a2568c9e90011 0x166c496865b099a 0xfa62ca83f107d2)))))) (q (q (q (q (q (w 0x287a026c0550099 0x19c442484b7097a 0x166e17388a2899b 0x166c45d4ad39252) (w 0x24344c6851e8b37 0x16642ca8239046a 0x263604b80b68b2b 0x1442574c0570779)) (q (w 0xb22121c243048e 0x18fc49642478572 0x2bde17288a295d7 0x2be61d7811108f9) (w 0x2c1645d82e31145 0x265c57d879f07e5 0x3bc08a8ada95f7 0x60c31d89a0960f))) (q (q (w 0x45c05b813102be 0x17e416440b78136 0x24344a68a2a82bf 0xdc22283a91282) (w 0xfca01bc48311de 0x4e43b480cd00da 0x20540d68187026a 0x267c080810f0ff6)) (q (w 0x1e444f6873708f6 0xd8c1a186370f1a 0x120c01b84a11146 0x1d6c45d8239046a) (w 0x165c14d89190b6a 0x13a432889250b32 0x24c426b83f107de 0xde32988ff0c7e)))) (q (q (q (w 0x1cbc2f6874b0a55 0x11142a784f712ee 0x210a11cc4d70b6a 0x2bdc45d43638732) (w 0xde01b87d70eb6 0x24b21f7c1db044d 0x135c2774037806e 0xfce222848b07e3)) (q (w 0x143c2cbca350791 0x1fec03e8afa8b33 0x68c3eb87b1102a 0x6340d381a90332) (w 0x8e624582388c77 0x22ec32988ff0c76 0x23bc2ba89190eb6 0x18442c289250b12))) (q (q (w 0x2bac498803710da 0x4042584037925a 0xdc3ad8b048917 0x12c62cf89aa806f) (w 0x27c4529463b8b42 0x1d523b4c3a90eb7 0xe64289466f8cde 0x104423b41df83be)) (q (w 0x40c08284c88eab 0x1f5c01b8a548207 0xd1419f86c48f63 0x16d45388950867f) (w 0x1fee32d892c8faf 0x24a2477c6b90405 0x1fec2cdc0370b36 0xdc4ac89288ff7))))) (q (q (q (q (w 0x1fee3fd88fe921b 0x1ef22cdca170b35 0x17b429648ff81ee 0x281a48cc5b514a6) (w 0x4043de492d806e 0x2af41f48a7f01ee 0xb9c43688bb036e 0x24b444488a3151a)) (q (w 0x24a427587b1046a 0x1fec49884d7006e 0x205435088a2846b 0x24a449884d7046a) (w 0x2ad211ac7fb006e 0x166c11a43e980ee 0x984133852c846b 0x1ec601583a08b37))) (q (q (w 0xf5e1c7843707ad 0x24923fdc03715a5 0x24a42ca855713ea 0x21b411a8543006e) (w 0x24343fd88bb13f2 0x1af439484be806f 0x12fe25b86be846b 0x11a22cac0490da1)) (q (w 0x287a1fec39707fa 0x288c2468411096a 0x1ca6243897d08ee 0x223fdc3291339) (w 0x1854318481585fe 0x1d3c31e486d8c52 0x222632288aa8e9f 0x1b438248a39152)))) (q (q (q (w 0xc9c42348bb81e2 0xe9c342490d81ee 0x193c49e4925872a 0x408949298cb6) (w 0xdfc29f8a010d36 0x1b12000c4b507f2 0xd342f6859d03ba 0x10fc318886d0692)) (q (w 0x132433a853f0836 0x1f7453a87c50216 0x124259837f0f86 0x19143ef41dd8976) (w 0x6fc486492d8fba 0x200a498c801121b 0x256648688010c8a 0x25de0df81c30f2d))) (q (q (w 0x224c0ee890d0fd5 0x2adc25d84b30a1a 0x11bc23b83991556 0x260c3a2894b12aa) (w 0x183453f87770eea 0x226c40a84870c16 0x7764f4893f05d6 0x2aac44989591259)) (q (w 0x182c25984bb03ba 0x24fc175889b102a 0x7760b1850d13d2 0x1c9a4acc90d0fe9) (w 0x34425181f500da 0x173c09a82cf0262 0x1fac07b8507037e 0x29fc08087c512b2)))))))) (q (q (q (q (q (q (q (w 0x29d425988150c16 0x226c0ee88930976 0x2aac4f4893f05d6 0x1a12068c1630c16) (w 0x77607384b7097a 0x1772283c6431135 0xf8a4acc4110836 0x196c44d499d8722)) (q (w 0x24fc17588b3120a 0x18641a549a193d2 0x106c30b83e28697 0x8d24f8c6370c6a) (w 0x18d431b86170836 0x1b3c30b876c93eb 0x3741c98391124a 0x27e604d805a8d9f))) (q (q (w 0x291407381910009 0x13da503c0c106fe 0x14fc4f8841102e2 0x14fa50bcab70972) (w 0x18c4089841b0d36 0x2adc1bf86190696 0x1d40574a558092 0x1b7435783530356)) (q (w 0x44c27b86770d2a 0x285c4f88411083a 0x12455b837f0a7e 0x1e8a057ca550972) (w 0x8521a9c7c515e2 0xd4a132c07504ca 0x85204cc09915be 0x2bbc142839b0a52)))) (q (q (q (w 0x18dc13286c50132 0xd4a04ccab709d6 0x2b210ac7c512ee 0x5c40ba86c5050a) (w 0x1afc377809906a2 0x2adc080837f0d86 0x104427b40998092 0x44c10a8099032e)) (q (w 0x1a1c351869b0286 0x12e44498a55015e 0x7400f846911b2 0x304424801b0042) (w 0xbac0688a0701aa 0x11dc024893f05ea 0x260c4a589550e6e 0x40435d86ad0d12))) (q (q (w 0x1dfc3bb87750efa 0x2684275860d14fe 0x20541bf84870c16 0x26615d876c803b) (w 0x2b63f5832f1125 0x11a2057c9e91135 0x191448240d1933a 0x228c4494171920e)) (q (w 0x7600e893f05d6 0x11a423b80210b29 0x1ddc3ba89831296 0xdfc243860d14fe) (w 0x85655e82ce82eb 0x9961c883ab1249 0x22ca142c1b90fc1 0x241a17ac6570cb2))))) (q (q (q (q (w 0x190c45943518cb6 0xd4446143538c8a 0x42c23e435186a6 0x4f408480c886a7) (w 0x18b42da80988193 0x4f606d81dc8133 0x135c45488890e3d 0x7600e860b015e)) (q (w 0xd5a1cdc01b079d 0xdc11d4357806e 0xd5601b83548477 0xc8a127c037049d) (w 0xdc18f4323806e 0x14a601b89fa863f 0x2a9a18dc0370635 0xdc4fe4595806e))) (q (q (w 0x1abe01b88ac8d0f 0x20da35dc0371585 0xdc34c46dd806e 0x1b2e01b86ca8d33) (w 0xe6a01bc03703a9 0xfd427c41d587ee 0x212426481a307c6 0x721cdc02106fe)) (q (w 0x1200ec21305d6 0x1c121fac37f0182 0x205609a86ef822a 0x1a4439580c101d9) (w 0x841bf83e31402 0x20de080872a8d23 0x212609d81310e26 0x1c020b8c1711165)))) (q (q (q (w 0x4f4237488981e2 0x22b60d6880a9147 0x18a420582590b5d 0xcd430d816d0c82) (w 0x25de07b81ad04b3 0x267645482ed0fb9 0x24024d0c64f1209 0x22a24fdc64f0c9a)) (q (w 0x7443949fd85da 0x19c457c891e9403 0x29d410f80db0412 0x7ac10a82cf052a) (w 0x1ef408a81170e0a 0x206c47a81b70106 0x11a41cc83970db6 0x1dd44c1894b141e))) (q (q (w 0x182c06a860d0eee 0x22a4275837f090e 0x8560b1899d1402 0x58a494c9291209) (w 0x8544944a0781aa 0x223c17088a8842b 0x23d210ac2151253 0xf2250bc9050a6a)) (q (w 0x2302209c4190826 0x740044215842a 0x25a64b4872a8833 0x24f410a84d91341) (w 0x20c2c3845c842b 0x85610a88c088bb 0xe0441f87e30d3d 0x1a7e306877d0e6e)))))) (q (q (q (q (q (w 0x29560f6857b1605 0x29c63ef82ed1155 0x205c08b80770e11 0x9dc26c87bd043e) (w 0x18f432789fb06f2 0x1c0c2fc85fd06ae 0x294435782cd064a 0x212c36486df03da)) (q (w 0xb32192c4cf121e 0x1d3a0ebc1d703a6 0xdcc2fc85fd0b3a 0x294454a82cd0a46) (w 0x1a7c276891303da 0x1d9c234838f0042 0x18343bb877b1306 0x133c24384d509a2))) (q (q (w 0xd5e327890501aa 0x182c1ab864d0649 0x2674500892901aa 0x23040b1893d042a) (w 0xdf2192c645042b 0x29c21abc3550d5e 0x6dc4ca4373864a 0x45c0f5870689db)) (q (w 0xb2c3de82cf0572 0x182c1948a070e9f 0x6dc275801d10ea 0x1a640f48226902f) (w 0x27ee17088aa932b 0x214440b8a019122 0x8541b9832506a2 0xdce1768892864b)))) (q (q (q (w 0x2a361928a078f8e 0x6d43d289bb1575 0x1c2c10f49bb831a 0x17e41b08a7d04e2) (w 0x7ac16782cd0d0e 0x45408b870100ee 0x182c4dd87bd0202 0x13ac461861b105a)) (q (w 0x21e417088929377 0x217424380d51376 0x26ee4068163003a 0x26ea53ec3610475) (w 0x2a34192821509b2 0x28c182818a864b 0xc941a840a3822e 0x38c3e24215842a))) (q (q (w 0xb8444740e390ee 0xc9617388a8860b 0x160458149bb842a 0x16842f24a8d83da) (w 0x15b44b34aa78512 0x4ce24e81329557 0x94255ac1c10a69 0x1f12128c49d0106)) (q (w 0xbf410a8abb85ce 0x169c2924ac3842a 0x45c3934ad38af6 0x22b405f89470f7a) (w 0xaf43f580ed066a 0x2b7e40580d5023a 0xe941d7835b113d 0x112c32088a495d7))))) (q (q (q (q (w 0x11f40808adb0f46 0x20fc1cd843715d6 0x20c56f81a301b6 0xaf4305880b1132) (w 0x252c06a84eb023a 0xe3c3be87370eea 0x283c0b184690042 0x121c30687771306)) (q (w 0x20fe17382148737 0x106441f839b1155 0x26ec1cb86db0d1e 0x135426c8ac306fe) (w 0x1ddc4c1846909a2 0xe6e24382150c1a 0x1a7a347c3ab08f9 0xcd445287eb0346))) (q (q (w 0xe3c44e8a5114aa 0x841cd841905ce 0x1ddc06a898308d2 0x1354268860d02c6) (w 0xe6e4dd8215090e 0xb9c44d86431155 0xe6e1cd89bb042a 0x88a22ec49d08b9)) (q (w 0x189c291469f840e 0x20fe0f68a51152a 0x18a4046808f0b5d 0xd8442c408d82da) (w 0x2c393408f8c0e 0x24439340138026 0x5a40a381450476 0x29f2009c01302da)))) (q (q (q (w 0x1a3a048c63d0a66 0xa143f941458222 0x1dbc10a42859392 0x6d43cb42158736) (w 0x6f43cc439b835a 0x2aea299c39b0fc2 0x191450385af85fa 0xb9c460463d933a)) (q (w 0x1c144a383270d1f 0x6b43de8115022e 0x206c43988011152 0x25da3ccc0d50c16) (w 0x217440687ed14a2 0x22b23f0c6450ff6 0xb9c3f5485985ce 0x26763f0885912ef))) (q (q (w 0x96612c8a510011 0x136406a899d066a 0x18f43cc87e112ee 0x13ac259801d01aa) (w 0x1e6610a84bb09b2 0x62413780530049 0x5840458361139e 0x7ac4a38039063e)) (q (w 0x45c382800b00ee 0x3dc0d687bd022a 0x2e40d88731002 0x19143f680f70fc1) (w 0x3dc42c825880a7 0x2c0298977066a 0x1e64237838f0c7a 0x12cc267801d0c16))))))) (q (q (q (q (q (q (w 0x260c25d84d909d6 0x121c10a860d0eee 0x58628388a88017 0x285c43942598016) (w 0x18f63de88648a0f 0x23020b8c2e702e1 0x5c417386430c9e 0x2aaa005c00b04b2)) (q (w 0xe3c4c4817183da 0x1e6632188c084b3 0x4da3f0c0cf02d1 0x2d242cc083093a) (w 0x5b40bf8323052e 0x21e2045c08b02ce 0x2c447864505ce 0xf241d5813c82cf))) (q (q (w 0x1df44c186fd08de 0x21da0bfc4870eee 0x8ea005c00b02ce 0x1f120b3c2990542) (w 0xc8c00942a185ee 0xbcc44940139052 0x2032191c8a90c8a 0xc8a4bbc4ed035a)) (q (w 0x22c2005c00b05c2 0x22a2191c7130f92 0x22aa389c8930c8a 0x7b4046499d8016) (w 0xcd416582cf0bfa 0x2c17687de9377 0x3dc3a749c9933a 0x6b41708891066a)))) (q (q (q (w 0x13ac42884bb1006 0x7443a82150c16 0x27244ce800b127a 0x18a42058092842b) (w 0x17f40f28657011a 0x2b5c528816d059e 0x23619a80f7128e 0x2c49e82e706a1)) (q (w 0x1f1a005c215133a 0xbf43e24215925a 0xfd23a7c7130817 0xbb410a43f581d6) (w 0x12340d18174842b 0x8520bac48708da 0x1ef210ac74f05ce 0x1cdc279848d831a))) (q (q (w 0x18340b1877d01aa 0x1d3e27584870c16 0x13dc496c44b0f49 0x1d3a4cec18d037a) (w 0xc123a7ca7f0202 0x1914276880111fe 0x182c53f8101021e 0x10643a784bb09d6)) (q (w 0x272600582150e26 0x273e3f6897711fd 0x2c10a874f0831 0x29f61708878942f) (w 0x29f400e86a100a5 0x285c25984bb1182 0x85400587131392 0x260c179817480a7))))) (q (q (q (q (w 0x18343be87370eee 0x112c3d14175890e 0x6f4452897d0e27 0x182c47f8641031a) (w 0x1fac080887709d6 0x23fa4e4c8a910b6 0x250c50f4a17835a 0xe640088671110a)) (q (w 0x28402d4abb8a1a 0x272256fc2071587 0x1df439b801d05ce 0x12ec53f84870c1a) (w 0x85408e805302ea 0x66439442158016 0x30407583f50ce2 0x121c23b804906fe))) (q (q (w 0x14c17982149393 0x85650d87c480a7 0x264250dc10114fd 0x11a423b899184b2) (w 0x1ddc3ba89831296 0x2682575c3bf090e 0x2c53f49a18c8a 0x26843cc88b28017)) (q (w 0x3ec39c479980a6 0x1d7207dc7b901e6 0x1f403b87ad0d92 0x12744af47ad80d6) (w 0x2bbe173889a9343 0xe3c4528a551429 0x247c2b6852094ab 0x23d40f683a9152a)))) (q (q (q (w 0x19c257bc38f1562 0x14c0b04afb8732 0x228a029c79905ce 0x12dc24383a704ca) (w 0x15e6224857882c3 0xe42d485ab0129 0x2563f388f48073 0x200a2d4c05314e1)) (q (w 0x6dc40b88ff0976 0x24f4455810f103a 0x182c483800b0202 0x230c00e88750b52) (w 0x24f2005c0531122 0x14c00584eb06a2 0x2c02989fa8017 0x2e02988ab05ce))) (q (q (w 0x288c081841107c5 0x47c07084f709a6 0x1f62029c38309ae 0x19643ca818d141a) (w 0x81c02d806706fa 0x8ec39c83550142 0xae40f281eb0d5e 0xca416582cf056e)) (q (w 0x1f1457e87bb0fba 0x14c3df87c30f8e 0x29fc080841901aa 0xe943be873709ae) (w 0x18343ba894b1406 0x14f2081c4870016 0x17fc15b8577006e 0xe6442182cb113e)))))) (q (q (q (q (w 0xb3c4cd889d03ca 0x22642438a7514a2 0x227208fc7c51126 0x15dc2c0889f06c6) (w 0x3cc393806f07b6 0x121c3e287eb128e 0x1dd44a58a75071e 0x226444984870c1a)) (q (w 0x182c27584a7023e 0x280c02483a50706 0x135c53f87751296 0x12ec25a846f07f2) (w 0x1ddc4c1810308da 0x1064243800b0c1a 0xe5418b87c4823f 0xe0c26b811f091e))) (q (q (w 0xfe43ba894b1406 0x40c23684b508de 0x2c30687771306 0x268a08fc877090e) (w 0x26ec0f280930bfa 0x251c167816d0596 0x2bfc16b8918862f 0x1bc1ed85770fa6)) (q (w 0x19643ec831701f6 0x99453a81b10f9a 0x1f1c3ee87b90f76 0xbb457e810b0f86) (w 0x12cc25a84bb023e 0x40c237846d071e 0x25545018383074a 0x1dd44c1894b0e96)))) (w 0x129c53f860d0eee 0x121c30584eb09ae 0x81c4190016 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1182075624587667308012432321767702822859759622),(2,163424406791147737239764647940),(4,1376296),(5,69277353590888),(6,1117012568181407864),(7,85772108734599),(8,8523422693281852891271),(9,5131994375935335012078228694155318),(10,1031423831812767891),(11,702641815212294172),(12,1121526065091354820),(14,8121024553),(17,4685909879624235917343),(18,792726454290980997),(19,56826191981916165036359704),(22,66800826099900788803485832),(27,1040433780048076967),(28,42041642864809811335573355605408153733),(33,9187383869000824160409),(35,3991974965117418938032051443494425045818843140),(37,972865490711117959),(38,972869339471618183),(39,113263121064073),(41,7139722649295479760313031162257429),(52,5030552625516973389041000359534712),(56,14130714927699797540944),(57,8560081976655388745861),(58,1720444882952527919),(60,562167573939998184095022029174287450488876),(69,2821343744180241810753128682455294829202047109),(70,626465670073138378874262102169),(71,9408965504507206557855),(72,631424986976139917555720798367),(74,76170628431751115529437256),(76,1022660578643487147123047915570),(81,4503234736435614099234905578946695),(83,125355601207437),(86,1139514613868970012),(87,6442893353),(91,5172529480350418232650777607864455),(92,53199193144132843315724369),(97,86441664369572614550757395),(100,15827531612268540362771),(104,8276064949556524417626995826434114),(108,1135017066924613713),(113,98966247489557),(114,136347495440437),(125,6678405983748827086872),(129,45943645734860487966326836),(140,1121523314164293729),(148,436893147877081117),(150,12986944725439260139551),(153,68009493705636830541693076),(158,32039965665502439871258630),(159,2150128559605231334346751075393563),(160,3137893),(162,1540279455971729415),(164,5152356035464600899817050412916891),(165,16911966261),(166,103366241001619),(170,14905212431228647825414),(175,135802303979684),(176,56494644254892364997884182707214368774),(177,66527433555988),(179,1085469776657326242),(184,1040457421158785193),(186,36573843403010711197589528),(191,513165916040404387381072138537310370676765),(221,1842008535035191302),(228,626467786099367263922881372313),(229,38387564200851427920691238),(230,130305551278212),(231,14499402080404399087634),(232,623994323909329235071697453192),(234,6652887869636691537966286678171653),(235,12148039828),(236,124804368744580),(238,262471398731795987425350795270),(239,13134550210374361489413),(248,99517413433477),(251,564565947324798962360032346260),(252,1026919682631049348),(257,10846928735012546469894),(258,10847144907794660253702),(263,572010483688054813),(264,126455515504774),(266,85772107956245),(278,1121527164602982497),(279,918830541721149572),(280,1026924081684324520),(282,262472305979671133941301526556),(283,15237582624165078884425),(284,4685981958111477964832),(285,102266259734690),(289,13134550210374361653293),(290,33853944744784538091667493),(291,103366241058963),(292,129359047465727611898200076),(294,126034354072509867390173237),(295,76171514145718916993065096),(296,8892344063958369771673),(298,76171182140357687318487176),(300,69822845645164964259340352),(302,33853944744784538091667500),(303,74961998030262588937085009),(305,2292179711696774792755624393572369),(306,32039854962522750940889106),(313,139649252048961),(316,7047444454062500708488),(322,725163659088871452),(325,1080969466973855761),(329,1035953266741813302),(333,9187550532977523703905),(336,83571004325941),(346,487325560224952354817216188726437334679653),(349,222108194734179),(353,2157837539572592677285980216923087208524815185518937882656),(378,139104394936384),(381,16643530793),(384,4685981958111477964862),(386,138550545686583),(387,1144046262788087982),(388,224307217989731),(395,5132043907440586469611377580548244),(397,869298643609600157),(399,851279847053607069),(401,475420058105111980443754364992),(402,16912425025),(408,4685909892269290553373),(411,38387896215216009163317279),(415,14905541226988472623148),(421,1720444882952609823),(425,1540279455770402835),(426,869299742987010207),(427,477901681540642181157739561119),(428,7969862721992052097160),(429,69823140833611887920095368),(430,12654961887705280823366),(434,139650863194270),(435,272378244514564324466952290326),(441,105561236963353),(447,67),(450,13208413752811003355174),(451,887298196832829572),(452,896305396087570564),(453,14631461010),(454,1085494515534733448),(461,725166961448943632),(464,112163609419908),(465,125358017388676),(472,13503521126143398363182),(473,1531277205525930013),(476,126457663258823),(477,113263121064070),(478,126457663250566),(490,72544146368541726703468748),(491,7969898772228406386757),(497,15053020595190753755202),(500,6235720159176139391109),(501,932334193106534532),(502,7674552683927042113669),(503,1044931881915711525),(504,12987079838376689074256),(505,12987079847173117673545),(506,16322454054790491575328774),(509,3969686470582679748221268326546125840978395172),(510,107606942200102012205072461),(515,887303695062114436),(517,83571004416054),(518,628940642424295230179183345806),(521,99135754559057272326660164),(524,11275280488),(527,7261974179330826700152283356323872),(529,31435871794171488485277716),(535,138551350452277),(540,99135754568064471581401156),(541,70126110225834137407889544),(543,1720444884026515518),(552,4888635187575022632449832779841668),(558,8892344063958235553945),(560,8560158544446727987336),(561,1144046262788145326),(569,436893148883689497),(572,13577744952702140219440),(581,227059285344344),(582,74961665718644490443587617),(583,1540300899669893193),(585,2576145827361938038853907807453232),(587,74960817064825511073480744),(588,12986944728737324933137),(597,15237560095721850101786),(598,124523196739434889154707464),(600,18777556485582551763053622968556306476),(607,118780872905758594239578141),(612,1842008532686258180),(613,136897653825589),(614,17614157401381870244437316511660556292),(621,111225344864159682557190192),(625,2555846082366163931527589801771038),(630,869283249036443676),(634,436899197539844116),(643,76168230282957338354188328),(645,15436906723),(652,32644834507279763644121108),(660,76171182117838041390874820),(661,13208364209916567371849),(665,725163654659670032),(666,8301940149613870915732),(669,1071984270166769830),(671,15053020599040051101762),(687,1080989261941514281),(696,136904701452441),(700,111225344864159680946511889),(705,1540279455770402841),(714,1139516821281816738),(715,107900466719733738002497604),(716,2190757759251544668352068463411268),(717,13208337187768711503919),(721,7969754636150751019143),(722,1639370194458083372),(726,229254349127748),(727,10201538625),(728,1135039063399170220),(734,136905774579814),(736,1040442026653720711),(737,9408924972660920205478),(742,1144046262788341966),(743,869294245831483545),(749,74959193782878819228614776),(756,102767402575407293557080152),(761,229256362475570),(765,9261373541367982907558),(768,108203546837467422882455593),(782,3579091739248066871328),(784,9187383865151929393300),(785,13208440776058035019846),(797,2292182188181463838263381710028846),(798,614085965235094272387098345512),(821,1751936540138848260),(822,16911867929),(823,1643872141999194156),(824,1787965337157812228),(825,572010485164589076),(826,1823994134176776196),(827,3318039),(828,3514711),(829,138555176788080),(830,194069977038868),(831,3547447),(832,8560262138230790037573),(834,262470492037476332790507159556),(835,1139514621721690274),(836,3547409),(837,7768477347008829157951931509571650),(839,138551350992951),(840,31240779577656524346638988440122899203518472847381),(842,3252503),(844,58337607564905675761115289),(845,3350807),(846,3547417),(847,8560077473055761301639),(848,544992735825158175),(849,3350811),(850,30528771416412520993398789),(851,3547421),(852,571989053166296435671879008280),(853,250092300385911634847986851862),(854,3547423),(855,869296994543542434),(856,3350817),(858,3252519),(860,3350823),(861,76473265944715673285705885),(862,14352044320389790793794),(863,14499618272979467206722),(864,8781690621112601616550),(865,14942340130748496445506),(866,1819512527466643500),(867,1842030525603495980),(868,1031423831812808851),(869,71939646596761015184359593),(870,188022796787734),(871,562167573797939605874769175981462533611526),(872,163423802254450953630540414980),(873,1589840493960429638),(874,96718234826099057001496593),(875,4685909894469522079776),(876,1139548160517439581),(877,14610298741271156064322),(878,574473396168380401240396406920),(879,1031430430090764457),(882,2150158270770895451292580360273924),(883,3547457),(884,2150187984958800258232302042628102),(885,247610980104290664207699984388),(886,3285359),(887,9297875169613139984516),(888,1026900988382969956),(889,252563344724350999821138575364),(892,3449161),(893,3481929),(894,3514697),(895,900800198816596040),(896,864771401797632064),(897,869298644079460514),(898,138548264091780),(899,1143994578694602878),(900,1080944183911415920),(901,1139542110049312935),(904,2941269),(905,648580475258544182),(907,3514709),(909,2576145825245948775514051426254880),(911,16644571177),(913,9408961004756541432034),(915,80273342496822),(916,8032705816201340562148165765578784),(917,1540287703315718166),(918,1035908187637710950),(923,3514721),(924,684627416702812184),(926,1121531562716569753),(927,1008886589873487968),(928,810728206269186100),(930,3416421),(931,3481957),(933,3383655),(935,51082761127397373780934748),(936,3481959),(938,1540282755513458767),(939,32946918338680239438708780),(941,38387896287281850478166086),(942,657604719426961424),(943,463926291855605782),(947,3481969),(948,38387896287281850478166089),(950,227057339220018),(951,12080586817),(952,1035937877538168884),(953,8855473082259450224692),(956,13208364209916567396390),(960,8855464075059792781364),(961,1080989263015518262),(962,1080989268317249641),(963,3137877),(964,1026930674324283446),(973,62870599741582824055120008),(974,1135039062794510441),(975,7969754636151019479173),(979,188024609292310),(982,6678482547141717557264),(984,112163609419913),(990,74961665718648338935627924),(992,74357498236005667636035718),(996,7969898756287098986646),(997,1080990362527146085),(1003,945894393560867997995703517246),(1008,66497856775238581576958099),(1009,12987016787981637361696),(1011,8301940149613870915734),(1015,1135032463845695593),(1021,1139514621720789020),(1026,1878070870179274802),(1027,136895640559641),(1033,126454441230359),(1034,623987067697765108574973902980),(1039,1121526065091354693),(1040,8560081976655523029127),(1041,4685981958109867065366),(1043,115461677079162465094197310),(1045,4685909892269961642006),(1047,31435465907250673673076744),(1048,6493974569610130817105),(1049,462801633332184017381191570540257448730630),(1051,1540314092601540681),(1053,13208364209916567396425),(1055,9335083933375988572308),(1056,103366241173637),(1057,465523892308108917260798054164442099269636),(1059,564567155771003225575670390932),(1060,56828391438636114132129889231525576768),(1062,7969808679346279424133),(1064,139648580722783),(1066,9408884439712303276198),(1068,8301940149613401129108),(1071,16913072217),(1072,812122821762973238486863740936),(1073,1144046262788145329),(1075,1121523316177100897),(1076,1121531560635736217),(1078,945862663279975253389777682526),(1085,1031427681311695017),(1086,9150454357554480742416),(1092,58035117751989548841205824),(1098,1540300898462081103),(1099,1540300897455104031),(1110,725165861937528862),(1111,1720444883154198590),(1117,76169743042074924440166532),(1122,1878068121399910453),(1123,123314603042287727034376258),(1124,6494042136800291520647),(1125,1139540462862303411),(1127,4103816276144165773997616754870209056508084256),(1128,1121531562649387177),(1129,4685909893919766200352),(1130,1117018059497611305),(1131,1044928033423687717),(1132,1531277205727543364),(1134,1116972980930379896),(1136,3579091739248066560020),(1137,51083277834420611336814740),(1138,4685909892269290823709),(1143,15089679871965743341574),(1151,614085966009929586575100027030),(1158,68916889154720540321357977),(1164,945894393560867997995703713830),(1170,2150158270166432550494117516427270),(1172,16912908409),(1174,7084198304779726364736),(1176,623990696688986379089479933980),(1183,11275280449),(1184,1540287703919870025),(1185,1540287703919820879),(1186,1080990362527146038),(1187,846776247090651269),(1188,188025011970118),(1189,3383639),(1190,2810185),(1191,1071984270166614182),(1192,14093884496544566927422),(1193,75263048623324056102576276),(1194,3383679),(1195,3579091737046694486045),(1196,13577312604388730724423),(1197,139104931807296),(1198,16710893632),(1199,8302007698110253547656),(1200,977365239832772680),(1201,977347096280104984),(1202,98964100350004),(1203,1044962122512498852),(1204,1535784103688347670),(1205,17114800192),(1206,16711139392),(1207,869283249036984350),(1208,65287639638491247896166430),(1209,105557411668009),(1210,14093884489946423025695),(1211,5940558740992907526172),(1212,423386748182626324),(1213,2576128490155799620174094440783916),(1214,12987052816779059003424),(1215,8456699968),(1216,2941271),(1217,3416405),(1218,2892117),(1219,103668968123693699798007840),(1220,1026930679088717888),(1221,1967626490880917485956264448360480),(1222,4219246329085289787507094672441476),(1223,14093884496543291547703),(1224,495234050831976115316858593344),(1225,65287861012938630558646300),(1226,38552257027463477718431273704848826504),(1227,972865490711109768),(1228,57429843203460139597349006),(1229,135802303979668),(1230,58489926435844348162013877882845855808),(1231,1585336894332870685),(1232,8301940144115842990216),(1234,13577871053491706593360),(1235,1135039063399170237),(1236,13134635780416750518308),(1237,262470492037476332793191841836),(1238,103366240927891),(1239,8264857501485405077600),(1240,19949305399692064763060228),(1241,846776247359185044),(1242,8560185559446818193543),(1243,65287861030954679141466247),(1244,70126110225834137407783044),(1246,31435797993684394429415444),(1247,12581116358017210253344),(1248,8855464059666629992472),(1249,61146779990769587196180854342714753090),(1250,6641553030194527731764),(1251,725165861937872960),(1252,3925396681326061128581923743628768696166703125),(1253,127554691555464),(1254,3579082729845963333654),(1255,41210611604507295248805200708881334300),(1256,7261830578286269596025549368918022),(1257,8560329678483520290951),(1258,136904701649097),(1259,194070111256598),(1260,3579091737048506433558),(1261,8560158541147924643976),(1262,7969862734086948462728),(1263,8892235973167320187016),(1264,17114800224),(1265,1720444884831707167),(1266,7969714103204348756103),(1267,3579082729847573962781),(1268,1843241),(1269,628941247145531512119742349454),(1270,3449175),(1271,8560329674634894049415),(1272,8276168942867201469388755357417534),(1273,2109610787560398836092709978243080),(1274,519972560299800188599326803698117400576028),(1275,2109610787560398836092710112460808),(1276,59847953106111429574983815),(1278,16912424985),(1279,15827743316089602965536),(1280,139650057355385),(1281,1540300898059354182),(1282,210015244632155),(1283,105563317805120),(1284,1013420427815624854),(1285,9335097462319832735908),(1286,106389641527148872540094481),(1287,1531279404817907785),(1288,1531277205525733396),(1289,1026930678283411508),(1290,125357747904566),(1291,614085966009929586025344213142),(1292,812122821504678280811744927752),(1293,83021248921694),(1294,139646432976921),(1295,14610298737421724516418),(1296,74357498236005667501834374),(1298,3023201),(1299,2292179711696774792755625400336416),(1300,314470321470415540720478142508),(1301,99136086627472196929921094),(1302,1139547610224246884),(1303,136904499511396),(1304,16711139440),(1305,2150158270771006118223683948429316),(1306,2924873),(1307,12886376473),(1308,180875568906260),(1309,9335097462319832473764),(1310,864776896871931929),(1311,1720444882952634419),(1312,12544920962997009711124),(1313,85768417288246),(1314,12987052816779058610205),(1315,16911966233),(1316,186930197921880),(1317,7121298999746992791697),(1318,12886278169),(1319,29319919509901367253925910),(1320,1031427680908943508),(1321,14093884496544566927454),(1322,60452969463275849995821110),(1323,12544812889798481444884),(1324,1121523316177813670),(1325,544758906216522944908151144581),(1326,1531279404549349396),(1327,188572418899988),(1328,423388948413464596),(1329,102767107283366575902031892),(1330,1121524411662123108),(1331,7969898751339095335045),(1332,1612345298226061350),(1333,1121523865060425782),(1334,103669226351078687398985736),(1335,7516717110),(1337,188572418900036),(1338,106115557138460),(1339,139654889455711),(1340,136904701681880),(1341,846776246755106969),(1342,864790092622331959),(1343,66527433572374),(1344,210562785673238),(1345,14130692406402655993924),(1346,16912425001),(1347,572023680109109270),(1348,15101075510),(1349,1080973869248733255),(1350,8449514117048363720852),(1351,124807187701924),(1352,8707894637619112747177),(1353,812122821762932697843544236040),(1354,124806717800596),(1355,62870636594538024132477063),(1356,10604437637),(1357,210562785525782),(1358,314470925933212749247080038431),(1359,1108009767241400443),(1360,136347495243801),(1361,188022797180950),(1362,12953493667),(1363,111225344837136434384609325),(1364,564565947583156974830799093892),(1365,1040457421158686884),(1366,136347495342121),(1367,16912728087),(1368,138553767559237),(1369,815249949449183366),(1370,8301940149613669589140),(1371,210015244607582),(1372,1720444882952659003),(1373,17175382609140244257401757984493728101310688088051372980846598),(1374,106115557138606),(1375,1603340298196131908),(1376,1540282755513245715),(1377,59848285179034901876375687),(1378,1720506457818873950),(1379,12617949347),(1380,125731864331660682236395552),(1381,1144046262788169902),(1382,196269000294468),(1383,99139259480963673854910532),(1384,1843368),(1385,9335137994714465509540),(1386,1139546507558756505),(1387,846776247694631065),(1388,7969898762884168753285),(1389,6235715653377287422097),(1390,7969898751338826858641),(1391,59848285192545700758487175),(1392,3579091739248066560022),(1393,76473118411324069437014148),(1394,1878054376833458205),(1395,3579091737045083799572),(1396,126457663250583),(1397,7646943844261894217899797115379776),(1398,1080990362527146057),(1399,123153423269953),(1400,74961665678112093797253265),(1401,1860043277463175241),(1402,3579091737047499776020),(1403,76169706148595573046435909),(1404,1540287703315570695),(1405,14647169696025328893958),(1406,1540297599322873887),(1407,14093884491596093440062),(1408,115457101755155197662339103),(1411,6235715655576511996049),(1415,9335097462319832539309),(1417,1720444884026662974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e0c48051030d 0x47a0a3c14706ad 0x5a208fc14706aa 0xdf414e8187828e) (w 0x102415280928313 0xd540c3816506fa 0x196c3ee4187828e 0x2a2444d43518f9e)) (q (w 0xd44176810306af 0x21da081ca070206 0x43c543435185da 0x18f44d7880e86c7) (w 0x11240bf85ac8813 0x200430687b70eee 0x1a640c38935054a 0x23d453b8ab10cc6))) (q (q (w 0x7ac20485350cb6 0xb3c52881d303ca 0x18ac00e84870c16 0x13844b784df06fe) (w 0x3420bfc00b09ae 0x514068c13d0992 0x1ddc3ba89831296 0x141c07380db0c1a)) (q (w 0xd5c0bf832914ea 0xdfc00e848701aa 0x13844b784df09ba 0x1322204c00b09ae) (w 0x5141ca8af706a6 0x260c4a583e308de 0x58c3bb8775097a 0x241428385350c1a)))) (q (q (q (w 0x5fc1ab832914ea 0x13741bf801d090e 0x135c270896f09be 0xfea0bfc4090016) (w 0xc0c282838503fe 0x7940f6823b11f2 0x1d2c3bb874503b6 0x7ec16c43038eea)) (q (w 0xdf410f833b06a7 0xb2415782b70d5e 0x1ba456f85b50606 0x137c26e847d074a) (w 0xec26b84e1101e 0x1dd44a5877f0cfe 0x160435782268607 0x2bea1c2c1ed0dbe))) (q (q (w 0x287c181846f0216 0x58c3bb84bd1306 0x23e417a89010c1a 0x25c425183bf070a) (w 0x1cfc01d806b022e 0x182c40789050fe6 0x137c26e837f090e 0x2c26b84e112de)) (q (w 0x3e407880f70812 0xf044e1430382fe 0x42c159847d0132 0x11bc1ca83930992) (w 0x252c3b386c307c6 0x1dec25e88f51306 0x58c24e87770eea 0x45c49a89710c1a))))) (q (q (q (q (w 0x1c14331803b00d6 0x121c32d8a771002 0x137c26e837f0c56 0x102400584d709c2) (w 0x5fc07c80f101ee 0x241419483028133 0x2a9400584d70132 0x135c081841906ae)) (q (w 0x45c09840998016 0xae4380417f80d6 0xace16782cb03d6 0x34607380db01a1) (w 0x22dc38080771091 0x11bc53182590d92 0x260c4a5814501a2 0xdfc24387770eea))) (q (q (w 0xc0e45985351162 0x224c15987fb0c1a 0x137c26e848702fe 0x22cc270880d0372) (w 0xd5e460800b09ae 0x132445b810b0e55 0xf8c237839504b2 0x1dd425e89831296)) (q (w 0x121c30681630eee 0xefc00584df09ba 0xec08b83231126 0x3c407c87ed0e02) (w 0x6e41ab80d501ee 0x106404c88b3101a 0x138426b810306fe 0x196c44740998016)))) (q (q (q (w 0x264440825990f2 0x2bf204cc00b09ae 0x1dd427687eb1296 0x121c3a7860d0976) (w 0xd8c44d4357837e 0x2c0e3835712de 0xd5e04c81030832 0x106c4ac859d10d9)) (q (w 0xd8e1cc8671143e 0x128c08583850fea 0x1ac3fe81390fd6 0x12423780170cb2) (w 0x1f9406a80f101f2 0x23fc3de8a031002 0x260c4a589550ece 0x1dd43bd810114ea))) (q (q (w 0x12e425a84bb0eee 0x1d3c3068a7f0966 0x2c243860b09d6 0x8641be401786fe) (w 0x286c31e4409859e 0x1022253c01d0c16 0x404557813106aa 0x29fc16781e503a6)) (q (w 0x2a4a204c4a70cb6 0x17449a87b715ee 0x4c43318adb08ee 0x404557894b0dfa) (w 0x183453f87750efa 0x24142838535090e 0xd5c00b84090652 0x1064081801d0132)))))) (q (q (q (q (q (w 0x24041b188f88813 0x11dc25182f5070a 0x25543b3813908de 0x12f425b89831296) (w 0x1dec080810b0966 0x29fc0b187770eea 0x2c243860b0c1a 0x1ac01d87f306fe)) (q (w 0x5c41c873f1136 0x22a200bc017120a 0x127447a82650216 0x1c1425b806b0272) (w 0x11dc080837f1002 0x1dd44c1894b08de 0x183453f81630eee 0x5e00b865b090e))) (q (q (w 0xbd6103806b043d 0xb1c42987050d5e 0x5c1948319157a 0x35407b80f101f2) (w 0x40c20c83570812 0x43c4e740178132 0x1d3c53f84bb0202 0x203218cc60b1166)) (q (w 0x224c18c81b90d42 0xd8e25d874e86af 0x102653f810f1125 0x26408183570831) (w 0xc644494357802e 0x1ac50d81308633 0xc0c44944a78566 0x252c25b817f091e)))) (q (q (q (w 0x10243ba8aeb101a 0x1fec00584870c1a 0x14d445888c1094e 0x5c18c84eb06ae) (w 0xc0e20c81030132 0x11bc23b83bf1321 0x4044c1894b0646 0x183453f87770eea)) (q (w 0x13ac18180d5090e 0x106400b83570632 0x1fa200bc0990206 0x21e44e281bf06c6) (w 0x182c50d87bc8607 0x40c04c830304b2 0x7e212cc0170832 0xc6610f82250af6))) (q (q (w 0xa742f2859d0d75 0xf644ca84370502 0x220c32c85811116 0x42c4048abb15be) (w 0x4e42518877021e 0xec035838f074a 0x1d9c3a0846f1406 0xcbc07789831296)) (q (w 0x1dd43bd810101ea 0x12e425a87e90eee 0xd8c3068a7f0966 0x121c30588810e9e) (w 0xc0c43c882506fe 0x223c00584190206 0x5c04c825901aa 0x5c43c888f0cb6))))) (q (q (q (q (w 0x2661ca86e4802f 0x1322081c6b90409 0xc5a12cc0d701c2 0xc0e19a84c70cae) (w 0x2262191c5af002d 0x22a21abc89b0a6a 0x4ec25187eb0606 0x182c1df83cf00ba)) (q (w 0x121c306877d0dfa 0xa1411a83f706ae 0xf41e5430386fe 0x1dd44a583ab08fa) (w 0xd5a1b1c77d0dfa 0xfde44d880b0372 0x119c181813d06c6 0x138426b84870c1a))) (q (q (w 0x106400584df09ba 0x29521b1c32306fe 0x1db41e0862d1386 0x3b406080c508fa) (w 0x1af434882bb0d1a 0xefc1c883930d86 0x1dec3b387751296 0xdfc20c84df09ba)) (q (w 0x11a40108323023a 0x18343bb898306c6 0xa141ab84870016 0xc8c00584e109ae) (w 0x11243d140218832 0xf344058a5515b6 0x99423e8101007a 0x1dd44a583bf01a2)))) (q (q (q (w 0x1374270877d0dfa 0xc8c1bf841909be 0x1ddc4c1836308d2 0x36c243800b0c1a) (w 0x138426b83f70042 0x8620c83230016 0x15b40988837113d 0x2a54393852100ee)) (q (w 0x6e40bf81ed0d92 0xefc44d880b142a 0x8423783f7071e 0x1dd44a587771306) (w 0x138426b84870c1a 0x8620c83230016 0xf6343826d043d 0x316105856d0445))) (q (q (w 0x14c44a883450405 0xea44e885b50bda 0x2b4c45280c5113e 0x1c9c0f6803b00d6) (w 0x741df8a151152 0x3c43ba89550e96 0x354237838f01f2 0x121c30687771306)) (q (w 0xa1604189a081db 0x6e4041849d13c9 0x226c40588990e4e 0xfe436186b701da) (w 0x3c407c816308de 0x1ddc4c1802101aa 0x135c24380170c1a 0x2c26f84dd09c2))))))) (q (q (q (q (q (q (w 0xb9c191837f0832 0x175428b4021802e 0x27c413382bb0762 0xf842548a050eda) (w 0xc0c1e781cf0dda 0x1a5c34d867708d2 0x39c00d801f0d26 0x260c0028113072a)) (q (w 0x1df437e87770e8a 0xe0c4aa8ab90832 0x30423b83a90092 0x1dd44a5848f14fe) (w 0x47400584870c1a 0x27d20e7c0170042 0x34423486d103aa 0x278c1a386170132))) (q (q (w 0x25543bb8983039e 0x1241c1877d0dfa 0x123c53f80c108ee 0x121c30687751296) (w 0x5c010811d0016 0x278c4d487ac839f 0x7c4f98113088e 0x1a6c09b818d0036)) (q (w 0x128c3de86d108ce 0x13ac4cf81750a7e 0x1d1430580c1039e 0x1df439b89550eee) (w 0x11dc02483830202 0x106408e802114fe 0x1dd44a5848f077e 0x2c24380170c1a)))) (q (q (q (w 0x5fc03b8726839f 0x2fc40581b90262 0x1608e8101000a 0xd1c084816113e9) (w 0x1241c1889b000a 0x13ac246897c800b 0xfe41ca83c1000a 0x182c0e7816308de)) (q (w 0x1cdc4aa87771306 0x1dd44a584770efa 0x29fc08084870c1a 0x106400580170042) (w 0x1fac25f86b2800b 0x1dd44a5848f01da 0x11bc0b183f901ee 0x18343bb898301aa))) (q (q (w 0x11dc1c184870016 0x121c30687751296 0x5864cf87ea81db 0x5c01080ed0009) (w 0x216444c40058832 0x40420c80ed9136 0x73e0108a7f000a 0xdc41868a511139)) (q (w 0x5e428980ab03ab 0xd1c0a1844d0bda 0x1a8c3868b0113c6 0x14fc35f86e90226) (w 0x25f439484110d2a 0x1b44233818d003e 0x5d425c84b50f7a 0x3040e784eb133e))))) (q (q (q (q (w 0x1dfc35686e70c16 0x1df439b87770e8a 0xe0c08089551572 0x1dd44a584770092) (w 0x8453f84870c1a 0x106408e800b002e 0x40407640ab800a 0xb0c121837081db)) (q (w 0x141431b85bf1452 0x18bc101877882eb 0x2bfc0ba4179868a 0x31c28285f302f2) (w 0xfe43a281130002 0xb0c0ea4001896a 0xd1c31b81750b7e 0x1ad437480011602))) (q (q (w 0x25f439484110d2a 0x13ac25a87bd031a 0x58c23783f901da 0x1b9c00e860b0156) (w 0x1ddc3a289830efe 0x2ae43be87370e96 0x1241c1810112aa 0x18343ba894b08ee)) (q (w 0x5c0108a7f090e 0x1420c811d0016 0x6e43f388988003 0x2a2a055c89b1016) (w 0x4e424e80950cae 0x1ea412887b2812b 0x1eb41d28095038a 0xc541b882871136)))) (q (q (q (w 0x1ba41cc8aff1452 0x27c420d818f0992 0x42430b863713ea 0x1b9c05589e3068e) (w 0x4044aa8ab90efe 0x252c23b80490706 0x29fc243860d0eea 0x11bc0b083f90016)) (q (w 0x406a80f702c6 0x1cdc3bb8983000a 0x183401084190efa 0x6243800b002e) (w 0x5a002c3091009 0xff2000c0010816 0x863a289830a0a 0x8d204ac1ed12cd))) (q (q (w 0x2ae1d68a530c2e 0x21dc00b82e70001 0x4a000c01705ce 0x224a009c2090416) (w 0xbcc00040178cb6 0x5e4548017018f 0x3b600584d71136 0x11da089c5bb0bbd)) (q (w 0x271a0b0c3a914da 0x1ef20bcc7f305e6 0x272406a8893037e 0x260c4a5873708de) (w 0x1ddc3ba877d0202 0x12ec3068a7f0fd6 0x182c08e80171136 0xa840768001090e)))))) (q (q (q (q (q (w 0x1ac37f41cf8002 0x296c2d1872683ab 0x1fac05680bf037e 0x12d425d847704ca) (w 0x224c44d84a31296 0x31c00b87750202 0x182c1df860d14fe 0xe0425980ed090e)) (q (w 0x287a00bc8a9039e 0x12dc2cd82030d6a 0x2ac57f89190a0a 0x160444f889d075a) (w 0xe9402483db0aee 0x252c3a5895508ee 0x22943068a7f0eea 0x121c275849d08ba))) (q (q (w 0xe3c076800b003a 0x20c0e783f90702 0x14ea055c0171132 0x1704105840f10c6) (w 0x226444f86e90aee 0x98447740ad874a 0xeb457f89190a7e 0x1c9c53785d1015a)) (q (w 0x6fc3de80f501de 0x11dc02482f31126 0x4044a5874b12aa 0x183453f87eb0eea) (w 0x2ac44d84b50976 0x74243860b002e 0x3b4000800b0c56 0xa840e783f90702)))) (q (q (q (w 0x5cc25540178002 0x1b3c04c89f10bde 0x3742348391091e 0x11dc02481bb12aa) (w 0x2ae243846d1296 0x35407481790f79 0x29fc0b1874f0202 0x4ca056c0010c16)) (q (w 0x2ac44c80ad0382 0x1fac23b804907ea 0x35407489831296 0x58c3bb87750202) (w 0x3b4005860d14fe 0x5c17b87c506fe 0x7400484870002 0x26426480048017))) (q (q (w 0x2a002c3950726 0x24aa000c00105c2 0xd0c47e88b90cb6 0x2554318863309ae) (w 0x163c2c9860d0eea 0x44508001090e 0x5e45080008017 0x5a00ec0f71569)) (q (w 0x191445c401785ce 0x2c497892b002e 0x260453440018002 0x15d43e0400b8e56) (w 0x162424d8612802f 0x1ffc06f87da8157 0x31e067830a815b 0x1f7a076ca250bc5))))) (q (q (q (q (w 0x144a099c80301be 0x1f3a0b1c9131562 0x11da0b9c7f301be 0x19e439b847b00a6) (w 0x267c25d867c80a7 0xf6163803c82f3 0x24cc288814115fd 0x1414314859d0cae)) (q (w 0x16ec2dc83fa8283 0x24620e7c5ed0c2e 0x1c8433c87510f22 0x90e5408afe8407) (w 0x1f22130c04f0449 0x1c4431142658942 0x18c4433888484cf 0x7a451d428794a6))) (q (q (w 0x45408b88dc83d3 0x251c4d981868543 0x17242fd4187864e 0x8243038577011e) (w 0xb0e14c82268577 0x66457042f38b0e 0x81c112430389b2 0xc0a191c2990613)) (q (w 0x2b641504303821e 0x13ac3ed89630372 0x274381434591e6 0x1ed4152837d0176) (w 0xd5e42784370896 0x1f6a1b1c3a507ad 0xe46046838185ca 0xe560c680011272)))) (q (q (q (w 0x2d4012845b012d 0x27414b82090176 0xda012c6870666 0x187c41382c903ca) (w 0x16ec10240978bfa 0x17c42f682d90c66 0x25c314859d0a1e 0x287c1a186b5004a)) (q (w 0x104c1d2891d09c6 0x51423e847b0e56 0x252c4aa86fb0e8e 0x1c6438787150cfe) (w 0x213c109839308de 0x5be000890302de 0x23cc102c3450509 0x195c499816f0783))) (q (q (w 0x66c3da87db00fa 0x55c25e84b7033e 0x24e40c683950ffe 0x66e25980011206) (w 0x240c49c81b30721 0x34423741b38966 0x252c11b8983028a 0x1d7a1c8c6e10dc6)) (q (w 0x9448e858b07de 0xe56479850d109e 0xa0414887b500fa 0xdc21ebc9330372) (w 0xf5c1c8c3430722 0xe4c49987ff061a 0x9a42bc43d791e6 0x8dc3b380b11356)))))))) (q (q (q (q (q (q (q (w 0x1c6438787150d12 0xc54188815b08de 0x1124148839102b2 0xa82058c4b7097a) (w 0x2b6c0acc2cf03d6 0x1f406a816e82b7 0xf5c05887b502b6 0x12dc25e88f30726)) (q (w 0x190c49d89330ffe 0x240c25981b90cae 0xefc102416f8002 0x4481811d02de) (w 0x24e40cd81b30702 0x13fc206416f8002 0x8bc206419b852e 0x2ec05a84fd08b6))) (q (q (w 0x3e446e809b0336 0x2b6c4af864301e2 0x66e0dc808d00fa 0x3e416388c911b9) (w 0x24e20d9c13101e2 0x2c449d42058cae 0x67c10289330c86 0x23cc1c9819b0f6a)) (q (w 0x6e404682850ffe 0x5bc08081070fb6 0x24e4453837f0966 0x5be000890306d6) (w 0x56c34382970729 0xa841a280f9077e 0x474427807d0336 0x12c2117c1b9011a)))) (q (q (q (w 0xc5418884dd0b76 0xdc423d85790bca 0x1b9c4a582370ece 0x112438c870f0e2a) (w 0xc46148819f141e 0xc421a2c11d0781 0x24ec3da83118686 0x234321822f0ffe)) (q (w 0x6e41b588a706fe 0x432b8933068a 0xe56321893a845f 0x56a188c0010622) (w 0x9422a809f005a 0x3418887b500fa 0x131c26084c50ffe 0x24cc395891d045e))) (q (q (w 0x213c453837f0cae 0x283c387894b0372 0x23204fc001068a 0x28c46e422f898e) (w 0x18a2051c0f101f2 0x16741d2891d012e 0x17941e485b5061a 0xa44224857906e2)) (q (w 0x24ec3da8343033e 0xdac45386430336 0x6e411787ff068a 0x17454940979266) (w 0x28c56d81310f6a 0x1304262800d09ca 0x8bc1028933012e 0x1bec3b3809f0202))))) (q (q (q (q (w 0x1c3c38a86e712aa 0xd141c98a0f0e32 0x448189390372 0x4453838102de) (w 0x285c4a382a0812f 0x190449d409f866a 0x12ec57084d702df 0x66e275809f0ffe)) (q (w 0x8be5078445137d 0x1b9c4d5833d06e1 0x289c39d85a10b3e 0xc46225829109f2) (w 0x7ac42683d5044d 0x2ec150845908a6 0x1ed404e82970316 0x1a1c12d83610622))) (q (q (w 0x24cc275884f061a 0xa7c05d43c18106 0xd841af84370476 0x26c398818b09f2) (w 0x11b446e82a11306 0x56c06a80f101f2 0x18a42ce82630f6a 0x20c30d884f0782)) (q (w 0x56e499822f11e6 0xc34343825b0621 0x1ed4131859d0c52 0x186c427815b036a) (w 0xc443da415b9266 0x1a1c1e0825b036a 0xa7e499884f061a 0xb20acc1590f79)))) (q (q (q (w 0x10dc22587b50136 0x23744c1873109f2 0x35407880f908da 0x242016c4eb02b2) (w 0x16cc167899b03ca 0x1d9c23685e301aa 0x13e439887351306 0x6d43da844b0522)) (q (w 0x20c0ad829f005a 0x66c499822f11e6 0x134426a893b0c36 0x213c57084cf09ae) (w 0x27c3ff81a30976 0x2372048c00109d6 0x844f8419b80d6 0x135c34586d70e62))) (q (q (w 0x12ec1a1899f11a6 0xff44f8429f8346 0x17b426489830e8a 0x1b5c31a80e70e62) (w 0x267c46984d70d16 0x68c25d834302f2 0x42c088816f0623 0x13ac04f87ff0122)) (q (w 0x139c0a8435f8002 0x3c4137818b0306 0x5461b087bd0366 0x1b1436d833d1315) (w 0x16842cf86750ce2 0x112c14882630d4a 0x96c0a881b50f6a 0x213c18686870642)))))) (q (q (q (q (q (w 0x68c11788f30106 0x13ac04f87ff0976 0x13540ad41518002 0x260c39884f3099e) (w 0xb406a846d09ea 0x8bc479808302b2 0x1ffc25d81a31266 0xb600084eb013e)) (q (w 0x8ec46e83a515bd 0x7ac15b82b90c3a 0xb3c16586db03ca 0x11b41cc80d50ce2) (w 0x167c39889830b5a 0x1ed4225826309f2 0x20c0a8802d036a 0xd7c499822f11e6))) (q (q (w 0x42c08883111276 0x12ec0d180910202 0x4427809f0ffe 0xdfc04b838109d6) (w 0xb60008939114e 0x18dc1448421027d 0x1e441b8817b02ee 0x1c9433c86e70d5a)) (q (w 0x2460c784e108f6 0x43c1bf84bd072a 0x24cc48188a70682 0x213c343825b061a) (w 0x25e40c83350ffe 0x24423d839714e5 0x25a4507413f89c2 0x25c09f839482a3)))) (q (q (q (w 0x1a1c19a825b0ffe 0x43c427837f061a 0x240c32b89330682 0x25e00088a71032) (w 0x26ac11a83150121 0x12a42dc85bb07fa 0x278c1a586370bda 0x19e44c187450f22)) (q (w 0x24ec270847b0e3a 0x448189390c86 0x18dc0ed81ce827f 0x1e4416789e30696) (w 0x1c7433c80d50e8a 0xe54270847b14c2 0x43c49c837f027e 0x240c45388190682))) (q (q (w 0x195c04b80011266 0x401689391206 0x30c52e8174812f 0xd2c13481430762) (w 0x1744320893b12ea 0x1b0c3b081990682 0x3dc0de83168187 0x112c3da8381066a)) (q (w 0x14fc35180c31266 0x5ec0bb812d082e 0x1d1439787910ffe 0x12d437386ad1306) (w 0x19e425984bb0972 0x2b84392871d1296 0x25c26c819908f6 0xb440c810f0682))))) (q (q (q (q (w 0x449c88a706fe 0x25e32d8902805b 0x6fc18b40c3917e 0x14fa09fc32901ee) (w 0x16e42dd82d90206 0x40e31b8a3f15fe 0x13dc15281a50f69 0x40c19d835706fa)) (q (w 0xe4c01d88f3092e 0x354079846f11ba 0x213c10981b1030e 0x56e25d87ff128e) (w 0x40c0bd804505b1 0x20641a78193147e 0x1e4409f87db02b6 0x19fc35689830e5e))) (q (q (w 0x1c9438e894b0cf2 0x1ffc49d84d708f6 0x84c25984bb0c8a 0x4fe32c89330652) (w 0x1ac02880bb0f69 0x2acc21b844b0d5e 0x5643de84ef056e 0x3540c6872f0596)) (q (w 0x11ec5308ae11296 0x24ea05dc4eb109e 0x2ec0adc4d70c8a 0x2ee32c89330652) (w 0x6340c981871031 0x298457080d5015a 0x25fa0bac7db109e 0x4fc05d817509ae)))) (q (q (q (w 0x4fe49c80c3117e 0xd5c3da8375152d 0x13cc27781a1086e 0x24cc4c1806b0e62) (w 0x12ec26b846d11ba 0x35407880f90cb2 0x19140ac87ff1276 0x20643ed81b7013e)) (q (w 0x13ac09f810f020e 0xb445f83290186 0x4453837f1272 0x1eb414b821e805b) (w 0x30e48881ed0f6a 0x7ec06181950da9 0x1b9c33f834105b2 0x137406841598e4a))) (q (q (w 0x4c403b88dc82ef 0x125c1c2418382fe 0x3cc4a3884f0426 0x6560f68327059e) (w 0x6ce11b83a70959 0x1f6c32d82e5117d 0xcd416780f7039f 0x7ec411891c846b)) (q (w 0x1a1c3da80c3004a 0x961a281b9109e 0x2c41c780390a45 0x1dc01280a9033e) (w 0x6e41a281830542 0xb3c36482350ffe 0x7b432b8933152a 0x206201cc0011222))))))) (q (q (q (q (q (q (w 0x195c49980390122 0xb3c186868704b6 0x1ffc25e8343109e 0x448881ed046a) (w 0x1d443c887d68073 0x81439086791266 0x2461a2872b0752 0x2bfc1c78ad31265)) (q (w 0x19e44c1879108de 0x2064270847b0e3a 0x1ac062891d0122 0xe406a80f911ba) (w 0x2444364893903da 0x147a01cc3430002 0x11b2048c5a70af6 0x260c23d814502ee))) (q (q (w 0x1b84371894b046e 0x940cf829106e2 0xd140c182a100ee 0x1b2411a87ff0372) (w 0x24cc167830d0686 0x24440f68a950122 0x13840ac847a804b 0x24449980251032)) (q (w 0x2a541868687055e 0x7b442782cf059a 0x1cac48e40259222 0x20644a580c5068a) (w 0x2374270870f00d6 0x35407c8a6108da 0x24e40f68039004a 0xe5400089110d92)))) (q (q (q (w 0x449c88a706fe 0xe632d88be804b 0x73c0008939004a 0x960008939114e) (w 0x26fa058c33514f5 0xe3c28f846904be 0xb3c54a883f0c4e 0x7b405887ff0976)) (q (w 0x21ec2d5823a8187 0x2b7c47986871522 0x11f448e83a50752 0x1c3c035894b018a) (w 0x3e423688dd0542 0x1b240f6884f01aa 0x22fc0d180c282b3 0x273440c81590176))) (q (q (w 0x7b405887ff0976 0x30e00083808177 0x126410f80670f69 0x8ec47988dd040e) (w 0x1ffc2d58195128e 0x12cc25d872f0c52 0x1f6c23d81751296 0x17f436f884f0d5e)) (q (w 0x7b419482c90572 0x2ec06188bf02b6 0x244445380251206 0x62a012c0011272) (w 0x2b7c01e83b90856 0xf634382070142 0x28410f826d0315 0x16ac27f823b040e))))) (q (q (q (q (w 0x28c00640bb8c52 0x2ec26084c509f6 0xf443d82c90bfa 0x237403580c512be) (w 0xa140dc818301f2 0x7b405886c9109e 0x148c4c18a48801b 0x98c27c859d0e62)) (q (w 0x2443da89330896 0x68c25d8a9515b6 0xf60f680b10ffe 0x21ec051ca3b0475) (w 0x81c29786870a06 0x11d412f822303f6 0x31427984f9123a 0x260c035874b0e62))) (q (q (w 0x3e423688dd0e1e 0x213c0d1803d01aa 0x3448184bb0d92 0x7b405887ff0202) (w 0x100c1d0400d8002 0x16ac2c086290a46 0x1a6407c85fd1476 0x1abc1678a8f0592)) (q (w 0x3445f83290dbe 0x43c08388190fb6 0x24440f68939004a 0x442788a7005a) (w 0x9442c389b4801b 0x2a741ca40258106 0xa441118577123a 0xbcc3da80551266)))) (q (q (q (w 0xc3434381c51566 0xb3c42c8535059a 0x1ffc0c78083109e 0x2472016c819003a) (w 0x87c2bb82810e36 0xc3434382070446 0x2a0c57f403d909e 0x15dc4f740bb8a0a)) (q (w 0xb242ce88ca8187 0x2474270803d0176 0x12cc23283950186 0x206400e87ff031e) (w 0x3e446e80251266 0x240c1a2802d01e2 0x12243ed80830906 0x2ee000848511e6))) (q (q (w 0xe5c1cc841d0d09 0x5ec238861708fe 0x260c2f989ed0192 0x1e343c882af0d5a) (w 0x2bfc16487930f16 0xec0c784e1007a 0xe54061891d0a0a 0x9449980bb01aa)) (q (w 0xb407880f911ba 0x1ffc041837f0682 0x206408788f3003a 0x12142418903068a) (w 0x24e445384890fb6 0xe9423f403d8002 0x1b842bb894b1372 0x2ee38d8371123a)))))) (q (q (q (q (q (w 0x173421483e51551 0x26e410d857704fe 0x8ec02a805700a2 0xc3416582b71566) (w 0x7143da82910176 0x20c42788590a6a 0x79400e87ff031e 0x2064270862b03d6)) (q (w 0xb442f940519266 0x2bfc0a0878b0c2a 0x10ea064c5050396 0x2a7a0a0c577076a) (w 0x130416885f30716 0x72c57f80c90f16 0x247428586090a0a 0xb1c16288dd0282))) (q (q (w 0x195c499805101e2 0x20c31584e106ca 0x22fc4538341021e 0x76c28688190cb6) (w 0x120401e839503d6 0x24e432d88bf11e6 0x12142418903068a 0xf600084890fb6)) (q (w 0x2a3c36e8a3b0559 0x9ac46e8687004a 0xb4111822701f2 0x24440f686c90b02) (w 0x24e432d88bf007a 0x240c47983450106 0x122424184850fb6 0x36000884f001a)))) (q (q (q (w 0x1a1c43d8a8f0145 0x96111822704d6 0xf60f680830b02 0x1a7a051c10b0131) (w 0xd41c3823b092e 0xb242908a3b0572 0x84c43d82cf151e 0x3262c081ed109e)) (q (w 0x1c120acc1150e4d 0x1e7c166804b0572 0x56e24f81c101ee 0x225c40d811712bd) (w 0x1c14387806b1296 0x35407880f908de 0x51421f813c82eb 0x19e43c78a0f08de))) (q (q (w 0x1d343a987511306 0xd0c1d485b50c46 0x15d44ae891f027b 0x5d416685f90c26) (w 0x2ac449e8801126a 0x13ac286815b11ea 0x56e24f865d0c92 0x181447a875f123d)) (q (w 0x4ec080821d0c26 0x127c0e080f7026a 0x5fc40a417783b6 0x63c4ae41838372) (w 0x2abc53b834f0d56 0x20040ba81831036 0x5dc47a8ab1127a 0x1924454815b03d6))))) (q (q (q (q (w 0x341bf84eb093e 0x1614161415b8a1a 0x15d42e4872282eb 0xf8c57c84c882ef) (w 0x1ac38241839286 0x5d4334418f80ee 0xc9c18f82b9031e 0x3dc42982cf059a)) (q (w 0x6b447141958c56 0xe940808aaf0a7a 0x144c501847b0a06 0x1e2c3c6874513da) (w 0x181432f88c1131e 0x73e2c281db09ae 0x108c0b0801b1361 0x238c29d42058ebe))) (q (q (w 0xe9408085b3035a 0x280c23d86371036 0x1d0c4a58955112e 0x17b446081630686) (w 0x2ac42c281cf0cbe 0x73e0ed84d70a1a 0xdc357818f0449 0x19a42e782b70572)) (q (w 0x81448f81cf0aea 0x135c0ca81db03ca 0x23d4429837f0c56 0x54c482850d1562) (w 0x7c4d8419581ee 0x252c23785130e56 0x1bdc37a89830e8a 0x7e28283a90792)))) (q (q (q (w 0xb3c54a8177063d 0x8ec15b8ad6839f 0xe942cb4205863e 0x824281885502c6) (w 0x76c0f2820502ee 0x7c48f8575039e 0x24f43238935088a 0xdfc0a980f7032a)) (q (w 0x143455888f510a6 0x197c4604163920a 0xfcc4cf893502ef 0x68c4b641958976) (w 0x24f43238935045e 0x283c4c18731032a 0x24140b188010976 0x340ad88a911ea))) (q (q (w 0x58e0bf881082b7 0x101419c865f0b61 0x148428f82b704ae 0x15fc5288a95059a) (w 0x73428f419583da 0x3dc18f82ce839f 0x1cf42fb824e8437 0x140c127421d8afe)) (q (w 0x11b4387874b0a5e 0xea410e89050976 0x3e438280c5123e 0x86c400819501aa) (w 0x89c11181fb04d6 0x15fc0f686c9031e 0x56c42988f51226 0xe8c1ef40c5801a))))))))) (q (q (q (q (q (q (q (w 0xef41f2845082b7 0xa644dc822500b2 0xb34334831f03d6 0x7407b89dd15ae) (w 0x84200ec0831396 0xb34135843b00b2 0x20c2c480430446 0x21a430285f90942)) (q (w 0xf94212815a8087 0xe3c1ef415b9372 0x141448289bd0a02 0x244c49e891f02f2) (w 0xdec06a88011182 0x15c11281f70272 0x26e40ad83bd00b2 0x7402181db03d6))) (q (q (w 0x17e43018605049e 0x21a404184a10bee 0x7600680c50b12 0x224c45281a30471) (w 0x22643f5889f1136 0x24041c9813c818b 0x239c3f988fb1166 0x12ec0d1822e827b)) (q (w 0x246c3fb88b7032b 0x10e431182448437 0x1d4446c85130a1e 0x260c3a280210df6) (w 0xea44a0871d0e42 0x135c1c9821b0a0a 0x234c3458afe843b 0x23ac25d81a30686)))) (q (q (q (w 0x8743f888b111e2 0xdfc062813d09ae 0x224c0ca88a4818b 0x4f644c87eb1136) (w 0x200a10ec63f120d 0x91210fc4bb0c7e 0x143c26885d50882 0x250c41d83c90a26)) (q (w 0x1d2c37d874708ee 0x283c38787151296 0x86c28283a9043e 0x18fc47b421f8726) (w 0x31410e821f046b 0x2c41bf85850aea 0x91632982cf0652 0x824111806b002d))) (q (q (w 0x87410f88f684af 0x194431f8257018a 0xca42fc8653048a 0xb3c54a82cd0d0e) (w 0x876058837f03ae 0x22941d4826708dd 0x91644c889f142a 0xfac0ec88630a6d)) (q (w 0x89c111820b0712 0x15d4309812f1396 0x2c43288655018a 0x97e31580f901e2) (w 0x57c19486510189 0x97e058825f0c0a 0x24da10dc21b11f5 0x143c1e485d50c7e))))) (q (q (q (q (w 0x86c28283a91076 0x1c543a586fb0e8e 0x8d41c9846f0e1e 0x82c383426381aa) (w 0x184c097863f0446 0x194432a82630aea 0x98e07c80f10162 0x1a1c10f816705e9)) (q (w 0x1c1c42b83290642 0x18140af88f7120e 0x194c12f82630c06 0xdfc10e80f101f2) (w 0x134405141678162 0x25044a1872b0792 0x2422051c1450752 0x1be40518a6504ae))) (q (q (w 0x13e439787331296 0x243c25d81a3088a 0x22d4329865111f2 0xb3419486870bf2) (w 0x20f447482cf152a 0x242210ec0b10fea 0x28a10fca6513de 0x1cbc399894b0df2)) (q (w 0x22d422281a309f2 0x12ec3288655121e 0x2c43fa865311f2 0x3e4378806b043e) (w 0x23a444e821d01e2 0x28aa051c37f02ce 0x14141d48513146a 0x876138882082cf)))) (q (q (q (w 0x8242ff8539002e 0x97e19a820515ae 0x227c2ba8655027a 0x226c452844502ce) (w 0x19443298899142a 0x204c0c6882a82cf 0x145a131c9b70096 0x12e43a280790b42)) (q (w 0x8bc46987310e5e 0xa5c3d781a9141a 0xd0c1318611044a 0x11141c9837f09ae) (w 0x2482117c20700d6 0xae4396822f0c7e 0x86c19a820515ae 0x74c47d891b116e))) (q (q (w 0x86e0f581e503b6 0x283c209801b0999 0x1bf438b84770796 0x4443a187491296) (w 0x108c3af85130216 0x8be1c985050752 0xdfc11786550435 0x76c00e811d001a)) (q (w 0x185c4a183fa8437 0x17cc3a289ed0c32 0x96c157878b0f1a 0xcd41028ad70c6e) (w 0x31426b85b50686 0x7940ed81d306fe 0x2b3428940c58a0a 0x22c40628234840b)))))) (q (q (q (q (q (w 0x74c0ed81e502ce 0x23c432988e70146 0x86c32a88eb0ca2 0x7940b386510ca6) (w 0x7405181d303b6 0x74c12f40c5801a 0x77210dc57503ca 0x1d0c4a58237028a)) (q (w 0x140c05f89bd0a26 0x7761c980170e7e 0xa5c1c8819f0f55 0x77403582250502) (w 0x67e1c98575096e 0x77631985b30a71 0x1c3c2f6850312aa 0xdc0cf8a0f040a))) (q (q (w 0x74c18683210d0e 0xe4c0f581e503b6 0x86c3f986511202 0x22cc31f89070686) (w 0x67e32985750caa 0xdc39f821d129d 0xb2c15b82b90476 0x7ac0f281d3033e)) (q (w 0x283a0cfc5750ca6 0x12ec4cf8205930a 0x97e3fe88bd043b 0x1d1403c8765154d) (w 0x1bd456742638e86 0x168428180790a7a 0xd0c13185170a26 0x12ec25c84b50ff6)))) (q (q (q (w 0x99e22284d70726 0x283c136c98507e5 0x99e12f826704df 0x25fc51881951005) (w 0xc8401b826684ff 0x14f2133c1e503b6 0xdc13885cb04c2 0x17fc15b829b0476)) (q (w 0x67c13f82670596 0x19440f281d30002 0x86c2ba863f0caa 0x36c0888310833f) (w 0x68c0bc84d715c2 0x239c45888f70976 0x18fc10d819f0fe2 0x194c0b380c50caa))) (q (q (w 0x7940ed81d306fe 0x316006801d0146 0x1d0c3a5804714d1 0x108c3af851301ce) (w 0xdfc44f87eb0a0a 0x87447d40478726 0x16f445b87f70ca6 0xdfc1098047045e)) (q (w 0x3430281db023a 0x1a1c12d83350652 0x11e0e9801d1336 0x13220cfc65311cd) (w 0x187407380db075e 0x12ec0d18179053e 0x23dc3f8819f09ae 0x11c44c88eb1162))))) (q (q (q (q (w 0x18144cd8329066a 0x28c1bf80c50c06 0xfca023c00d003a 0x1fdc47d891b0976) (w 0x82c0ee40c59242 0x241c459873f0686 0xa6c26b8ac483bb 0x15d432a81dd04fe)) (q (w 0x260c4aa8731018a 0x11bc2f685030e1e 0x41c98423137a 0x195445840c58ca2) (w 0x23dc3f888e702f2 0x59c31f80c503bb 0x195445b40c58ca6 0x16f43fb88fb02f2))) (q (q (w 0x180c0ee86050846 0x3dc0788653018a 0x76c0e9804701aa 0x7405181eb03ca) (w 0x6340b14047801a 0x1bc41808239069e 0x18fc15c8909122a 0x7ac19a8ad70436)) (q (w 0x243c32988f911d2 0x1b4c1f940c58ca2 0x59e4878a2d02c7 0x260c04c80d108d5) (w 0x2b8439888d30216 0x135c1f983430346 0xeac32a8a2f116a 0x243c25d8167074e)))) (q (q (q (w 0x3dc06240d18ca2 0x194c47c80d10fea 0x239447c40c591d2 0xcd445a87f50ca6) (w 0x180c48a899b0652 0x34630289090752 0x58c0b3c651121d 0x1fd432988f90976)) (q (w 0x24241d480d101ee 0x3143018605122a 0x28c02388e9113a 0x11e00e800d06fe) (w 0xb3c54a86270a3d 0x7b44e580248147 0x1ac0ec8ae2804b 0x7b4364802500ee))) (q (q (w 0x7400680470afe 0x1d8c23c83de808f 0x16d44de874b071e 0x241c48085050c46) (w 0x188c3fb40d191f6 0x1c8425d87510ffa 0x233a0e9ca030dae 0xf7c3b38731086e)) (q (w 0x11b41c787151306 0x200c28284bb137a 0x3440e989211462 0x1fd2068c6510ca6) (w 0x34448a88f90662 0x35407b82c7031a 0x8940fb81390502 0xe941de805900ae))))))) (q (q (q (q (q (q (w 0x76c0f589b902b6 0x180c01280430ca6 0x12842b885f50bf2 0x11c2c488690106) (w 0x75200ec00d003a 0x188c49a404780ee 0x141428987430e96 0xf7c1c7893d123e)) (q (w 0x4e42c4865d0a02 0x15c48989050106 0x26e40ad83a5077a 0x93c02181db03d6) (w 0x20c2fb86030c0a 0x120442f858910d2 0x1a042f140d18906 0x1d143b182810a26))) (q (q (w 0x1643a6874b044a 0x56c1d283bd0c46 0x7ac28285b51372 0x241c47d890103b6) (w 0x194c328804311f2 0x16240418571004a 0x1214068863f033e 0x3400e84810906)) (q (w 0x160c31187d8803b 0x11bc387894b0e96 0x1f7202cc3930752 0x13ac00e88a9100e) (w 0x11cc00f40d1801a 0x1f7448f8935088a 0x23d40e9c393120a 0x15d4489837f1152)))) (q (q (q (w 0x34425286130b0a 0x160a0eac01d001a 0x22a43ee891f0752 0xe4c237870f1296) (w 0xb3406a88f50c0a 0x340ea801d0bf2 0x41c3af41d59226 0x76c45487dd123e)) (q (w 0x74c45441dd8c0a 0x77430985850aea 0x12940ea800d06fe 0x244c47a801d01a2) (w 0x227c2ba8a6a81a3 0x584090824483a7 0x22940e985270472 0x18fc45584d70ca2))) (q (q (w 0x1f1432984a51136 0x194c00641218726 0x75630288d082c3 0x12e407083ab1465) (w 0x236423783c90872 0x1c844c186fb141e 0x135c222847b0e3a 0x1f4c490891b020e)) (q (w 0x7a0eec39311f6 0x8e40b1844502ae 0x1f3c3ef87d900b2 0x240200fc3a90726) (w 0x96420a85d50a7e 0x11bc28783c91076 0x260c3a286fb0ea2 0x2c38e87210402))))) (q (q (q (q (w 0x7c083858302a2 0x7540ee85050752 0x584252863f0ca2 0x341bf83930242) (w 0x177a005c0d1003a 0xfec2d0801f847e 0x28140ff834912f6 0x1d9c3c8852d15fe)) (q (w 0xeb43a280210ea2 0xd9c38e87210cf2 0x135c2da850508f6 0x75447b88f111d6) (w 0x1294473863f0ca2 0x22643e681070ca6 0x74006837f0016 0x17b41b3400b81a2))) (q (q (w 0x135c2da83a90ed2 0x75448a890f1212 0x129447c863f0ca2 0x22743e881070ca6) (w 0x34068800b11d2 0xd40e6400b803a 0x230202cc5210a3e 0x1f7445480d185ca)) (q (w 0x16416641218cc2 0x4820a8c5f70bf2 0x54430984a50ca6 0x34005857f03da) (w 0x194c454400b803a 0x19840684157801a 0x194c3ee81570ca6 0x1f72068c00d003a)))) (q (q (q (w 0x9c41104157803a 0xb3c14d86870e16 0x4445704161952a 0x12ec06d81a30622) (w 0x9c435441cd89ae 0xae414d823b006e 0xcd416585ff056e 0x5840f281cd0f72)) (q (w 0x1f1c3df858901aa 0xe8c1ad41dd8caa 0x9c44318acb07ca 0x82c2e083b50a76) (w 0x3ec4d641f780de 0xcd44a381f70e72 0x7740bc82018f72 0x162432886550f8e))) (q (q (w 0x1a2a0eec62b0fa2 0x17cc289861708ce 0x1f6457f878b0e8a 0xb2c32881db055e) (w 0x7343dc8335059e 0xd0c28284d701aa 0xe640858182839b 0x11b4237847b096a)) (q (w 0x1e344c1802113da 0x19443ec8aff0f16 0x135c3e88343039a 0x1f1a0c1c1dd0fa6) (w 0x1f7a0c1c1830caa 0x1f3c0ab81830c7e 0x2c00e837f0f8a 0x8ea0abc0d1001a)))))) (q (q (q (q (q (w 0xb2c16782b703ca 0x14ea0e6c31f0307 0x82c2e083b50bce 0x1c14037830883bb) (w 0x251c0e682b9052a 0x75c53a88010596 0xfea117c0d501be 0x24641d681fb11ae)) (q (w 0xd2428285b506ce 0x7dc081891f069a 0xec037865f126a 0x20044a3814d0e0a) (w 0x298425d84b514ea 0x1e4448988c1045e 0x19e433f87450ea2 0x1b34392871d0e42))) (q (q (w 0x41c172890509ae 0xdfc109862b1152 0x344006800b0b12 0x291c0ab422f82ae) (w 0x64e0c98ae08473 0x8fe460864b1279 0x8be006822f0472 0x246211cc2e51135)) (q (w 0x229433a889f02aa 0x96c328803b03ee 0x251c0a681cd0e4e 0xdfc1098215066a) (w 0x3540eb862b0b12 0x1e443a982e502ab 0x38411c84d700a6 0x7dc39f424581ae)))) (q (q (q (w 0x96e19a8947029a 0x9862c4865103ed 0xf6435c83a513a1 0x107c1c784370a7e) (w 0x1d44397846f09ee 0x1c74390894b1306 0x97419f807884cf 0x26f428c870f03c6)) (q (w 0x210c361839908de 0x135c25c8267112a 0x238428281a709ea 0xec0378261113e) (w 0xcd44a3814d0e4e 0x84c44e81790fd6 0x135c315858906fe 0x91411c82e5034e))) (q (q (w 0xf8a11cc63f143a 0x188c0108a05075a 0x98412c88b70b6a 0x22d4159871d0076) (w 0x41c32a88bd0d9a 0xb3c0aa81eb0ca2 0x14c3fd87910ea6 0x35406f80d701c2)) (q (w 0x14e26b863f06fe 0x1c0206bc6551125 0x22dc4a3814d03ee 0x1fec32a86510fda) (w 0x3862c4863f0976 0xfea0aaca5f0d99 0xeb42ce89ab003e 0x188c436861903fe))))) (q (q (q (w 0x14142da8a531232 0x1fec32888b5117a 0x12e425a80e10caa 0x1e440aa84b30976) (w 0x19e43a287510ece 0x41c366871d0e42 0xdfc26b805301ae 0x8bc11c895b12fe)) (q (w 0x7400080d102ae 0x269a00fc00d0016 0x57c290851f073a 0x1624055865d0bee) (w 0x7fc296405383da 0x2043db40ab8b6e 0x55652387dc81a3 0x251c0a6806f0e09))) (q (w 0x230453a8801070a 0x3420abc4bb10a6 0x23045708385034a 0x8fc08384d710a6) (w 0x1f7448281571152 0x2c00e805302aa 0x68c01f001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(2,567612091668746423928229493552451414016006),(4,1376296),(5,60452969463252759714922548),(6,1116992224732463208),(7,85772108734599),(8,8523422693281852891271),(9,42041521148061108579830053115740192822),(10,1031423831812767891),(11,616568497025439362126112407686),(12,1121526065091354820),(14,6678482547139637215284),(15,68915450200555163937865780),(16,15385052988466640126029),(17,4685909879624235917343),(18,9335097462316812542088),(19,56826191981916165036359704),(22,2821381865110723992326494328705463649009860673),(27,1040433780048076967),(28,1139547060267057216),(30,76473007604734096521314457),(33,75264044891631319927521433),(35,7379458821943284801608),(37,972865490711117959),(38,972869339471618183),(39,113263121064073),(40,835857088405922078978043087892935787408473742647166391787464430174230),(41,76171514145718368579526825),(44,8560320698774136848533),(52,5030552625516973389041000359534712),(56,14130714927699797540944),(57,8560081976655388745861),(58,1720444882952527919),(60,562167573939998184095022029174287450488876),(69,2821343744180241810753128682455294829202047109),(70,626465670073138378874262102169),(71,9408965504507206557855),(72,9335137994716478775460),(74,8560329707622390735017),(75,1139547058119573600),(76,262470492037462823644113813510),(79,5132063715689882546844679919575160),(81,9335097462316812501140),(83,125355601207437),(85,108203030288100962167349295),(86,1116978479696379925),(87,6442893353),(88,1139510222534189209),(91,5172529480350418232650777607864455),(92,53199193144132843315724369),(93,102032733311706688722577971972549489921439248916805976907491573782),(97,8523301078498653831303),(98,189339823455828832761367034858282418207040937145155639),(99,75564874335441879278215315),(100,626472621728732638758105849976),(104,76169005118242938986102836),(107,139104931545142),(108,1135017066924613713),(112,42041886251250686861570020718452383808),(113,98966247489557),(114,136347495440437),(118,13023910283276955811888),(125,6678405983748827086872),(129,285874654246201747948771095031145805949191246288437254),(137,111225861386506744799559727),(140,1121523314164293729),(143,36889991853602365062748048183925121159),(144,138555177050264),(148,436893147877081117),(150,12986944725439260139551),(153,1144000077460652053),(158,594278926082443357566324637750),(159,337590185196999950144113710563732012589078),(160,571997214891462477152714293383),(162,1540279455971729415),(163,3914970570949589667402261145559195),(164,5152356035464600899817050412916891),(165,16911966261),(166,103366241001619),(168,9113736533433573089444),(170,16912678977),(172,5866753749204746666038),(173,70126110225837436143992964),(176,42041886261163274119500206725678661729),(177,38387564173824881951580230),(179,1139547610224132196),(183,1139547061340848248),(184,1040457421158785193),(185,1008892088639291413),(186,9187564012436163166344),(187,138555177181248),(188,4685909892268954984468),(191,6235720160275651002503),(193,6936791018916199809172),(195,477899565293223516106281689236),(196,36557684859612731954942076035150356628),(199,1135000025098764425),(201,29319919527920161192615958),(202,34155881083313710780915741),(205,74959636504734939191738488),(207,1139547608344952904),(217,314470925970209831183125651464),(221,1842008535035191302),(228,626467786099367263922881372313),(229,38387564200851427920691238),(230,6678505073937625620628),(231,70126147164357731277897860),(232,623994323909329235071697453192),(233,1121515065813286966),(234,136904701575337),(235,12148039828),(236,124804368744580),(238,8892375605648637108359),(239,13134550210374361489413),(244,9335097462319832473769),(248,99517413433477),(251,5152326320672602230556326653649028),(252,1026919682631049348),(256,2832539045850259093272798868351713380478976024),(257,103670075013913113367658534),(258,1589826199973724233),(263,572010483688054813),(264,126455515504774),(266,85772107956245),(269,42041886295825595920521175168326017177),(270,38387121451964912892387357),(271,616563054571575572791290544228),(278,1121527164602982497),(280,1026924081684324520),(282,1139547608345198664),(283,15237582624165078884425),(285,102266259734690),(289,38387564200847579227340822),(291,103366241058963),(292,129359047465727611898200076),(294,126034354072509867390173237),(295,76171514145718916993065096),(296,8892344063958369771673),(298,76171182140357687318487176),(299,41377211416042006888383615623876608153),(301,2832539045850259093272799716992019361877434464),(302,33853944744784538091667500),(303,4868253721004279430196851724976201),(304,5152358512251558383805648023380100),(305,267150717207274473765422956950655944241860010142343230),(306,9187383865151929393302),(310,12581251477551507537993),(311,38387564191842029508689993),(313,139649252048961),(316,7047444454062500708488),(322,8301940149613803806870),(323,63475687685751986537701670216299954228),(325,1080969466973855761),(329,1035953266741813302),(336,9150301217023463555192),(346,487325560224952354817216188726437334679653),(349,77077544396104293640642719),(381,16643530793),(384,4685981958111477964862),(385,3579082729848245248031),(386,138550545686583),(387,1144046262788087982),(396,596741507091464576815783280772),(397,869298643609600157),(399,851279847053607069),(401,8892375574860163776647),(402,16912425025),(411,38387896215216009163317279),(418,614086268241384489682369183816),(421,1720444882952609823),(424,98964167098393),(425,11437733460926244732950),(426,869299742987010207),(428,7969862721992052097160),(430,12654961887705280823366),(433,7969898738139854856261),(434,139650863194270),(435,272378244514564324466952290326),(441,105561236963353),(447,67),(448,1116976278525190199),(450,69218419633349396719222920),(451,887298196832829572),(452,896305396087570564),(453,14631461010),(454,1085494515534733448),(458,1139547060267106424),(461,725166961448943632),(464,112163609419908),(472,13503521126143398363182),(473,1531277205525930013),(477,113263121064070),(478,126457663250566),(500,6235720159176139391109),(502,7674552683927042113669),(504,12987079838376689074256),(505,12987079847173117673545),(506,16322454054790491575328774),(509,3969686470582679748221268326546125840978395172),(515,887303695062114436),(518,628940642424295230179183345806),(535,138551350452277),(540,99135754568064471581401156),(541,70126110225834137407889544),(558,8892344063958235553945),(560,8560158544446727987336),(561,1144046262788145326),(581,227059285344344),(585,2576145827361938038853907807453232),(612,1842008532686258180),(613,136897653825589),(621,111225344864159682557190192),(634,436899197539844116),(652,32644834507279763644121108),(660,76171182117838041390874820),(661,13208364209916567371849),(665,725163654659670032),(666,8301940149613870915732),(669,1071984270166769830),(671,15053020599040051101762),(687,1080989261941514281),(696,136904701452441),(714,1139516821281816738),(716,2190757759251544668352068463411268),(722,1639370194458083372),(726,229254349127748),(727,10201538625),(736,1040442026653720711),(737,9408924972660920205478),(743,869294245831483545),(749,74959193782878819228614776),(756,102767402575407293557080152),(761,229256362475570),(768,108203546837467422882455593),(782,3579091739248066871328),(784,9187383865151929393300),(797,2292182188181463838263381710028846),(821,1751936540138848260),(822,16911867929),(823,1643872141999194156),(824,1787965337157812228),(825,572010485164589076),(828,3514711),(829,138555176788080),(831,3547447),(834,262470492037476332790507159556),(835,1139514621721690274),(836,3547409),(839,138551350992951),(844,58337607564905675761115289),(846,3547417),(849,3350811),(851,3547421),(854,3547423),(855,869296994543542434),(856,3350817),(861,76473265944715673285705885),(863,14499618272979467206722),(864,8781690621112601616550),(865,14942340130748496445506),(866,1819512527466643500),(867,1842030525603495980),(868,1031423831812808851),(869,71939646596761015184359593),(870,188022796787734),(871,562167573797939605874769175981462533611526),(875,4685909894469522079776),(876,1139548160517439581),(877,14610298741271156064322),(879,1031430430090764457),(883,3547457),(884,2150187984958800258232302042628102),(885,247610980104290664207699984388),(887,9297875169613139984516),(888,1026900988382969956),(889,252563344724350999821138575364),(893,3481929),(896,864771401797632064),(897,869298644079460514),(898,138548264091780),(899,1143994578694602878),(900,1080944183911415920),(905,648580475258544182),(911,16644571177),(913,9408961004756541432034),(915,80273342496822),(923,3514721),(924,684627416702812184),(927,1008886589873487968),(928,810728206269186100),(930,3416421),(931,3481957),(933,3383655),(936,3481959),(938,1540282755513458767),(939,32946918338680239438708780),(941,38387896287281850478166086),(942,657604719426961424),(947,3481969),(948,38387896287281850478166089),(951,12080586817),(952,1035937877538168884),(953,8855473082259450224692),(956,13208364209916567396390),(960,8855464075059792781364),(961,1080989263015518262),(962,1080989268317249641),(963,3137877),(964,1026930674324283446),(973,62870599741582824055120008),(974,1135039062794510441),(975,7969754636151019479173),(979,188024609292310),(984,112163609419913),(990,74961665718648338935627924),(997,1080990362527146085),(1008,66497856775238581576958099),(1009,12987016787981637361696),(1015,1135032463845695593),(1021,1139514621720789020),(1039,1121526065091354693),(1045,4685909892269961642006),(1047,31435465907250673673076744),(1048,6493974569610130817105),(1049,462801633332184017381191570540257448730630),(1056,103366241173637),(1059,564567155771003225575670390932),(1064,139648580722783),(1068,8301940149613401129108),(1071,16913072217),(1072,812122821762973238486863740936),(1073,1144046262788145329),(1075,1121523316177100897),(1076,1121531560635736217),(1086,9150454357554480742416),(1092,58035117751989548841205824),(1099,1540300897455104031),(1110,725165861937528862),(1111,1720444883154198590),(1117,76169743042074924440166532),(1122,1878068121399910453),(1123,123314603042287727034376258),(1130,1117018059497611305),(1131,1044928033423687717),(1134,1116972980930379896),(1136,3579091739248066560020),(1158,68916889154720540321357977),(1164,945894393560867997995703713830),(1170,2150158270166432550494117516427270),(1172,16912908409),(1174,7084198304779726364736),(1176,623990696688986379089479933980),(1183,11275280449),(1184,1540287703919870025),(1186,1080990362527146038),(1187,846776247090651269),(1188,188025011970118),(1189,3383639),(1190,2810185),(1191,1071984270166614182),(1193,75263048623324056102576276),(1194,3383679),(1195,3579091737046694486045),(1197,139104931807296),(1198,16710893632),(1200,977365239832772680),(1201,977347096280104984),(1202,98964100350004),(1205,17114800192),(1206,16711139392),(1209,105557411668009),(1210,14093884489946423025695),(1211,5940558740992907526172),(1212,423386748182626324),(1215,8456699968),(1217,3416405),(1219,103668968123693699798007840),(1220,1026930679088717888),(1222,4219246329085289787507094672441476),(1223,14093884496543291547703),(1225,65287861012938630558646300),(1226,38552257027463477718431273704848826504),(1227,972865490711109768),(1228,57429843203460139597349006),(1229,135802303979668),(1230,58489926435844348162013877882845855808),(1231,1585336894332870685),(1234,13577871053491706593360),(1236,13134635780416750518308),(1237,262470492037476332793191841836),(1244,70126110225834137407783044),(1246,31435797993684394429415444),(1248,8855464059666629992472),(1249,61146779990769587196180854342714753090),(1253,127554691555464),(1257,8560329678483520290951),(1258,136904701649097),(1259,194070111256598),(1260,3579091737048506433558),(1261,8560158541147924643976),(1263,8892235973167320187016),(1264,17114800224),(1267,3579082729847573962781),(1268,1843241),(1269,628941247145531512119742349454),(1270,3449175),(1272,8276168942867201469388755357417534),(1273,2109610787560398836092709978243080),(1275,2109610787560398836092710112460808),(1276,59847953106111429574983815),(1278,16912424985),(1279,15827743316089602965536),(1280,139650057355385),(1281,1540300898059354182),(1282,210015244632155),(1284,1013420427815624854),(1285,9335097462319832735908),(1286,106389641527148872540094481),(1287,1531279404817907785),(1288,1531277205525733396),(1289,1026930678283411508),(1290,125357747904566),(1292,812122821504678280811744927752),(1296,74357498236005667501834374),(1299,2292179711696774792755625400336416),(1301,99136086627472196929921094),(1303,136904499511396),(1307,12886376473),(1308,180875568906260),(1310,864776896871931929),(1311,1720444882952634419),(1312,12544920962997009711124),(1313,85768417288246),(1314,12987052816779058610205),(1317,7121298999746992791697),(1318,12886278169),(1319,29319919509901367253925910),(1320,1031427680908943508),(1323,12544812889798481444884),(1324,1121523316177813670),(1326,1531279404549349396),(1328,423388948413464596),(1329,102767107283366575902031892),(1331,7969898751339095335045),(1333,1121523865060425782),(1335,7516717110),(1339,139654889455711),(1340,136904701681880),(1342,864790092622331959),(1344,210562785673238),(1346,16912425001),(1350,8449514117048363720852),(1351,124807187701924),(1354,124806717800596),(1356,10604437637),(1357,210562785525782),(1360,136347495243801),(1361,188022797180950),(1365,1040457421158686884),(1366,136347495342121),(1367,16912728087),(1368,138553767559237),(1369,815249949449183366),(1371,210015244607582),(1375,1603340298196131908),(1376,1540282755513245715),(1377,59848285179034901876375687),(1379,12617949347),(1380,125731864331660682236395552),(1381,1144046262788169902),(1384,1843368),(1386,1139546507558756505),(1387,846776247694631065),(1388,7969898762884168753285),(1389,6235715653377287422097),(1390,7969898751338826858641),(1392,3579091739248066560022),(1394,1878054376833458205),(1395,3579091737045083799572),(1396,126457663250583),(1398,1080990362527146057),(1399,123153423269953),(1400,74961665678112093797253265),(1401,1860043277463175241),(1402,3579091737047499776020),(1407,14093884491596093440062),(1408,115457101755155197662339103),(1411,6235715655576511996049),(1415,9335097462319832539309),(1417,1720444884026662974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec3e381790f9d 0x9c00a832901aa 0x9e0f687df0e72 0xb2419482e51165) (w 0x7b444d873f0572 0x2a3400a838681f7 0x3cc3f5415783ae 0x1baa0afc2e50e4e)) (q (w 0x5742358089010e 0x1cc408286a71306 0x135c4cf8ae10e76 0x69c1bf88ab0f46) (w 0xb2418682e50976 0x54c07e80bf0572 0x1c02043c0d502be 0x19543fd87ed029a))) (q (q (w 0xca412340898976 0x416449872701fb 0x1fec3cb814d0eb9 0x1c1a0aec19d034a) (w 0x2b8426b88c301fa 0x224082810702ba 0x9c07d8157010e 0x1bc03d80810ca6)) (q (w 0x7b406880250c7e 0xefc2c4801f0a1a 0x2e00e800d0016 0x120c3e786530fb9) (w 0x3400e800b0912 0x3626c81928017 0x194c00ec00b111d 0x21e000800b111a)))) (q (q (q (w 0xd0c51583ab0205 0x19544458879088a 0x1bec3c88a0f0ca2 0x1c8433c867f1306) (w 0x84c23d87250e3a 0x223400e887706fe 0x135c43f88830002 0x22600580871102)) (q (w 0x2b6c4f981a90f41 0xfea00dc0d50036 0x8ac11481e30bda 0x1c3c4aa8079131e) (w 0x14fc264801b14ae 0x44408581011426 0x98c044810f1012 0x135c43f8445096a))) (q (q (w 0x21c44084b90686 0xdfc005888310ee 0x8dc37a84388037 0x22400d826e8113) (w 0x194432a888b10f2 0x2204000888d003a 0x21fc44187c3010e 0x224200dc00b1426)) (q (w 0x223400e801b0c7e 0x4da00dc00b0002 0x11ec1d281010876 0x2bfc3c689ed1292) (w 0x222c43c84d70686 0x194444286551122 0x20c25085710c7e 0x4446801b0b12))))) (q (q (q (q (w 0x21c440801d10ee 0x222a00dc00b0f86 0x16cc4e140d18ca2 0x1dc425c84b5045a) (w 0x1d9c39783c907e6 0x2234390894b0df6 0x224222850d0002 0xa443d040fb90fe)) (q (w 0xd0c2068493036a 0x118c43c8431086a 0x202410485b30caa 0x4040878a59045a) (w 0x252423d83a50ee2 0x3442e8887f10ee 0x224426b8001111a 0x22143b9852a81fb))) (q (q (w 0x642d989a4820b 0x17b40828193845a 0x1d9c3c8838f050e 0x1c8433c80fb0ea2) (w 0xdfc44884d701fa 0x223406884450ba2 0x202207dc87f0002 0x43c3f48139035a)) (q (w 0x1cdc23d899f0202 0x2bfc3c6879113da 0x195444588790686 0x12842b88651110a) (w 0x224407d84d70106 0x22343e1801b0c7e 0x220400e88770002 0x28da00dc00b010e)))) (q (q (q (w 0x223400e80878caa 0x6e005801b0002 0x2c00d848312c9 0xe84294400b8002) (w 0x1dc03581d88037 0x1b242bd80250122 0x1424048401d83da 0x2944547805880ef)) (q (w 0x3ee17287dc8123 0x1f6207ec2e50fa1 0xb943e6410585ca 0x7660008938833b) (w 0x2a089c2830225 0x45c37741e38296 0xf7c21283bc83ff 0xeb41b3422b87b6))) (q (q (w 0x15c382422f89be 0x7bc1cf85248473 0x1e7c382423f8b02 0xe7c2fb8520848b) (w 0x45c0ac424783de 0x22644a987ea82b3 0x99e13489aa84b3 0x2a134c0e902f1)) (q (w 0x253423d427185b6 0x19c429f86db0872 0x12e406e80eb0376 0xe942258a4e81bb) (w 0x6f44dc84d90f6e 0x188454c881b031a 0x12842c4810112a6 0x3d411c40eb8106)))))) (q (q (q (q (q (w 0x162407580cb0876 0xfa2075c0830942 0x9ac108427f835a 0x5a2141c2270446) (w 0x47a0c0c1890302 0x74208fc29d06ee 0x51c0b541898a12 0x24e20b5c29d06ee)) (q (w 0x78c0e8c00112ba 0xa2606a87bc850f 0x6260f781890505 0x6340da892d0251) (w 0x128404181391326 0x230214bc8b10507 0x16e4379429b83c6 0x6262bf8188853f))) (q (q (w 0x21841e480411065 0x260c55889130112 0xefc39086fb0e3a 0x6243824089888a) (w 0x62608b8115031e 0xc042d9822d123d 0x62440d834f12ea 0x1e4449a800b0112)) (q (w 0x2bfa159c8a90cf2 0x62448f881b069e 0x23d425080eb14f2 0xecc40088a90566) (w 0x1c7433c89830f22 0xdfc005810108f6 0x76414d865f126a 0x78c4bf84d70fba)))) (q (q (q (w 0xd72075c2870002 0xea44a081898bda 0xace2da84d70ed2 0x1d42d286190cdd) (w 0x136c2ee86310482 0x8b41f985b30972 0x1d9c39787910a1a 0x1c844a586790112)) (q (w 0xacc48f844509ae 0x13dc02f81aa80eb 0x260c37d873110c2 0x6ec264846f0e2a) (w 0x12d429f89250d62 0x11141bf84bb0972 0x14234405f874e 0x17c27787311306))) (q (q (w 0x514085810f074e 0xacc03a847b08ee 0xac426b837f088a 0x206c4ab8800800b) (w 0x20c1328359037e 0x22a400288f50942 0x24d43ee84d701d6 0x78c005800112fe)) (q (w 0x76414d865f050e 0x69422584f8800b 0x2c336800480eb 0x1424181d0800b) (w 0x684094400583c6 0x5e30280168113 0x3ae1d783ad0d09 0x4a632d82db117d))))) (q (q (q (q (w 0x448180050016 0x1c7457287fe828b 0x4041508aa30f3e 0x35451c88608357) (w 0x6ac1ac87bd00ba 0x7462758001036e 0x9343c885ed0c69 0xd3c551871d0cf2)) (q (w 0x24cc0e88819021e 0x135c16d88bf0cb2 0x7661c980010fb6 0x7640f1c2db12fd) (w 0x229c0a284eb0946 0x447980050016 0x40948004828b 0x39400541298016))) (q (q (w 0x1a62120c00103b3 0x148431385ab0432 0x7441ac838f0a3a 0x24cc42781b70356) (w 0xf320e8c0010cb2 0xfcc08183ab007e 0x1bec397879105b2 0x1c844a586790cfe)) (q (w 0x43c1a78aa30e4a 0x14242b681d11032 0x24cc22282b3123a 0x135c12088bf0cb2) (w 0x84c09489030946 0xac447987db11b6 0x140a28911114e 0x229c0f1800b0002)))) (q (q (q (w 0x22fa01fc0010016 0x51632d812981ca 0x746002800b0002 0x112c3da82a500d1) (w 0x60425984ef086e 0x213c150811501ea 0x15dc46b4069837e 0x24742f681fb07f6)) (q (w 0x22bc16c85b90b76 0x25d41a58aff0c6a 0xcbc0348819069e 0x1cbc3c883b30ffe) (w 0x19e433f89830e8a 0x11ec392871d1296 0x446d80050202 0x2c15884d70106))) (q (q (w 0x1b140f083fa8303 0x1d4436186190156 0x12e425a87450be6 0x2984117871d0e42) (w 0x141415884d708f6 0xb540e540ab8b6a 0x178a0f0c0ab09ae 0x1d2c3da87630896)) (q (w 0xdf43bc8281054a 0x2ac0f0833b05ae 0x2374008891d0b6a 0xaf419783e901de) (w 0x446d80050016 0x2ae06a81810a1a 0x1a6412982b5044d 0xa9405e879b0b2a))))))) (q (q (q (q (q (q (w 0x13bc0d084370f6a 0x260c3a5873109e6 0x1ffc1d984bb0e1e 0x2c0db87bd0156) (w 0x135c041884f000a 0x78600089030302 0x1ffc0df80ab0f79 0x6040f0881912ae)) (q (w 0x22fc32c8933114e 0x74448184d70482 0x2ae002800b0002 0x6061d2838f12f1) (w 0xe241ba80c70d5d 0x1b0429d822500ae 0x16cc0fd891d0c2a 0x25d416c8aff0c6a))) (q (q (w 0x229c54c82b1069e 0xcbc49980691032 0xecc3ff81290cb2 0x19fc4c1872f0f22) (w 0x1c9438e894b0cf2 0x20c427810108f6 0x51448184d70b02 0xfa42ed40c78002)) (q (w 0x5aa0e8c1bf0f7a 0x13a41f384c30126 0x47c0a389990866 0x265414e82a506ea) (w 0x24e0df83e9065e 0x19e433f87910205 0xd3c23d8a610e4a 0x3540498819021e)))) (q (q (q (w 0x6fc0e887bd0076 0x18ac42788db0426 0x1964499890309ae 0x1e6c2ca8994823f) (w 0x68421b87b5054a 0x1cc40db84f309de 0x12ec4ab89831032 0x229c08f87ff0766)) (q (w 0x240c26b80c70252 0x2ac4888581028a 0x442780050016 0x7644bf40ab8106) (w 0x1f6c01f80010156 0x135c481403f8002 0x2ae45f897f0cb6 0x2c063c2df114d))) (q (q (w 0x229a01fc001007e 0xeec2a04129820e 0x206408788a6828b 0xf3c02083c8828f) (w 0x6ec29f404181ba 0x5ae15f802281bb 0x1ef413f80110bb5 0x7861a38afe83b3)) (q (w 0x22bc277844300f1 0x8662c0824683c7 0x2c4ae82db1135 0x8be002803f0ca6) (w 0x135c120c63f1155 0xb6c1178005007e 0xfc00584d712da 0x6a4506424d845e))))) (q (q (q (q (w 0xfcc259808a850f 0x6d456d825902b2 0x1f143f5880b00fa 0x229414387a31052) (w 0xfc32882bf0046 0x3a406a822f000a 0x11ec4a5872f0016 0x119c020429b849a)) (q (w 0x1884458844507e6 0x22f43f6899d0083 0x1bec397829b0f8e 0x195423d87211296) (w 0x8bc002803f0ca2 0x3a406a837f049a 0x2b6c3d1429b8016 0xa1c08080d51016))) (q (q (w 0x12423b894b0e5e 0x22940b580e307ea 0x1401f8651057a 0xa6c005824d045e) (w 0x1401f86551126 0xad632888a48537 0x99a161c005007e 0xc4c0bd8637087a)) (q (w 0x8c1a3882b0696 0x7543e9417b8332 0x99e3e684a50566 0x20a40ac80f50115) (w 0x64c44f408b80fa 0x226450a82b3088a 0x1e8c1cd808b04ca 0x5ec3e287eb1016)))) (q (q (q (w 0x1401f82c3050e 0x12e425d84b306fe 0x1ab41178a61096a 0x1cbc39087670e4a) (w 0xe3c33c87911296 0x11ec38e898308de 0x224c14d800b049a 0x22e002803f0caa)) (q (w 0x1b1c1cc87570225 0x13dc463843d0992 0x1c3c397876308de 0xc4c18784b900f2) (w 0x43408484f511c2 0x2c0cc8023068e 0xa1a011c24d045e 0x1e6225829101da))) (q (q (w 0x2fc27a80490131 0x6a40d989f313ee 0x5fc3d1805d0e4e 0x9fc1268adb0262) (w 0x6b41328899088a 0x202c00582690fd6 0x8bc01f81010046 0x29641db88628213)) (q (w 0x88c12581f9045a 0x4bc393820b044a 0x74c2ba810901de 0x99444c82b3113e) (w 0x1fac40581ad04fe 0x9a445280230f8a 0x194431f800b057a 0xdfc1178005007e)))))) (q (q (q (q (q (w 0x224c04581010536 0x8e002803f0caa 0x22aa045c0dd08d1 0xfc002863f0046) (w 0xdfc06a80408047 0x22f44ce87210df6 0x260c1d987ed0ca2 0x8bc4a5872f0e3a)) (q (w 0x93423d82db0f8e 0x1432a800b0046 0x2aac45b4041807e 0x22c453182b303de) (w 0x1c0206ec0f50c42 0x5f2084c115022e 0xc02286a30286 0x16e416c81030a7e))) (q (q (w 0x12d44ba834f0696 0xacc0c988b68007 0x9944588a63088a 0x374001880d0212) (w 0x104530846f071e 0x1f1c45e87ed133a 0x1cbc3c882db0766 0x19fc35689830ece)) (q (w 0x1c74390894b0cf2 0x1954109847b0e4a 0x8bc002803f0ca2 0x8c158837f049a) (w 0x9c401140418016 0x20bc367872e808b 0x6cc29f83f302c6 0x112c09888b100ba)))) (q (q (q (w 0x1fb43d2897712a6 0x35407481bb15b6 0x2c158837f045e 0x22f43e381110202) (w 0x43c022880d0ca2 0x1432a80230082 0x17c1f940dd807e 0x260c4a5873108ee)) (q (w 0x1d8c2ee405f8e1e 0x2642d9859d046e 0xe3c25a822d0032 0x17c237846d14c6) (w 0xefc22282b3116e 0x203406e829706fe 0x42c02287c7117a 0x104080810f0222))) (q (q (w 0xfc32886550016 0x8c126822f000a 0xfc00580230996 0x10600582f10047) (w 0xfc02080d70009 0x16005802305be 0xea43ad818908ed 0x2a044ba40238b6a)) (q (w 0x22020c4d7021e 0x10d4206404585ba 0x296202fc5cb0862 0x9dc13d827d13d6) (w 0x12414f409988c6 0x37610284ee81af 0x2272081c26d08d9 0x2172086c8990afa))))) (q (q (q (q (w 0x2814075411392e6 0x16d426b8ac11406 0x17e02f809881d7 0x118c1dd827714b1) (w 0x3a425d81028133 0x19540898878822b 0x1d9c26d4113800a 0x50e3d287350516)) (q (w 0x6f44f980610f49 0x1fb407b8847031a 0x9bc25984bb0ff6 0x135c42e88b51312) (w 0x28a030c8b1088a 0x17c093810903ea 0x19444498041101a 0x25ac4b686550ca6))) (q (q (w 0x8b42d98a790ad2 0x6d40a1412792b6 0x1040c6880d09ee 0x8b42d98893024e) (w 0x15c4458844500c2 0x195442e8651117a 0x1864b6895b09ae 0x19e43c781df01d5)) (q (w 0x1d4c3a887450042 0x8628286010e9a 0x184c2be88b51126 0x22dc15988b10942) (w 0x22f41bf811300c2 0x195442e87c70ca2 0x1864b6895b000a 0x4e409a806d1111)))) (q (q (q (w 0x2832075cad90212 0x1e94145844b01da 0x21e4075818d036a 0x104458880d05ba) (w 0x22dc44982b30b6a 0x135c03086050c1e 0x25b445e87c710ba 0x14328865512b6)) (q (w 0x18632a8005149a 0x12cc312881f08d1 0x245c159892281d7 0x44e1c9851881db) (w 0x195445c41279216 0x15c4458406180c2 0x22f4030885d0aca 0xfb415641438ca2))) (q (q (w 0x89c12b8429086a 0x42408b81ef0132 0x20344bb805f0256 0x1fb431584eb0082) (w 0x224c11685b30a12 0x156445a850903d2 0x21a40ea88b1022a 0x22f403085430286)) (q (w 0x21a445840998ca2 0x22dc2a8854f10ba 0x18432888bd0132 0x58204cc6550f8e) (w 0x22dc0f6850900b2 0x15642a7885d116a 0x22f425088b10aca 0x20b42a186510c26)))))))) (q (q (q (q (q (q (q (w 0x21e404c896c8257 0x195403087c70256 0x26415e80868133 0x734040879a810f) (w 0x63451e84370f4a 0x2b84277807501aa 0x20b428680e114c2 0x252c3978651117a)) (q (w 0x9203ac4d708f6 0x25645a809507a6 0x1d4070800d1019 0x293408380950a1a) (w 0x22dc03085431126 0x184c08e84eb094a 0x21e404c80610a86 0x2a3a006c655010e))) (q (q (w 0xf4c29085250c4e 0x22d40f680250c26 0x153c2a2885d1162 0x194445e800d0aa2) (w 0x1842a1808710f2 0x364ad896d0caa 0x151403ac6511179 0x1d62a88074810f)) (q (w 0x22c4328854f1179 0x20340848282812b 0x21e445e85b50082 0xf4123865112b6) (w 0x22d403a885d012a 0x1842a187c7010e 0x22dc30188c3105a 0x3432a88930c0a)))) (q (q (q (w 0x1954174889280eb 0x21c030409980ea 0x19540068605116e 0x3540ae8122810f) (w 0xb3402e808100de 0xb7c43c81ed004a 0x135c23d87250d3a 0x25432982471166)) (q (w 0x26442e8087116a 0x22dc4498075020e 0x180c30286551186 0x1842a1800d0bf2) (w 0xbc312816c801b 0x21c2030c5210a3a 0x21e01f8075955a 0x4d204ac00d0002))) (q (q (w 0x26606a872f0916 0xe5c21e85bb1355 0x13bc1a588af0c6e 0x260c397879108d2) (w 0x38638e894b0cf2 0x6dc3ff89571031 0x3d40304109837e 0x1cc40f14061873e)) (q (w 0x11a4387898312aa 0x178c06080d681eb 0x11b41cc8a0308f6 0x260c2d6894b0ece) (w 0x13bc398872f0e6a 0x12ec48687fe8183 0x112c06040d78966 0x4140887d0183))))) (q (q (q (q (w 0xa8403681308247 0x3dc0a681f111ba 0x1fc05388308257 0x1cbc3da82cf09de) (w 0x29844a581a101aa 0x3020a1c47b15c2 0x1e1c4f840c1851e 0x132406a867308da)) (q (w 0x404088810b15e2 0x1ffc1cb83990286 0x229c11e812b01ea 0x143406b884f0d32) (w 0x3d61be833b1206 0x9e43ff80a70161 0x2064453836913ce 0xca4118837d01ea))) (q (q (w 0xfc481850d01ae 0x1ed40e1807f0002 0x8c406b81230182 0x240c01f88710a1a) (w 0x29e194800111e6 0xed4036820d1585 0xadc46e823b0542 0x173c0a6812b00c2)) (q (w 0x15ac2848329109e 0xaac135853a8183 0x147c2f181f30b66 0x1cd41d2859d0ece) (w 0x68427786d7144e 0xa0428480a90896 0x109c1f2898c8153 0x237404d818b09d2)))) (q (q (q (w 0x210416580cd0542 0x187c15b830b029e 0x1ed443e807f0546 0x191406087ff0152) (w 0x196c48186591266 0x26e1ba856b0652 0x21f4087819715c1 0x2a62e782b7114e)) (q (w 0x1ffc066c9e7114d 0x240c04d88190152 0xd4c4a7409b8cb6 0x1c942e7867f055e) (w 0x279c23d85b30ffe 0x229c40c810f0082 0x3d6427833b06aa 0x26e194809b06f9))) (q (q (w 0x6340db814715c1 0x196c48180f50136 0x14242b58b0f0002 0xed4106853c8137) (w 0x17e415b88dd0476 0x173c0df814d00c2 0x2c3c04d84bb0ffe 0x29c48885090ad6)) (q (w 0x23cc04a888d0652 0x213c3ed803f06fe 0x2ac322897f123a 0x196c48186591266) (w 0x40a04dc001001a 0x9ba04cc3f30132 0x2372053c50d01ae 0x2c40a6804b03ea)))))) (q (q (q (q (q (w 0x26425d87ff01ee 0x332025c3290002 0x6dc3ff88190976 0x244402580cd837e) (w 0x128c04a888d014e 0x24cc481809b077e 0x196432d897f0156 0x34000803f0fb6)) (q (w 0x175c50286e88097 0x25627784430eaa 0x76408089d700d1 0x1cc404a406989d6) (w 0x12404ac94b12aa 0x83c530870f1306 0x26e26b80e90766 0x174c2ec80850491))) (q (q (w 0x3840b282c1057e 0x3bc067834f0082 0x424034811b1032 0x11ec33c8a61114e) (w 0x4427581d10202 0x156c43882bd0a1a 0x26c3ff832f09ae 0x1f82042c8f3123a)) (q (w 0x744034811b01de 0x12cc25d87ff065e 0x135c08484eb010a 0x23cc2ad88710022) (w 0x24cc48e82bd0a1a 0x3403a40118cb2 0x175c00184ee80d3 0x19fc356872f0f22)))) (q (q (q (w 0x1c944a586790082 0x404150847b1032 0x150c0a9811f00c2 0x196449984d709d6) (w 0x26a030c0830426 0x18403440758976 0x42447988a70562 0x44488850909ae)) (q (w 0x1ffc197891d0fb6 0x12c32c893300ea 0x240a008c00d06fe 0x4404b406195a2) (w 0x112c5644011801a 0x25fa034c4d91306 0x1ac0e840118022 0xac400140858272))) (q (q (w 0x19fc3568791114e 0x11ec40c87250cf2 0x26404281010356 0x159408a88710ffe) (w 0x24cc48184a30212 0xdfc32c865b0156 0x25fc1df800d0fb6 0x2062001c04b0022)) (q (w 0x196c48180c10152 0x35457887b48023 0x240c5708a610342 0xae403688dc810b) (w 0xb3c165813103ea 0x1c3c4c1809480db 0x1b406a867308da 0x240c47980850222))))) (q (q (q (q (w 0xe7c0fa8520810b 0x20641508084812b 0x142404a890313ce 0x150c47988d5123a) (w 0xdf400887ff114e 0x196c481832901ea 0x235448e8509161e 0x150c47986591266)) (q (w 0xed402a853c8023 0x5342fc806d11ba 0x12ec3ff85cf01ee 0x196c48183290022) (w 0x235448e8509012a 0x150c47986591266 0x2160fb88dc8023 0x229a04bc0f901e2))) (q (q (w 0x1ef40808099827e 0x21c401e8911012e 0x2ac48180cd0022 0x196432d897f0c8a) (w 0x12c2a1837f11e6 0xc446891d109e 0x162008c00d0fb6 0x24442848a5103da)) (q (w 0x150c2b2855910e2 0x19644994059877e 0x2234194801100b2 0x12c006891d0006) (w 0x4608082888007 0x89204dc2e11131 0x227a053c9cb0d5e 0x13644ab40a985c2)))) (q (q (q (w 0x20d404189ca8183 0x35e2e48538819b 0x1da070c9e710ed 0xdc110407783da) (w 0x1b7c0f681e90d5e 0x3343df40f58a12 0x2a605488848207 0x196443782eb14dd)) (q (w 0xc02580090ac6 0x42e17087c28213 0x4561cf81ef1555 0x3d4001810b0f89) (w 0x40c32c80031382 0x42e02585430212 0x29ba08dc2e10f05 0x45c049412385c2))) (q (q (w 0x40436c8ae08127 0xf6402d81970a36 0x118c21a85f50f46 0xa9414a880b1596) (w 0x1704049853b0a7a 0x196406183b50416 0x20c28486450cb6 0x18944c185e880b7)) (q (w 0x1e9c0b4871d0966 0x3bc3de8101019e 0x45402d87268187 0x142432d84d70186) (w 0x1d43f5805b837e 0x150c32d82e11136 0x3408d81230136 0x16cc020409b8cb2))))))) (q (q (q (q (q (q (w 0x82c049853b1012 0x16c0618741076a 0x14240418645037e 0x45432d888109ae) (w 0x2b8400888e08127 0x265415287a10342 0x4644084bb036e 0x12ec00880e11011)) (q (w 0x20c26b80930fd2 0x26c43f87811102 0x196c32c8543001a 0x1bc2008c6451402) (w 0x7dc07887090aae 0x1e142a188410596 0x26e01b80a68127 0x20c2308093056e))) (q (q (w 0x42c00880f50f0a 0x191432c800306fe 0x12c2a181090206 0x24241c280a88023) (w 0x1f4c47587cb0106 0x1f0a049c5430206 0x1f7c3e787b900ea 0x1fc2054c37f0fb2)) (q (w 0x239c47b887f00ea 0x894054808311e2 0xc741978329006e 0x24c008832d06ee) (w 0x12c2a1837f0212 0x191432d86590006 0x1d6091888a8023 0x21bc32c884b01ea)))) (q (q (q (w 0x159c2b08aed0f0a 0xc32c8011077e 0x1fe2001c04b0a86 0x221c1d982b100b6) (w 0x1e2c07a89830be6 0x135c55b886b1216 0x23f449785630aae 0x196432d86451246)) (q (w 0x1f542c88593108a 0x249c0008543122e 0x4600188ed001a 0x248a025c0830135) (w 0x21ac2b1805b8cb2 0x44196831d0096 0x150c48b87d511da 0x3400189270002))) (q (q (w 0x442b0805a8023 0x3400189270002 0x4649380868007 0x12e3a589551231) (w 0x12ec025870f08d9 0x1b406a80f70ffe 0x6dc101847b0202 0x10401088191222)) (q (w 0xfc43885b503fa 0x4444688a7124e 0x24cc47987db06fe 0x4632d89030cb2) (w 0x1ffc2ce84b30d75 0x1cbc1d985e109de 0x1c844a589830ece 0x1ffa010c84f0e3a))))) (q (q (q (q (w 0x11ec080811f0112 0xa743da844b0042 0x265414082a5052a 0x213c49380411032) (w 0x196c48186591266 0x20c01e888d114e 0x15442a288711222 0x24cc2da80110a86)) (q (w 0x23cc32c897f0156 0xc00687db109e 0x243c01e80748023 0x23c443787d91096) (w 0x15542a685470cb2 0x4600180110002 0x1ed4277807f0171 0x23844c181a10e62))) (q (q (w 0x255c25d83b31032 0x2ac1bb83791206 0x22342ca80e90cb6 0x1f6c42788f30ffe) (w 0x44194832f001a 0x153432c80748043 0x4419480210002 0x153c15940118006)) (q (w 0x196c4bf89331206 0x44001800d0cb2 0x842a980008043 0x31c001c0030022) (w 0x3455080028023 0x12e063888c8043 0x223407a80991221 0x21c42bb8129018e)))) (q (q (q (w 0x213c46d89270006 0x23cc48e8021001a 0x324025405b801a 0x21c401f85451222) (w 0xc32c89330042 0x16c00688f3124e 0x46008888c8043 0x8600680210652)) (q (w 0x1e0a025c2f706a1 0x16e2a1894501ea 0x12e010804b0005 0x2422036c2ed14dd) (w 0x16a03ac90f0a9a 0xbfc176885b158e 0x8400080030096 0x8602583290cb2))) (q (q (w 0x1b2008c00d0021 0xc00880010ac2 0x7b404840118042 0x1642a7891c8097) (w 0x24cc5508871007e 0xc00689270cb2 0xe00883290042 0x19643c2804b10dd)) (q (w 0x42b385610a86 0xefc00883290006 0x29f445f40038042 0xc449800d0006) (w 0x8ec01b80d68023 0xf441c640218c0e 0x20b401e87c6806f 0x22c402cc37310ba)))))) (q (q (q (q (q (w 0x16e2ab8561116a 0x3400182eb117d 0x1c02036c0031126 0x60c07c80f103ba) (w 0x20b43e38083071a 0x1bc0a0408790ba 0x150c1b980868113 0x445a8547116e)) (q (w 0xdc2f54087917e 0xccc2e282990d96 0x21c34383210c4e 0x20b445a8547116e) (w 0x3445f80010a86 0x22c4036885d0022 0x22fc45880590006 0xc0368011001a))) (q (q (w 0x22d403b88b6806f 0x401b855d0aa6 0x2174008800d117e 0x22f201bc00300da) (w 0x44036803700b6 0x3400188bf0002 0xa006c2e30007 0xb8c43b401185de)) (q (w 0x4600480030022 0x8b201bc1bd15b9 0x16e0ac805980be 0x16cc2da822d113d) (w 0x1dac1b689fe80bf 0x1b622284db0926 0x1de06984af0715 0x294050827d0289)))) (q (q (q (w 0xc60188406810f 0x232048c3830de5 0x194c029408d8382 0x24e0eb81cc80a7) (w 0x1ba204ccac70305 0x120c0bc409b8706 0x2962c6863a8143 0x8a043c275010d)) (q (w 0x6bc05b40238a9e 0x2ae1c189f08153 0x23205bc3350299 0x6c40c3408d898e) (w 0x30e24184f48173 0x2aa032c0650151 0x15d40b040a9956e 0xc17188aa8157))) (q (q (w 0xa063c0090c7e 0xbe400140c985ca 0x34e1398002819f 0xc06bc2f90f89) (w 0x1fc2070c009001a 0x15c406b40f58142 0x1e8a06bc8990006 0x22942da8079006e)) (q (w 0x2843f580f70ca2 0x128426b80030a96 0x2b5457a87ea806f 0x128401b810d0c26) (w 0xc26b80cf0f8a 0x2bc06b889f1132 0x23ec05087f6806f 0x35e05087fc815f))))) (q (q (q (q (w 0x4400182e3006d 0x240201bc009018e 0x12cc137410384be 0x16a084c89d108e) (w 0x3dc058810903ea 0x227c1b58335115a 0x229444d84d70046 0x8e40580030c56)) (q (w 0x44a02dc103121d 0x16ec2f68617014a 0x1c3c4aa86370c6a 0xefc50a40a594ba) (w 0x76c058805a8207 0x17b430c89bd014a 0x255423b8635074e 0xdac52e870f1296))) (q (q (w 0x296081889d0006 0x4f2081c4d71135 0x19441df836b0046 0xc1a38ad105c6) (w 0xb8c06787c5113a 0x1f1408180a50006 0x19442af80cf06fe 0x29600182e315a2)) (q (w 0xa3444d805f00d9 0x194408188a50aca 0x29400182e315a2 0x4406380370012) (w 0x2964768004806f 0x18fc47b88690fbd 0x162405240c78c0a 0xb6c44840a58a86)))) (q (q (q (w 0x33e00182410c7e 0x40e43b82f10005 0xe943c689ed1291 0x6b40ac81388213) (w 0x280c1b1812c8217 0x260c4f6873708de 0x2c043c5878d0f22 0x227410c810b1016)) (q (w 0x194444f88a50a8a 0x15c443484a10106 0x22643e287eb000a 0x40c00182691142) (w 0xdc329889b10ee 0xb6c0014103819e 0x14cc132410b8206 0x11ec4cf82870202))) (q (q (w 0x1e343c889ed0e6e 0x222c3b986370082 0x25942b8865109ae 0x32408587c310fe) (w 0xc06781030686 0x940fb4103806e 0x2dc4a3872700de 0x2843f5410b866a)) (q (w 0x1944001863f0216 0x1ec0af8156821b 0x227425d802500de 0x227c005854511c2) (w 0xaf415a810d1142 0x226c00181a709ae 0x29432982411132 0x44e2a2800a821b))))))))) (q (q (q (q (q (q (q (q (w 0x74c44e88a1114a 0x194406684a1007a 0x43444c82bd0f8a 0x33601b8103014a) (w 0x28ba086c00305ca 0x194401e89370a8a 0x43406387df1242 0x215c49788f70016)) (q (w 0xdc081863f057a 0x21a456a80d6818f 0x9a06bc6510fb2 0xa013c06f00f6) (w 0x8043e940d781ae 0x1f4400585450142 0x4362e882bd0faa 0x2bc4dc810915fd))) (q (q (w 0x20c0218ad503d6 0x4342b888690942 0x2be26b84eb0c7e 0x2bc0128083004d) (w 0x13ac052863f01ae 0x151447840278006 0x2b5410d865111d6 0x2c07a88e90162)) (q (w 0x11a057c2bd11da 0x1f3405780250d92 0x9e00180a5004e 0xf4023c54511f1) (w 0x1f3c47d89010016 0x194c47388fd1072 0x9c4b181d50ca2 0x33406383430192)))) (q (q (q (w 0xdc0018103057a 0x16342c88126804f 0x2afc00240af800a 0x24dc2ac8004818f) (w 0x194c25240c9925e 0x35e2a788a4819b 0x33407ac65114d6 0x228408e83bf000a)) (q (w 0x150c2bf80ae8207 0x2bc1728102815f 0x156415a41038006 0x14cc02c880a8213) (w 0x2a8c143812d0202 0x1c3c4c1894b0e62 0x111426b862b06d6 0x18da086c8a51136))) (q (q (w 0x1e442f084f706de 0x252c33c87670e5e 0x644a4859d0e42 0x434237838f0786) (w 0x17c26b8445113e 0x229444d82690a9e 0x129444e865110ee 0xc05780f5077e)) (q (w 0x127c3e240198212 0x40c05780f50032 0x6445080048033 0x45616d80d08033) (w 0x31c00180190ab2 0xe4c52e87150e8e 0x1f4c2a787d8822f 0xefc25281d50ca2))))) (q (q (q (q (w 0x47e16d8882823b 0x45600181150031 0x162091c21f0de1 0xa1c4cf81010a66) (w 0x1e444f687371546 0x10431b88090f1a 0x221402cc22d0b66 0xdac26b811f05b6)) (q (w 0x47e2e883430c56 0x153c08f82db1101 0x64081811d022a 0x9c06781170006) (w 0x1e2c55b4103806e 0x221c47e88c509ae 0x40c00285930b22 0xdc01380cf0032))) (q (q (w 0x194406440198ca6 0x184c09780cc8193 0x940f681510146 0x32606489148147) (w 0x76c05886510ff9 0xec4114825d0a2a 0x13bc25c86bf0eb2 0x18dc1d383c50bda)) (q (w 0x280c4578ab7131e 0x25541c984d70142 0x260c39887150e8e 0xc1a185590a92) (w 0x2974387894b06fe 0x3343288900819b 0x4242ac82e5023a 0x18fc1df80a30192)))) (q (q (q (w 0x1d1c0638003015e 0x31e1c98a5d0e2a 0x3e4078812f0245 0x18140ea80c50156) (w 0x233441e890b1212 0x3142a78166818b 0x1444e82e5023a 0x28c06388f91216)) (q (w 0x194c00180af077e 0x6601b80270032 0x226a013c4e103c1 0x2574241803785c6) (w 0x2b44057c48310ca 0x194c3e740c78032 0x33e2418489019b 0x40e44d82db12b5))) (q (q (w 0x194c00c848312ca 0x94023800a8213 0x20c47e88fb1202 0x67c15e86530b12) (w 0x11e0ea8651019a 0x122424180c70212 0x6600c8481090a 0xc063c0e51119)) (q (w 0x1172084c019019b 0xa08ac2510302 0x16d404840e581ca 0x25c48e41178b72) (w 0x47e00c88a6823b 0x6408f83810005 0x49e38f88708247 0x4a600c800306d6)))))) (q (q (q (q (q (w 0x4541a284e11031 0x237208ac3bf1276 0x251c0a680990646 0x1ffc07b812b866a) (w 0x20c08a89030142 0xc49981290b0e 0x48c00c893b0212 0x251c0a68084822b)) (q (w 0x4040284085866a 0xd1442c8365005a 0x1ffc050890312c2 0x151448e8097010a) (w 0x1744094803f0a86 0xdac493850d022a 0xc08f83430212 0x48c1df80191276))) (q (q (w 0x244401e8126812f 0xdac4278123012e 0x25e00c80030212 0x252c04f88971031) (w 0x2974050870f0ffe 0xb8c438801d1222 0x25c479811f0212 0x24ec48181230006)) (q (w 0x282c3d841158032 0x14240f68171004a 0x150c2ac89110247 0x24741718871007e) (w 0x240c08a89330602 0x47c1a18109124e 0x25c479893b0006 0x72448e41158032)))) (q (q (q (w 0x24cc2ac854f1222 0x1f6c01f85430cae 0x23cc08a82e515a2 0x64493811f012e) (w 0x240a04bc1090006 0xed44fc41158c86 0x112c46e87b50416 0x26427c80f101f2)) (q (w 0x260c15d87310d0e 0x2474470846d099e 0x1ffc2a281a30976 0x20c01e809f1222) (w 0x45440c87db09d6 0x213c080810f020e 0xc01f88a711e6 0x640848097124e))) (q (q (w 0x237401d809a813f 0x3c407c847d0fc6 0x1a1c04c894b0e62 0xee047870f1306) (w 0x27c04dc6411265 0x27e00c80970252 0x7942ff82b70041 0x8619a80b115ae)) (q (w 0x206426784d50075 0x30c1818ae108da 0x1ffc30d81a30976 0x24442a2891d0042) (w 0xb943ed88f3007a 0x150c04f809b114e 0x4a44938003007e 0x644278109012e))))) (q (q (q (q (w 0x8600c8097022a 0x153c48881231239 0xee1df85430ab2 0x4a401f80210136) (w 0x644938109012e 0x8424180608043 0x6406340618032 0x8424189030072)) (q (w 0x14401640398032 0x229c0878365068e 0xf41a286571032 0x22fc240848511e6) (w 0x12243ed80390cb6 0x213c01084831206 0x14600c893b00c2 0x24cc02885450239))) (q (q (w 0x244424189030cae 0x213c24487db007a 0x150c010848511e6 0x249c03082bd0016) (w 0x240c32180390032 0x6600c80210906 0x38424484830f9d 0xe642889d88043)) (q (w 0x6340de8a4315c1 0x1fc09b813b0202 0x15442da80790f46 0x135c42d889f114a) (w 0x144171800880a3 0x15c425080d501a6 0x2192028c0030ca2 0xc0288037806e)))) (q (q (q (w 0x14605780210032 0x186241848511cd 0x98c4d4407981a6 0x12e40ed8347066e) (w 0x11140588023096a 0x22942af813d04de 0x2264450889d142a 0xc26b836b06fe)) (q (w 0x1944030800d00c2 0xa34036400d8012 0x2264452805f0aca 0xb8c030800309ae) (w 0x3400480610006 0x4401b80790ca2 0x8402880610006 0x120c17d80028013))) (q (q (w 0x244388903001b 0x3443840098c7e 0x171c391400d8012 0x240a008c5090ad2) (w 0x1faa004c00d0012 0x22006c87701d2 0xb943e1400995a2 0xc00c80e305b6)) (q (w 0x1c4c01c4021819e 0x3412c88a5037a 0xc07482db1136 0x634328863f077e) (w 0x20c09b81010c42 0x128400c80d50012 0xd0c12140238042 0x2244445887709ae))))))) (q (q (q (q (q (q (w 0x4040118881110a 0x15c431f8651026e 0x6406a84a10106 0x8e00180090042) (w 0xde00182db0481 0x5a01cc0231131 0x3ac0d6801302fe 0x1424006810d1016)) (q (w 0xc004802101aa 0xdc00c80e90046 0x3644f80390ca2 0x2274006816b1135) (w 0x6400188a50ab2 0x35c01c8651006e 0x2ada006c0390ca2 0x248c26b844500e2))) (q (q (w 0x142c6858f11fa 0x2401c800d0027 0xc16d8651006e 0x5e2e880d0801b) (w 0x156444280591105 0xd0c00b888b0a9e 0x18fc44884d710ee 0x2204443800b10fe)) (q (w 0x240108023001a 0x36329800306d6 0x120c4b286530205 0x44c44e400d801a) (w 0x42c167889f03da 0x229410a88a1066a 0x6406a88990ca2 0x34052863f057a)))) (q (q (q (w 0x151449040178012 0x1c1c0f681f7122a 0x2dc0058947059e 0x4cc4978937066a) (w 0x18fc15e801901aa 0x18da010c009001a 0x1b5c4aa8111022e 0x68c25d872f15c2)) (q (w 0x1ee40738023933e 0x135c1a180bf016e 0x1ce201bc00305ca 0x7ac01b81ed04c2) (w 0x75c17287d30156 0xc31f801901aa 0x96a01bc009001a 0x5cc47d833514a2))) (q (q (w 0x41400c80d5006e 0x294006863f0042 0xc00b86510012 0xe7c03783868043) (w 0x565468015004a 0x151400f82e50fa9 0x414010801501fa 0x3540eb82bd0ca2)) (q (w 0x3400180a50032 0x5c0ce80170012 0x150c07a40178006 0x18fc32888ab0026) (w 0x2400b83bf094a 0x5cc17282668043 0x266c08283350ab2 0x28c30980c901fa))))) (q (q (q (q (w 0xc328801901aa 0x5c1df84a50c7e 0x860108009001a 0x7c06480ed11f9) (w 0x194401085430afe 0xefc252863f03aa 0x2400682bd002e 0x56c57489b8802f)) (q (w 0xf409b804303d6 0x75c25085710106 0x39c06d80228043 0x1814055821b0fe2) (w 0x1944478854511d6 0x135c47488990686 0x23b411a80a30016 0xaf4052802111ce))) (q (q (w 0x6406a800903ae 0x8600b8003001a 0x194400985591149 0xefc05180c9113a) (w 0x24006863f0042 0x8e2a4800a8027 0x246c0588ad50435 0x324328836b00b6)) (q (w 0xc31f83bf0146 0x181410d80aa806f 0x65400f89170ff2 0xaf406280370ab2) (w 0x4c00c80d503ae 0x5c01083bf0146 0x5e004800d0006 0xc044918023121d)))) (q (q (q (w 0x4c1a182bd002e 0xefc05180c90ca2 0x3431f80030042 0x156400540138012) (w 0x4c47e890111f2 0x3415e80a30ca2 0x4e01083bf0012 0x11141d483930b31)) (q (w 0x23f449189171216 0x1614002858d0b22 0x4c2a185750afe 0x4e32980090042) (w 0x12242418485008d 0x2400680130902 0x332009c0e5001b 0xb944534017801a))) (q (q (w 0x86006801f8fb6 0x11a426483970151 0x2b844c189550222 0x12ec398872f0dae) (w 0x39c06d899f0346 0x229c1a1812b0ffe 0x24ec26b80210106 0x35400a89110c82)) (q (w 0xc42788db0032 0x249c004803f0a86 0x5c00688f31206 0x172436082ca8047) (w 0x24c19a80850412 0x18da01bc84f002a 0x255408b88a70686 0x1b5c570872f0092)))))) (q (q (q (q (q (w 0x68c49d84d7133e 0x18c05940398976 0x1a0c21e841d0522 0x19ac04886890f6a) (w 0x404024873b15b6 0x84c57084f30c3a 0x1a1c04c404391b6 0x10c267808f008f)) (q (w 0x186c45389e71032 0x36c0d184bb0072 0x1ffc05680df01ce 0x24442a2891d006e) (w 0x5c0118933002a 0x213c00c80d511e6 0x2401f85430006 0x560068903124e))) (q (q (w 0x4ac05b89470335 0x8743ff4023866a 0x8400e89110046 0x150c001801901aa) (w 0x240c4938009007e 0x34009888d002a 0x5a009c00d02de 0x5400989330076)) (q (w 0x344938009007e 0x24046801e8027 0x5c0098003001a 0x7e32b8012802b) (w 0xb2c373830d06e1 0xd0423e8ab30e4a 0xa4445383a500ae 0x4040f587b51372)))) (q (q (q (w 0x2064016818d038a 0x14d442c8083007a 0xec479834512c6 0x2b406f801f1266) (w 0x13ac00b80150ffe 0xc01f85430026 0x249c004801901aa 0x2ea009c00d109e)) (q (w 0xb2c186839509c2 0x15c14883411566 0x195c4dc8933114e 0xf4016854303d6) (w 0x2064074888d0016 0x4043ff87b5117e 0x7040e281c70372 0x20c29a8859031a))) (q (q (w 0x12143ed890311e6 0x4c24084890906 0x240068927109e 0xa004c01901aa) (w 0x360048487127e 0x24243876f0005 0xe3407b80928027 0x190417388aa802b)) (q (w 0x5e00484870006 0x5200cc2e70525 0xb9c3c487eb0106 0x2bbc00080a10b5e) (w 0xc00b8013001a 0x1e2200ac009090e 0x11c1c6808305ce 0x3400085af03ae))))) (q (q (q (q (w 0x2424380030026 0x400c801501aa 0x5600484870006 0xc00a801d0b5d) (w 0x4c0068009090e 0x1f2c03a40158cae 0xc1738782802f 0x2400a8001090e)) (q (w 0xe8404185ae8033 0x5c450580250056 0x150c24380030a12 0x4c0f680090002) (w 0x23c200ec00d0032 0x1f4a00fc7d90106 0x7c2a688eb0106 0x121c001802505fa))) (q (q (w 0x4c00c800d0a86 0x2400a800115da 0x15344754003803a 0x20c4ef400991e2) (w 0x4e1038318801b 0x2262004caed0011 0x147200ac8a50ac2 0x6622f840107fe)) (q (w 0x24d200ec2a51495 0x95200fc9050cba 0x1c0c04c40218056 0x96323893c8047) (w 0x2842015c00310a5 0x9dc231402d892a 0x1c1201bc53d0a6e 0x19c4e940398006)))) (q (q (q (w 0x27418d801c8077 0xbc0f380b506aa 0xc200ec2a50052 0x115c12a402984a6) (w 0xbe1cf823f07be 0x118c08c804f13b5 0x181431c80370cd2 0xc44740318862)) (q (w 0xfe1528072807b 0x147c29084050041 0x1dc0a4402183de 0x21fc2b0888a8087) (w 0x1260d28a0c808f 0xa9c18d832b0025 0x14ea009c06b000e 0xaa405e404f88c6))) (q (q (w 0x6dc3de40518386 0xbe03d802e80b3 0x16e041849d07b9 0xc9202fc0030fb9) (w 0x151c48940618006 0xc4604063923e 0xbb400188a880cf 0x184033405f80be)) (q (w 0x2b6408d878080c3 0x265c044843b0712 0x20c24e8535002e 0x150c01581c70cc6) (w 0x198c3c2401795a2 0xb8400a4017802e 0x2200ac663008e 0x1c0c33182210412)))))))) (q (q (q (q (w 0x7b436f804b0d5e 0x2b442a1802b002a 0x113c0274009802e 0x29c02d89450466) (w 0xf4026805705c2 0xe144cb80390c9e 0x20c24e8a09005e 0xac00b80090cc6)) (q (w 0x2b4402f8061038e 0x2600085430006 0x5643985631269 0x5e47a85611269) (w 0x14240b881ed039d 0xbe0e3842e8057 0x15c38280350455 0x11e09280cb0876))) (q (q (w 0x12e2758545003d 0x12026c15b0779 0x217c48f804f8a9e 0xa140ea893511ea) (w 0x21cc495849f0cba 0x1f7408388a880bf 0x13a02fcaaf00be 0x13e32e89351256)) (q (w 0x206c53b8a81004d 0x23d433082851182 0x24d449e891f009e 0x127c32e864903aa) (w 0x2a030c05f10e6 0x23d4495854f0cda 0x186030812080cf 0x16c01383a51535)))) (q (q (w 0xa14280881b14ee 0x1f7442f858904ca 0x24d402f895d0912 0x13ac4f0893d0cba) (w 0x18424081d5123e 0xac51b402790e6 0x156448985090042 0x19c002891f0a86)) (q (w 0x7c439892b0922 0x23d4330865d09d6 0x217c027891e803f 0x7c3ee849f03aa) (w 0xfc87311ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,253),(2,92915846938712),(4,1843321),(5,92915846938676),(6,8892235973167320187033),(7,85772108734599),(8,1148554809681158351),(9,4888538616463603294812570570137735),(10,1135039058767978601),(11,1135039060915462249),(12,594281345004146902877802709192),(13,623994323909329235074046558340),(14,3914923527112218375201432844509317),(15,1135044010396155944),(16,76171182117838041390588037),(17,7121258459653295325332),(18,138555177181310),(19,1135044010395746344),(20,108312969576589),(21,70126220964844823924514948),(22,1531290400269246484),(23,9298172411586726518837),(24,2810232856133999714459860993244673422610735201),(27,628947897750361596845895565510),(28,9798992004),(29,8560329678483520364679),(30,1474612),(31,8560158537849054044293),(32,4685968444013456842783),(33,628949711360424898034364817563),(34,11274739765),(35,5111741693820096679309080318369941),(36,106389641527148872540037137),(37,9298280533158934667365),(38,4706088549382000430088857016385668),(40,72845455346594921403482248),(41,9187509996730573037737),(44,614085966452651443794104991892),(49,1135033565236371561),(50,77076695562125935744524423),(52,844309262526116190601418629137),(67,74357461319985226751139983),(69,56494339996463878542870390203616501766),(73,815247201408360596),(74,8560320698774204096645),(80,572010483352313876),(92,58337349278957948676317332),(96,436897545923584029),(108,1135017066924613713),(110,30528956037008634728284233),(125,138548666179639),(144,138555177050264),(165,16911966261),(170,16912678977),(186,9187564012436163166344),(187,138555177181248),(199,1135000025098764425),(229,38387564200851427920691238),(255,1134994527540666500),(257,103670075013913113367658534),(264,126455515504774),(278,1121527164602982497),(283,15237582624165078884425),(284,1135016517638963332),(290,623987068029811007700732100742),(295,76171514145718916993065096),(306,9187383865151929393302),(386,138550545686583),(387,1144046262788087982),(399,851279847053607069),(401,8892375574860163776647),(428,7969862721992052097160),(450,69218419633349396719222920),(454,1085494515534733448),(473,1531277205525930013),(477,113263121064070),(500,6235720159176139391109),(504,12987079838376689074256),(505,12987079847173117673545),(669,1071984270166769830),(696,136904701452441),(736,1040442026653720711),(737,9408924972660920205478),(784,9187383865151929393300),(822,16911867929),(828,3514711),(829,138555176788080),(831,3547447),(839,138551350992951),(868,1031423831812808851),(870,188022796787734),(898,138548264091780),(936,3481959),(974,1135039062794510441),(990,74961665718648338935627924),(1015,1135032463845695593),(1075,1121523316177100897),(1076,1121531560635736217),(1117,76169743042074924440166532),(1136,3579091739248066560020),(1164,945894393560867997995703713830),(1172,16912908409),(1176,623990696688986379089479933980),(1183,11275280449),(1188,188025011970118),(1189,3383639),(1194,3383679),(1198,16710893632),(1205,17114800192),(1215,8456699968),(1217,3416405),(1219,103668968123693699798007840),(1226,38552257027463477718431273704848826504),(1227,972865490711109768),(1244,70126110225834137407783044),(1258,136904701649097),(1268,1843241),(1269,628941247145531512119742349454),(1278,16912424985),(1292,812122821504678280811744927752),(1296,74357498236005667501834374),(1311,1720444882952634419),(1312,12544920962997009711124),(1314,12987052816779058610205),(1320,1031427680908943508),(1331,7969898751339095335045),(1340,136904701681880),(1346,16912425001),(1351,124807187701924),(1354,124806717800596),(1367,16912728087),(1392,3579091739248066560022),(1395,3579091737045083799572),(1401,1860043277463175241),(1411,6235715655576511996049),(1417,1720444884026662974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x13e02982db111d 0x12c310802f0015 0x24ac0278913008e 0x48448f85890936) (w 0x257400f89d51152 0x27a443984eb004e 0x9e5738800803f 0x2600f80091271)) (q (w 0xc1200fc9fd1271 0x21ca017c083070a 0xf62023c939150a 0x14411388f50052) (w 0xfc403e8437078a 0x260c0d087310f6e 0x16406a802d11c2 0x11ec1d28101155e))) (q (q (w 0x42a184831292 0xa9c49c893d09ae 0x1f7433380470cca 0x241440084bb003e) (w 0x7ac01f40298012 0x1ef440d87b703fe 0x3540c681910342 0xecc0168a45111e)) (q (w 0x1c744a589830e5e 0x150c24188010052 0x24e449e84d70002 0x243338047120a) (w 0x24a2014c01f0fba 0x1fba016c8530172 0xb6452881fb001a 0xd3c4478a3f064e)))) (q (q (q (w 0xb440d88a905c2 0x135c00087bd0202 0xa40df80470cca 0x19fc00f87dd0cce) (w 0x24f433c87910e4a 0x3600489051272 0x24e400680f71251 0x36014801f0fba)) (q (w 0x4c557899500c5 0x63c38282250416 0xfa43de80ef01ee 0x6fc006847b0202) (w 0x199402382a70052 0x214c49e84d70cce 0x150c00489050906 0x7c3ee89390002))) (q (q (w 0x22a43478938801b 0x193401780168027 0x3400988a910a6 0x24e4000801f0fba) (w 0x5c326879c802f 0x4c00689390002 0x193449f88c08027 0x40068013002a)) (q (w 0xb8c46040019272 0x4e32f8000801b 0x223a00ac873001a 0xba43ee4017808a) (w 0x24d41718176803f 0xa645488730002 0x29e4016c4a1003d 0x23d4489891f0002))))) (q (q (q (q (w 0xa42b2855b0aa2 0x27aa014c8731152 0x21c13d83bb00ae 0x6a017c307085a) (w 0xdc51083e5000e 0x135c01240078a12 0x6e0008009120a 0x14ec49e85b31625)) (q (w 0x255423b83a50b86 0x2448284831296 0x6e00d80010ade 0x24c2012c2e310e5) (w 0x372022c4b30976 0xb43094047888a 0x120c02388f50ae6 0x24d448f860510e6))) (q (q (w 0x25fc26b8913002a 0x2448280010c16 0xb4022801e805b 0x21cc00489051182) (w 0xb643982e3002e 0x1c40d81b7005d 0x23044bf896b0082 0x182c2418571004a)) (q (w 0x14242b480150c0a 0x4016822d0b66 0x7c0048905123e 0xba4439400790e6) (w 0x7e25088f4802b 0xb606a80f71481 0x80c0e582d308f5 0x197c3258935127a)))) (q (q (q (w 0x120c48982e31182 0x7f40148009120a 0x1160008873000e 0x6dc1ac88bb0269) (w 0x3dc0508800808f 0x12e004890501aa 0x17dc04a80470019 0x21cc250857d0c26)) (q (w 0x5c00080150fba 0x365578101008a 0x4c402e8a190cf5 0xb417188c1036e) (w 0xea457986f50e1e 0x404557800d11ea 0x1c00489050906 0x400a87dd10e6))) (q (q (w 0x246449a400d802e 0x2304305865f12fe 0x443981fd0052 0x19e43c887210ea2) (w 0x120c003800d08f6 0x21cc1718009120a 0x135c012897e800f 0x182c0048905000e)) (q (w 0x1a41d940078002 0x200440d87b70976 0x6340df81b70386 0x3600489050906) (w 0x12003c0071151 0x2414003892b0906 0x22c23740158012 0x99447a82370786)))))) (q (q (q (q (q (w 0x11dc23d81010222 0x1cc439789831296 0x22a44bf84d709ee 0x237c495836b001a) (w 0x182c00489050906 0x2302006c0070002 0x5400680178296 0x265c122400d8fba)) (q (w 0x2004060881a804b 0x241424181bd036a 0xd411c40298012 0xa43108265132e) (w 0x1f425083dd07be 0x112c22287b711ea 0x542a1800d086e 0x1c3ee8009120a))) (q (q (w 0x197c00b400d8002 0x40068935002f 0x25241e284f0801b 0x1c3c4c1894b0e62) (w 0x2522014c4d70906 0x11a41e183c7130e 0xa626b84830052 0x65c46082a50f6d)) (q (w 0x15440d82250332 0x634533802503fe 0xfc3db40258106 0x68c0d080331182) (w 0x265c012880101fe 0x1624250862104ca 0x24d2012c18d0106 0x1cc44bf865f07e6)))) (q (q (q (w 0x68c1d988c11306 0x23d430584830976 0xaf43ee800d004a 0x244828001000e) (w 0x153c01d891e805b 0x2c1c00e80050e0a 0x241424188531256 0x7600382a50012)) (q (w 0x247c48988670081 0x25fc2a785591152 0x2414241892b000a 0x1c000860b0012) (w 0x89c00e881b06d6 0x61200ec007054a 0xdc02181ff086a 0x14240108031005e))) (q (q (w 0x247c4898605045a 0x144b5854f0ab2 0x2448284831256 0x24d447a80070002) (w 0x1f400e402f86d6 0xbc40d81970f6e 0x1c01288f5031a 0x24d400489050002)) (q (w 0x1c1400c8064803b 0x2c1c00885090042 0x206c334891f1226 0x6642a785590f6e) (w 0x7446080050352 0x23d4241892b126a 0x400387dd004a 0xaf400b8009120a))))) (q (q (q (q (w 0xb4400800d0002 0x142a18014800b 0x8401540058cda 0x156448f89130a12) (w 0x24d42a188f50a9e 0x247c2a28912801b 0x214c0418571070a 0x3cc06a80268023)) (q (w 0x170410480390046 0x244c0f58545123e 0xa941c28225044e 0x1cbc02487b70102) (w 0x1f7408386cd1296 0x4c49a800d0022 0x192c49e88a909ae 0x24482848310a6))) (q (q (w 0x2c2a18001007a 0x464958007000a 0x2c006857101f5 0x1c002803d1256) (w 0x22a400888c10002 0xc7c00782108027 0x180c54a8a8f10d2 0x444298669049e)) (q (w 0x88c135800d0012 0x151448981ed044e 0xf449a8013123e 0x1400585430002) (w 0x552007c92b000e 0x2c006800f0106 0xf400888c11256 0x247a006c007000a)))) (q (q (q (w 0x85c2a4872f0036 0xb3448981a909ee 0xae436487b701b2 0x63c03e88f501e2) (w 0xb941a187dd0106 0x2304495800b0906 0x191c49e84d70022 0x14003803d001a)) (q (w 0x22a400489050002 0xb9402587dc801f 0x34323893d1152 0x23040008005007a) (w 0x1344dc40138022 0x244c2a488f50942 0xe340f681eb123e 0x562a1832302ea))) (q (q (w 0x404014801f026d 0x200425d81a315c2 0x1f7400980150126 0x135c00788a905ca) (w 0x23040068647127a 0x1401e800b0022 0x24142418001000e 0x1892b0012)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h91 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3959 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z186,Z4041,Z186,Z186⟩,Z1182,Z2223,Z3341⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u28 Z1415 28),(R u128 Z2481 128),Z3663⟩,⟨Z762,(R u37 (R u1 Z1666 1) 37),Z2689,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u37 Z1974 37),(R u121 Z3144 121)⟩,⟨⟨Z343,(R Z4059 u91 91),Z343,Z343⟩,Z1221,Z2269,Z3447⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,Z1533,(R Z2591 u122 122),Z3721⟩,⟨Z792,(R Z1760 u106 106),Z2766,Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z2022,(R u128 Z3292 128)⟩,⟨⟨(R u1 Z408 1),(R Z4077 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1302 28),Z2358,Z3521⟩,⟨Z622,Z1559,Z2646,Z3774⟩,⟨Z816,Z1819,Z2829,Z3922⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u128 Z3309 128)⟩,⟨⟨(R u42 Z474 42),(R Z4100 u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u28 Z1398 28),(R u43 Z2401 43),Z3614⟩,⟨Z705,Z1599,Z2664,Z3824⟩,⟨Z901,(R u37 Z1875 37),(R Z2883 u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 Z1940 101),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z262,Z4045,Z262,Z262⟩,Z1197,(R u43 (R u42 Z2227 42) 43),Z3399⟩,⟨⟨(R u43 Z525 43),Z4141,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u85 Z1493 85),(R u121 Z2516 121),Z3680⟩,⟨Z774,(R u101 (R u65 Z1698 65) 101),Z2693,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R Z3209 u122 122)⟩,⟨⟨Z353,(R (R Z4063 u62 62) u91 91),Z353,Z353⟩,Z1228,(R u37 Z2284 37),Z3460⟩,⟨⟨Z598,Z4157,Z598,Z598⟩,Z1539,Z2613,Z3742⟩,⟨Z797,(R u43 Z1773 43),Z2796,Z3906⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1102,Z2030,(R u128 Z3296 128)⟩,⟨⟨(R Z429 u41 41),Z4085,(R Z429 u41 41),(R Z429 u41 41)⟩,(R (R Z1336 u92 92) u122 122),Z2375,Z3533⟩,⟨Z648,Z1566,Z2650,Z3782⟩,⟨Z830,Z1839,Z2850,Z3926⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R u21 Z1145 21),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u128 Z3314 128)⟩,⟨⟨(R u42 Z478 42),Z4106,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u28 Z1402 28),(R Z2429 u107 107),Z3620⟩,⟨Z720,(R Z1605 u91 91),Z2675,Z3830⟩,⟨Z922,(R u101 Z1892 101),(R u128 Z2900 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3973,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z988 u91 91),(R u37 Z1959 37),(R u128 Z3095 128)⟩,⟨⟨Z290,Z4049,Z290,Z290⟩,Z1202,(R u43 Z2232 43),Z3420⟩,⟨⟨(R u43 Z532 43),Z4145,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1503,(R Z2563 u58 58),Z3708⟩,⟨Z781,(R u42 Z1723 42),(R u37 (R u21 Z2719 21) 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z377,Z4067,Z377,Z377⟩,(R u57 Z1239 57),Z2325,Z3475⟩,⟨⟨(R Z612 u92 92),Z4161,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1543,(R Z2619 u59 59),Z3759⟩,⟨Z806,Z1788,Z2803,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4013 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1107 85),Z2043,(R u128 Z3301 128)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 Z1343 28),(R u43 Z2383 43),Z3564⟩,⟨(R Z669 u69 69),Z1573,Z2654,Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),Z1851,Z2859,Z3932⟩⟩,⟨⟨⟨Z178,Z4031,Z178,Z178⟩,(R u85 Z1159 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3321⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,(R u28 Z1406 28),Z2457,Z3645⟩,⟨Z730,(R Z1630 u64 64),Z2680,Z3840⟩,⟨Z926,(R u101 Z1901 101),(R u57 Z2927 57),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1027,(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨⟨(R Z323 u5 5),(R Z4053 u91 91),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1215,Z2241,Z3428⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4149,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1527,Z2580,Z3715⟩,⟨Z787,(R u42 Z1732 42),(R u101 (R u85 Z2745 85) 101),Z3897⟩⟩,⟨⟨⟨Z87,Z4000,Z87,Z87⟩,(R u85 Z1073 85),Z2016,(R u128 Z3245 128)⟩,⟨⟨Z403,Z4073,Z403,Z403⟩,(R u121 Z1271 121),(R u42 Z2340 42),Z3506⟩,⟨⟨(R Z616 u92 92),(R Z4165 u62 62),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1550,Z2642,Z3763⟩,⟨Z810,(R Z1812 u107 107),Z2814,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),Z2050,(R u128 Z3305 128)⟩,⟨⟨Z465,Z4096,Z465,Z465⟩,(R Z1367 u59 59),(R u43 Z2389 43),Z3582⟩,⟨Z690,Z1587,Z2659,Z3820⟩,⟨(R u85 (R u65 Z875 65) 85),Z1867,Z2866,Z3936⟩⟩,⟨⟨⟨Z182,Z4035,Z182,Z182⟩,(R u85 Z1169 85),(R u43 (R Z2192 u41 41) 43),Z3327⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,(R u28 Z1411 28),(R Z2461 u64 64),Z3654⟩,⟨Z748,(R u128 Z1648 128),Z2684,Z3861⟩,⟨Z934,(R u37 Z1910 37),(R u121 Z2938 121),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3960,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,(R u101 Z1936 101),(R u121 Z3026 121)⟩,⟨⟨Z187,Z4042,Z187,Z187⟩,Z1191,(R u43 (R u42 Z2224 42) 43),Z3351⟩,⟨⟨(R u43 Z516 43),Z4138,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1447,Z2488,Z3665⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),Z2690,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),Z1983,Z3155⟩,⟨⟨Z344,(R Z4060 u91 91),Z344,Z344⟩,Z1222,(R (R Z2270 u106 106) u107 107),Z3449⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,Z1536,(R Z2592 u122 122),Z3722⟩,⟨Z793,(R Z1763 u106 106),(R Z2777 u62 62),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),Z2025,(R u128 Z3293 128)⟩,⟨⟨(R u1 Z411 1),Z4078,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1313 u58 58),Z2365,Z3522⟩,⟨(R Z643 u5 5),Z1560,Z2647,Z3775⟩,⟨Z820,Z1821,Z2837,Z3923⟩⟩,⟨⟨⟨Z165,Z4022,Z165,Z165⟩,(R u21 Z1141 21),(R (R Z2112 u106 106) u107 107),(R u128 Z3310 128)⟩,⟨⟨(R u42 Z475 42),Z4101,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u28 Z1399 28),Z2406,Z3615⟩,⟨Z715,(R Z1601 u91 91),Z2665,Z3826⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3965 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u101 Z1941 101),Z3052⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,Z1199,(R u43 Z2228 43),Z3408⟩,⟨⟨(R u43 Z528 43),Z4142,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1496,Z2537,Z3689⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),Z2694,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1995 101),Z3211⟩,⟨⟨Z363,(R Z4064 u91 91),Z363,Z363⟩,Z1231,(R Z2299 u41 41),Z3463⟩,⟨⟨Z600,(R Z4158 u62 62),Z600,Z600⟩,Z1540,(R Z2615 u59 59),Z3752⟩,⟨Z798,(R u43 Z1774 43),Z2797,Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z2031,(R u128 Z3297 128)⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1337 u92 92) u122 122),(R Z2376 u106 106),Z3546⟩,⟨Z650,Z1569,Z2651,Z3784⟩,⟨(R u21 (R u1 Z836 1) 21),Z1842,Z2851,Z3927⟩⟩,⟨⟨⟨Z175,Z4028,Z175,Z175⟩,(R u85 Z1156 85),(R u42 (R Z2139 u41 41) 42),Z3317⟩,⟨⟨(R u42 Z479 42),Z4107,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u28 Z1403 28),Z2435,Z3632⟩,⟨Z721,Z1606,Z2676,Z3831⟩,⟨Z923,(R u101 Z1894 101),Z2908,(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R u37 Z1960 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z296 u69 69),(R Z4050 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1205,(R u42 Z2234 42),Z3424⟩,⟨⟨Z533,(R Z4146 u62 62),Z533,Z533⟩,Z1511,(R Z2565 u58 58),Z3710⟩,⟨Z784,(R u42 Z1726 42),(R u37 (R u21 Z2720 21) 37),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,(R u57 Z1251 57),Z2329,Z3500⟩,⟨⟨Z613,Z4162,Z613,Z613⟩,Z1544,Z2630,Z3760⟩,⟨Z807,Z1797,Z2806,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4014 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z2044,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1347 28),Z2385,Z3569⟩,⟨Z671,Z1574,Z2655,Z3791⟩,⟨(R u85 (R u65 Z862 65) 85),Z1859,Z2860,Z3933⟩⟩,⟨⟨⟨Z179,(R Z4032 u62 62),Z179,Z179⟩,(R u85 Z1166 85),(R (R u42 Z2143 42) u58 58),Z3322⟩,⟨⟨Z491,Z4111,Z491,Z491⟩,(R u28 Z1407 28),(R Z2458 u64 64),Z3651⟩,⟨Z736,(R u128 Z1636 128),Z2681,Z3854⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3979 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨Z331,(R Z4056 u91 91),Z331,Z331⟩,Z1216,Z2266,Z3430⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4150,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,Z1529,Z2586,Z3716⟩,⟨Z789,Z1735,(R u101 (R u85 Z2746 85) 101),Z3898⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),Z2017,(R u128 Z3247 128)⟩,⟨⟨Z404,Z4074,Z404,Z404⟩,(R Z1282 u91 91),(R u42 Z2342 42),Z3515⟩,⟨⟨(R Z617 u92 92),Z4166,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1553,Z2643,Z3764⟩,⟨Z811,(R Z1813 u107 107),Z2815,Z3919⟩⟩,⟨⟨⟨Z139,(R Z4018 u91 91),Z139,Z139⟩,Z1129,Z2052,(R u128 Z3306 128)⟩,⟨⟨(R u42 Z466 42),Z4097,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u28 Z1395 28),Z2392,Z3602⟩,⟨Z691,Z1588,Z2660,Z3821⟩,⟨Z883,Z1868,Z2869,Z3937⟩⟩,⟨⟨⟨Z183,Z4036,Z183,Z183⟩,(R u85 Z1170 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3328⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,(R u28 Z1412 28),Z2462,Z3656⟩,⟨Z749,(R u128 Z1652 128),Z2686,Z3862⟩,⟨Z936,(R u37 Z1911 37),(R u121 Z2939 121),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u101 Z1937 101),(R u121 Z3027 121)⟩,⟨⟨Z247,Z4043,Z247,Z247⟩,Z1194,(R u43 (R u42 Z2225 42) 43),Z3385⟩,⟨⟨(R u43 Z521 43),(R Z4139 u62 62),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u85 Z1487 85),(R u57 Z2490 57),Z3668⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),Z2691,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u101 Z1985 101),(R u128 Z3198 128)⟩,⟨⟨Z346,(R Z4061 u91 91),Z346,Z346⟩,Z1225,(R (R Z2271 u106 106) u107 107),Z3454⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,Z1537,(R Z2593 u122 122),Z3724⟩,⟨Z795,Z1765,(R Z2778 u62 62),Z3903⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1083 21),Z2028,(R u128 Z3294 128)⟩,⟨⟨(R u1 Z414 1),Z4079,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1322,Z2369,Z3524⟩,⟨Z645,Z1562,Z2648,Z3776⟩,⟨Z821,Z1824,Z2839,(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u21 Z1142 21),(R u42 Z2128 42),(R u128 Z3311 128)⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,(R u28 Z1400 28),Z2417,Z3618⟩,⟨Z718,(R Z1602 u91 91),Z2666,Z3827⟩,⟨Z920,(R u101 Z1889 101),(R Z2885 u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1957,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,Z1200,(R u43 Z2229 43),Z3412⟩,⟨⟨(R u43 Z530 43),Z4143,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1500,Z2541,Z3690⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3225⟩,⟨⟨Z374,Z4065,Z374,Z374⟩,Z1232,(R u101 Z2317 101),Z3467⟩,⟨⟨Z604,(R Z4159 u62 62),Z604,Z604⟩,Z1541,(R Z2616 u59 59),Z3756⟩,⟨Z804,(R u43 Z1782 43),Z2799,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),Z2034,(R u128 Z3299 128)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1338 u92 92) u122 122),(R Z2377 u106 106),Z3555⟩,⟨Z651,Z1571,Z2652,Z3786⟩,⟨(R u21 (R u1 Z842 1) 21),Z1843,Z2853,Z3928⟩⟩,⟨⟨⟨Z176,Z4029,Z176,Z176⟩,(R u85 Z1157 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3318⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,(R u28 Z1404 28),Z2444,Z3635⟩,⟨Z723,(R u28 Z1612 28),Z2677,Z3833⟩,⟨Z924,(R u101 Z1895 101),(R u57 Z2923 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,(R u37 Z1961 37),Z3105⟩,⟨⟨(R Z297 u69 69),(R Z4051 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,(R u42 Z2235 42),Z3425⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,Z1514,(R Z2566 u58 58),Z3712⟩,⟨Z785,(R u42 Z1727 42),(R u101 (R u85 Z2736 85) 101),Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1256,(R u42 Z2330 42),Z3501⟩,⟨⟨(R Z614 u92 92),(R Z4163 u62 62),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1545,Z2636,Z3761⟩,⟨Z808,Z1801,Z2811,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),Z2046,(R u128 Z3303 128)⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,(R u28 Z1349 28),(R u43 Z2387 43),Z3578⟩,⟨Z678,Z1582,Z2656,Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),Z1861,Z2862,Z3934⟩⟩,⟨⟨⟨Z180,Z4033,Z180,Z180⟩,(R u85 Z1167 85),(R u43 Z2188 43),Z3325⟩,⟨⟨Z496,(R Z4112 u62 62),Z496,Z496⟩,(R u28 Z1409 28),(R Z2459 u64 64),Z3652⟩,⟨Z741,(R u128 Z1641 128),Z2682,Z3858⟩,⟨Z929,(R u37 Z1906 37),(R u121 Z2935 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1031,(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨Z334,(R Z4057 u91 91),Z334,Z334⟩,Z1219,Z2267,Z3439⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1530,(R Z2588 u122 122),Z3718⟩,⟨Z790,Z1750,Z2753,Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4002,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,Z2019,Z3263⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,Z1288,(R u42 Z2347 42),Z3517⟩,⟨⟨Z619,(R Z4167 u62 62),Z619,Z619⟩,Z1554,Z2644,Z3769⟩,⟨Z814,(R Z1817 u107 107),Z2823,Z3920⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,(R u21 Z1131 21),Z2054,(R u128 Z3307 128)⟩,⟨⟨(R u42 Z469 42),Z4098,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u28 Z1396 28),(R u43 Z2394 43),Z3611⟩,⟨Z697,Z1589,Z2661,Z3822⟩,⟨Z896,Z1869,(R Z2880 u64 64),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z184,Z4037,Z184,Z184⟩,(R u85 Z1171 85),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3331⟩,⟨⟨(R Z507 u106 106),Z4135,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u28 Z1413 28),Z2466,Z3658⟩,⟨Z750,(R Z1653 u92 92),Z2687,Z3863⟩,⟨Z945,(R u37 Z1913 37),(R u121 Z2941 121),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u101 Z1938 101),(R u121 Z3036 121)⟩,⟨⟨Z258,Z4044,Z258,Z258⟩,Z1196,(R u43 (R u42 Z2226 42) 43),Z3390⟩,⟨⟨(R u43 Z522 43),Z4140,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u85 Z1490 85),Z2511,Z3670⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),Z2692,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3985 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),(R u101 Z1986 101),(R u128 Z3199 128)⟩,⟨⟨(R Z349 u69 69),(R Z4062 u91 91),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1226,(R (R Z2272 u106 106) u107 107),Z3458⟩,⟨⟨Z595,Z4156,Z595,Z595⟩,Z1538,Z2594,Z3733⟩,⟨Z796,(R u43 Z1770 43),Z2790,Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),Z2029,(R u128 Z3295 128)⟩,⟨⟨(R u1 Z420 1),Z4080,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1331,Z2371,Z3525⟩,⟨Z647,Z1563,Z2649,Z3780⟩,⟨Z822,Z1830,Z2849,Z3925⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u21 Z1144 21),(R u42 Z2135 42),(R u128 Z3313 128)⟩,⟨⟨(R u42 Z477 42),Z4105,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u28 Z1401 28),Z2424,Z3619⟩,⟨Z719,(R Z1604 u91 91),Z2667,Z3829⟩,⟨Z921,(R u101 Z1891 101),(R u128 Z2894 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z983 u91 91),Z1958,(R u128 Z3084 128)⟩,⟨⟨Z288,(R Z4048 u62 62),Z288,Z288⟩,Z1201,(R u43 Z2231 43),Z3415⟩,⟨⟨(R u43 Z531 43),Z4144,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1501,(R Z2562 u58 58),Z3707⟩,⟨Z780,Z1712,(R u37 (R u21 Z2716 21) 37),Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z3226⟩,⟨⟨Z376,Z4066,Z376,Z376⟩,Z1235,(R u101 Z2320 101),Z3471⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,Z1542,(R Z2618 u59 59),Z3758⟩,⟨Z805,(R u43 Z1785 43),Z2802,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),Z2042,(R u128 Z3300 128)⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1340 u92 92) u122 122),Z2382,Z3563⟩,⟨Z660,Z1572,Z2653,Z3787⟩,⟨(R u21 (R u1 Z847 1) 21),Z1844,Z2856,Z3931⟩⟩,⟨⟨⟨Z177,Z4030,Z177,Z177⟩,(R u85 Z1158 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3319⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R u28 Z1405 28),(R Z2456 u64 64),Z3644⟩,⟨Z724,Z1614,Z2678,Z3835⟩,⟨Z925,(R u101 Z1896 101),(R u57 Z2925 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3977,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,(R u37 Z1962 37),(R u57 Z3117 57)⟩,⟨⟨(R Z298 u69 69),(R Z4052 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1214,(R u42 Z2236 42),Z3427⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R Z1525 u62 62),(R Z2567 u58 58),Z3713⟩,⟨Z786,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R u121 Z1268 121),(R u42 Z2336 42),Z3505⟩,⟨⟨(R Z615 u92 92),Z4164,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1546,Z2641,Z3762⟩,⟨Z809,Z1810,Z2813,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z2048,(R u128 Z3304 128)⟩,⟨⟨(R u42 Z463 42),Z4095,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1358,(R u43 Z2388 43),Z3579⟩,⟨Z684,Z1583,Z2658,Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),Z1866,Z2865,Z3935⟩⟩,⟨⟨⟨Z181,(R Z4034 u91 91),Z181,Z181⟩,(R u85 Z1168 85),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3326⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R u28 Z1410 28),(R Z2460 u64 64),Z3653⟩,⟨Z747,(R u128 Z1647 128),Z2683,Z3859⟩,⟨Z932,(R u37 Z1907 37),(R u121 Z2936 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R u37 Z1972 37),(R u121 Z3138 121)⟩,⟨⟨Z335,(R Z4058 u91 91),Z335,Z335⟩,Z1220,Z2268,Z3445⟩,⟨⟨Z566,(R Z4152 u62 62),Z566,Z566⟩,Z1532,(R Z2589 u122 122),Z3719⟩,⟨Z791,Z1754,Z2765,Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z2020,(R u128 Z3291 128)⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,(R u28 Z1300 28),(R Z2353 u62 62),Z3519⟩,⟨Z621,Z1557,Z2645,Z3773⟩,⟨Z815,Z1818,Z2824,Z3921⟩⟩,⟨⟨⟨Z154,Z4020,Z154,Z154⟩,(R u21 Z1133 21),Z2058,(R u128 Z3308 128)⟩,⟨⟨(R u42 Z472 42),(R Z4099 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u28 Z1397 28),(R u43 Z2399 43),Z3613⟩,⟨Z702,Z1595,Z2663,Z3823⟩,⟨Z899,Z1870,(R Z2881 u64 64),Z3939⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,Z1180,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3339⟩,⟨⟨(R Z510 u106 106),Z4136,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u28 Z1414 28),(R u128 Z2467 128),Z3661⟩,⟨Z761,Z1659,Z2688,Z3864⟩,⟨Z954,(R u101 Z1932 101),(R u121 Z2943 121),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
