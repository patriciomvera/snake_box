import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2611504 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 13758963909) (lf 811059) (lf 1597622)) (node (lf 29139004497941) (lf 1712209) (lf 1148553160883421374) (lf 16643981424)) (node (lf 319523) (lf 119311441764553) (lf 3539287) (lf 319523)) (node (lf 1482805) (lf 15101321433) (lf 123155772080156) (lf 1482805))) (node (node (lf 13221568645) (lf 118210990497927) (lf 8389599349) (lf 15033983072)) (node (lf 118207768879239) (lf 14430150867) (lf 3252619) (lf 118207768879239)) (node (lf 6641602578041397330052) (lf 1827035) (lf 3506553) (lf 6641602578041397330052)) (node (lf 16711590041) (lf 131407143297191) (lf 138549069316126) (lf 16711590041))) (node (node (lf 40134925950983) (lf 7969930299079227113608) (lf 8523800679) (lf 123159530176596)) (node (lf 10330573015638421438472) (lf 52232641372183) (lf 3227941) (lf 10330573015638421438472)) (node (lf 1053944579064430754) (lf 14295867549) (lf 15771762704) (lf 1053944579064430754)) (node (lf 16980091053) (lf 66527500509225) (lf 15436374118) (lf 16980091053))) (node (node (lf 96217938927759) (lf 15906513101) (lf 1121531563521933528) (lf 15772418144)) (node (lf 18144022470681) (lf 66526426882133) (lf 3408201) (lf 18144022470681)) (node (lf 16040583343) (lf 123710025195679) (lf 123155503644696) (lf 16040583343)) (node (lf 1564833) (lf 69826572574823) (lf 123156577386536) (lf 1564833)))) (node (node (node (lf 1597573) (lf 13758931077) (lf 2007267) (lf 15033876576)) (node (lf 46732801187861) (lf 62128917192777) (lf 8523817073) (lf 139654620758136)) (node (lf 1466531) (lf 123709622509721) (lf 3514795) (lf 1466531)) (node (lf 11363716799950764670996) (lf 1859683) (lf 139648446742556) (lf 11363716799950764670996))) (node (node (lf 1543577607) (lf 8486430125394151096454) (lf 8389566517) (lf 16644595832)) (node (lf 118209782210711) (lf 14430134419) (lf 3350935) (lf 118209782210711)) (node (lf 56627600613383) (lf 16980386011) (lf 3383707) (lf 56627600613383)) (node (lf 1116992775226982552) (lf 9076843046387410583718) (lf 12080021539) (lf 1116992775226982552))) (node (node (lf 40134926016521) (lf 8560262142083443753096) (lf 16712130791) (lf 138552693194836)) (node (lf 50029859676187) (lf 103367511405016791359471638) (lf 3408169) (lf 50029859676187)) (node (lf 15906250925) (lf 1135030266031079580) (lf 139647641436176) (lf 15906250925)) (node (lf 17114325179) (lf 16712016073) (lf 16643981347) (lf 17114325179))) (node (node (lf 6493974569610265067656) (lf 1695823) (lf 17114816731) (lf 139653010145376)) (node (lf 18143888220177) (lf 53332287348761) (lf 3244363) (lf 18143888220177)) (node (lf 62125695688745) (lf 140202833862863) (lf 136349643374616) (lf 62125695688745)) (node (lf 104466222547104) (lf 1144045712696983726) (lf 138549740404776) (lf 104466222547104)))) (node (node (node (lf 1335443) (lf 56630151028807) (lf 2023651) (lf 1491056)) (node (lf 117108525670533) (lf 123709085573265) (lf 8389599329) (lf 117108525670533)) (node (lf 29139809902597) (lf 136904298930389) (lf 3457383) (lf 29139809902597)) (node (lf 9076653868811560468630) (lf 1099005867595432100) (lf 12215107614) (lf 9076653868811560468630))) (node (node (lf 4765048839) (lf 40136939708425) (lf 16712114389) (lf 117661166649416)) (node (lf 1253401) (lf 12544182333624451366932) (lf 3277079) (lf 1253401)) (node (lf 1384489) (lf 16980336797) (lf 85771570872336) (lf 1384489)) (node (lf 33539064504349) (lf 62129454243913) (lf 1597603) (lf 33539064504349))) (node (node (lf 110512261243017) (lf 1695939) (lf 17114783959) (lf 14362173526)) (node (lf 1286173) (lf 8191327264458147414166) (lf 3309867) (lf 1286173)) (node (lf 15906218125) (lf 69825498701911) (lf 92369177608216) (lf 15906218125)) (node (lf 12819226783) (lf 1941739) (lf 17046683683) (lf 12819226783))) (node (node (lf 7674638256168252833928) (lf 16040730831) (lf 16980484285) (lf 139653412798566)) (node (lf 10805829785) (lf 53332287332377) (lf 3391829) (lf 10805829785)) (node (lf 11879686289) (lf 140202699612319) (lf 10940022812) (lf 11879686289)) (node (lf 1614019) (lf 7583965233) (lf 109963242962996) (lf 1614019)))) (node (node (node (lf 872488965) (lf 118211393167559) (lf 2056371) (lf 13423370312)) (node (lf 17044108140551) (lf 1728595) (lf 3162371) (lf 17044108140551)) (node (lf 11342749829) (lf 136904298930329) (lf 3252619) (lf 11342749829)) (node (lf 2039991) (lf 108203214755541699262988326) (lf 123155906297886) (lf 2039991))) (node (node (lf 13355901063) (lf 99135754527527676485861384) (lf 2007253) (lf 136352864600136)) (node (lf 84628054144109948558278664) (lf 14295916693) (lf 3490073) (lf 84628054144109948558278664)) (node (lf 385069) (lf 16980385997) (lf 12214992912) (lf 385069)) (node (lf 12685107357) (lf 57731273269289) (lf 14362001443) (lf 12685107357))) (node (node (lf 42333143965709) (lf 1679437) (lf 16577650871) (lf 138552827412566)) (node (lf 7010483411371519295630) (lf 9076798001593970114710) (lf 3506485) (lf 7010483411371519295630)) (node (lf 11879702671) (lf 69825364418639) (lf 13087473688) (lf 11879702671)) (node (lf 140200551833759) (lf 16980484269) (lf 11274838056) (lf 140200551833759))) (node (node (lf 10134659219) (lf 13893165199) (lf 1148555360443678942) (lf 16644923512)) (node (lf 15100813469) (lf 53332287234073) (lf 3359063) (lf 15100813469)) (node (lf 3557187603) (lf 140202699514015) (lf 13087506460) (lf 3557187603)) (node (lf 1613893) (lf 974931) (lf 136351522422836) (lf 1613893))))) (node (node (node (node (lf 1106053) (lf 14295834821) (lf 679987) (lf 13423263816)) (node (lf 46731190542357) (lf 53331750412361) (lf 8523849849) (lf 16912449648)) (node (lf 417827) (lf 136903762043093) (lf 3318163) (lf 417827)) (node (lf 11363464594523139899412) (lf 15101272273) (lf 10469900316) (lf 11363464594523139899412))) (node (node (lf 11074183301) (lf 127007083520135) (lf 8121131093) (lf 917571)) (node (lf 100615985488019) (lf 14698586323) (lf 3260675) (lf 100615985488019)) (node (lf 1368103) (lf 1794259) (lf 3539321) (lf 1368103)) (node (lf 1384601) (lf 9076870068535266394310) (lf 139648580960286) (lf 1384601))) (node (node (lf 40133852209157) (lf 8560226109437932765320) (lf 8523800663) (lf 15772319828)) (node (lf 7969714099905612644488) (lf 103367511432038939215151174) (lf 3309861) (lf 7969714099905612644488)) (node (lf 3288703013) (lf 16980287645) (lf 9664593936) (lf 3288703013)) (node (lf 16980091037) (lf 16712016103) (lf 1925283) (lf 16980091037))) (node (node (lf 113810124972175) (lf 1679557) (lf 17114833147) (lf 15033303136)) (node (lf 18144022470673) (lf 48934106603545) (lf 3457353) (lf 18144022470673)) (node (lf 16040452239) (lf 123710025162959) (lf 126454038577176) (lf 16040452239)) (node (lf 1548465) (lf 140203773452495) (lf 126455112319016) (lf 1548465)))) (node (node (node (lf 1204359) (lf 14295801989) (lf 2007251) (lf 15436529766)) (node (lf 117108257235091) (lf 62127843385361) (lf 8523817057) (lf 139654889193596)) (node (lf 1859747) (lf 136903762043081) (lf 3539297) (lf 1859747)) (node (lf 12148056213) (lf 1892579) (lf 10940039198) (lf 12148056213))) (node (node (lf 4764803079) (lf 8486466157489704943750) (lf 7852433461) (lf 16913031292)) (node (lf 118209782145159) (lf 8043744303020015894674) (lf 3416479) (lf 118209782145159)) (node (lf 10847144907794593103878) (lf 15101288605) (lf 3506559) (lf 10847144907794593103878)) (node (lf 4228358203) (lf 9076870068535266164902) (lf 12080930868) (lf 4228358203))) (node (node (lf 40134926082057) (lf 12175328519692063703106) (lf 16712130775) (lf 139652204838996)) (node (lf 102815008792731) (lf 103367511432038939215052822) (lf 3457321) (lf 102815008792731)) (node (lf 11611185293) (lf 1135026967093543068) (lf 85772107743256) (lf 11611185293)) (node (lf 12819292335) (lf 16712016041) (lf 16644333688) (lf 12819292335))) (node (node (lf 7674566190327676371080) (lf 6375989319) (lf 17114816699) (lf 15435956326)) (node (lf 53328528777241) (lf 66526426882121) (lf 3293515) (lf 53328528777241)) (node (lf 62125695672361) (lf 123710025097375) (lf 138548666662936) (lf 62125695672361)) (node (lf 565315) (lf 1076488969238724782) (lf 139649252048936) (lf 565315)))) (node (node (node (lf 1597587) (lf 56630687899719) (lf 2023635) (lf 16644489336)) (node (lf 6641530511650192507012) (lf 123709085556937) (lf 8389533793) (lf 6641530511650192507012)) (node (lf 10773096719422698307588) (lf 136903762026697) (lf 3285391) (lf 10773096719422698307588)) (node (lf 1499317) (lf 1099008066618687652) (lf 13087522846) (lf 1499317))) (node (node (lf 10134560903) (lf 99135754527527676485877828) (lf 2072821) (lf 123158724870216)) (node (lf 18143619768341) (lf 12544308436063486623764) (lf 3375385) (lf 18143619768341)) (node (lf 10920940888539839889416) (lf 15101239501) (lf 10939924496) (lf 10920940888539839889416)) (node (lf 33538661785629) (lf 62129454243881) (lf 13423108168) (lf 33538661785629))) (node (node (lf 6198790635083801870468) (lf 1794255) (lf 17114783927) (lf 15772336214)) (node (lf 10478020867438799962132) (lf 9076798002144061571222) (lf 3375413) (lf 10478020867438799962132)) (node (lf 1433647) (lf 53332690001951) (lf 98966247473176) (lf 1433647)) (node (lf 17114325167) (lf 1958123) (lf 17046986878) (lf 17114325167))) (node (node (lf 1812127763) (lf 14027448463) (lf 1139548161054703804) (lf 917611)) (node (lf 10805829777) (lf 66526426865737) (lf 3473749) (lf 10805829777)) (node (lf 797232803100295312) (lf 140202699579599) (lf 92369446043676) (lf 797232803100295312)) (node (lf 1630403) (lf 111225344864161882050265136) (lf 117659824472116) (lf 1630403)))) (node (node (node (lf 4630585349) (lf 127007486189767) (lf 1859795) (lf 14228676692)) (node (lf 47830836387863) (lf 5839167571) (lf 3187075) (lf 47830836387863)) (node (lf 12148121765) (lf 136903761928345) (lf 3375481) (lf 12148121765)) (node (lf 1482921) (lf 108203214782563847118569510) (lf 126454441230366) (lf 1482921))) (node (node (lf 13356032135) (lf 119310502125765) (lf 8523817079) (lf 138551887888456)) (node (lf 10330573015638421454868) (lf 14564368533) (lf 3522841) (lf 10330573015638421454868)) (node (lf 10994736881380318609442) (lf 15101173917) (lf 13087408144) (lf 10994736881380318609442)) (node (lf 16980091067) (lf 66528037642313) (lf 14362632278) (lf 16980091067))) (node (node (lf 86321394720901) (lf 5436448837) (lf 2039929) (lf 139652339056726)) (node (lf 8191210140627843104910) (lf 1777753) (lf 3522869) (lf 8191210140627843104910)) (node (lf 16040468655) (lf 69825364418591) (lf 109961363914776) (lf 16040468655)) (node (lf 140200551768223) (lf 15906480301) (lf 13087604776) (lf 140200551768223))) (node (node (lf 10403111059) (lf 16040845519) (lf 1148555360443678910) (lf 16912449643)) (node (lf 15100813465) (lf 66526963769369) (lf 3408215) (lf 15100813465)) (node (lf 12550856883) (lf 8265145767599913156766) (lf 109961632350236) (lf 12550856883)) (node (lf 46734412161093) (lf 974899) (lf 138550545711156) (lf 46734412161093))))) (node (node (node (node (lf 1204357) (lf 117111478853765) (lf 2023669) (lf 14228570196)) (node (lf 46730922074117) (lf 62128917192783) (lf 8523849841) (lf 17046683760)) (node (lf 1351843) (lf 123709622509769) (lf 3408225) (lf 1351843)) (node (lf 11363716799950764785684) (lf 15101272225) (lf 136349911810076) (lf 11363716799950764785684))) (node (node (lf 13221798021) (lf 127008023109831) (lf 8121131061) (lf 1597552)) (node (lf 118209782145171) (lf 14295916691) (lf 3293443) (lf 118209782145171)) (node (lf 25841275035655) (lf 1794203) (lf 3219847) (lf 25841275035655)) (node (lf 2039977) (lf 9076870068535266394278) (lf 11274616867) (lf 2039977))) (node (node (lf 22541666230281) (lf 8560262138234951729288) (lf 7986798679) (lf 14227996756)) (node (lf 17044376608787) (lf 103366625961301253300994070) (lf 3211559) (lf 17044376608787)) (node (lf 3020201997) (lf 16980222109) (lf 136349106503696) (lf 3020201997)) (node (lf 12819325111) (lf 15638257865) (lf 917539) (lf 12819325111))) (node (node (lf 927837191354310790) (lf 1941709) (lf 16980599003) (lf 136354475212896)) (node (lf 18144022437905) (lf 53332287348809) (lf 3490121) (lf 18144022437905)) (node (lf 1450033) (lf 140202833862871) (lf 15771828248) (lf 1450033)) (node (lf 1548449) (lf 140203773452463) (lf 11275206696) (lf 1548449)))) (node (node (node (lf 1335431) (lf 7822338331541218279556) (lf 2007219) (lf 1491051)) (node (lf 117108525703317) (lf 123709085573321) (lf 8523751521) (lf 117108525703317)) (node (lf 1351717) (lf 136903762043033) (lf 3359079) (lf 1351717)) (node (lf 12819292327) (lf 1099008067021586628) (lf 92369580261406) (lf 12819292327))) (node (node (lf 2617434119) (lf 1646665) (lf 16980582645) (lf 17047249022)) (node (lf 6715326495144419672198) (lf 1744981) (lf 3547567) (lf 6715326495144419672198)) (node (lf 127005875364007) (lf 16980336853) (lf 3309953) (lf 127005875364007)) (node (lf 9224227824150620029082) (lf 1908841) (lf 1490979) (lf 9224227824150620029082))) (node (node (lf 110511187370119) (lf 1695949) (lf 16712130743) (lf 123159664394326)) (node (lf 981871590655615122) (lf 122610110881991) (lf 3522857) (lf 981871590655615122)) (node (lf 15906218149) (lf 1826911) (lf 10200834072) (lf 15906218149)) (node (lf 12819292319) (lf 15638012073) (lf 16912449571) (lf 12819292319))) (node (node (lf 7674638256168252850316) (lf 14027448519) (lf 2072701) (lf 136354877866086)) (node (lf 53328528744465) (lf 48934106505241) (lf 3342667) (lf 53328528744465)) (node (lf 62125695639569) (lf 140202833862815) (lf 139648178307096) (lf 62125695639569)) (node (lf 581699) (lf 1144045712696787118) (lf 12215287860) (lf 581699)))) (node (node (node (lf 873787397950718084) (lf 56629748359175) (lf 2056419) (lf 16912924796)) (node (lf 1237015) (lf 123709085556881) (lf 8121098337) (lf 1237015)) (node (lf 10773132750418740527108) (lf 119311307448473) (lf 3457393) (lf 10773132750418740527108)) (node (lf 1499305) (lf 1892455) (lf 109961766567966) (lf 1499305))) (node (node (lf 13355786375) (lf 99135754527523827993837576) (lf 16980549845) (lf 126457259802696)) (node (lf 13745439023113) (lf 102762974708232082422267924) (lf 3408153) (lf 13745439023113)) (node (lf 10920940892388331929608) (lf 16980386005) (lf 92368640737296) (lf 10920940892388331929608)) (node (lf 68723570810925) (lf 66527500755017) (lf 14227767331) (lf 68723570810925))) (node (node (lf 1155085) (lf 1794243) (lf 16577781975) (lf 14362214486)) (node (lf 10478020867438799912972) (lf 9076770979996205891734) (lf 3391797) (lf 10478020867438799912972)) (node (lf 3288719399) (lf 69825498701903) (lf 12215058456) (lf 3288719399)) (node (lf 17114325151) (lf 2056427) (lf 98967321215016) (lf 17114325151))) (node (node (lf 5570224147) (lf 14966972615) (lf 2089087) (lf 1925232)) (node (lf 15100813471) (lf 48933972287513) (lf 3490133) (lf 15100813471)) (node (lf 1466419) (lf 122609976598687) (lf 98966515908636) (lf 1466419)) (node (lf 1728707) (lf 958547) (lf 123157382692916) (lf 1728707)))) (node (node (node (lf 9463472261) (lf 113812943986823) (lf 1728691) (lf 14362001475)) (node (lf 47830433718279) (lf 6107603027) (lf 3195139) (lf 47830433718279)) (node (lf 11611185285) (lf 8265118743802991411352) (lf 3408249) (lf 11611185285)) (node (lf 1482905) (lf 128108608413863) (lf 10604118046) (lf 1482905))) (node (node (lf 1122313) (lf 128107132035271) (lf 8121147495) (lf 139651399532616)) (node (lf 10330573011789929414664) (lf 9002984002601856041108) (lf 3391773) (lf 10330573011789929414664)) (node (lf 1433773) (lf 16980385949) (lf 109960827043856) (lf 1433773)) (node (lf 16980091061) (lf 66528037642281) (lf 15033172003) (lf 16980091061))) (node (node (lf 95118293082253) (lf 14027432133) (lf 13872496543863466164312) (lf 126458870415456)) (node (lf 8191210140627843072142) (lf 53332287348821) (lf 3547567) (lf 8191210140627843072142)) (node (lf 12819226791) (lf 123710025195735) (lf 116558433779736) (lf 12819226791)) (node (lf 1564861) (lf 1135037413930401964) (lf 109962437656616) (lf 1564861))) (node (node (lf 46730922074131) (lf 16040714383) (lf 1148555360443547838) (lf 17046683755)) (node (lf 15100813457) (lf 66526426767385) (lf 3473751) (lf 15100813457)) (node (lf 12282388627) (lf 1843297) (lf 116558702215196) (lf 12282388627)) (node (lf 46734143692805) (lf 1007715) (lf 139650057355316) (lf 46734143692805))))) (node (node (node (node (lf 1335429) (lf 13490495621) (lf 2056437) (lf 14362787926)) (node (lf 46732801155093) (lf 62127843418185) (lf 8523849825) (lf 138555109113976)) (node (lf 1368227) (lf 136904298930391) (lf 3490145) (lf 1368227)) (node (lf 11363716796102272647188) (lf 1013431976446263456) (lf 138548935098396) (lf 11363716796102272647188))) (node (node (lf 7231862348606289805445) (lf 7896134315035445444742) (lf 8389566549) (lf 16643981379)) (node (lf 100615985488007) (lf 14698602707) (lf 3326211) (lf 100615985488007)) (node (lf 56628003282983) (lf 15101288661) (lf 3416479) (lf 56628003282983)) (node (lf 2039961) (lf 8781695141208057757862) (lf 11275624488) (lf 2039961))) (node (node (lf 40133852274697) (lf 8560262142083443769480) (lf 17114800375) (lf 136353669906516)) (node (lf 32437673631771) (lf 103367511432038939215151126) (lf 3227943) (lf 32437673631771)) (node (lf 11879686309) (lf 1008926177527169180) (lf 138548129792016) (lf 11879686309)) (node (lf 12819325087) (lf 128108608430249) (lf 1335408) (lf 12819325087))) (node (node (lf 1187857) (lf 15906480269) (lf 16980598971) (lf 138553498501216)) (node (lf 53328528793625) (lf 66526963769431) (lf 3162443) (lf 53328528793625)) (node (lf 26941189333009) (lf 123710025162911) (lf 10201464856) (lf 26941189333009)) (node (lf 1450145) (lf 140203773255855) (lf 136350717116456) (lf 1450145)))) (node (node (node (lf 1597575) (lf 1630279) (lf 2056439) (lf 1925302)) (node (lf 117108257235077) (lf 114912858284177) (lf 8389599345) (lf 117108257235077)) (node (lf 29140078370853) (lf 123709622493385) (lf 3408231) (lf 29140078370853)) (node (lf 12282290327) (lf 1099008067021586596) (lf 98966650126366) (lf 12282290327))) (node (node (lf 4764917767) (lf 44535120453701) (lf 2040053) (lf 116561655005256)) (node (lf 7895918115861830975622) (lf 12544308436063486623812) (lf 3358995) (lf 7895918115861830975622)) (node (lf 6715398561535624495238) (lf 14698586269) (lf 83572547584016) (lf 6715398561535624495238)) (node (lf 1548349) (lf 66528037642343) (lf 1491107) (lf 1548349))) (node (node (lf 110511187370117) (lf 1679555) (lf 17114783975) (lf 126458199326806)) (node (lf 981886983818403986) (lf 9076798002144061571270) (lf 3244331) (lf 981886983818403986)) (node (lf 15906349229) (lf 69825498701915) (lf 10939990040) (lf 15906349229)) (node (lf 17114325175) (lf 1117020816129196200) (lf 16912769148) (lf 17114325175))) (node (node (lf 7674638256168252850312) (lf 14966989007) (lf 8389500989) (lf 138553901154406)) (node (lf 10805829789) (lf 66526426882073) (lf 3375445) (lf 10805829789)) (node (lf 11879702673) (lf 140202699612375) (lf 86871887822876) (lf 11879702673)) (node (lf 680003) (lf 7584211025) (lf 13087703092) (lf 680003)))) (node (node (node (lf 1089541) (lf 56630687883271) (lf 2056403) (lf 17047142526)) (node (lf 47830433718291) (lf 123709085524113) (lf 1729450434685173856) (lf 47830433718291)) (node (lf 11611218085) (lf 136904298930377) (lf 3482023) (lf 11611218085)) (node (lf 1499289) (lf 108203214782563847118798918) (lf 117658348077086) (lf 1499289))) (node (node (lf 11208417415) (lf 99135754527527676485877768) (lf 16980549813) (lf 13422690376)) (node (lf 10330320810210796666888) (lf 12544308436063486509076) (lf 3473689) (lf 10330320810210796666888)) (node (lf 10920940892388331913224) (lf 15101239453) (lf 98965710602256) (lf 10920940892388331913224)) (node (lf 68723570810909) (lf 66527500754985) (lf 14228414548) (lf 68723570810909))) (node (node (lf 24740957921293) (lf 1053962173398220994) (lf 16577781943) (lf 136353804124246)) (node (lf 1302559) (lf 9076798002144061472918) (lf 3473717) (lf 1302559)) (node (lf 11879702695) (lf 69825364451415) (lf 10201096216) (lf 11879702695)) (node (lf 140200551866527) (lf 16980484301) (lf 12215189544) (lf 140200551866527))) (node (node (lf 82814444134824463330082835) (lf 16040714439) (lf 115457101795695841518534718) (lf 16643981419)) (node (lf 10805813393) (lf 66526426865689) (lf 3539285) (lf 10805813393)) (node (lf 3959857203) (lf 140202699579551) (lf 12215091228) (lf 3959857203)) (node (lf 1859779) (lf 958515) (lf 12080513076) (lf 1859779)))) (node (node (node (lf 10000343173) (lf 127008023060679) (lf 9224480056518695862450) (lf 14362894422)) (node (lf 10256777031044682629126) (lf 5704933395) (lf 3227907) (lf 10256777031044682629126)) (node (lf 12148056197) (lf 9150562459341049888920) (lf 3473785) (lf 12148056197)) (node (lf 2039989) (lf 127008828350631) (lf 136350046027806) (lf 2039989))) (node (node (lf 22541666164743) (lf 8560262142083443769540) (lf 8121147479) (lf 117661971955796)) (node (lf 10330573015638421454856) (lf 1761367) (lf 3522845) (lf 10330573015638421454856)) (node (lf 1532079) (lf 16980287693) (lf 117657408552976) (lf 1532079)) (node (lf 12684992669) (lf 62129453998121) (lf 15033720928) (lf 12684992669))) (node (node (lf 918828892453707908) (lf 1712333) (lf 16712016089) (lf 15033262176)) (node (lf 1318945) (lf 48934106603593) (lf 3178821) (lf 1318945)) (node (lf 16040452263) (lf 140202833862875) (lf 117657945423896) (lf 16040452263)) (node (lf 1564849) (lf 1957999) (lf 117659019165736) (lf 1564849))) (node (node (lf 29139004465171) (lf 8781650092566125265038) (lf 1148555359906676926) (lf 17047576702)) (node (lf 303139) (lf 123709622509781) (lf 3490135) (lf 303139)) (node (lf 6863008549520194945170) (lf 12986944728738332016672) (lf 117658213859356) (lf 6863008549520194945170)) (node (lf 11953832472922519257092) (lf 811091) (lf 1491011) (lf 11953832472922519257092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3630583af0c21 0x502163c29b058d 0xb12347c1c903a6 0x612162c2cb07f2) (w 0xdcc16742cb810e 0x14a427c469188a2 0x104c20b84788d27 0x1a5e34984b28d2b)) (q (w 0xa6c16fc2df0565 0x1a6e22882d28d33 0xb46168841305ad 0x61216bc3630432) (w 0x5ec067469d8102 0x7440a0417d82fa 0x149c25e41c7838e 0x13e429484ee83a3))) (q (q (w 0x199407a859e897b 0x1a7e216846089f3 0x1a861bb81d508f9 0x1a8e288851709f9) (w 0x15a2352c52709e1 0xe32353c55b0792 0x68c2eb46a9879a 0x87c1d446ab832e)) (q (w 0x141e28485068d5b 0xb42357c46308e5 0x60a358c3650442 0x13aa0c1c18907ee) (w 0x4ec12584d10a06 0xac41fa82b68313 0x1354293851c8563 0xfd60ea80dc856f)))) (q (q (q (w 0x521fbc52709a9 0x1362314c5cb0c52 0x61c359c4f50a12 0x111c34f46b5856a) (w 0x13d628484f48d3f 0x147235ac42b0d69 0x14a428646b78d4a 0x1346268813a8a1b)) (q (w 0xfd607a836d07e9 0x164e2c585930029 0xe4235cc2030579 0x100c0c246bb8406) (w 0x1afe23184788d7b 0x14ba360c48d0acd 0x146424f40498092 0x1b0e00084cf0a5f))) (q (q (w 0xe341c8814d07b9 0x429784e88d8b 0x149c270452f8496 0xf5c1c644e189e2) (w 0x1b261eb838e8d8f 0x107a253c4a9094d 0x142427f44a982f6 0x126c26f81fe89ff)) (q (w 0x126e12584e703ff 0xaca232c465083d 0x159a26fc42b0112 0x1642273c56b0926) (w 0x10bc23046cb83aa 0x1b3e24986108d9b 0x1b3a368c29b0565 0x101c23046d38332))))) (q (q (q (q (w 0xb36240847b059a 0x139236ac46b0281 0x12b425d44e58a12 0x15d236bc0c10977) (w 0x127c00046d98106 0x10bc1c6449f8942 0x1b6e20182b28943 0x55c0f446dd830e)) (q (w 0x12b4266415782ba 0x12b625684da899b 0x4ea26dc6c30275 0x12c11a413b899e) (w 0x13a6274824a899f 0x12d228ac5170a29 0x185a26ac4d50a4e 0x21c0c345278332))) (q (q (w 0x145c27146c38856 0x1b6604386d889c7 0x14d236fc4e10569 0xe3a29ac04b008e) (w 0x1a9425a46e187b2 0x12ac27882b28dc7 0x132e28b84ca8957 0x7fe00081ff0931)) (q (w 0x1b5224cc1cf08f5 0x1b8c05d44f187aa 0x40c36146d58566 0x118c23d410381fe) (w 0x1b9e0cc86068dcb 0x185a374c09b0b21 0x5743728611091a 0x11240d28199025e)))) (q (q (q (w 0x1bae1d0803b020e 0x1852376c03d00dd 0x1bac36986ef8332 0x1bae15082d28da7) (w 0x89c378c3170c11 0x1204203827508c2 0x4bc0ae82cd08f6 0x69401d81f3020e)) (q (w 0x1b4c1d0839d0892 0x8ec1ed84a082bb 0x9d42308257044e 0xf54203846909e2) (w 0x634166847b0902 0x1124083815d025a 0xe7c1ce803b03e6 0xee0cc86170742))) (q (q (w 0xc720aec2a10579 0x11da113c2250436 0x2ba11dc39707fa 0xe5a057c011001a) (w 0x1842166c2c907fe 0x121430b431d890a 0xc7618e8616873b 0xe7e34384850d01)) (q (w 0x32606380c90311 0xf0c1fec38b0751 0x138411c44778892 0xa9c1ae82ce8de7) (w 0x1bde05286288deb 0x11640e7836508f9 0xb1c25e82b28df3 0x12c022853c897b)))))) (q (q (q (q (q (w 0x6e40df81408a7b 0x6fe1b6847c8373 0x1a8e1cd86a30591 0x1a0237dc27707d9) (w 0xe2c1d246fd8766 0x144628b85108dff 0x1baa28bc6930a35 0x1adc15946eb85fe)) (q (w 0x1c0624486108d6f 0x84c31b47038c2e 0x121434447058caa 0x1c2624286868e0f) (w 0x2385c28b0471 0x15c06444a7894e 0x15e07180d301aa 0xe4a064c36505a1))) (q (q (w 0xd9434d40e38292 0x1b7e36f82348d37 0x18e213fc06304fd 0x123c2fb470d85da) (w 0x6ec0a0470f8bf6 0xe2c1c941bb8382 0x12f614d84bc8e23 0x1c4e1e083bd0c6d)) (q (w 0x11f238ac4150725 0x1c5e278814103ae 0x1c6624784890d15 0x11fe23f840f0901) (w 0x8aa0bfc10902fd 0xf4c1f5422b83e6 0xfa61e983e887d7 0xaaa114c1f30451)))) (q (q (q (w 0x7c410642ab83ea 0xb5e18282d6841b 0xfb2097c107025d 0xf441ee43ed87a6) (w 0x416082812087a3 0x4aa090c3d30df5 0x3fc08941018202 0x3fe07f81148227)) (q (w 0x1b2208ac3050d61 0x10e435d412b8866 0x120621986e087bb 0x1a8a358c4270565) (w 0x110411d46a3888a 0x129625280008477 0x224ec49d0001 0x12bc03b40018946))) (q (q (w 0x128e275824a80ef 0x1da125c4ed0495 0x142425c40778a52 0x12e626e84be895f) (w 0x130224ec5250939 0x146426344bf8a32 0x628980008983 0x128a252c5030949)) (q (w 0x94400a44a38a06 0x7d60fa801484a3 0x520f8c1f10029 0x7dc00a41f383e6) (w 0x93e127801483ef 0x5212ac2550029 0x186400a44c78bb6 0x13ae30d801489bb))))) (q (q (q (q (w 0x52276c62b0029 0x189400a45038c5a 0x144e30f80148a13 0x5228cc6010029) (w 0x188400a45258ab2 0x15662f780148a53 0x5229dc53b0029 0x4c12b40158af2)) (q (w 0x15e62d882568027 0x95a004c00904ad 0x170c2bc400f801e 0x7de08581f684af) (w 0x1372263c5a7098d 0x16dc27544dd8b66 0x13b62e784ec89d7 0x1422281c5d30a05))) (q (q (w 0x16ec28945098b8e 0x14662d785188a27 0x14a2292c54f0a49 0x16ac2ac45298b7e) (w 0x14ce299853a8ab3 0x136a00ac5710029 0x614088817902ee 0x4c314453b8306)) (q (w 0x15c633c8009001e 0xb1a15bc2b70309 0x1da2bcc43f05c2 0x191a03bc179018a) (w 0xa7429740c585e2 0x1b8c158452f853e 0x4a426d45b18182 0x118c23e44db824e)))) (q (q (q (w 0x5c40b781408b67 0xf7c1a684788b6f 0x19e42db85448b87 0x425845cf8b96) (w 0x11442d94001813e 0x12c63658616813f 0x12c40e681cf0b45 0x176e1b785708963)) (q (w 0x17be1bb81d5013d 0x1a42300c21d0481 0x3c28146198432 0x1bda30dc67f0012) (w 0x7642d9461f8156 0xb401783988c43 0x18961fc845c805f 0x8da315c4bb0a45))) (q (q (w 0x12c06042378096 0x1f403a82b28c5b 0x1f613286ae80eb 0x144a35dc01303e5) (w 0x194c0098009001e 0x88405582d48ca7 0x4a41cc46c988b2 0x119e23384728d97)) (q (w 0x13a2370c1250269 0x186a1a7c355069e 0x1aea1aac67f0026 0x142230dc2190442) (w 0x1aee33a8013001e 0xea41d1815f025d 0x91c010823e825f 0x5860b083ea8dc7))))))) (q (q (q (q (q (q (w 0xb4204fc09f0d7e 0x118237bc2210156 0x83c12346fb888e 0x1c7613883ec8e37) (w 0x15c2358c0830d61 0xbe431c471f80c6 0x74036472185f6 0xdbc167401d80de)) (q (w 0x1c8e21184bc80db 0x11d41d1803b0749 0x9dc114403b888e 0x1c9e14683868e4b) (w 0x9d4115472986d6 0x1cb621882bc8e57 0x1cbe2f4848f0bc9 0x1792398c4890bc9))) (q (q (w 0x1cd62f38733892a 0xaca39bc04d03e9 0x10441c8473987f2 0xeec2f2473b880a) (w 0xe8c36983a48e7b 0x1cfe15082d48da7 0xb323a0c4470b65 0x1182166c6930a1a)) (q (w 0x20405d47438792 0x137c35981848e8b 0x58c06e46b38112 0x86c1d1474788fe) (w 0x11fa3a4c44f07c6 0x9cc06e474b86d2 0x534082474d870e 0x1d461b6847e8e9f)))) (q (q (q (w 0x10cc23181c108e5 0x1d56347875387b2 0xb523abc291070d 0xb4a3acc2d304ea) (w 0xaf23adc44b0606 0xdcc3ad475d84c6 0x1d861e184608ebf 0x1d8e167803905a5)) (q (w 0x1d9622582a10606 0x1d86224842f0ec1 0x7bc21580870569 0x58423e476783d6) (w 0x10e435c416188f2 0x1da61e0845c8d73 0x1d8a3b5c2230489 0xf423b6c40f082e))) (q (q (w 0xb8422e476f82a2 0xa9435c47718846 0x9bc138847e854b 0x1dd615387628ee7) (w 0xb44026826f0481 0x8a4167426f8142 0x1de615382d28eef 0xe323bdc4630df1)) (q (w 0x102c20d83910e9e 0x1df604582a48e9f 0x13aa3bfc1970bfd 0x190c00780090026) (w 0x9dc01a822a89d7 0x12a2321c23f0492 0x9408244a988ae 0x9fe147827e8f03))))) (q (q (q (q (w 0x2400780130a49 0xa4c007428f8aca 0xeec3354525851a 0x109422e43b5876a) (w 0x160c1a186448f07 0x1aea3c2c081010e 0x1d1235dc6750012 0xa9c036474581c2)) (q (w 0x87c1fe406d88a2 0xeb438983b70cd6 0x10540e1847287fb 0x9f41f544098812) (w 0x18ac22e478782c6 0x123c2e247898176 0x17123c6c5c90f17 0x12242e2478f892a))) (q (q (w 0x18ac06045d18ba2 0x1bfe09686fe8f23 0x3023c9c3bd0b89 0xd942d94795808a) (w 0x64c2d6479788a2 0x46e08d84808f33 0x120615083010d71 0x1b923c7c78f0b79)) (q (w 0x3a4060479b889e 0x1e7e18a86b88f3b 0x16b23d0c1970b59 0x1e363c687a38332) (w 0xb843d2c0870565 0xa6c3cc85a90856 0x1e9c3d0854c8f4f 0x16960d185a48f43)))) (q (q (q (w 0x16923d0c7a10b91 0x40c22e854d0f26 0x14743cc85a90856 0x1e8427b86a5095a) (w 0x40e3d185c905c2 0x40c2da83350f1d 0x1e8c2e4878d0b9a 0x153622b86fe8207)) (q (w 0x169622981cf0dc9 0x40c21f87a30b91 0x125437c85bc8207 0x1e8c2e481030b72) (w 0x17242e884630b8a 0x1e2c2e685ad0f46 0x155a081c7a30b92 0x99c3b745578efe))) (q (q (w 0x16a6150875a84cf 0x1df22d6c7670aad 0x112436945b5862a 0x16f621f87708b73) (w 0x1da2e2c2a10ebd 0xef41fe407780fe 0x27e228809e80ff 0xb321fec43f0e45)) (q (w 0x10441d542cd888a 0x1242ad43a7874e 0xadc3c140498a7a 0x1bcc15742b7884a) (w 0x7fe08181fe8757 0xb1a29ec4530c41 0x1a122e4c0bb0d2e 0x120e38c86830906)))))) (q (q (q (q (q (w 0xb222e6c4950d09 0x3fa2e8c4450426 0x145c2de41438286 0x125434145178af2) (w 0x4c29945798922 0x14ce2a0800f0012 0xb422a0c1d5037d 0x1bd201ac033006a)) (q (w 0xb2a310c455043e 0xa4400442cb82ee 0x40c02b46d3852a 0x14ee081853a80af) (w 0x127226dc10309b5 0x40c297449d8206 0x129e08184a68a5f 0x129224fc103093d))) (q (q (w 0x40c26844a58206 0x4ee081813a89a3 0x622000c1030001 0xc841bd41038206) (w 0x2400785288313 0x92a294c6610026 0x9ec1474661894e 0x99437285b30642)) (q (w 0x1bd60de84370d5e 0x158237fc4950acd 0x114c2aa4719892a 0xda414746f58dea) (w 0x15943aa86f48e47 0x1d542d946f58a9e 0x1c8a2b2c54f0aca 0x15962b287190672)))) (q (q (q (w 0xaa422c80a505a5 0x1c66244856685a7 0x1c8e17e82f50c8d 0x15f604380810af9) (w 0x53e0a7814903d1 0x1b72330c1fb0cc1 0x148c28e84ad0d4a 0x1d5624a85288dbb)) (q (w 0x2f205fc0e5017d 0x12ec05e475b810e 0x1d9e24685288ebf 0xe323b7c44708f5) (w 0x1aa3b8c38f0f02 0x5e426d405f80be 0x127c1a7477d82ee 0x114c0ec81be869f))) (q (q (w 0x1dfe0258136837f 0x12623c0c1990c1d 0xf4e1e983d508a6 0xb2a1eac4db0731) (w 0x27425341ab8356 0xf4c30742cb812e 0x1e0433c84890cfe 0x43c29d43d38cea)) (q (w 0x8410644998306 0x183e1b6853c894f 0x40233ac1930c2d 0x556099813702aa) (w 0x19e62bb833d0c11 0xaca018c0310265 0xb8428e86a50846 0x40233fc5bd0536))))) (q (q (q (q (w 0x50c07f81350272 0x64c30840ff82aa 0x185209cc4950203 0x19ca0a1c1930cf2) (w 0x123c08047818912 0x19fc09c80830286 0x6c118849a8273 0x50e16480bd04d6)) (q (w 0x17d436c833d0e1d 0x8c609c867f010e 0xabc1bf825b03fd 0x131426180ff0426) (w 0x2cc05a849d094a 0x1334211867f010a 0x141c28e86a50a46 0x145c04e80970a42))) (q (q (w 0x10fc17082c303da 0x16f428d86930536 0xb8414d84230f4a 0x2162de851d0d4a) (w 0x17ea059c53d0351 0x163c2fe80b30922 0x2141a88353069a 0x8c409c845b0162)) (q (w 0xb8414d84230f4a 0x2162de851d0d4a 0x1a9404287a50ba9 0x108c09c85bd0a3a) (w 0x17b2042c2e10536 0x1bd42b640b3832e 0x16f205ac5530ad6 0x122433140ff8d6e)))) (q (q (q (w 0x64c0ce85548273 0x7fe042871883db 0x1842059c0b30aa5 0x7fc2448231832e) (w 0x15ac0cb861483ff 0x9ae229819084b7 0x185a157c1c30aed 0x12762b6849b832e)) (q (w 0x4ee0b581690275 0x15ea0b5c1cf04d5 0x160a135c633067a 0x8c42b344c3867a) (w 0xc840cb8564898b 0x19e422981cf0b66 0x1274262848f04b6 0x19fc0ff80850112))) (q (q (w 0x2140f680b283ff 0x65c2b340b383fe 0x2cc24a84c483db 0x19d42fe40b3810a) (w 0xae015803083ff 0xb2401680290265 0xcf42a5402b8056 0x114c0e785b28063)) (q (w 0x43c0d9818284b7 0xc60188560893b 0x131622981cf08f9 0x1a3a283c3d90209) (w 0xf4c0a0451787a6 0x71e1e981c68283 0x6e22b2c3d30d89 0xf4c0dd41b987a6)))))))) (q (q (q (q (q (q (q (w 0x19d61e987168377 0x16da004c3d30011 0xf4c00745b787a6 0x4e1e98012801f) (w 0x149230dc3d30c35 0xf4c369452587a6 0x2ce09880b287a7 0x19fe1c583c50ac9)) (q (w 0x1a3e23f878701b9 0x159a35bc48f0cc5 0x242ac46c5891e 0x2400985188ab3) (w 0x154237ac5250da7 0x66c042c0b3010a 0x1b16362856a8e2f 0x1566009800f0ab1))) (q (q (w 0x1c5c36280870e1d 0x14743c1870e8f17 0x1c5c3c582b30d4a 0xb8421f84230536) (w 0x68c059872e8e1f 0x123c276470f8e1e 0x1c5e0088007001a 0x66c397c4950bed)) (q (w 0x3fc04286ff010e 0x1bfe17084230536 0x11b401880890169 0x17d419e86d88063) (w 0x3fc018819b010e 0xb84211829b0dfe 0x131a018c0850e1e 0x1cca042c0090026)))) (q (q (q (w 0x2d601881a30166 0x1754044833d0ae5 0x147435282b3033a 0x108c14d85e10b7a) (w 0x2d40d180b305c2 0x1552018c0310e1e 0xa3a05ac5ed010e 0x75c34740ff87ae)) (q (w 0x75e33a8141089e 0x17da0edc1db0e8d 0x154a263c567010e 0x16f636c854b0112) (w 0x75a347c0630d75 0x26c3a241d783b6 0x1bfe07a859083b7 0x10fc04d80e10f11))) (q (q (w 0x9d413b84788e1f 0x9ec1bd47338456 0x521bdc5b30dca 0x560048013001e) (w 0xaca3a3c6b70ccd 0x3c042478b8b7a 0x1b4e00786d2810b 0x18220e2c1c50281)) (q (w 0x72c0e246ff8dfe 0x19860fe8660838b 0x18da3c6c0870acd 0x1c04018478f8912) (w 0xc40598731032a 0x159c0d185e48063 0x29c05186288167 0x68e09083a4814f))))) (q (q (q (q (w 0x20e2c280830ad1 0x15c21d2c78701b5 0x15c2380c291052a 0x56c1d3479386e2) (w 0x1e863af85008f33 0x1e8e195833b0025 0x1a0210bc2170d45 0x1e9634486a3891a)) (q (w 0x1e9e1af83690ae1 0x1e4a3d4c4930d01 0xc841a3479386f2 0x1eb624386828f57) (w 0x1ebe19483390ab1 0x8aa3d8c20f0585 0x1ece122824904da 0x1b42125c2cb0495))) (q (q (w 0xe92165c4d909ea 0x124c33243a5889e 0xc941d2854089eb 0x97c3b9857108d2) (w 0xdb423f80f5070e 0x654309432583aa 0x1b463838686874b 0x90e01e820f0485)) (q (w 0x92a3dac4450c15 0x8cc11a82870086 0x198415a84f309c6 0x15c2119c0970536) (w 0x37211ac3290672 0x14f4344424b84fa 0xd4c2cf834d06a2 0x1ede07586d4850f)))) (q (q (q (w 0x1ee6043842b0979 0x18423ddc1990aa9 0x113433c47bd889a 0x1efe0d387ba8cf3) (w 0x11f43e0c7530a2d 0x1bee1e486fa8f87 0x118c23d827b0b65 0x26c07385c884f7)) (q (w 0x66424686108f8b 0x1e5607687948f8f 0x11da163c7a1058d 0xb0c099820f0246) (w 0x134c26b86930996 0x4dc260813a8267 0x1a9434c415582aa 0x5dc0aa84c908ef))) (q (q (w 0x10ac14d81330d86 0x12c163809d072a 0x1a4c3d84133810e 0xad400184ef025e) (w 0xe4409581f9041a 0x180c3088133021a 0xab41c58609062e 0x21c21584430536)) (q (w 0x12d2095c42d08c2 0x21c21580bd08ee 0x27416082328267 0x180c308804b0266) (w 0x4ac1ac83570de2 0x21c215842d08c2 0x6642eb83c30bfe 0x1b0c0bb813a8257)))))) (q (q (q (q (q (w 0x4ce26684ad026e 0xe1c39483290de9 0x4de37f85910672 0x10b409dc3170e85) (w 0x1e842e842338c12 0x8ec0d584da8583 0x14ac1f0810f0736 0x184425681330a22)) (q (w 0xb0c28084fd09fe 0x1b7c0fe849f0886 0x25c04e842b0426 0x17fc301804b0582) (w 0x1982099c29b010e 0x1b7c099835906ae 0x12c160809d012e 0x182c04bc6030426))) (q (q (w 0x21c215829b0466 0x4ae2eb85ff0256 0x110c04d835b058d 0x6ae0f586608267) (w 0x17b2095c1990255 0x66409581eb833e 0x4ae3df81a50f8e 0x8ce37f87290b21)) (q (w 0x8cc09b83610da5 0x3842e441378b22 0x110c04d835b0467 0x4de19c81368477) (w 0x21c215829b012d 0xc5c09b40978bfe 0x19e4305823b012e 0x4ac22684490c12)))) (q (q (q (w 0x175c3df80870f8e 0x25e095844d034a 0x25c095844d03d5 0x4ae1a987c4812f) (w 0x1f409bc3210da5 0x127429d41eb885a 0x27427b84ad0587 0x1edc26f815306a7)) (q (w 0x7ac0d782af0376 0x1d4c28b85b304f6 0xa6c2ff86170b5e 0x6640f5c0870856) (w 0x175a1acc7bf012e 0x6941ac839b8332 0x9ec190855886b3 0x1f43a985170b66))) (q (q (w 0x10b40cf85fd0b56 0x127e0cc85ec88ef 0xd6404b8477037a 0x111c226861686b3) (w 0xd6604b835908ef 0x145c194827b0da5 0x1f40cc85af0c12 0x26c11944c1885a)) (q (w 0xf942c887b50467 0x16cc0dd8541069a 0x16bc30482af08f6 0x1304231819903ba) (w 0x1efc04385270ea6 0x127a0eec359012e 0x11dc0ee82af833e 0xfc24c4097812e))))) (q (q (q (q (w 0x21c21582c70596 0x7760cc860c807f 0x69c3604097812e 0x6640f585d686b3) (w 0x6940d387c70f76 0xc5c30141eb855e 0xefc30844778c12 0x175c30483170c06)) (q (w 0x7ac0cc81a508c2 0x7ae04b83ad085a 0x118622684490c15 0x175c23083b30f79) (w 0x7ac04b844d034a 0xc842b8409783ba 0xf940dd86af04ca 0x145c2d9879b04f6))) (q (q (w 0x7ae21985cb0ea6 0x15a4230c1970c25 0x126604b803108f7 0xe420f5c44f03d5) (w 0x127e219838d0a0e 0x1a2223dc09708f5 0xefc34044c183d6 0x81c08f839089a7)) (q (w 0x15441de8566823f 0x13f638c847a89af 0x6ec19080ff0d5d 0x16cc3cd827b07ca) (w 0x113c21987530a2e 0x153c2b184fd0ada 0x18441de86aa81ff 0x13fe38985dc89fb)))) (q (q (q (w 0x3fc27ec19709f9 0x19aa07fc49908f6 0x141e2f18499877a 0x14462f583bd0d09) (w 0x169c28bc3bd0b8d 0x240f8849e8a57 0x9ec190800f0026 0x99429587c10b66)) (q (w 0xe2c288844f0d5e 0x1e6a29dc3ad0866 0x153e3e081bb07ca 0x144629d85110a56) (w 0x14ee2fb83bd0ba9 0xc41db83af0165 0x15a059c0ff08f6 0x167a02bc0d500b2))) (q (q (w 0x3e407786650256 0x123419e866480b3 0xe8c0c7824a81ff 0x86c1b5812b8752) (w 0x199419c83290ae2 0x161411d848d0b3e 0x21c0ef81e701fe 0x4c40c081a908ae)) (q (w 0x63e1c583c50162 0x161411d848d09f1 0x79e221808700b2 0x72c0c681a30751) (w 0xe2c0c781e703d2 0x115c31c8681078a 0x2c409881810352 0x11d404b866d0166))))))) (q (q (q (q (q (q (w 0x13dc25d8794831b 0x13e407984df0a8a 0x1642c2823b0b3e 0x16622180870536) (w 0x25c336818d0981 0x179c04b83a481e7 0x3ce04b80f3031b 0xca419c871f00dd)) (q (w 0xf40228545052e 0x55e0ab8798831f 0x25c0d1c1930c25 0x25c07985f90397) (w 0x14040c7875e81e7 0x5f20f3c29b0592 0x64406e80d906c2 0x123433281e7012a))) (q (q (w 0xea43408163041e 0x110c1e2838b0a9a 0x161436c823b0b3e 0x78c0d4812d08ae) (w 0x4c40dd866d0c72 0x1b6411d859f038e 0x2c40de81c30b0a 0x17e402c85cb0382)) (q (w 0x2cc04b80f3037a 0x5f61d285e681b3 0x3cc2a7868901b2 0x36604b866d0b96) (w 0x1e72079c7b90bf1 0x18c0f3c545008a 0x13dc1b584bb01ba 0x3fc15985710b0a)))) (q (q (q (w 0x73434083290672 0x3cc04a809b0b3e 0x111414d86a30cca 0x6a402c80870856) (w 0x2cc05881310bf2 0xfa413f40f3812e 0xb342a2820f02de 0x1b542b884ef01d2)) (q (w 0xa6c19483390566 0x1bf419e8585072a 0x3fe2fc80870856 0x13dc03184bb03cd) (w 0xca419c82b30ae2 0x25406e833d0b0a 0x7a434083e101fe 0xd6c332859f039a))) (q (q (w 0x6a4079834d050e 0x4c414d847500b2 0x17e4043842b0162 0x12f2079c0b3012e) (w 0x1f207fc42b088a 0x26c2cf87930866 0x21c12d834d01fe 0x3cc344861301ff)) (q (w 0x72c04b80b30bf2 0x25c31c809702fa 0xd4c26f40f381b2 0x10ac14d87b702df) (w 0xa6c0b7803e8397 0x6ec0a9842b088a 0x189c0d785f90b96 0x70c2c286d90cee))))) (q (q (q (q (w 0x4a410b403f837a 0x10ac14d82cb0586 0x12bc3ce412987c2 0x18426c818f0a8a) (w 0x27406e82c303c6 0xd343408129012a 0x8ec2cf81c7007e 0x1bf421581c100b2)) (q (w 0x6ec0a981cb0cca 0x1b642c285f90b96 0x189c0d781bd0386 0x36407980b30cee) (w 0x167a01fc0970c72 0x96c307834d0466 0x72c332803f0d12 0x111431386770c26))) (q (q (w 0x2cc36c81af01b2 0x6f42fc81c30b0a 0x172c07981bb02a6 0xfe04b818d012e) (w 0xe8a030c08707f9 0x1aec10d836b0496 0x3d40e683390652 0x126422b859d0716)) (q (w 0x198c1db83bd075a 0x1c4c24c85110916 0x18404a809b0c22 0xedc1de81310302) (w 0xef42fb40618062 0x198c1de84c281b3 0x1840c980d881e7 0x18601883bd0c22)))) (q (q (q (w 0x4aa079c3bd01e5 0xce419486bb0436 0x16741c580f5039a 0xd44331861108ae) (w 0x1c4c24c851106b6 0xef409883ad0302 0x1841a68031076e 0xce4194868e8253)) (q (w 0x17a095c15902e6 0xe9c19c81730e3a 0x88c019803702ae 0x36c06e807b0a12) (w 0x7a407980d10256 0x46c07a811f038e 0xeb424c859d0716 0x10dc1a683b70262))) (q (q (w 0xd6c23a812901b2 0x145c03083510cc6 0xc43898031077a 0x113c3e085b280bf) (w 0xd3402f85070d0a 0xedc1de813100c2 0x141a02fc0310a2e 0x11c43b840618a22)) (q (w 0xeb428384330716 0x17c01881bd0382 0x17e0188131076e 0x4c004800f09b9) (w 0x3460ca861080f7 0x3ce02f80d98bca 0x179208dc09b0dfd 0x1224079411f8336)))))) (q (q (q (q (q (w 0x9ec132813681e7 0x10cc3e086af08fa 0x185c3468463089e 0x3641d78061032a) (w 0x99404241298062 0x113c357832904f6 0x141c2f585e10f82 0xebc24a819b086e)) (q (w 0x4a606c81290062 0x10cc20f83230555 0x174c2e08463089e 0x4a400881090216) (w 0xab407980d9075e 0xfc02f8031057e 0x13540c141298166 0x1841d785e48257))) (q (q (w 0x185c2a7868c80c3 0x17c0188061032a 0xfc09480f3037a 0x6542d740618166) (w 0x2cc02f80610b4e 0x54c161403f807e 0x1861b5874c80bf 0x2543518665046a)) (q (w 0xab4116831f058e 0x73402c8443057e 0x12c099859f0c26 0x2cc05885f9010e) (w 0x50a079c03f012e 0x7ec25d8693012a 0xeac27b84ef00c2 0xce414086990ae2)))) (q (q (q (w 0xd5c33283870652 0xc7c14d834d06a2 0x2c415f82ad045a 0x167c31386770886) (w 0x1a041df80f30266 0x4cc2cf8613039a 0x10ac01f804b00b2 0x2cc04b85f9010e)) (q (w 0x36202cc097031a 0xc4030c3bb0782 0x68c02cc03f00b2 0xf0408f40f3812e) (w 0x16407980310776 0x72c3324059807e 0x6ec307858502a6 0x3fc2cf81af0386))) (q (q (w 0x19b4160809b0c26 0x19dc14d804b03d6 0x17e404385cb0c4e 0x25c34481a302fa) (w 0x16602c803f0166 0x1640188061007d 0x16610086c6807f 0x1860bc817707a9)) (q (w 0xaa04bc3eb0dc9 0x1aea015c4c909f6 0x2ce29e837106f2 0x127a04bc27b012d) (w 0xf4c00e40f3841a 0x3fe1f2854c803b 0x188208fc42d00f9 0x10bc09d4129860a))))) (q (q (q (q (w 0x4de0f7852e8267 0x1b7209dc4250ed1 0x20438741438856 0xee4335415785de) (w 0xb8c3dd416f877e 0x6420b9c1a7007e 0x1c6a0bcc40f0832 0xa34004418d807a)) (q (w 0x65c2b4418f8526 0x184c0b9803f05c6 0xda4393417382e6 0xb8c16e85608337) (w 0xf0c1f1803a8383 0xedc2f2403b8716 0xef42c641cb875e 0x1cf427f41e78b3a))) (q (q (w 0xd7c35d41eb8e26 0x18dc1d7863483df 0x5cc170803e841f 0xcb419f8084807f) (w 0x85e0cc860482e7 0x6ea10dc1cf04f5 0x5dc0c3405f80be 0x5d40c8415582aa)) (q (w 0x12b4266815482ef 0xdac03180dc82ab 0xca419c84ea81bb 0x88e1ec81c4830f) (w 0x8ce196833f0ae1 0x8ee196833f0029 0x92e0d881b309a1 0x3a13fc2ef0e19)))) (q (q (q (w 0x86a12ec25d04e2 0x134300428188a6 0x104c35c808f0c52 0x16d4101877304f6) (w 0x123434487c10466 0x15a42e586390d02 0xb9417382e905b6 0x15b4353869e850f)) (q (w 0xb941ac82db034e 0xa1e17482e7050e 0x8c2155c7c104f5 0x122c2e642c1892a) (w 0x8ca165c7a5058f 0x86c308423386f2 0x113c196833f0d76 0xb0616084608437))) (q (q (w 0xcb41bd84530c25 0x172c1be82bf0f82 0x184c12d82330596 0x3440e542338596) (w 0x19ac2b3842502ae 0x184419f80b281a3 0xd0c2c180d10b3a 0xb0411984950436)) (q (w 0x2bc0b540b38596 0x2be08481070b5e 0x2cc24a81010bed 0x1514023863881a3) (w 0x41e0d185f88203 0xdea059c0b301a2 0x111c1be82bf065a 0x1f0415f80ae81a3))))))))) (q (q (q (q (q (q (q (q (w 0x2be05981a701a2 0x12ec0d2862d02e5 0x1ec144837f0a16 0x7c40fa872d0626) (w 0xa3c04080eb0126 0x95c0098009001e 0xd0c19f823b0d76 0xd34223827b034e)) (q (w 0x3460ea874106e2 0xdc4068833f0ab1 0x111c0ea874104f6 0x2be0598287015e) (w 0x2ca068c12b0181 0x1842057c0af0a4e 0x1f1c057412b8332 0x67c05940af8166))) (q (q (w 0xcfc29440af815e 0x74c3a540b3865a 0xbbc175855a82e7 0x74e14086088347) (w 0x19a2059c6690166 0x122405941d383a6 0x2ce05786650cc6 0x5ca10dc7190ad9)) (q (w 0xed4107417387ce 0x8ce24485d2841f 0x2ca11dc0790125 0x66430440b3866a) (w 0x2be05780b304f7 0x18d2059c25703e9 0x5be0b786370766 0x1742057c335015d)))) (q (q (q (w 0x125432242878806 0x191a160c03f015e 0x2bc32082c1042e 0x123432242c1807e) (w 0x61e140818685bb 0x1914244864b0c0a 0x2bc01f86470582 0x2bc01f82168583)) (q (w 0x61c32540af8582 0x18140cc86470912 0xf1412441878c8a 0x1441e682488583) (w 0xf72028c203062a 0xeec30142e5879a 0x240fa42e78c22 0xc8e10984ce85d3))) (q (q (w 0x7ba13cc27900dd 0x9dc1f541ef86d2 0x5e416c815f0742 0x114c23e847f082e) (w 0xd9418282ce86a3 0x197c3bd867a86a7 0xd4a1abc495091e 0xd6622c86f9082e)) (q (w 0x194433e83570ce5 0x7760ee86770c1a 0xd5e15082ff059d 0x11721adc7810ced) (w 0x6641ad43618f22 0xdc605480dc86b7 0x776306835b03b9 0x1aca1adc6bd0565))))) (q (q (q (q (w 0x10442b24379884e 0x122432d437b880a 0xbdc179855a8743 0x424085841e8747) (w 0x12c0ca85d48213 0x7fc070843b06c2 0x42e2f8858f0aea 0x7fe21d804506c1)) (q (w 0x55a1d2c35f0989 0x6bc02f4157884a 0xea61de865480bf 0x19121d5c219059d) (w 0xed63bd864b0912 0x18fc1da81990c8d 0x122432a43b5815e 0xed21e9c2810cb6))) (q (q (w 0x1c8c31c43b5866a 0x195a1eac2ad05ee 0xfc17b83dd8332 0x21c0c985f287c3) (w 0x10ac39c43e7807e 0xea422e43e98d4a 0x12d4257852107d2 0xfc2f9842b0bbe)) (q (w 0xe3c0a5877087d3 0x148c25c80d48297 0x193c0d7843d08ba 0x52c20a838b08e6) (w 0x16da02ac43300aa 0xe820a5c1e308ce 0x148c256805f0d5e 0xf14327843d08ba)))) (q (q (q (w 0x15fc0a5807100aa 0x17cc30e85bb067a 0x10cc2ef83a901fa 0xe8202ac2970caa) (w 0x1541eb86530502 0x10ac0ee83290caa 0xf405d80290be6 0x11429f804b0c62)) (q (w 0xf840c983e90182 0x157c1f381990cae 0xed401f81950bbe 0x6bc36d82b680ab) (w 0x1a94219814b03d2 0x10ac2dd845d0a3a 0xfc074853f01be 0x196c32b843b0752))) (q (q (w 0x165c0e6860f0332 0x177c19e857f01c2 0x157c1f383e1032a 0xed401f81930be6) (w 0xf4c329405580aa 0xfc194805507ae 0xed401f83dd076a 0xd8c18283aa80ab)) (q (w 0x40c0b386e080bf 0x6c431c81fb0356 0xa7c14e818500be 0x127415984030532) (w 0x12dc1fb86a50996 0x3a406085b1096a 0xcf411a858504d2 0x21c21580450c4e)))))) (q (q (q (q (q (w 0xfc0ee81930bf2 0x6642a28459076a 0x5a424b410380aa 0x14b41258125026a) (w 0xa7409b81850946 0x1a9426582b30806 0x12dc0fe81fb07ee 0x10ac06085b1096a)) (q (w 0xdc20a5c04b010e 0x52c070859f039a 0xd8c1c383050c72 0xcf411a858504d2) (w 0x3f438081930bf2 0xca4236837d0206 0x189c1da803f03ba 0x4d2081c0550332))) (q (q (w 0x1a040d8816d09b6 0x504336815300ae 0x11cc0d683d9078a 0x12740e885cb0c4e) (w 0x54c02b414b87ee 0x52a02bc1af0376 0x132c02b84730446 0x12cc25b81d100ee)) (q (w 0x151402280b7096a 0x13e400b86e30bf2 0x64c06680df01fa 0x102c20e829903ea) (w 0xe1c04a80a9082e 0x86402f86f705a6 0x9a41b1828d05ae 0xcf411a85850106)))) (q (q (q (w 0xfc0ee832906fa 0xb6c2e5862708b2 0x6542f3810307aa 0x15e1da80550332) (w 0x1bdc16986e303e9 0xc14146821900be 0x18e203bc36308b2 0x8d403b80cd89a6)) (q (w 0x15a402b85cb075a 0x1540cc81950bce 0x14d402485dc80af 0x37429b404986c2) (w 0x3d40e680a901d2 0xf04025810b06c2 0x1ebc2f885750876 0x1dec2a985fd0baa))) (q (q (w 0x15c1d1842300aa 0x6540c9833d0b7a 0x18941594103876a 0x132426586a50a3e) (w 0x3742a4410b8846 0x30407080e90b46 0xd5427b804b0976 0x10ec15985890c7a)) (q (w 0x14c206ec42307f2 0x5ec07080e50b6e 0x5e40c880010212 0x2f409a8123005a) (w 0x117429184bb06c2 0x1e3c31e402d82ca 0x6bc0f4802d0096 0x100c14c829f056e))))) (q (q (q (q (w 0x1a9408885ad0566 0x37422e851d0286 0xb61d1810b0846 0xadc25f81b30225) (w 0x7ec201829d09d2 0x1a9415882b303fa 0x10ec22e851d0286 0x17ac2ee85d904d2)) (q (w 0x37621180850ae6 0x12c2bd80e10b29 0x1e2429184bb017a 0x3842d1410988ba) (w 0xfe421d86d50b12 0x108c04a80a90212 0x12c07086d68227 0x162431e85a309ee))) (q (q (w 0x108c1fc843b0566 0xa4413c82d88247 0x12c0ef807b06c6 0xa641b08049007a) (w 0x117428e86a50566 0x44c01681cd0246 0xce408180dd08b2 0x1543bd832903ba)) (q (w 0x64c19e85bd0846 0xe8c01f81950866 0x166a03dc3b500ae 0x71401783d90e22) (w 0x734219858b0002 0x5413481aa805f 0xbc070809904d6 0x7e41ff829d00f6)))) (q (q (q (w 0x16b415882b300ea 0x1a94286810d0222 0x42428e851b0286 0xb40e6812308ba) (w 0xca41be80dd0226 0x1543bd845903ba 0xce402b83a30846 0x10cc0c9833d0b7a)) (q (w 0x40c1da803f032a 0x4d40b48566805b 0x128c020824b024a 0x100c14e8137030a) (w 0x44415882b303f6 0x14740a184ad0d4a 0x10ec134845d0a46 0x15442ad828f0a96))) (q (q (w 0x42c21185570ada 0x122017c3a303d6 0x37c07a80fd0246 0x7ac017802d01ba) (w 0xce419e85bd0206 0x77419483a30326 0x1543bd8195007e 0xb61da80570846)) (q (w 0xbe1aa81ff0a65 0x17c04a82990da9 0xbc042404185ae 0x64c2de83390082) (w 0x1dec22c81950652 0xbdc016842300aa 0x3f406f8057076a 0xd8c393402f81f2))))))) (q (q (q (q (q (q (w 0x11405f4041860a 0x1ebc3a280148093 0x12ec2c98193067a 0xb542918367012a) (w 0x186c0fa845d059e 0x3c00980090876 0xce4020835504ae 0x1dec22c8329005e)) (q (w 0x15401683050846 0x5602b83b505ee 0xbe1de83390d75 0x1dc01783390109) (w 0x65419483ad0a56 0xb602a802d00ae 0x15c01680150435 0x560cb80550ef6))) (q (q (w 0x1b4a016c4510d7d 0xbe1948339002a 0xd4a020c3630ead 0xbdc3c4405588a2) (w 0x1d617b836080af 0x1a1a03bc0030159 0x7c203dc0af090e 0x312042c0ab014a)) (q (w 0x3f4037409985f6 0xa400d813680df 0x2ec06082b10566 0x181c01f86048037) (w 0x3162498648817f 0x1a4c16685c30589 0x40e05785f281bb 0xe1a084c42f0df5)))) (q (q (q (w 0xd94016410b8612 0x44e1db845c805b 0x18a2085c3650215 0x1c0088199092a) (w 0x2bc38b4123801a 0x440918518824b 0x1462091c00d000e 0x3400381378332)) (q (w 0x49431441438022 0x44003800d0286 0x1c5c3bd8518824b 0x50c31481230b7e) (w 0x4400381250a26 0x50c3148233001a 0x1e0068011000e 0x362258307059d))) (q (q (w 0x1d6a008c4890c51 0x69c05641238096 0x34183836705aa 0x112c00381f503e6) (w 0x93c12887670332 0x46008800704aa 0x4428183650ea9 0x1c12a824f04a2)) (q (w 0x4bc22f82d4824b 0x1dbc1bb83eb015a 0x5fc09f81c908fa 0x11440cf81a50332) (w 0x7d40f981f7083e 0x140c228800704a2 0x13b20a1c0b10022 0x50c231814b8926))))) (q (q (q (q (w 0x52a0a1c0110a06 0x320a1c143085a 0x69c147400d86ca 0x7cc00685290286) (w 0x93c12a825103ea 0x360088503000e 0x49600681250c51 0xc242f7825b0159)) (q (w 0x1254247852909da 0x18a409282cf05b2 0x442818451001a 0x93c12881f304aa) (w 0x15c2006c00703ea 0x2bc276848f026e 0x954128800d0ca6 0x1592006c007049e))) (q (q (w 0x38a008c3c9085e 0x109c34340ad828e 0x2bc34340e3807e 0x4de04782bc824b) (w 0x50e35d80090019 0x51e14985250026 0x1a2a0a5c1b706f1 0x66434441658926)) (q (w 0x80c3a741678c2e 0x1c4139806882d3 0x5a435c406981ee 0xd74199835481ef) (w 0xb4c30b416986c6 0xaec0b483370126 0x5e4165866882f3 0x192c0c5802308b6)))) (q (q (q (w 0x59a0bcc49b02ce 0x62e334817b858e 0x942e980850c2d 0xa840bc8439057a) (w 0x116430b40258c96 0x5ec33481690dd6 0x62a012c64b004a 0x96325802505fe)) (q (w 0x21602582fd06c1 0x59c32d80af0905 0xf043bf4025804a 0x5a61ae877882cf) (w 0x8aa09bc205026d 0x5e6001804f0582 0xd220bdc2ed0645 0x220c5c24d04a6))) (q (q (w 0x12020d6c61b0432 0x80c00841b180f2 0x1920d9c4110666 0xc049416382c6) (w 0x72615785f8838b 0x8a20dcc1b903d1 0x58a036c06d0eea 0x8440d5416384fa)) (q (w 0x1a5434841cd842a 0x77e223813283a3 0x78e138826d03a1 0x112c18182a1059d) (w 0x80c20d801083e3 0xaaa008c3130d72 0x11443e141f788a2 0x27e1b2809e83ff)))))) (q (q (q (q (q (w 0x7ca027c04f0e6d 0x7c43b285a900f2 0x71600581c4840b 0x137a108c46902c1) (w 0x142c25680890d7a 0x1572044c5050d4a 0x1c2e3421b8e46 0x360068508800f)) (q (w 0x18ea111c2a708c9 0x123c2f44233891e 0x68c17e86308497 0x1d1a0d1c27f0cae) (w 0x13d4343424f8af2 0x3342f342558d02 0xfc32b40cd83d6 0x1e2c32241eb8c8e))) (q (q (w 0x22c047825084af 0x10607e80408117 0xb52047c0810f39 0xccc2b842698452) (w 0x32c06d426b864e 0x38e21180e28197 0x68a0e5c1cb0a0d 0x10cc02c41a38162)) (q (w 0x42e07d810a80b3 0x78a138c4690749 0x10f408941e386e6 0x5ee1dc817a8227) (w 0x742091c2f50245 0xbdc3ad41d186e6 0x75e00381d684e7 0x15a03ac42300e9)))) (q (q (q (w 0x56403240578846 0x1a0a032c07100d6 0xc2035c5e9077a 0xebc337415989fa) (w 0x9f601f861484f3 0x9f413fc48f0c21 0xb22147c19504fb 0xa6c21f82730486)) (q (w 0x12d401883ad05c2 0x53c1c6424389f6 0xdb40eb8407029f 0x26c0f380f5037e) (w 0x72c1c583ad012a 0x12ac12141e7839e 0x1aec100829303ce 0x120c247874904e2))) (q (q (w 0xb8414d845b01c6 0xe2c01f806b075a 0x9f40c9853b010e 0xc414784d70396) (w 0x9e4341406b82b2 0x3340ca82e681c7 0xc6035803108b6 0x1ae21481b70d39)) (q (w 0x11541c583c50d59 0x11441b28762819b 0x79e05785e882b3 0xe1a121c1e3070d) (w 0x87c337427984be 0x174434b812284fb 0x1134099428f8536 0xa662bc86668267))))) (q (q (q (q (w 0xa6437780310d0d 0x10ac36a42998d0e 0x18540cc8298854f 0x45608a84828533) (w 0xacc14e829f0355 0x123c0e441ab8562 0xf2436641c98bee 0xaee1e082368557)) (q (w 0x40e08181c90bf5 0x5060a084f10951 0xe341c98119079d 0xaf604a80568233) (w 0x17d4157872f0bf1 0x10e02182388583 0x7fa108c2530421 0xb0408183650b56))) (q (q (w 0x7242fd85fd08c6 0x7261e286e28207 0x17e42fb84890205 0x543034103855e) (w 0x1254326848f0cb2 0x6f408142398caa 0x113c234847c837b 0x5c40e380ca8583)) (q (w 0xdcc2ed40cb8b6e 0x196414c864882e3 0x7bc39386ba858f 0xb261b7821083df) (w 0x23a16ac44b0555 0x2da16cc06b09aa 0xc2c16a40b781ca 0xb8613286ba81cb)))) (q (q (q (w 0x1aea173c3370b05 0x15e4340432386de 0xc9c0f743298256 0xccc35d41ef8666) (w 0x6760ce81028673 0x120a1a9c69b0905 0x78423e41ef83de 0x2bc248868286ab)) (q (w 0x15e42f782ca86bb 0x7dc19082e086c3 0x1c23181ff0d5e 0xd9e0c9810285c3) (w 0xb2c170c43305c1 0x19540f282e086e3 0x4ac19482cb015e 0x6ec1b841e58cc6))) (q (q (w 0x2bc32a80cd025a 0xca433140cd800e 0x1c0dd82e0825b 0xada170c0af0caa) (w 0x19ac0ba81af087a 0xf940b581e900fe 0x254170815b02be 0x116437281950bca)) (q (w 0x18440e780af0caa 0x1e2406681ca80ff 0x1a1403f82a707f2 0x109430881950916) (w 0x1a043c280e705f6 0x96a03fc6370256 0xcfc16582810646 0x2bc32a807f0c8a)))))))) (q (q (q (q (q (q (q (w 0x7943318611025a 0xd9c30881ed0256 0xd8432a407f8c22 0x198c03f859d0d02) (w 0x1a04331835d0256 0x3d40f7407f8256 0xc3c17781db0b3a 0x148c25d80310c8a)) (q (w 0x184400a82e70206 0xce2066c0310c8a 0xeb4138838b0e92 0x44c22e84830cd6) (w 0xc43228193019a 0x1a0c210843f05de 0x3363408611002a 0xa8402f83270671))) (q (q (w 0x100c035405f88b2 0x40c19d858304ae 0x147425686a50326 0x108433581130a46) (w 0xbdc05880150d06 0x87c0e4406b8c8a 0x1ae182829300d6 0x1c0d683590905)) (q (w 0x16c032412d802a 0xf42c18543052e 0x9cc3a2804901be 0x40c26384bb00ae) (w 0x44c0c9859d0a46 0x72c04a80a9087a 0x94c09481690cd6 0x1a0c210806b025a)))) (q (q (q (w 0xc1409880b1002a 0xc32282f708b2 0x3202bc68100be 0xd4a02dc0ab014a) (w 0x17e18280150552 0x16c02f81150019 0x54066865500ae 0x179202bc6810c22)) (q (w 0x159c3088057032a 0x18dc308807f032e 0x10f432740578256 0x2bc11c405f887e) (w 0x1ae00f825080cb 0x181a03fc0af0c99 0x2963b08303015e 0x1b4c09f817f0445))) (q (q (w 0xc09782270242 0x2fc1c580f3000a 0xfb409e8770819b 0xe2c066824d07ae) (w 0x1b4c19887aa819b 0x1f042a785b3023e 0x3342d784490076 0x10bc22481a5033e)) (q (w 0xf0c1c585b906fa 0x1d8405280bf061a 0xc4c18580be8077 0xc4418380be814b) (w 0x1d84052803b0c12 0xfec01581548077 0xad435a84f70d4a 0x12841c781f9021a))))) (q (q (q (q (w 0x14e2015c29b085e 0x524010870b00e2 0xf4410684e303f2 0x99c13284f30aca) (w 0x40c05a802b0d32 0x1814213860d085e 0xefc2aa804b0c2a 0xe141c1819f0c22)) (q (w 0xc6416d838b072a 0xc1c23b85d70c0e 0x1d843048311062e 0x860d283c30076) (w 0x1852015c4e10561 0x8401d80718d9e 0x82400440218332 0x2961af82c08077))) (q (q (w 0x2d61f1822503a1 0xfca05fc48d02c9 0x97412340cd8516 0x1d2a079c245074e) (w 0x63c371411587c6 0xa3429282e8823f 0x2405941218526 0xcc01b80f28013)) (q (w 0xde00781428067 0x2ce19d87a30656 0x1afa01bc013006d 0x22079c3e306e6) (w 0xd1401b4009801e 0xda096c331001f 0x2d4097c32d067e 0x4fe1af8036816b)))) (q (q (q (w 0x50e18b819b0165 0x8440b0824d0695 0x1ecc00180f68293 0x84396804f0342) (w 0x16d410183c90636 0x556228821081ef 0x101c30c836502c1 0x9dc35f41658816)) (q (w 0x5a622883730d22 0x1e7a0b5c39b0e69 0x1e5c1254175811a 0x5ac2f0839b0bce) (w 0x123c0f3416b8bd6 0xe6c2f3816b0bbe 0x5ac0e785d682d7 0x9ba0b5c5e50bd6))) (q (q (w 0x1cc40b5417f8432 0x1b20b5c39b0bce 0x1c52036c25306de 0x78c085418f880e) (w 0x24e0c080928217 0x6a2081c4370205 0x60408241938302 0x66e0c0823a820b)) (q (w 0x60a0c0c1810389 0x11c047419f821e 0xb41f18234808f 0x1c0fb809e805b) (w 0xcd40f5802d013f 0xe1a016c1df0d0e 0x48420b841306aa 0x1e9c1938007054a)))))) (q (q (q (q (q (w 0x11b4008830f0d72 0x51a008c333005a 0xa6c358402d851a 0x4a40aa414785c6) (w 0x5561b28387005a 0x68615083010c31 0xc9c00981b105ad 0xd403540138666)) (q (w 0xa8410186b90482 0xdc01681ad06c6 0xccc1938305000e 0xfc14c40138026) (w 0x1ae1b28242806b 0xd6a03dc07b0d11 0x6a621583f70d4a 0x9a0d8c6e70cad))) (q (q (w 0x9e08e839302a2 0x9601284830e11 0x9c15683d10726 0x195a013c4390836) (w 0x15c0138065015e 0x105c1508733045a 0x87404581f30826 0xf241e2824d0482)) (q (w 0x16d402783150492 0x62a013c0070406 0x11fc012408b815e 0xab407881e10312) (w 0xc5415c80c30542 0x4f41f5822d00ae 0xccc1328393020a 0xe40bc83c9067e)))) (q (q (q (w 0x9241e282a10456 0x13c18a82030482 0x2421c819d000e 0x106c2da82a3004e) (w 0x97c1a4400980a2 0xa8c0048121004b 0xf42013c0070b6a 0xb94354811704c2)) (q (w 0x2420d82030872 0x121423c86888073 0x23407b8254809f 0x1c0048121004e) (w 0xe415085b50546 0x1c090824e804f 0x9c00485b50546 0x19405781b08013))) (q (q (w 0xda004c0090542 0xc9c19985250c02 0x16d4006804d0406 0x10e418a8009026e) (w 0xe61e2876a804f 0x90409783210049 0x284110817f05a2 0x93a012c04d062a)) (q (w 0x9c0128239015e 0xc5409b85b5001a 0x80c00481750872 0x1a1c243868880a3) (w 0xc8415582110cca 0x9b4097803706f6 0x9c0268039047a 0xc5409b85b5001a))))) (q (q (q (q (w 0x97c02882030872 0x124c34340398012 0x1994050c12f011b 0xf2404580c38d02) (w 0x6c40268039048a 0x34013802500a2 0x10e418a81370b6a 0x96101800902ea)) (q (w 0x9041e4821d0185 0x9c02880250492 0x80c2da800d009a 0x2418a8439026e) (w 0x9637486068013 0x199434083430119 0x124c0924027866e 0x1a02026c6650073))) (q (q (w 0x1d6405040518072 0x1a0403c861308b2 0x195c24083010542 0x1b24309407980a2) (w 0xc0400f8079001a 0x14432b84810542 0x7c049810680f3 0x1b4200fc0270012)) (q (w 0x1a0400f83350022 0x13a008c0790cca 0x15941bd872b082a 0x14c1e68643047e) (w 0xc9c016868100ce 0xccc00580050026 0xcd434384390012 0x199418782030022)))) (q (q (q (w 0xe1a004c39500f2 0x151407e87070f4e 0xc9c01686810012 0xc3c19a86870666) (w 0x19b2004c0790cca 0xccc19a80090cfe 0x80c21c80790cca 0x2e02686568013)) (q (w 0x184a008c1270585 0x1214344847f039e 0x9ac343827504ee 0xc9c0168241066a) (w 0x1a041018665061e 0x2634387a90012 0x1da00fc169025d 0xbcc10d4005800a))) (q (q (w 0xe8c317402788b6 0x141344027804e 0x4b43d540038006 0x198c16581ff03ee) (w 0x13610f8054800b 0x1f2027c1390cc9 0x1912029c103037a 0x121401a4055891e)) (q (w 0x1de0d2816a80cf 0x6b203cc3cb02d5 0x42a045c33f065a 0xdcc01b408d8612) (w 0x21c15e409386de 0x30e05786e68143 0xe2078c1470069 0x11441644039892a))))))) (q (q (q (q (q (q (w 0x3ce22780f281ef 0x552036c45100d9 0x118c0ff4103860a 0x42e17e82ba820f) (w 0xa3a044c42b0111 0x3bc065411785da 0x3be04382a68197 0xa6c01a842705bd)) (q (w 0x4961e6816a8243 0x5aa093c3c702d5 0x4c40824137832a 0x4e609883ce820b) (w 0x412098c1310325 0x12841c88105829a 0x4141c6413d885e 0x10e41c841058722))) (q (q (w 0x5361998036828f 0x20a8c115014a 0x1cc06a8019007e 0x16140d784b901a6) (w 0x20c05d80c10052 0xbc425d80b10386 0x13440a981ba8003 0x6f201fc5cb0cee)) (q (w 0x31c01f81450306 0x6403984a50002 0x2ec01480d501a6 0x70c2c280830182) (w 0x2c425d84ad0972 0x1902000c2f1035e 0xcbc29482f70682 0x190432686330342)))) (q (q (q (w 0x6617b82ef05fa 0x1584014c1970c11 0x69c33240198032 0x424332403f8032) (w 0x20e16d82aa80e7 0x2ee00c8665088e 0x1714063c3410a51 0x31a069c02100da)) (q (w 0x24410240c786e6 0x82c02d86088123 0x31c048843102ba 0x34c010806d0b7e) (w 0x18cc17a86410cca 0xb6c01f85610176 0x1cc319403f8032 0xb6c2b082ed00e7))) (q (q (w 0x69c00c803f0c9a 0x7a00cc0190cca 0x3dc294401f8542 0x123c33380b5067e) (w 0x42433286630342 0xc0cd875c807f 0x7c434883770a52 0x10c415084510e7e)) (q (w 0x8a2001c02100da 0x246126875d0302 0x24429481690315 0x1b40cc82af0006) (w 0xbf433280210862 0x6416d803f0c66 0xe15080290ac2 0xbb416d81090c65))))) (q (q (q (q (w 0xc32682ef0cca 0x1ca001c0290ac2 0xc32082f705ea 0xe16d80290ac2) (w 0x193422580830c65 0x199417a80b10382 0x1224334401985ee 0x199401fc6630006)) (q (w 0xb543324073855e 0x1da01fc2db007e 0x1ae439d8023027a 0x104420982030792) (w 0x64320807305b6 0xfc32682ef0cca 0xbbc04186648033 0x6601f864d0032))) (q (q (w 0x18cc17e827b0cc9 0x69c02740198032 0xc33480190ac2 0x41c19085288007) (w 0xeec1c5863300b2 0x199c03f80f30cc6 0x19a41d685bf0d6e 0x198c1d784890cba)) (q (w 0x1f41b785288033 0x153c0798433020e 0x1224334807f0b7e 0x8e331848f0cce) (w 0x16fc02981f70a51 0x12240e9403f80fe 0x13e331848f0cce 0x1d1415b809502ed)))) (q (q (q (w 0x6bc0e185810102 0xc3c185230976 0x64405086408007 0x7a4206843501be) (w 0x56c0af800300fa 0x11440e785a5012e 0xfc21e85ef0b32 0x182432e807f01ee)) (q (w 0x13c29480290ac2 0x19a403f802301ee 0x198c24784890cce 0x1f400240038032) (w 0x162a784630866 0x194156800708b6 0x125424586850af2 0x21406c40198006))) (q (q (w 0x64335820f087a 0x108c02b822d010e 0x1942f7859d01ce 0x125424586850af2) (w 0x1407b40198006 0x6402981f7006e 0x194003845b0ace 0x125424586850af2)) (q (w 0x125411882ad0006 0x7dc09740058006 0x15e403280050c8a 0x122c24a80070d0a) (w 0x27c11c40038006 0xba002c003015e 0x2bc11c800501e6 0x5438140058006)))))) (q (q (q (q (w 0x1dda002c0050006 0x66228836502b2 0x8e13f80050c29 0xa6002823300ad) (w 0x8e4163803100a9 0x8a018c0050006 0x99408c403f826e 0x73c1a8805b0076)) (q (w 0x101c20a845b0046 0xdc1b2845102c2 0x14241803101ee 0x18ac091403b8006) (w 0x19242b5804f8226 0x159a029c4250cde 0x123c322866b009e 0x2541b3842500a6))) (q (q (w 0xfc01181cf06a2 0xa401d808d004e 0x14241803106ca 0x1436240278006) (w 0x474104818e8077 0xf940a0804f87b6 0x105420b803700b6 0xd4408a847f080e)) (q (w 0x8c0e784c504e2 0xc0188365004e 0x9e0028483000e 0xd5c23f82770031) (w 0x661b282a105fe 0x59c1c4810d028d 0x7e41f783f1072e 0x19bc109817b0216)))) (q (q (w 0x148c26680050d06 0x1484272851b0a1a 0x1054199856480a7 0x26c2ce40558872) (w 0x7e402a854101ba 0x123c335870502f6 0x146c29084e500a6 0x8e4175805f0276)) (q (w 0x65c01d845b0272 0x114c0e78019026e 0x8c00180050906 0xd9c0148027041e) (w 0x298046 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,71949597335563681151716696958540447769),(1,1835129),(2,2072697),(3,163),(4,1135043459835043960),(5,1117015867252473969),(6,9798992004),(7,139102852333725),(8,3434472669206327475009080086338762692630839302),(9,123709488275657),(10,16980385975),(12,631423777459965941927145701566),(13,462830544345350766277167698487401334906900),(14,68010120926460533521105029),(15,1148557007697666261),(16,2040039),(17,1491065),(18,963870386418819095),(19,14228717689),(20,15436677241),(21,1481732661621325844),(22,123709689569481),(23,16980385998),(24,14363033721),(25,574474001738252496559116836999),(26,8322211925),(27,14631420108),(28,136347025940567),(29,10201538584),(31,991272),(32,1013428677844263057),(33,812120101089506725772176596997),(35,84628054328772926913060881),(36,84628054184645643940839441),(38,9408879932815282159817),(39,138002468020357),(40,136347495702615),(43,917576),(48,32702415023542671729326757736682542253991788879876),(51,69826572378197),(52,7637744766371566289032),(53,9408852906269715587232),(54,9408875425917187055816),(55,8301971678658546483336),(56,16912924769),(58,299617156656046248980019052552),(59,2039848),(60,16712015912),(61,1144050652847808599),(62,1148557009576632508),(68,13023797679539423191069),(69,9335020892328396644514),(71,84628054238687739957616648),(73,140202699579596),(76,1117009262330716185),(82,1148544913673773246),(83,9150409306713055330424),(86,1099002567047127213),(87,2072663),(89,15101182109),(91,84625951183758698876117000),(95,139654889087073),(97,16980582614),(98,1135023661914005588),(100,9408852906269715513494),(101,67101913865684573723173006),(102,911158025127214137755302232081),(104,217895582757038166813528195080),(113,1135033558257049705),(114,16711868617),(119,26599504347338681117515798),(120,1531271707766267929),(121,1148557008704299215),(123,140203169374423),(127,1148545463831945391),(128,9150485859658302169097),(129,1148541614467653792),(130,73753035303663857673084969),(131,1148557008100319394),(132,140204444418249),(138,1148544913673674942),(139,255041945365640239257001074710),(141,6715339975152680247319),(143,70125999554385140944257157),(144,1531271707766628372),(145,84627943648308485461057558),(146,15638011944),(147,128108608430120),(148,1040455223679312073),(149,2039920),(150,16980230301),(152,1116992773346992169),(153,136904298799287),(155,1499176),(159,1148541615004565708),(161,9408960997607634895005),(164,631425591586659710658405892252),(165,37782178872765186451062813),(166,123709689602254),(167,73753035303663861566382240),(168,1148544913673724094),(171,36573843357952170841579545),(177,131402243891334),(178,631423778013390787634328690889),(183,126457259827241),(184,9408956492909435781240),(185,140202833731759),(190,16643981352),(195,139103322144852),(198,8560262142083442728969),(207,11363464594522804396052),(209,1117010368754556953),(212,15384980920974245797908),(213,6896306499370463381959342223949830),(217,9298280545261616537801),(220,7010555477212431384733),(223,1148555359033942175),(227,105014904504479),(230,262474421489152474352848510994),(235,9408839371277886283926),(238,876630),(250,950348591616016516),(251,1148557007630491810),(267,16711843924),(283,812120101089506725772310945817),(284,14362288214),(309,1117016416941883512),(312,140202833830071),(316,1013431976446238880),(317,16711942240),(318,9298127397583772942438),(323,103366958002694579468787734),(341,136905708208329),(343,2039860),(344,1531272257522401300),(354,12617996333166656798742),(357,17047683169),(358,1022571721747150195846537592854),(361,999917878961954963),(364,309511608144956658305802051592),(366,116556756164692),(398,17047142525),(402,9408956494009014149240),(423,2576128492272046993798198600974340),(424,9408839394919399743638),(428,9408852905719020175543),(435,1499188),(462,139650191564913),(463,138555109138552),(506,1148541610709139598),(507,3416373),(516,139104060465309),(560,16644251768),(575,140203706269886),(577,17047715961),(592,1121526065158439108),(595,954875284611965065),(598,3547445),(600,12818825246),(605,3547417),(606,292188911588502819581324345364),(610,140204511576247),(613,3481897),(625,3481929),(627,138548666441752),(632,1148555905367113890),(636,1116981226327769118),(646,3383655),(650,3481969),(659,17047691390),(672,1148555360443572383),(679,1148557008704086178),(702,954848886466486293),(728,26599504284276740992434184),(731,102266460979345),(743,1116994974048518160),(759,140204712845471),(783,9150553435095270719608),(826,77078097798411661318832287),(841,3383639),(848,1148555360443490463),(850,3416405),(869,886400735277397600362400391175),(870,136905708339416),(883,16711860310),(886,7674638256168252850185),(887,16913473660),(889,103064763441275221303656456),(891,8191327264457543311495),(892,1148555359034204343),(912,1117002665260949529),(913,1117009261793714201),(914,1076486768202145926),(932,9408884439714182586569),(936,1148548761964232863),(950,1130525566757953671),(958,2150190453584401461496005454520324),(963,16040902799),(966,684608721716158485),(970,84628386437713650757304337),(979,9408956494009484279928),(982,138546988843105),(986,126456051982423),(989,16711352344),(991,2039832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14e08a80a5006d 0x8c01481cf02a1 0xc0028483004e 0x9e07c81b88047) (w 0xa6193836b006d 0xc3c1c383270059 0x1541b4813e80ab 0xc08180310666)) (q (w 0x15600284830046 0xe2c19387490299 0x161c0ab83ad01c6 0x15c01d848f0b42) (w 0x3d407c822d000a 0x4c11c805501f6 0x9f202cc0030046 0x185403a8359087a))) (q (q (w 0x15f43248547008a 0xc401d848f077a 0x8c116800500ae 0x3f407d80f901be) (w 0x164001803f00aa 0x1852001c0050906 0x1402b848f06ce 0xe0118003045a)) (q (w 0xddc0ec80a906a1 0x1db439282ce800b 0x114423e847f082e 0xa5414880368047) (w 0xee1a681068063 0x1c0fb80f7001d 0x3dc03e8036801f 0xfe00381f70866)))) (q (q (q (w 0x105413181250719 0x3e40a4834b04ca 0x15607b810302ca 0x47c154803303e9) (w 0x4a410f804d0192 0x4b41a34033860a 0x10cc083807d06de 0x13607980070a9e)) (q (w 0x15ba019c1270065 0x72007c5ef001e 0xda00ec0fd0b6e 0xfa01bc27900d6) (w 0x13401f4059835e 0x24c04582ce807f 0x1c1508451067e 0x6d40cf404d8602))) (q (q (w 0x5600a861280b7 0x7f4021405f873e 0x1600281308087 0x19614f829d0399) (w 0x1a82035c1c3007d 0xec1bf407388a2 0xa2406084bb0a16 0x39c31c87210096)) (q (w 0xee00385ef0b3e 0x12d41bf82850035 0x6a404484f704b2 0x6bc000834d02e2) (w 0x189c33b803f020e 0x17bc2cf80e70d02 0x10ac33280990102 0xec02680070c8e))))) (q (q (q (q (w 0x1a0424986870102 0x1aa000c6650596 0x1a1c00085850686 0x15a434082cb0926) (w 0x10a000c17d0cca 0x6200dc1fd0056 0x114430981cf02a2 0x5434384850d12)) (q (w 0x33200cc6810002 0x14542a2846f02da 0x12d425b801d0352 0x187c1ef812302c6) (w 0x11fc23580950156 0x73c13886f906a2 0x1a241b280050262 0x191c3918087090a))) (q (q (w 0x18e40be83bf0032 0x400a86870ad2 0x15200cc0070d02 0x1a2422883650066) (w 0x1a0400a8687090a 0x400c8013060a 0x1c0e3401d800e 0xce00384f08057)) (q (w 0x16da01dc0070ce9 0x1c065403f800e 0x1e00380268087 0x4d2013c045016d) (w 0x132c0c2805b0efa 0xecc25a84b707ee 0x2543368017004e 0xb4c1a8821f001a)))) (q (q (q (w 0x184c0e783590dee 0x15140db816d008a 0x167c07c80fd0b0a 0x1a241b280050206) (w 0x191c043801d090a 0x1a0400c8013060a 0x10a42b486270cee 0x118400080150d0e)) (q (w 0x1282002c0770003 0x1742048069094e 0x10c0f4802b07b2 0x4b41a2837500c6) (w 0x70c181853908be 0x8541a7400d8332 0xacc11b837f053e 0x12ec35284e30a16))) (q (q (w 0x3040fd84b5096e 0x4e00d804b0b62 0x3b42ce800d0b05 0x5606f80e701d6) (w 0xacc0d583ff0d95 0x12cc14186a50a1a 0x304009822f096a 0x4e220804b0b62)) (q (w 0x1e3400980150f59 0x19ac31186730c6e 0xb74215848d0ace 0x840b7830305b6) (w 0x5637982b08027 0x138c1598065046d 0x5425a84b70d4a 0x4c13d40178096)))))) (q (q (q (q (q (w 0x37c0064013860e 0x5bc21580170182 0x21c02582db0042 0x3ac2d18589017e) (w 0x5c3ca80c101ce 0x21c02582890856 0x19f4342863d0c96 0x4c2b686710cd2)) (q (w 0xb6c010800502de 0x3600083070606 0x8425a80590351 0x39c075800e8027) (w 0x181404380130182 0x3e0cc80210096 0xc0c16d81990aaa 0xc0c06286448027))) (q (q (w 0x19ac249866e8033 0x124c33d80168037 0x12c06086110512 0x105422f814e803b) (w 0x1cc1bb81d503ae 0x2540914027885e 0x7742c88017004e 0xafc144801503f2)) (q (w 0x7407380df0096 0x10ac04380210036 0x184416d81990032 0x840b784e70332) (w 0x66430140138026 0x1413d8013002b 0x160008307001a 0x422580790d99)))) (q (q (q (w 0x1234293400d800a 0x4c00f800e8027 0x1bba007c12b05f2 0x1eec095800f0926) (w 0x3e0028001001a 0x3e00780150001 0xc72009c33504f5 0x4c00cc6ef0332)) (q (w 0x182a009c001001e 0x23a00dc0210332 0x10429c828b002e 0x10ac04382f50aee) (w 0x6640c3833d005e 0x6c15f81dd0096 0x840b7812b0002 0x3c006801304f6))) (q (q (w 0x400c8001000a 0x400a80010f76 0x4007827a801b 0x8c0f08036801f) (w 0x3c010806d06ca 0x69c0008005001a 0x600080e50002 0x16000807b0cad)) (q (w 0x1a24002805f0cc9 0x40407480b8800b 0x454135400d8a8a 0x1994002866d039e) (w 0x1a0400086570072 0x12ec0918136801f 0x4842cf84f70136 0x191c18f8087064a))))) (q (q (q (q (w 0xe43328613001e 0x18e400286810cae 0x1e9a007c5690002 0x400540138666) (w 0x28c067400b8d02 0x167c27c83f501b6 0x11f4235827106fa 0x1bb200ac453039e)) (q (w 0x2e407e8031007e 0x38416684b3001a 0x161404080150136 0x432b82130346) (w 0x11f423582710c72 0x73c23f83df08a6 0x15a423f8787066e 0x18e434083b1072a))) (q (q (w 0x14007800b039e 0x1400580130c26 0x26c08b81368017 0xe433283250b3e) (w 0x184c0058647063e 0x432b8639001e 0x2e00286810ad2 0x432b80af0012)) (q (w 0xb140c680bc8013 0x40288656801b 0xcc0278104801f 0xe040064013880e) (w 0x13142cf834d0136 0x3fc10080130a82 0x1a4c09b838b078a 0xacc27b84ef0976)))) (q (q (q (w 0x191c043829b05c6 0x9c4029802d0012 0x184c0e7800f0cca 0x2bc22786870852) (w 0x15a400086570cda 0x52006c00b000a 0x35c1b687510f0e 0x3840774013839e)) (q (w 0x1614009859f0136 0x195c14d82e3072a 0x81c05640138002 0x5cc053803b000e) (w 0x101c20a80b307ea 0xdb43a881bf0f0e 0x1ba003c453039e 0x11fc23587870b9e))) (q (q (w 0x15141a6803d098a 0x26c02484bd017a 0x4c09b80070b3e 0x3c3328271005a) (w 0xb8c15984f70976 0x191c21580870536 0x111430981cf0012 0x195c005800d072a)) (q (w 0x1600285690002 0x444087850d00c1 0xb6406884b30802 0xee402580e9008e) (w 0xe62003c1b70102 0x100428784ad0022 0x3c40a581a909ee 0xa6c043842b036e))))))) (q (q (q (q (w 0xa1c0c24009806a 0x12d425983f70d26 0x65c002400b817a 0x406140058c26) (w 0x12006c071000a 0x36006800f8332 0x36006827b0009 0x4600280010dcd)) (q (w 0x1400080c30ddd 0xe1c19980288027 0x181418883270062 0x27401285390012) (w 0x84c00580070236 0x180c30582ed0096 0xdf4000816f0c1a 0x443da85ff0102))) (q (q (w 0x6dc21480050042 0x34002801300ee 0x1552003c0050332 0x6640038005034e) (w 0x1dc0024007800a 0xc5c0d982aa8013 0x42430b400b88da 0x2c18b860500ce)) (q (w 0x14008822d00ae 0x4c0068007001e 0x140cc8576800f 0x4ac0024007800e) (w 0x1c19b800c8017 0x3c10b8004801f 0xfd43c38750801f 0x9424286170962)))) (q (q (w 0x408b80950136 0x3400980050042 0x6c301800f0012 0x140cc80050022) (w 0xe72000c0050f7e 0x1c09980f90286 0x3400280010026 0xabc000c0030016)) (w 0x60008366800b 0x400180050c25 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h64 h92 h96 h110 h114 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u114 Z1750 114),(R u57 Z2927 57),(R Z4052 u27 27)⟩,⟨Z471,Z2011,(R Z3262 u128 128),(R Z4162 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2251,Z3724,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1288,(R u110 Z2462 110),Z3952,Z1288⟩⟩,⟨⟨(R u65 Z65 65),Z1800,(R u57 Z2947 57),Z4086⟩,⟨Z547,(R u121 Z2093 121),Z3322,Z547⟩,⟨Z930,(R u110 (R u101 Z2304 101) 110),Z3863,Z930⟩,⟨(R u92 Z1436 92),Z2639,Z3979,(R u92 Z1436 92)⟩⟩,⟨⟨Z151,Z1866,(R u57 Z3010 57),Z4115⟩,⟨(R Z591 u28 28),Z2188,Z3491,(R Z591 u28 28)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 Z2373 110),Z3913,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 Z1541 96),Z2667,Z4004,(R u96 Z1541 96)⟩⟩,⟨⟨Z334,(R u101 Z1934 101),(R Z3099 u128 128),Z4136⟩,⟨Z778,Z2226,Z3653,Z778⟩,⟨(R u85 Z1170 85),Z2412,Z3931,(R u85 Z1170 85)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z2811,Z4025,(R u96 (R u92 Z1638 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u114 Z1757 114),(R u121 Z2932 121),(R Z4056 u27 27)⟩,⟨Z478,Z2028,(R u64 Z3269 64),Z4166⟩,⟨(R u85 (R u65 Z873 65) 85),Z2256,Z3763,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1314 u28 28),Z2488,Z3960,(R Z1314 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),Z1814,(R u57 Z2953 57),Z4098⟩,⟨Z557,(R u121 Z2106 121),Z3328,Z557⟩,⟨Z946,(R u110 Z2358 110),Z3881,Z946⟩,⟨(R u92 Z1444 92),Z2644,Z3983,(R u92 Z1444 92)⟩⟩,⟨⟨Z160,Z1870,(R u121 Z3027 121),Z4122⟩,⟨Z622,Z2194,Z3509,Z622⟩,⟨(R u85 Z1106 85),(R u110 Z2379 110),Z3917,(R u85 Z1106 85)⟩,⟨(R u96 Z1583 96),(R u114 Z2687 114),Z4011,(R u96 Z1583 96)⟩⟩,⟨⟨Z400,Z1958,(R u121 Z3143 121),Z4140⟩,⟨Z788,Z2230,Z3665,Z788⟩,⟨Z1189,Z2416,Z3937,Z1189⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z2854 u120 120),Z4032,(R (R u96 Z1656 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1771,(R u121 Z2936 121),(R (R Z4061 u27 27) u120 120)⟩,⟨Z503,Z2046,(R u64 Z3276 64),Z503⟩,⟨Z897,Z2261,Z3789,Z897⟩,⟨Z1393,(R u114 Z2591 114),(R Z3965 u27 27),Z1393⟩⟩,⟨⟨(R u1 Z104 1),Z1822,(R u121 Z2975 121),Z4104⟩,⟨Z565,(R Z2139 u46 46),Z3427,Z565⟩,⟨Z989,(R u110 Z2365 110),Z3896,Z989⟩,⟨Z1506,Z2653,Z3992,Z1506⟩⟩,⟨⟨Z187,(R u101 Z1894 101),(R u121 Z3037 121),Z4127⟩,⟨Z671,Z2218,Z3524,Z671⟩,⟨(R u85 Z1112 85),Z2388,Z3922,(R u85 Z1112 85)⟩,⟨(R u96 Z1587 96),(R u101 (R u85 Z2736 85) 101),Z4015,(R u96 Z1587 96)⟩⟩,⟨⟨Z405,(R u101 Z1987 101),(R u110 Z3204 110),Z4153⟩,⟨(R u96 Z809 96),Z2236,Z3708,(R u96 Z809 96)⟩,⟨(R u96 Z1222 96),Z2424,Z3942,(R u96 Z1222 96)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u64 Z2879 64),Z4038,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1796,(R u121 Z2941 121),Z4080⟩,⟨Z517,Z2064,Z3317,Z517⟩,⟨(R u114 Z925 114),Z2268,Z3854,(R u114 Z925 114)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2618,Z3972,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1844,(R u121 (R u114 Z2980 114) 121),Z4111⟩,⟨Z587,(R u110 Z2150 110),Z3437,Z587⟩,⟨(R u21 Z1044 21),(R u110 Z2369 110),(R Z3902 u27 27),(R u21 Z1044 21)⟩,⟨(R u96 Z1529 96),Z2657,Z3997,(R u96 Z1529 96)⟩⟩,⟨⟨Z262,Z1905,(R u121 Z3041 121),Z4131⟩,⟨Z771,Z2222,Z3569,Z771⟩,⟨(R u85 Z1158 85),Z2399,Z3927,(R u85 Z1158 85)⟩,⟨Z1598,(R u114 Z2797 114),Z4020,Z1598⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1997 101),(R Z3258 u128 128),Z4157⟩,⟨(R u96 Z819 96),Z2241,Z3716,(R u96 Z819 96)⟩,⟨(R u57 Z1245 57),Z2428,Z3948,(R u57 Z1245 57)⟩,⟨Z1712,(R u57 Z2921 57),Z4047,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u114 Z1752 114),(R u57 Z2928 57),(R Z4053 u27 27)⟩,⟨Z472,Z2016,(R u64 Z3265 64),(R Z4163 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2252,Z3756,(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1309 u28 28),(R u110 Z2472 110),(R Z3957 u120 120),(R Z1309 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1801,(R u57 Z2949 57),(R Z4095 u120 120)⟩,⟨Z550,(R u121 Z2096 121),Z3323,Z550⟩,⟨Z936,(R u110 (R u101 Z2307 101) 110),Z3864,Z936⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2641,Z3980,(R u96 (R u92 Z1437 92) 96)⟩⟩,⟨⟨Z156,Z1867,(R u57 Z3011 57),Z4119⟩,⟨Z613,Z2191,Z3495,Z613⟩,⟨(R u21 Z1077 21),(R u110 Z2374 110),(R Z3914 u120 120),(R u21 Z1077 21)⟩,⟨(R u96 Z1542 96),(R u114 Z2675 114),Z4008,(R u96 Z1542 96)⟩⟩,⟨⟨Z335,(R u110 (R u101 Z1936 101) 110),(R u121 Z3132 121),(R Z4137 u120 120)⟩,⟨Z779,Z2227,Z3656,Z779⟩,⟨(R u85 Z1171 85),Z2413,Z3933,(R u85 Z1171 85)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z2849,Z4027,(R u96 (R u92 Z1643 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u114 Z1758 114),(R u121 Z2933 121),(R Z4058 u27 27)⟩,⟨Z489,Z2030,(R u64 Z3270 64),Z4167⟩,⟨(R u85 (R u65 Z875 65) 85),Z2257,Z3764,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1328 92),(R u121 (R u114 Z2516 114) 121),Z3962,(R u92 Z1328 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1817,(R u57 Z2956 57),Z4100⟩,⟨Z558,Z2112,Z3331,Z558⟩,⟨(R Z962 u27 27),(R u110 Z2359 110),Z3885,(R Z962 u27 27)⟩,⟨(R u21 Z1449 21),Z2645,Z3984,(R u21 Z1449 21)⟩⟩,⟨⟨Z161,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4123⟩,⟨Z647,Z2195,Z3512,Z647⟩,⟨(R u85 Z1108 85),(R u110 Z2380 110),Z3918,(R u85 Z1108 85)⟩,⟨(R u96 Z1584 96),(R u114 Z2688 114),Z4012,(R u96 Z1584 96)⟩⟩,⟨⟨Z401,(R u37 Z1969 37),(R u121 Z3144 121),(R Z4150 u120 120)⟩,⟨Z790,Z2231,Z3668,Z790⟩,⟨Z1195,Z2417,Z3938,Z1195⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z2855 u120 120),Z4033,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1773,(R u121 Z2937 121),(R Z4062 u27 27)⟩,⟨Z506,Z2048,(R u64 Z3278 64),Z506⟩,⟨(R Z906 u50 50),Z2263,Z3823,(R Z906 u50 50)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R u114 Z2592 114),Z3968,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨(R u65 Z116 65),Z1839,(R u121 (R u114 Z2977 114) 121),Z4105⟩,⟨Z566,(R Z2140 u46 46),Z3432,Z566⟩,⟨(R Z1013 u28 28),(R u110 Z2366 110),Z3899,(R Z1013 u28 28)⟩,⟨Z1517,Z2654,Z3994,Z1517⟩⟩,⟨⟨Z188,(R u101 Z1895 101),(R u121 Z3038 121),Z4128⟩,⟨(R Z694 u46 46),Z2219,Z3563,(R Z694 u46 46)⟩,⟨Z1129,Z2389,Z3923,Z1129⟩,⟨(R u96 Z1588 96),(R u101 (R u85 Z2742 85) 101),Z4016,(R u96 Z1588 96)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1988 101),(R Z3206 u128 128),(R Z4154 u120 120)⟩,⟨(R u96 Z811 96),Z2237,Z3712,(R u96 Z811 96)⟩,⟨(R Z1231 u120 120),Z2425,Z3943,(R Z1231 u120 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2882,Z4040,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1797,(R u121 Z2942 121),Z4082⟩,⟨Z519,(R u57 Z2067 57),Z3318,Z519⟩,⟨(R u114 Z927 114),Z2269,Z3858,(R u114 Z927 114)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z2619,Z3974,(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1846,(R u57 Z3000 57),Z4112⟩,⟨(R Z588 u28 28),(R u110 Z2156 110),Z3439,(R Z588 u28 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 Z2370 110),Z3905,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1530 96),Z2664,Z3998,(R u96 Z1530 96)⟩⟩,⟨⟨Z284,(R u37 Z1906 37),Z3052,Z4132⟩,⟨Z774,Z2223,Z3570,Z774⟩,⟨(R u85 Z1159 85),Z2401,Z3928,(R u85 Z1159 85)⟩,⟨Z1599,(R u114 Z2798 114),Z4021,Z1599⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1998 101),(R Z3259 u128 128),Z4158⟩,⟨(R u96 Z822 96),Z2242,Z3718,(R u96 Z822 96)⟩,⟨(R u121 Z1274 121),Z2430,Z3949,(R u121 Z1274 121)⟩,⟨Z1723,(R u57 Z2922 57),Z4048,Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1753,(R u121 Z2930 121),(R Z4054 u27 27)⟩,⟨Z474,Z2019,(R u64 Z3266 64),(R Z4164 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2254,Z3759,(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1311 u28 28),(R u110 Z2474 110),Z3958,(R Z1311 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1808,(R u57 Z2950 57),(R Z4096 u120 120)⟩,⟨Z554,(R u121 Z2100 121),Z3325,Z554⟩,⟨Z942,(R u110 (R u101 Z2311 101) 110),Z3868,Z942⟩,⟨(R u96 (R u92 Z1438 92) 96),Z2642,Z3981,(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨Z158,Z1868,(R u57 Z3013 57),(R Z4120 u120 120)⟩,⟨Z619,Z2192,Z3500,Z619⟩,⟨(R u21 Z1082 21),(R u110 Z2375 110),Z3915,(R u21 Z1082 21)⟩,⟨(R u96 Z1580 96),(R u114 Z2676 114),(R Z4009 u120 120),(R u96 Z1580 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u110 (R u101 Z1939 101) 110),(R u121 Z3137 121),Z4138⟩,⟨Z782,Z2228,Z3658,Z782⟩,⟨Z1182,Z2414,Z3935,Z1182⟩,⟨(R u96 (R u92 Z1644 92) 96),Z2850,(R Z4030 u120 120),(R u96 (R u92 Z1644 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1760,(R u121 Z2934 121),(R Z4059 u27 27)⟩,⟨Z498,Z2042,(R u64 Z3272 64),Z498⟩,⟨Z883,Z2259,Z3784,Z883⟩,⟨(R u92 Z1372 92),(R u114 Z2588 114),Z3963,(R u92 Z1372 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1818,(R u121 Z2973 121),Z4102⟩,⟨Z559,Z2117,Z3339,Z559⟩,⟨Z980,(R u110 Z2361 110),Z3891,Z980⟩,⟨Z1496,Z2647,(R Z3985 u27 27),Z1496⟩⟩,⟨⟨Z176,(R u101 Z1889 101),(R u121 Z3029 121),Z4124⟩,⟨(R Z666 u69 69),Z2201,Z3515,(R Z666 u69 69)⟩,⟨(R u85 Z1109 85),Z2382,Z3920,(R u85 Z1109 85)⟩,⟨(R u96 Z1585 96),(R u114 Z2689 114),Z4013,(R u96 Z1585 96)⟩⟩,⟨⟨Z403,(R u101 Z1985 101),Z3158,Z4151⟩,⟨Z795,Z2232,Z3670,Z795⟩,⟨Z1201,Z2418,Z3939,Z1201⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2856 u120 120),(R Z4034 u27 27),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1775,(R u121 Z2939 121),(R Z4063 u27 27)⟩,⟨Z512,Z2052,(R u64 Z3281 64),Z512⟩,⟨(R Z908 u50 50),Z2264,Z3829,(R Z908 u50 50)⟩,⟨(R u96 (R u92 Z1425 92) 96),Z2594,Z3969,(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨(R u65 Z118 65),Z1842,(R u121 Z2978 121),Z4107⟩,⟨Z567,Z2141,Z3433,Z567⟩,⟨(R Z1014 u28 28),(R u110 Z2367 110),Z3900,(R Z1014 u28 28)⟩,⟨Z1518,Z2655,Z3995,Z1518⟩⟩,⟨⟨Z247,(R u101 Z1898 101),(R u121 Z3039 121),(R Z4129 u120 120)⟩,⟨(R Z697 u46 46),Z2220,Z3564,(R Z697 u46 46)⟩,⟨(R u21 Z1130 21),Z2390,(R Z3924 u27 27),(R u21 Z1130 21)⟩,⟨(R u96 Z1589 96),(R u101 (R u85 Z2746 85) 101),Z4017,(R u96 Z1589 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1995 101),Z3211,(R Z4155 u120 120)⟩,⟨(R u96 Z813 96),Z2238,Z3713,(R u96 Z813 96)⟩,⟨Z1235,Z2426,Z3944,Z1235⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u57 Z2917 57),Z4041,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1798,(R u121 Z2944 121),Z4083⟩,⟨Z521,(R u57 Z2070 57),Z3319,Z521⟩,⟨(R u114 Z928 114),Z2271,Z3859,(R u114 Z928 114)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2630,(R Z3977 u120 120),(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨Z141,Z1850,(R u57 Z3001 57),Z4113⟩,⟨(R Z589 u28 28),Z2167,Z3452,(R Z589 u28 28)⟩,⟨(R u85 Z1060 85),(R u110 Z2371 110),Z3906,(R u85 Z1060 85)⟩,⟨(R u96 Z1539 96),Z2665,Z3999,(R u96 Z1539 96)⟩⟩,⟨⟨Z287,(R u101 Z1932 101),(R Z3076 u28 28),Z4134⟩,⟨Z775,Z2224,Z3620,Z775⟩,⟨(R u85 Z1166 85),Z2409,Z3929,(R u85 Z1166 85)⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z2803 u120 120),Z4022,(R u96 (R u92 Z1633 92) 96)⟩⟩,⟨⟨Z463,(R u101 Z2000 101),(R Z3260 u128 128),Z4160⟩,⟨(R u96 Z823 96),Z2243,Z3721,(R u96 Z823 96)⟩,⟨(R u121 Z1277 121),Z2435,Z3950,(R u121 Z1277 121)⟩,⟨Z1727,(R u57 Z2923 57),Z4049,Z1727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u114 Z1754 114),(R u121 Z2931 121),(R Z4055 u27 27)⟩,⟨Z475,Z2023,(R u64 Z3267 64),Z4165⟩,⟨(R u85 (R u65 Z868 65) 85),Z2255,Z3762,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1312 u28 28),(R Z2486 u128 128),Z3959,(R Z1312 u28 28)⟩⟩,⟨⟨Z87,Z1813,(R u57 Z2952 57),Z4097⟩,⟨Z555,(R u121 Z2102 121),Z3327,Z555⟩,⟨Z943,(R u110 Z2356 110),Z3875,Z943⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2643,Z3982,(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨Z159,Z1869,(R u121 Z3026 121),Z4121⟩,⟨Z621,Z2193,Z3501,Z621⟩,⟨(R u85 Z1103 85),(R u110 Z2377 110),Z3916,(R u85 Z1103 85)⟩,⟨(R u96 Z1582 96),Z2683,(R Z4010 u120 120),(R u96 Z1582 96)⟩⟩,⟨⟨Z353,(R u101 Z1941 101),(R u121 Z3138 121),Z4139⟩,⟨Z784,Z2229,Z3661,Z784⟩,⟨Z1188,Z2415,(R Z3936 u120 120),Z1188⟩,⟨(R u96 (R u92 Z1649 92) 96),Z2852,Z4031,(R u96 (R u92 Z1649 92) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1765,(R u121 Z2935 121),(R Z4060 u27 27)⟩,⟨Z500,Z2044,(R u64 Z3275 64),Z500⟩,⟨Z894,Z2260,Z3786,Z894⟩,⟨(R u92 Z1375 92),(R u114 Z2589 114),Z3964,(R u92 Z1375 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1819,(R u121 (R u114 Z2974 114) 121),Z4103⟩,⟨Z560,(R Z2138 u46 46),Z3401,Z560⟩,⟨Z983,(R u110 Z2362 110),Z3895,Z983⟩,⟨Z1500,Z2652,(R Z3986 u27 27),Z1500⟩⟩,⟨⟨Z182,(R u101 Z1890 101),(R u121 Z3036 121),Z4126⟩,⟨(R Z669 u69 69),Z2217,Z3521,(R Z669 u69 69)⟩,⟨(R u85 Z1111 85),Z2385,Z3921,(R u85 Z1111 85)⟩,⟨(R u96 Z1586 96),(R Z2698 u120 120),Z4014,(R u96 Z1586 96)⟩⟩,⟨⟨Z404,(R u101 Z1986 101),(R u64 Z3173 64),Z4152⟩,⟨(R u96 Z806 96),Z2233,Z3707,(R u96 Z806 96)⟩,⟨(R u96 Z1216 96),Z2420,Z3940,(R u96 Z1216 96)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u64 Z2867 64),Z4037,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z35,Z1785,(R u121 Z2940 121),(R Z4064 u27 27)⟩,⟨Z516,Z2055,(R u64 (R Z3290 u32 32) 64),Z516⟩,⟨(R u114 Z922 114),Z2266,Z3830,(R u114 Z922 114)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2615,Z3971,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1843,(R u121 Z2979 121),(R Z4110 u120 120)⟩,⟨(R Z586 u28 28),(R Z2143 u46 46),Z3436,(R Z586 u28 28)⟩,⟨(R Z1015 u28 28),(R u110 Z2368 110),Z3901,(R Z1015 u28 28)⟩,⟨Z1519,Z2656,Z3996,Z1519⟩⟩,⟨⟨Z261,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4130⟩,⟨Z724,Z2221,Z3568,Z724⟩,⟨(R u85 Z1156 85),Z2394,Z3926,(R u85 Z1156 85)⟩,⟨Z1595,(R u114 Z2796 114),(R Z4018 u27 27),Z1595⟩⟩,⟨⟨Z429,(R u101 Z1996 101),Z3237,Z4156⟩,⟨(R u96 Z817 96),Z2239,Z3715,(R u96 Z817 96)⟩,⟨(R u57 Z1242 57),Z2427,(R Z3945 u27 27),(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u57 Z2918 57),(R Z4046 u120 120),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1799,(R u121 Z2945 121),Z4084⟩,⟨(R Z538 u27 27),(R u57 Z2074 57),Z3321,(R Z538 u27 27)⟩,⟨(R u114 Z929 114),Z2273,Z3862,(R u114 Z929 114)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2636,Z3978,(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨Z149,Z1865,(R u57 Z3002 57),Z4114⟩,⟨(R Z590 u28 28),Z2170,Z3458,(R Z590 u28 28)⟩,⟨(R u85 Z1066 85),(R u110 Z2372 110),Z3908,(R u85 Z1066 85)⟩,⟨(R u96 Z1540 96),Z2666,Z4000,(R u96 Z1540 96)⟩⟩,⟨⟨(R Z298 u69 69),(R u110 (R u101 Z1933 101) 110),(R u92 Z3098 92),Z4135⟩,⟨Z777,Z2225,Z3632,Z777⟩,⟨(R u85 Z1168 85),Z2411,Z3930,(R u85 Z1168 85)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z2806,Z4024,(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨Z465,Z2009,(R Z3261 u128 128),Z4161⟩,⟨(R u21 (R u1 Z836 1) 21),Z2250,Z3722,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1282,(R Z2457 u46 46),Z3951,Z1282⟩,⟨(R Z1735 u50 50),(R u57 Z2926 57),(R Z4051 u27 27),(R Z1735 u50 50)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
