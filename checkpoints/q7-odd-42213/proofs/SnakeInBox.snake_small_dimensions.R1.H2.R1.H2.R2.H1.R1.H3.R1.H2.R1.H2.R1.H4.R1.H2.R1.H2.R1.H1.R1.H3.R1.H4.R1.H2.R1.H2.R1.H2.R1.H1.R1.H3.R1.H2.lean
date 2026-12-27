import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 12819226791) (lf 5839151123) (lf 8389599329)) (node (node (lf 17043571204103) (lf 136352864600136) (lf 17043571204103) (lf 17043571204103)) (lf 16711491737) (lf 139103053766813) (lf 3277117)) (node (lf 6715326495144419672198) (lf 581699) (lf 62129454243913) (lf 3219847)) (node (lf 55528088969221) (lf 1679555) (lf 1974385) (lf 98966650126366))) (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 91882494649641645491191824) (lf 999917878962077846) (lf 3383707)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 33539064504349) (lf 6376054863) (lf 3244363)) (node (lf 120407194837147) (lf 125907840344261) (lf 136904835916005) (lf 109960827043856)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 679987) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 123709622493337) (lf 3178785)) (node (node (lf 3557007365) (lf 15772467302) (lf 3557007365) (lf 3557007365)) (lf 139101174472885) (lf 123710025212113) (lf 3342685)) (node (lf 86441664369572614550798358) (lf 118211393167559) (lf 1925227) (lf 13087473688)) (node (lf 11879653513) (lf 14966989007) (lf 2040041) (lf 15302156388))) (node (node (node (lf 110510650499205) (lf 15435874371) (lf 110510650499205) (lf 110510650499205)) (lf 12282405033) (lf 53332555817045) (lf 3309867)) (node (lf 47832446984211) (lf 106115691405471) (lf 61029808365639) (lf 3285391)) (node (lf 35736342700049) (lf 12101532530700077023240) (lf 139104396091597) (lf 98966515908636)) (node (lf 4094009381) (lf 132505178595529) (lf 909375) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 6241820741) (lf 8120967233)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 1116998272785121432) (lf 139103322218701) (lf 3227973)) (node (lf 1677910025) (lf 1630403) (lf 57731273269289) (lf 3408255)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 132507192107185) (lf 13087522846))) (node (node (node (lf 882795696314450053) (lf 12214689846) (lf 882795696314450053) (lf 882795696314450053)) (lf 132504104607919) (lf 123709622509781) (lf 3522833)) (node (node (lf 1946361875) (lf 126458870415456) (lf 1946361875) (lf 1946361875)) (lf 68723839311925) (lf 123710025195679) (lf 3178833)) (node (lf 120409073901723) (lf 8412670172896167502018) (lf 132506789404841) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 2040021) (lf 12886237248))) (node (node (node (lf 22541666164743) (lf 136352327729216) (lf 22541666164743) (lf 22541666164743)) (lf 1387141674136125476) (lf 123709622395033) (lf 3309861)) (node (node (lf 10182836931263069306884) (lf 16108052592) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 103915996946589) (lf 123709958095056) (lf 3375461)) (node (lf 999886538786652302) (lf 127007083520135) (lf 1007723) (lf 123155503644696)) (node (lf 1433773) (lf 16040845519) (lf 8389615675) (lf 1335403))) (node (node (node (lf 110512261243017) (lf 16107724912) (lf 110512261243017) (lf 110512261243017)) (lf 16711688375) (lf 53332555767885) (lf 3391797)) (node (lf 87421443301523) (lf 105015911309471) (lf 13208337187768711561254) (lf 3391859)) (node (lf 303139) (lf 119311039013061) (lf 139104127590573) (lf 13087506460)) (node (lf 12684992653) (lf 123709085556937) (lf 1720442135247568958) (lf 123156577386536)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 26941189333009) (lf 52232641372183) (lf 3227907)) (node (node (lf 113811198828687) (lf 131955623329876) (lf 113811198828687) (lf 113811198828687)) (lf 8254890043) (lf 9298154428528259072156) (lf 3227975)) (node (lf 118757524684936) (lf 55531042054213) (lf 66527500738633) (lf 83572547584016)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 1085498367919587504) (lf 125354929586206))) (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 106114751766673) (lf 123709622509769) (lf 3408153)) (node (node (lf 5704491027) (lf 136354475212896) (lf 5704491027) (lf 5704491027)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 3490133)) (node (lf 981886983818403986) (lf 47834058006599) (lf 132506789388489) (lf 86871619387416)) (node (lf 10920940892388331929636) (lf 1695823) (lf 2072757) (lf 13423108168))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 1396149973036711958) (lf 9150593986187843240088) (lf 3375401)) (node (node (lf 30238247673875) (lf 16913358972) (lf 30238247673875) (lf 30238247673875)) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 18144022470681) (lf 8486430125394151096454) (lf 68727060930661) (lf 15771828248)) (node (lf 1925295) (lf 53331750412361) (lf 2072701) (lf 16643981347))) (node (node (node (lf 7379454317793767399556) (lf 16913031292) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12953493657) (lf 51132995575837) (lf 3359031)) (node (lf 118207768879239) (lf 1581121) (lf 130857454854310) (lf 3252619)) (node (lf 1351843) (lf 8560226109437932765320) (lf 7584211047) (lf 125354795368476)) (node (lf 3288719399) (lf 132505178579089) (lf 1024065) (lf 15771959336)))) (node (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 62125695672361) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 82209907429036952849072140) (lf 125358687682646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819325083) (lf 6510338135) (lf 3457353)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 66528037642281) (lf 100065222246416)) (node (lf 56628540203047) (lf 7315529805) (lf 1007715) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 132503030800529) (lf 119311441666201) (lf 3244315)) (node (node (lf 5704491033) (lf 15772450916) (lf 5704491033) (lf 5704491033)) (lf 103916399665309) (lf 1843297) (lf 3473751)) (node (lf 120958896808090) (lf 56630687948871) (lf 132506789159081) (lf 98966247473176)) (node (lf 11879653543) (lf 6375989319) (lf 1135043460841767092) (lf 14362632278))) (node (node (node (lf 40134926082057) (lf 15033172035) (lf 40134926082057) (lf 40134926082057)) (lf 12819292327) (lf 14832853147) (lf 3522857)) (node (lf 30238247673863) (lf 4228341815) (lf 13134550210374361710628) (lf 3539303)) (node (lf 53328528793617) (lf 12101532530700077023300) (lf 110016824881924623630434348) (lf 86871887822876)) (node (lf 1417261) (lf 62127843385361) (lf 139104127525053) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 125357748158536) (lf 112711552966797) (lf 112711552966797)) (lf 16711590041) (lf 123709890978005) (lf 3522871)) (node (lf 100615985488007) (lf 12953559217) (lf 1908841) (lf 3473785)) (node (lf 24741763391493) (lf 647245) (lf 132507192058063) (lf 136349911810076)) (node (lf 7449468967) (lf 5839167571) (lf 925793) (lf 100067638165556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 6107586579) (lf 8389402689)) (node (node (lf 25840603766799) (lf 138551887888456) (lf 25840603766799) (lf 25840603766799)) (lf 864791196094234776) (lf 123709890928845) (lf 3350935)) (node (lf 7896026205551422750854) (lf 680003) (lf 62129454243881) (lf 3416479)) (node (lf 55528894341157) (lf 1794253) (lf 62129856946225) (lf 100066161770526))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 106114751783081) (lf 122060287959190) (lf 3178761)) (node (node (lf 188435) (lf 136353804124246) (lf 188435) (lf 188435)) (lf 68723570860085) (lf 52232641437727) (lf 3260747)) (node (lf 120407060603027) (lf 125908377215173) (lf 128108608659657) (lf 116557896908816)) (node (lf 127005875364007) (lf 14832771277) (lf 1666398938913718322) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 12885778496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691405331) (lf 136903762026697) (lf 3244321)) (node (node (lf 5704491013) (lf 131956831289446) (lf 5704491013) (lf 5704491013)) (lf 106115557073053) (lf 123709890961617) (lf 3318163)) (node (lf 86441664369572614550765582) (lf 127007486189767) (lf 893035) (lf 109961363914776)) (node (lf 385069) (lf 14966972615) (lf 2040025) (lf 15435874339))) (node (node (node (lf 110511187370117) (lf 15436636262) (lf 110511187370117) (lf 110511187370117)) (lf 12282405017) (lf 68725718605909) (lf 3178801)) (node (lf 47830836371463) (lf 106115691372719) (lf 61029808136231) (lf 3342703)) (node (lf 87046201075363972919820312) (lf 12101532530700077006856) (lf 139104396091565) (lf 100066027552796)) (node (lf 4094009357) (lf 132506252353743) (lf 778303) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 1531274456545771588) (lf 3162371)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 1531963) (lf 123709890863261) (lf 3293509)) (node (lf 1261025489527685128) (lf 1613893) (lf 66528037642341) (lf 3441023)) (node (lf 8412526040113757855906) (lf 1925327) (lf 132507057856721) (lf 116558836432926))) (node (node (node (lf 1543577607) (lf 15772074038) (lf 1543577607) (lf 1543577607)) (lf 132503030849681) (lf 119311441764553) (lf 3178773)) (node (node (lf 3556974611) (lf 15033262176) (lf 3556974611) (lf 3556974611)) (lf 33538661785629) (lf 123710025162959) (lf 3375445)) (node (lf 120409073868947) (lf 8412634141899923931268) (lf 136904835915977) (lf 136349106503696)) (node (lf 1384489) (lf 13758931085) (lf 2039989) (lf 1335363))) (node (node (node (lf 40133852209159) (lf 138551351017536) (lf 40133852209159) (lf 40133852209159)) (lf 1499191) (lf 136904298930329) (lf 3211559)) (node (node (lf 10182981046451145162756) (lf 16643981419) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 139100905906333) (lf 123709958062288) (lf 3391845)) (node (lf 999903581552459926) (lf 127008023109831) (lf 1941739) (lf 125354526933016)) (node (lf 1417379) (lf 14966972559) (lf 1007707) (lf 1925283))) (node (node (node (lf 6198790635083801870468) (lf 16643981379) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282306713) (lf 68725987057749) (lf 3473717)) (node (lf 118207768879251) (lf 105015642808479) (lf 13208364209916567142438) (lf 3424627)) (node (lf 319523) (lf 114912455598217) (lf 8855504637150434525356) (lf 116558702215196)) (node (lf 15906349229) (lf 132505178579145) (lf 1024121) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 927837190414786694) (lf 136353669906516) (lf 927837190414786694) (lf 927837190414786694)) (lf 94905178124558541550665754) (lf 1826911) (lf 3342663)) (node (lf 1269787) (lf 46734143692805) (lf 66527500738601) (lf 85771570872336)) (node (lf 30239321546759) (lf 1679437) (lf 1085498367919390896) (lf 126454441230366))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (lf 132504104607917) (lf 136904298930391) (lf 3473689)) (node (node (lf 5704687635) (lf 138553498501216) (lf 5704687635) (lf 5704687635)) (lf 106115557187765) (lf 122609976598687) (lf 3539285)) (node (lf 981886983952621714) (lf 56630151028807) (lf 132506789388457) (lf 10200834072)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 1876181) (lf 14227767331))) (node (node (node (lf 22541666230281) (lf 14228676692) (lf 22541666230281) (lf 22541666230281)) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3408169)) (node (node (lf 47830433718291) (lf 136355548954736) (lf 47830433718291) (lf 47830433718291)) (lf 35738356211743) (lf 1876069) (lf 3359079)) (node (lf 18144022470673) (lf 8486466157489704943750) (lf 62129722662989) (lf 131951596797976)) (node (lf 1532067) (lf 53331750395977) (lf 8389615677) (lf 16644333688))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 16711688373) (lf 68725718556701) (lf 3408183)) (node (lf 118209782161559) (lf 4362592317) (lf 1071984270166769830) (lf 3375481)) (node (lf 1368227) (lf 8560262138234951729288) (lf 7449927759) (lf 126454307012636)) (node (lf 4228259887) (lf 132506252353737) (lf 991345) (lf 131952670539816)))) (node (node (node (node (lf 73733) (lf 13087719478) (lf 73733) (lf 73733)) (lf 35737416572945) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 936845489248256140) (lf 126458199326806) (lf 936845489248256140) (lf 936845489248256140)) (lf 104466222637210) (lf 6510338079) (lf 3490121)) (node (lf 10404369013426366930962) (lf 97926090784102505085681668) (lf 62129453998121) (lf 105562780467216)) (node (lf 56628540137479) (lf 6241755205) (lf 1007667) (lf 11274616867))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 132504104607889) (lf 136903762043033) (lf 3277083)) (node (node (lf 3556974597) (lf 131956697071716) (lf 3556974597) (lf 3556974597)) (lf 139100906021021) (lf 6510338129) (lf 3490135)) (node (lf 990895282651873420) (lf 56630687883271) (lf 9150666052579048063144) (lf 100065759117336)) (node (lf 128104984289447) (lf 7449731143) (lf 2039929) (lf 15033172003))) (node (node (node (lf 79791760533807327459983364) (lf 15033983072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819292311) (lf 14967070875) (lf 3162411)) (node (lf 47830433718279) (lf 4228309039) (lf 13134568226422339960868) (lf 3178861)) (node (lf 53330676293663) (lf 12101424440460528091144) (lf 139104396091621) (lf 10469269532)) (node (lf 3288703013) (lf 62128917192721) (lf 139104060407996) (lf 100066832859176))) (node (node (node (lf 918828891648401540) (lf 126457259802696) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953395353) (lf 139103322218715) (lf 3359035)) (node (lf 118208171532423) (lf 106115624304816) (lf 66527500755045) (lf 3506553)) (node (lf 55528357437477) (lf 745551) (lf 132507192058031) (lf 138548935098396)) (node (lf 7449600047) (lf 6107603027) (lf 925761) (lf 105565196386356))))) (node (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 1744981) (lf 8121098337)) (node (node (lf 9961593105864873598982) (lf 117661971955796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1116998272919437480) (lf 139103322218709) (lf 3547567)) (node (lf 1253401) (lf 811075) (lf 66527500755017) (lf 3359103)) (node (lf 55528894275589) (lf 1925325) (lf 132507192107241) (lf 105563719991326))) (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 118761685827734) (lf 3211535)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 35738221977645) (lf 6376054815) (lf 3293515)) (node (lf 120409073885339) (lf 117111478853765) (lf 136905372803303) (lf 125353990062096)) (node (lf 127005338427527) (lf 15906513101) (lf 2072825) (lf 12215148598))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 119311307448473) (lf 3326241)) (node (node (lf 5704687645) (lf 136354877866086) (lf 5704687645) (lf 5704687645)) (lf 139101174472877) (lf 1013431976714764496) (lf 3514795)) (node (lf 86441664369572064459407374) (lf 127008023060679) (lf 909419) (lf 116558433779736)) (node (lf 483375) (lf 16040714439) (lf 1024123) (lf 15436374118))) (node (node (node (lf 110512261111941) (lf 1925187) (lf 110512261111941) (lf 110512261111941)) (lf 12953510057) (lf 51133398294557) (lf 3326257)) (node (lf 47832447049751) (lf 106115691372703) (lf 13208364209916567371846) (lf 3482023)) (node (lf 87046201075363972919820304) (lf 128106595147973) (lf 132507057627309) (lf 105563585773596)) (node (lf 7315365933) (lf 123709085573265) (lf 8255168575) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 120960776315076) (lf 3187075)) (node (node (lf 96217938911367) (lf 14227955796) (lf 96217938911367) (lf 96217938911367)) (lf 4228358203) (lf 139103322218653) (lf 3342661)) (node (lf 14563877015) (lf 46734412161093) (lf 62129454227529) (lf 3506559)) (node (lf 1368103) (lf 1794243) (lf 132507057856689) (lf 117658348077086))) (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 106114751766697) (lf 136903762043093) (lf 3277077)) (node (node (lf 5704458259) (lf 15772418144) (lf 5704458259) (lf 5704458259)) (lf 68723570810925) (lf 123710025162911) (lf 3391829)) (node (lf 837756402579759250) (lf 8412670172895966150788) (lf 128108608430249) (lf 138548129792016)) (node (lf 22542605918217) (lf 15906611405) (lf 2072805) (lf 1597603))) (node (node (node (lf 40134925950983) (lf 13422362691) (lf 40134925950983) (lf 40134925950983)) (lf 34638307581975) (lf 136903761928345) (lf 3227943)) (node (node (lf 10182981059645553131524) (lf 16644923512) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 1564735) (lf 123709823844560) (lf 3457381)) (node (lf 999903581552459918) (lf 118211393151111) (lf 1958123) (lf 126454038577176)) (node (lf 1532077) (lf 8781650092566125265038) (lf 1007675) (lf 16107044899))) (node (node (node (lf 7379454313395251101828) (lf 16644595832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16711606425) (lf 53332555767837) (lf 3506485)) (node (lf 87421443301511) (lf 864796144299327662) (lf 131407143297191) (lf 3506547)) (node (lf 417827) (lf 8560262142083443769540) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 15906218125) (lf 132506252353741) (lf 1024113) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 927837191354310790) (lf 138552693194836) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819341499) (lf 53332690034775) (lf 3375433)) (node (lf 17044376608787) (lf 55530236715013) (lf 57731139051561) (lf 10939924496)) (node (lf 56628540153895) (lf 5436448837) (lf 1085498367650955440) (lf 15771877406))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 106114751733905) (lf 123709622509721) (lf 3490073)) (node (node (lf 1946361861) (lf 126459138850916) (lf 1946361861) (lf 1946361861)) (lf 106115557187741) (lf 1008928926708908190) (lf 3359063)) (node (lf 1286173) (lf 56630687899719) (lf 136905372803273) (lf 10939990040)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 1876149) (lf 14228414548))) (node (node (node (lf 40133852274697) (lf 14362001475) (lf 40133852274697) (lf 40133852274697)) (lf 1396149973036613654) (lf 6376104027) (lf 3457321)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 4362592311) (lf 13134568226422340206660) (lf 3408231)) (node (lf 18144022437905) (lf 1646665) (lf 68726792429645) (lf 136349643374616)) (node (lf 1925307) (lf 62128917192777) (lf 8389501021) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 12148088985) (lf 105181121531399715726917660) (lf 3473719)) (node (lf 118208171532435) (lf 4362575921) (lf 127558852591782) (lf 3408249)) (node (lf 1351717) (lf 8560262142083443769480) (lf 7449927727) (lf 10469859356)) (node (lf 7449485359) (lf 132506252353681) (lf 991329) (lf 136350717116456)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 62126769446953) (lf 119311441649815) (lf 3416479)) (node (node (lf 936845489248256136) (lf 14362173526) (lf 936845489248256136) (lf 936845489248256136)) (lf 1548349) (lf 6376087639) (lf 3539273)) (node (lf 87421711769747) (lf 97926681079912863791333380) (lf 66527500509225) (lf 9664225296)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 811091) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 123709622493385) (lf 3490079)) (node (node (lf 5704458245) (lf 136354743648356) (lf 5704458245) (lf 5704458245)) (lf 106115557138605) (lf 6510223393) (lf 3539287)) (node (lf 120958896808076) (lf 98531217785703672605851654) (lf 9150634525732254580904) (lf 105563317338136)) (node (lf 11342766217) (lf 5302181903) (lf 25233924200) (lf 15033720928))) (node (node (node (lf 110511187370119) (lf 15301640259) (lf 110511187370119) (lf 110511187370119)) (lf 104465886920854) (lf 122060556427418) (lf 3244331)) (node (lf 47832447000599) (lf 4228309023) (lf 1062977070777794724) (lf 3342701)) (node (lf 18143888220177) (lf 99135754491495030974873608) (lf 132507057823949) (lf 10940022812)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 1007711) (lf 105564391079976))) (node (node (node (lf 918828892453732493) (lf 15772221512) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711688361) (lf 123709890977949) (lf 3178813)) (node (lf 118209782210711) (lf 1597507) (lf 57731273498697) (lf 3539321)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 1080995317913600174) (lf 10940039198)) (node (lf 7449468943) (lf 5704933395) (lf 794689) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 6241820755) (lf 8121098305)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 1116992775226982552) (lf 123709890928797) (lf 3178821)) (node (lf 2214797335) (lf 1614019) (lf 66527500754985) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 132507192107217) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 106114751783057) (lf 122060220711062) (lf 3244303)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 35738221977629) (lf 123710025195735) (lf 3342667)) (node (lf 102815008776339) (lf 125907571875973) (lf 132506789404873) (lf 15771762704)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 2040037) (lf 12885426211))) (node (node (node (lf 22541129293831) (lf 131954281152576) (lf 22541129293831) (lf 22541129293831)) (lf 4094074917) (lf 136904298930377) (lf 3178789)) (node (node (lf 5704687621) (lf 138553901154406) (lf 5704687621) (lf 5704687621)) (lf 139101174472861) (lf 123709958095064) (lf 3342691)) (node (lf 122608365592731) (lf 118210990497927) (lf 876643) (lf 117657945423896)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 8389615707) (lf 1925155))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 12953510041) (lf 68725718605853) (lf 3375413)) (node (lf 47832446984199) (lf 106115691307167) (lf 13208364209916567371814) (lf 3359091)) (node (lf 1335331) (lf 128107668906183) (lf 139104127590605) (lf 10469531676)) (node (lf 15906250925) (lf 132505178595473) (lf 7449862207) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 35737416622121) (lf 1761367) (lf 3195139)) (node (node (lf 113810124955783) (lf 15772319828) (lf 113810124955783) (lf 113810124955783)) (lf 4094124083) (lf 139103053652125) (lf 3211591)) (node (lf 14563877001) (lf 55530505183301) (lf 62129454227497) (lf 3539327)) (node (lf 30239724216359) (lf 1925339) (lf 1085498367919587536) (lf 123155906297886))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 132503030833321) (lf 119311441764505) (lf 3375385)) (node (node (lf 3557007379) (lf 131956428636256) (lf 3557007379) (lf 3557007379)) (lf 68723570810909) (lf 123710025097375) (lf 3473749)) (node (lf 981871590655615122) (lf 1630279) (lf 136905372803301) (lf 85772107743256)) (node (lf 26940786663433) (lf 15906480269) (lf 2072789) (lf 13422362659))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 1396149973036711974) (lf 9150593986187843240136) (lf 3309863)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 4362592315) (lf 6913040483) (lf 3506533)) (node (lf 999903581552427150) (lf 7896134315035445444742) (lf 1941613) (lf 10201423896)) (node (lf 1433763) (lf 1712209) (lf 8255135803) (lf 16107462768))) (node (node (node (lf 7379454317793767399558) (lf 16912449603) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12953493673) (lf 68725718556749) (lf 3522869)) (node (lf 118208171548823) (lf 860289795624386718) (lf 130857454854342) (lf 3539315)) (node (lf 811043) (lf 7969930299079227113608) (lf 1957999) (lf 123155772080156)) (node (lf 1433647) (lf 123709085556881) (lf 1024097) (lf 11275165736)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 44533509529617) (lf 123159664394326) (lf 44533509529617) (lf 44533509529617)) (lf 12685107355) (lf 53332690001999) (lf 3408201)) (node (lf 32437673631771) (lf 55531042086981) (lf 66528037642313) (lf 98965710602256)) (node (lf 56627600613383) (lf 6241787981) (lf 1085497268139327664) (lf 136350046027806))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 136903762043081) (lf 3522841)) (node (node (lf 3557007385) (lf 15301697636) (lf 3557007385) (lf 3557007385)) (lf 139101174472891) (lf 1004422578034032798) (lf 3408215)) (node (lf 120956816408716) (lf 47833655336967) (lf 136905372803241) (lf 92369177608216)) (node (lf 10920940892388331913224) (lf 7449747535) (lf 1745077) (lf 14362001443))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 11437260579116744491030) (lf 14967087323) (lf 3506473)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 4362592303) (lf 13134568226422340206628) (lf 3457383)) (node (lf 35736342749209) (lf 40136939708425) (lf 68726792429613) (lf 138548666662936)) (node (lf 1053944579064430754) (lf 53331750363153) (lf 16980484317) (lf 16912769148))) (node (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (lf 16711590057) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 118209782145171) (lf 12953575601) (lf 130857387475110) (lf 3449251)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 110620845065368920025317422) (lf 15771861020)) (node (lf 4228243495) (lf 8855378520966094717072) (lf 991297) (lf 138549740404776)))) (node (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 62125695639569) (lf 122060287959238) (lf 3547567)) (node (node (lf 936845489248239752) (lf 15772336214) (lf 936845489248239752) (lf 936845489248239752)) (lf 35738222026805) (lf 52232909938719) (lf 3162443)) (node (lf 102815008792731) (lf 97926681115943859833552900) (lf 132506789404901) (lf 13087408144)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 811059) (lf 12080021539))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 136904298930389) (lf 3522847)) (node (node (lf 5704687641) (lf 138553766936676) (lf 5704687641) (lf 5704687641)) (lf 106115557138589) (lf 123710025212121) (lf 3277149)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 10201096216)) (node (lf 11879653541) (lf 14027448519) (lf 16712016089) (lf 15301640227))) (node (node (node (lf 110512261111943) (lf 15302418532) (lf 110512261111943) (lf 110512261111943)) (lf 12953510069) (lf 1810525) (lf 3260715)) (node (lf 47830836371475) (lf 106115691405495) (lf 1892455) (lf 3244399)) (node (lf 35736342732825) (lf 12101532526851584983048) (lf 132507057823917) (lf 92369446043676)) (node (lf 7315267629) (lf 123709085573321) (lf 909407) (lf 11274838056))) (node (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711688345) (lf 121510733455517) (lf 3244349)) (node (lf 118209782145159) (lf 565315) (lf 57731273498665) (lf 3187075)) (node (lf 55528894308389) (lf 1695949) (lf 1076488969238724782) (lf 92369580261406)) (node (lf 11879702695) (lf 6107619411) (lf 8389599345) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc246cc3f90829 0x1c0c36548db8a5a 0x188435a841891bb 0x2386085862f11bf) (w 0x1ad21d5c3ab00f5 0x239634a88e38e0e 0x18bc473c7070ce1 0xb6c0c7824e91d3)) (q (w 0x191c32e8187038e 0x182c308860d0c26 0x12a41c841878006 0x168420a4647895e) (w 0x23b611e825091d7 0x1c1c38248ef81ca 0x3a407680168e0b 0x12ac1a0842081d3))) (q (q (w 0x23c62cc85e881db 0x23ce42482810fb9 0x204440a855b1011 0x16ac2d888d691eb) (w 0x9d413887dc91ef 0xb8417381d684eb 0x23ee26784e491f3 0x23f6226844b10ed)) (q (w 0x23f445884491101 0x1d0c223874891fb 0x139247ec8fd0eaa 0x9fc47948f191e2) (w 0x23fc13d87f491ff 0x1b9c2d148f391e6 0x10e444b46e78c42 0x112443a490190ee)))) (q (q (q (w 0x1ae2480c901086a 0x1362481c6d70dca 0x1c0c35649058b3a 0x1f741358816920f) (w 0x99c13d87da9213 0x99439e49099212 0x2426484873b0e6e 0x1d52485c3450849)) (q (w 0x23cc39b873d04fa 0x243e2568422921b 0x244641b84491079 0x75a489c4fb114d) (w 0x9ec3bf4915845a 0x19c412749178f0a 0x246e1f984cc9233 0x24762d585a51029))) (q (q (w 0x224a48fc55b0bb5 0x248e2d289218b5e 0x9d43fd827b0fb1 0x16c42d7880284eb) (w 0x198436186a4924b 0x204a352c1c706fa 0x235a493c5b10b4a 0x167c26c49298bde)) (q (w 0x24b619784129257 0x24be1b983a106e9 0x5a498c7030cd1 0x20ba436c7d310da) (w 0x176a499c26b0502 0x228a49ac48f0ac2 0x21d2226c439089a 0x113622688810876))))) (q (q (q (q (w 0x176a49bc6c50d61 0x12b421049398a9e 0x24f638386d29277 0x17cc457493f8d92) (w 0x250e2f988469283 0x71a4a2c5fb11a5 0x17dc41e46618cc2 0x252622c84c6928f)) (q (w 0xf0c22b83a70721 0x11724a5c4cb099a 0x8dc2ca41238246 0x158c1178596929b) (w 0x253e2fb873c845f 0x1e263be8789002d 0x254607780f101d6 0x1ee442b80e90f19))) (q (q (w 0xb5412a40e992a2 0x25562d4887292a7 0x194a033c0670221 0x1af2334c6690e06) (w 0x255e33c841b0c3e 0x1c424acc4990825 0x1bc4308471180ae 0x2576001865d12b7)) (q (w 0xdf4001895b0d41 0x257e11e824892b7 0x1aac31086b512b1 0x1ab438186968d6b) (w 0x484240845c92c3 0x259611e824e92c7 0xaee15d82cb03ad 0xbb24b3c17f09b1)))) (q (q (q (w 0xbb60a781490532 0x135230cc61b0c31 0x1ab4365840b0b3a 0x1b1435d461b8c3a) (w 0x6c2356c6770c3b 0x1b2e28786bb82fe 0xaea4b4c2d512c9 0x17bc3ab496b8346)) (q (w 0x145426c496d8b4a 0xc4441b496f82fe 0xfe42094971907e 0x16540f3858e92e7) (w 0x25de356841892eb 0x25d62c789750ad9 0x6e60ff81b9034d 0x1a6a4bcc6ad04a5))) (q (q (w 0x187c31b469b8d8a 0x25ee188840a8c6f 0xa4bec0b90ec1 0x2462308c6130c22) (w 0x7fc17d46138c42 0xe942b642018402 0xd7a48cc5910b2a 0x47c0a5497f8a2a)) (q (w 0x25fe02c897e9303 0x260e40083111011 0x207641283111039 0x19e232cc61f0cb1) (w 0x187c33746798c3e 0x19be4ae81c68c3f 0x71a4aec3d506b1 0x167c127465d8cba)))))) (q (q (q (q (q (w 0x261e02c835e930b 0x75a350c6a106f9 0xae40eb42b38566 0x48422e42b98592) (w 0x262646e86968593 0x194a365c21d0d95 0x1b9434c498b91ba 0x25f24c6c6330d33)) (q (w 0x1cc09e497d817e 0x264606a8254931f 0x182e306860b0005 0x2642306c0bf1239) (w 0x1b9432a499385ba 0x26564bc84168cab 0x42a4cbc5fd1095 0x5cc0dc499981b2))) (q (q (w 0x20ec13488208373 0x267606b87829337 0x1fda4cfc23d04a5 0x17bc41849a18bde) (w 0x5fc28a81b29347 0x18843388252934b 0x1de03b813c8c43 0x26924c6c98d0215)) (q (w 0x12643f349a780b2 0x1b1436784da9353 0x26b638386509357 0x48409c46718ce2) (w 0x95e33c8256935f 0xaca4d8c2030125 0xe942c842b3857a 0x80c04a42bd8b2a)))) (q (q (q (w 0x26ce02c81b4812b 0x17b440849b58a36 0xcd42528418936f 0x105c2ce84e49373) (w 0x26f605c87629377 0x14ea4dfc5ed11ad 0x10c41b7837307e6 0x270629084f48a77)) (q (w 0x107a4e1c96106c5 0x3dc21249c5894e 0x1640298720938f 0x16a44be88029393) (w 0xad416181d69397 0x27362ce84e8856b 0xd7a4e7c5b51179 0x17b43a949d191ca))) (q (q (w 0x27561f484cc93a7 0x14d446449d78912 0x191c3c049d990fa 0x1b5a323c7ff101e) (w 0xf8c26546d78dca 0x277625684ca93b7 0x277e1f184ab0995 0x131a4f0c48b0999)) (q (w 0x1b4a4f1c4a708fa 0x20c33746d3935a 0x50c08b81150102 0x17a2040c1530282) (w 0xcbc27b40838b36 0x45e1e784cc822b 0x22420a1c9b71239 0x12943cc41538bda))))) (q (q (q (q (w 0x26ac35849ad914a 0x26ae2f688c88d63 0x105a366c6e50d99 0x17ac3ab46e5939a) (w 0x279647186f2939b 0x1d4a4f3c11f0535 0x47c09c49e98be6 0x27b62f5889493d7)) (q (w 0x231a4f7c5eb1105 0x17ac41849f18bd6 0x27d601b84f493e7 0xa1d2c3a50999) (w 0x15c1b146198c32 0x146428988ba93ef 0x27ee2f588d093f3 0x212a4fec5f11091))) (q (q (w 0x28062d889ff8bd6 0x40a501c4cf09cd 0x1ca2003c007000a 0x13a2081c21d0436) (w 0x1ca619a821d899e 0x2242502c33506bd 0xdd2503c723043e 0x1d5a504c3f30a4e)) (q (w 0x17ec3a94a0b8be2 0x283e2f587d6941b 0x2042508c5ab0fa5 0x17ac40a4a138be6) (w 0xb1415b81d6942b 0x28662d688bc942f 0x247250dc3350825 0x87c4234a1d8be2)))) (q (q (q (w 0x1a1431f471b8e36 0x1ac6358840a8c7f 0x20c2504c3491411 0x22fa50fc79901ca) (w 0xeaa510c8830622 0xe404a4027804e 0xeae01c89b0812b 0xd4a2bfc54d0afd)) (q (w 0xc241a843538612 0xd3e184834e86a3 0xcb2194c3070651 0xc1c195432d860e) (w 0x3b621880ec8657 0x6a20d3c173034d 0x15342be41a982e6 0x15ae2a5856a8afb))) (q (q (w 0x62a2b6c54b0ad9 0x150c2ac417182e2 0x6760b5819c8317 0x67a0d0c16b0341) (w 0xbfc18f419f82d6 0xc7617f831c863f 0xcf219fc301067d 0xbfc18d433d8602)) (q (w 0x15662a285768637 0x622268c54709a1 0x13f4394418982d2 0x1ca62dd88fe8aef) (w 0x252a47fc0d71371 0x16ac4e5494b860e 0x61e0b481869363 0xa30bc6170005))))))) (q (q (q (q (q (q (w 0x1854001460f8c1e 0x185632d81c68007 0xa4a0e3c65f038d 0x1a7c1be42938cf6) (w 0x197e351837c8cb7 0x13421bec6a706f9 0x1ba42d144d18d8e 0x1a7e37585a28cf7)) (q (w 0x168a351c6ef0b45 0x1c1c14945a38dda 0x19ee381867a8527 0x18d234fc6f70d3d) (w 0x1b1431e46358d8a 0x18a634286288c7b 0x196a30ac6ff0c29 0x1c04307465b8dfe))) (q (q (w 0x1936378864c8c1f 0x1a42342c6f10d11 0x1b8400146898de2 0x71e37081c68007) (w 0x1a2a32fc6e10cbd 0x1b0c30b468b8d86 0x191634186448c2f 0x5a332c6830cc9)) (q (w 0xc1c00b4387870e 0xbf617e8016860f 0x5a184c309002d 0xe3400b43818702) (w 0x1a0e3f08016871b 0x5a348c85f002d 0x214c00b46a7909e 0x1b1641a80168d87)))) (q (q (q (w 0x5a363c871002d 0x215c00b46e190d2 0x1bae40d80168dd3 0x5a376c863002d) (w 0x216c00b46ef8e82 0x1bde3ff80168de3 0x5a37fc71f002d 0x541c840178ed2)) (q (w 0x1c063d68390802b 0xe42005c00b0721 0x1f2c38040118022 0xbf63d582fc8723) (w 0x1a0a268c16f09a1 0x1f0434846838f3a 0x1a9e3d886a68d23 0x1b12361c7b50d85))) (q (q (w 0x1f5c36346c58f52 0x1b863e786e08d8f 0x1baa374c7b90dd1 0x1f1437646eb8f4a) (w 0x1bbe39a86ee8ddb 0x1bda378c7bd0de1 0x1c5437f46f78f42 0x5e3ae80168dff)) (q (w 0x922380c17f09b5 0x2822381c17f1256 0x144c43c405d80ba 0x237438147078a3a) (w 0x5443647039262 0x1c56466800b0022 0x14c41f9832706ed 0xb4c0728250864f))))) (q (q (q (q (w 0x1d0633c82508e3f 0xdd23aec2dd11dd 0x1a923b4c3f30a72 0x13642a181df073a) (w 0xcdc30847a589ae 0x1eb620a84190802 0x1ec6285851710f1 0x1f3e444851110e5)) (q (w 0x20223f0c3e30989 0x220a3ffc8010a22 0xc6a40dc8bf0a22 0xfec4ad46878d0e) (w 0x65c337483587fa 0x89c0eb41918322 0x34430842278462 0x2960528118909f))) (q (q (w 0x6c2429c1951405 0x258a42bc16b02d2 0x154c4ad485b8962 0x90c12845538302) (w 0x218e32a86f890bf 0x21a628c850f1179 0x942438c45f1271 0xc31648798b42)) (q (w 0x24ae0ca84e88c5b 0x2c00880150d89 0x16418883629273 0x258e0c9825292b7) (w 0x942427c0d9109d 0x154426a49b981aa 0xbfc182885d10de 0x288e16682fa9413)))) (q (q (q (w 0x102a512c4b30841 0x62a513c30305fe 0x28a62a1865b0db6 0x198e11086150cc5) (w 0x93a32dc65b0d51 0xd1420f46a985b2 0x28b60ef818a9457 0x135a354c2410d51)) (q (w 0x167c2744a2f8a8e 0x7cc0f882549463 0x28d60f9824e9467 0x28de0b581690365) (w 0x28e62aa83170c35 0x13a2066c62d0199 0x7c4501462d8062 0x1b3437c4a3b83ea))) (q (q (w 0x1be626785bd09ae 0x28f616082bf0ef5 0x1bf2316c02f0c59 0x16f40858a3f8c6e) (w 0x290e26784d49483 0xe6e1cd839f09b5 0x1afc05680a908ed 0x2a6350865f0c22)) (q (w 0x22521cfc39f09a9 0xd1427744778b6e 0x291e02c8360948b 0x972517c543145d) (w 0x1244cc4a498346 0x292e00f81b29333 0x2c00a80110d21 0x60402781b6949b)))))) (q (q (q (q (q (w 0x11de2d88476949f 0x294612e8041084d 0x186a49cc8451271 0x1352529c3950732) (w 0x26a52ac5430a8e 0xf3252bc08b07ce 0x22c1f385790696 0x5418443cd8966)) (q (w 0x83c10a866087cf 0x15ec0d184f0841f 0x2c00886e88967 0x109252cc89f002a) (w 0x102a52dc34701fe 0x120438a4a5d87f6 0x17f4424448f891e 0x1a641b14a5f8bea))) (q (q (w 0x262c0d94a618c66 0x262e267819509b2 0xbea531c1950365 0xeec2744a658476) (w 0x65426784ff10a6 0x42c474899294cf 0xd141ba48e981aa 0xf841f5871494d3)) (q (w 0x1b6633c86d894d7 0x75a309c6130ca1 0x22fa119c2330452 0xcbc2134a6d8bde) (w 0x2352538c0cf14df 0xf9a539c5f90bde 0x1b821a3c341068e 0xf9e46480150022)))) (q (q (q (w 0x24be497832d06e5 0x13d42778205034d 0xdd4012836c94eb 0x29e62f7884a94ef) (w 0x95253dc32d06d9 0x26a53ec421019e 0x1e32115c22b0112 0x1a4c19f478d81aa)) (q (w 0xc3c2aa84d494ff 0x2a0651388508aab 0x185c427819b04a5 0x1392541c6610cba) (w 0xd621dbc3b70766 0xd644264a85865e 0x1c52543c30105fe 0x8c03f4a898742))) (q (q (w 0x132a03fc09b013a 0x1fda04dc4af07be 0x2a2e3f985a50bda 0x1fca1a9c3c306a5) (w 0x17ac3fb4a8d8be6 0x2a462498412951f 0xd7a549c5f10fed 0x3bc4874a958622)) (q (w 0xd44fa490f886a 0x27d62ae8596806b 0x1fa254bc5f50fe9 0x142c3f949a99352) (w 0x13b40d4450b8fd6 0x2682102c041040a 0x3cc21244ed8b4a 0x2a6e27687e89533))))) (q (q (q (q (w 0x124c25d8a85083d 0x2a1607288d88977 0x1ac2276c4ed152d 0xcd420c46b18622) (w 0x34c06d8618952f 0x2a76350837d0f5a 0x2a7e20c890309c9 0x26ea550c90309d1)) (q (w 0x6a24ddc8e3127a 0x12142ed41a983fe 0x2a961f985969547 0x131201cc039029d) (w 0x132a553c4ab07be 0x5b41274aa987e6 0x37420b4aab82d6 0xd6c02a871c955b))) (q (q (w 0xbfc18083cf07ea 0x2abe47386f286b7 0x18fc34d84bb0281 0x25bc28a86d10d9e) (w 0xa043ef85a710ba 0xc1417f860910d6 0x12ee42682d302b6 0x19dc31e849b0281)) (q (w 0x33c0ad82d304a2 0xb54128415b9032 0x1d9c05b873e8c7f 0x56c3c3812101de) (w 0x116c21b84230226 0x21420adc819047a 0x2dc3b34ab18b52 0x1cfc559c1010242)))) (q (q (q (w 0x216255ac45b0846 0x33c25d8ab7898e 0x12ee21180ef0f0e 0x2ad425d815b156d) (w 0x206422c845b0226 0x116c2e18423014e 0x10b405c885082b7 0x48c05387670846)) (q (w 0x108a091c45908b6 0x1cfc09185c31566 0x116c0ad883304fe 0x56e2d587fc8247) (w 0x169c42e41238246 0x116422d84c6885b 0x2ace2f788588977 0x21ba55ac46b144d))) (q (q (w 0xf3c2644ab78b4a 0x2ac605f8ab09573 0x2af62d58abb8ffa 0x16a442886b51569) (w 0xc0c18085a510de 0x2164091c12310aa 0x1ad655e873f0896 0x1ad409184bb10b1)) (q (w 0xc0c1808aac8247 0x1ad64ac88548977 0x25ca4acc27b0fbd 0xc0447186e70bba) (w 0x25622eec3050606 0x1a541ac8abd8a3a 0x213426483cf0bba 0x1104224885510a2)))))))) (q (q (q (q (q (q (q (w 0xc0411e84c7086a 0x21ac2fa885905fe 0x206422d84590246 0x2afe13887fc8bbb) (w 0x17ac43745dd8bba 0x17ac2d8886e9583 0x48c2f5886a9587 0xfcc21884c4958b)) (q (w 0x2b265568854958f 0x2b2e05f85af10a1 0x2b0c3fe8ac510de 0x48c43585dd0e7e) (w 0x2b16192840c8bbb 0xbfc180851712b9 0x2b362fa885892bb 0x156c42e851109a9))) (q (q (w 0x2b3e18282ff0a9e 0x20ca568c3f50991 0xfcc4264ad38bee 0x2b5e2fb886a95ab) (w 0x48e2ee88330246 0x53a2eec34309dd 0x144c26c4ad98122 0x5400582fc95b7)) (q (w 0x2afa56ec3e305fb 0x2b7e3b38abf818a 0x1b9a570cabd0b79 0x8f451386ab0b8a) (w 0x123443782710ffa 0x117c182830315be 0x2b6a513cacd10a2 0x2b6e18282ff02fe)))) (q (q (q (w 0x289a56fc34514e9 0x12145664ae38b66 0x1b9c12485d310de 0x2b6c36886c90c3e) (w 0xc0c571885d02fe 0x16dc3fe823d060a 0x9ec3ef8819144e 0x1ad442c45d395a6)) (q (w 0xc04220842f0d6b 0x10be37988e30606 0x104c513c4930991 0x16ec1808855089e) (w 0x2b8e18186f311c6 0x2b3c572c2c70bb5 0x11b443788670ece 0x10d442c8ab512ba))) (q (q (w 0x14741ac83cf15c6 0x237417f830106aa 0x2a0442886fb0d36 0x10be37a8907085e) (w 0x213422484390d69 0x238c1818301085e 0x1e1a217c9590de6 0xc0449546b585ba)) (q (w 0x16b44374959860a 0x2b6c33d885d0b8a 0x9ec3fe87df047a 0x2374182830304e2) (w 0x257656986f51032 0x219a55ac5af1581 0x1f7c28c851d15aa 0x2b7256dc4cd04f6))))) (q (q (q (q (w 0x2af44264add87da 0x16f45668adb0892 0x174e2e98ad312ba 0x29ea4aec4af15b1) (w 0x2fc4284a7b94ee 0x1ff42e9873f156a 0x17cc43345d39586 0xd6e1ad8ad4957b)) (q (w 0x259a3a0c7410d79 0x442561c30505fe 0x132a011c13d0046 0x16944354acd87ca) (w 0xf0c2124ad58ba6 0x8f44dc4ad98846 0x2b54559886e95b7 0x256628489589567))) (q (q (w 0x21ba56ec86515b9 0x20ca571cad50be2 0x174c4358ae304fe 0x2b9e11e867a95c7) (w 0x1b2413e8ac30fbd 0x8f42f886e71066 0x16ac2d387fd10ba 0x21bc2e283050606)) (q (w 0x20642e9886b15aa 0x2ba606e841a9587 0x2b22575c5ed10dd 0x2b2618183010866) (w 0x2ba6181830115d1 0x1e1c56dc2dd15b5 0x19e45748855095a 0x8f42d186a30c3a)))) (q (q (q (w 0x124c2e283050606 0x8f42d14aed82b6 0x168e2e283050606 0x56a577cadd0995) (w 0x10b22d1c61d0b46 0x2bbc3ef88670a1e 0x2b242f8883304fa 0x20645618aed0b46)) (q (w 0x21bc2e9886b0246 0x2b8c39f8ab315aa 0x107c01f84228247 0x3ec1a68420885b) (w 0x1234244812f0022 0x18f433b40fb801a 0x1cfc1398aba869b 0x2adc2f8883304fe))) (q (q (w 0xf421b84248b47 0x2aee2d28aea9567 0x16a42d38035125d 0xd26002852b0692) (w 0x14341ac89891411 0x24be17f830110ba 0x42a4c4c0bf02b5 0x117c5404ac380aa)) (q (w 0x2b5648f885c9593 0x2b8e2d185f510d5 0x16f22c4c58905f5 0xb741284aeb8a3a) (w 0x2b264838ac895db 0x1cfa56bc5a315ad 0x2b4c3b380b9157e 0x168c43585af10a2)))))) (q (q (q (q (q (w 0x238c54884c6957f 0xc0c18086f3085e 0x219c2898ad49523 0x9ec2de85f30fbe) (w 0x2b5c41982c71522 0x2afc24685a310d6 0x1f7a548cae310b2 0x13e428983c9129a)) (q (w 0x217422d84d50022 0xd6c48f89350992 0x153c18282ff10ca 0x2af424682c70bb6) (w 0x237434c85f71066 0x1cfc55686b70d72 0xc0c1808abf1522 0x20642d1886b0246))) (q (q (w 0x1ff24a6cae310b2 0x2a4639f85b11596 0x4be22d84ad025d 0x5060a0834d04a1) (w 0xa5c1a6c3a50bb5 0x4bc0998011091a 0x219422d84ad0956 0x131a097c435001a)) (q (w 0x252421a886501f6 0x21545488435025e 0x2b8c42c8123129a 0x2a1c28b886681f7) (w 0x48e42683cf06b6 0x168c43580fb1581 0x117c2438a8081f7 0x4ce15f8138825f)))) (q (q (q (w 0x4bc05f87fd15a6 0x2e435b8767120e 0x10f442a8851155a 0x3ec18183010862) (w 0x4cc3b3412f9032 0x2fc22f80b90ffa 0x165a099c8511502 0x219c3ef8acf046e)) (q (w 0x16f427c85170a3a 0x1b3437a81238246 0x213435789070d32 0x1a64379812286b7) (w 0x1adc35c88e311ba 0x4cc2148855155a 0x3ec181830106b6 0x20cc097884d1032))) (q (q (w 0x10ba091cac10bee 0x2132097c6f51592 0x1104097844915c2 0x48e091873f15a6) (w 0x1332097c01115b9 0x16f2099c3f30246 0x45c543435b8a26 0x14442de86fb0d36)) (q (w 0x16d442e8133109a 0x4417e41178246 0xf8c432812e8267 0x4ca17ec3a3025f) (w 0x124c209885513be 0x11e424182fd0996 0x1bcc48388e31502 0x9bc3ef835b0dea))))) (q (q (q (q (w 0x16d442e85f71066 0x48c18188650602 0x4ca08bc11708be 0x18c193412390ca) (w 0x45e08b8abc8267 0x4e217ec4a708b9 0x3ec0628767091a 0xc9e08b88510ffa)) (q (w 0x3143b382c715a5 0x214408b87fd064e 0x12ac09141179582 0x2ad408b4327894e) (w 0xe9633d8672822f 0x56a217c0c50ecd 0x122c4288767018a 0x17c455b45a38906))) (q (q (w 0x168c26647679066 0x10ba2d1c11710d6 0x2aec435442f88fa 0x1ad42f4485d822e) (w 0x10bc26284930952 0x48c2e2869f0e16 0x25d411e856f0af2 0x169c3fe885110de)) (q (w 0x14942d585a90b4a 0x1316182830310ca 0xb74072895711dd 0xc04254869f8f0e) (w 0x1a7a35ac4930606 0xc0435a8123095e 0xc9c42a84930606 0x1af433c89528d3f)))) (q (q (q (w 0x20cc0ca80dd15d2 0x9e413987df0e7e 0x215434f87fd04ee 0x21842658493064e) (w 0x168c42e8867098a 0x131640c811710d6 0x63443089c11411 0x237449e81b512b2)) (q (w 0x1a7434b86950cb2 0x146c10f805706ba 0xefc433884d0e3a 0x48c09783df07ca) (w 0x17441e782ff0602 0x1ff421788508b47 0x10be2d585a908ba 0x21ac07d88190b46))) (q (q (w 0x21ac55b84c5022e 0x1ad40ad45a3822e 0xc9c1e088550246 0x45c43588190b46) (w 0x1ad43fe415b898a 0x9de193885504ee 0x45c43580fb085d 0x206408b886b04ee)) (q (w 0x24ba07dc15b0fbe 0x219c42685a50b4e 0x3ec091812f07be 0x13141e7811710d6) (w 0x21ac13e876681f7 0x16945044123822e 0xd7434b88dd0b4e 0x48c3ef851b00ae))))))) (q (q (q (q (q (q (w 0x45c43582ff0602 0x219c1f4884d079e 0x3ec1f7871d07da 0x262439f40fb898a) (w 0x3ec21f844b10a2 0x13d207dc11710d6 0x14ac1a28a751566 0x3ec3018858822f)) (q (w 0x1cfa07dc5a510de 0x3ec419827f1562 0x27a07dc5ab0ffa 0x174c435412380ea) (w 0x6ac29e40fb81f6 0x21ac1338ad2825f 0xdda0adc0fb04da 0x124c55c427787e6))) (q (q (w 0xdde22b84b4864f 0xdba217c64d0341 0xea4196406180c2 0x94a25ac36d14ee) (w 0x5436144c591d6 0x14f644780110016 0x1642111c2231229 0x176c15d857b044a)) (q (w 0xcd40d6835e844b 0xb6c35245a38aee 0x31c30c45d385b2 0x5437746038166) (w 0x1a563a8800b0022 0x4217ec47b05f9 0x94234ec3df07d2 0x239c06e869f91d6)))) (q (q (q (w 0xa540eb46b591c6 0x232400583e6852b 0x94c019841687cf 0x1bf4379867911c6) (w 0xecc19e470b81ce 0x19dc30e88d88e3b 0x1e9a3b3c8ef01ca 0x28fc2de478792d2)) (q (w 0x15dc48184188fbf 0x17c43ea4819866a 0x21762f587d0909b 0xc4426c48618b56) (w 0x240e2fa87d090cf 0x218643085b10fa9 0x1f0a48ac5f70fa1 0x147428387af15be))) (q (q (w 0x94a497c4f90f36 0x5ac4a4c5bd155e 0x16a43d9494d82da 0x5b41fc867a92a7) (w 0x21720b7c5c502de 0xd3a4abc7b30b52 0x26262788959878a 0x1e7c0b5827f0f0d)) (q (w 0x19ca3c3c85d10c2 0x5be4ab878702de 0x1f440b7826d0f45 0x2fc3cf416f8bd6) (w 0x5bc399878790c2 0x16b43df416f92ae 0xb3455549578a26 0x1e9c13382fb0f46))))) (q (q (q (q (w 0x924106829d05ea 0x1bf432c861f10ae 0x1f540b489570b7a 0x1e7c0b688e702de) (w 0xbd63c3873310c2 0x1e9c3d182f312c9 0x1e7c0b5827b04d6 0x1bf430f824910c2)) (q (w 0x1e7c0b4816d0b7a 0x112448d416990c2 0x5b63d787cd02d7 0x1f0c3df855b0449) (w 0x5ac3d785050a22 0x1eec062875b091a 0x1e9c30386090f9a 0x1e6c0b484f904f6))) (q (q (w 0x1f543e3816705ea 0x21843cf88e702de 0x1d6a0b3c7870e66 0x21843cf848d018a) (w 0xebc0f6856a82d3 0x59e0b387d085e7 0x5b628c851d02d9 0x5a40b6827b0f35)) (q (w 0x17dc3d385f50f76 0x1bcc05f85bd0e66 0x1e7c0b787d502ce 0x1f542d287d110c2) (w 0x16bc3d9416782de 0x5bc3ea816702d3 0x5b6034811082cf 0x5be26383c10999)))) (q (q (q (w 0x133217ac5cb0cf5 0x21321e0c3f3087a 0x2fc39945198b4a 0x1e7c28c87a704fe) (w 0x245428cc95310c2 0x28dc431835a8c13 0x11401b879b125e 0x1094088827b04ce)) (q (w 0x14643e881670f6e 0x253413d892e806f 0x33c07980f10f46 0x1f440b387b7006e) (w 0x1efc30487a70a32 0x146448140378b5a 0x19ee14e88708c13 0x1eea3adc0eb1215))) (q (q (w 0x1edc01b84350c12 0x2fc0b4403782ce 0xdc39988610f3e 0x15841f68596806f) (w 0x5a621c890a82cf 0x24d21a6c4890699 0xfb42664609858e 0x1f523c3c4890e67)) (q (w 0x146442e4037806e 0x56c39f4037806e 0xc1618284d082b7 0x1d6a25dc4bb02b5) (w 0x112402e44d18872 0x87627d821c80bb 0x4ca28cc4fb1405 0x13ec37c41338892)))))) (q (q (q (q (q (w 0x1cfe2188aa68df3 0x262a3adc51512b5 0x14a4112479b89fe 0x1bc0028070844b) (w 0x1c627f885280df 0x294a3cfc46f1471 0x144c45a47a3872e 0x11a41be47a78a0e)) (q (w 0x133c4b3446188c2 0x2724388874288d3 0x25ec33d87008e23 0x1bd448388dd0e06) (w 0x4f23d7c5110b7a 0x1ece2ed82f385e6 0xa34051862d0cdd 0x94c0d8824903e6))) (q (q (w 0x19e432c861f12ca 0x19be01b8195047a 0x19bc0d881dd0491 0x65411e86590c3e) (w 0x7ec30981b08cdf 0x1c40ca84ff1476 0x18b4051861683f7 0x239c26c82530042)) (q (w 0x8f4329865111ba 0x5fc267824b01f6 0x184e01b819509fe 0x92c07d801b0cdd) (w 0x171c1fe86a28c5b 0x160c51686170636 0x1e9400e8357073a 0x18b436884d909ae)))) (q (q (q (w 0x184c0d981b1005a 0x198430a868b0db6 0x13a4533824b01f6 0x7ec267819509fe) (w 0x1c42a2817f047a 0x100c351401d806e 0x20d435144038b9e 0x28a434285c90636)) (q (w 0xc6e01b839d0d42 0x1a8c30583fb0d0d 0x7418d85cf0806 0xd5c1ce858303be) (w 0x18b436884d909ae 0x1514533824b01f6 0x6cc01681b100e2 0x133c0ca84ff09d2))) (q (q (w 0xc14373431b806e 0xc444e1840a87f7 0x12343b2440387f2 0x1b342d184d88b07) (w 0x1aac357893d0d32 0x168e26783f912f6 0x171e47388e30989 0xdc4bd860308c1)) (q (w 0x13241f984528b93 0xa3c12745cf898e 0x26142734615851a 0x7d60fa81f30cdf) (w 0x133c272c33509c9 0x17cc2f588d48d0f 0x1a8e45c8a4c8d17 0x1b6e163848d0f65))))) (q (q (q (q (w 0x1332069c0d30829 0xfcc21e87a5890e 0x1eee55782508f6f 0x1efe070824304a5) (w 0xdc305862b0191 0x6260ed81888193 0x3741ad85c70de5 0x23644f285bc8f87)) (q (w 0x1f362f788828f8f 0x21fa3e8c5ef118d 0x1ec63d888bb0a22 0x1c823eac5eb1165) (w 0xf541ed887d044e 0x2c00a86fe87ab 0x13221edc7270022 0xa52390c3ed0916))) (q (q (w 0x4dc09c820703d2 0x10820f4c14b0292 0x2712103c03d0082 0x39412a4295868a) (w 0xc94030484d85ba 0x35c24f841480c3 0x215e349833c90a7 0xdc24e84a10d49)) (q (w 0xfbc1f2800a8d4b 0x35c0ab810a90bb 0x20601b808082af 0x154a0c8c0370321) (w 0xdc3054553806e 0xe01b80028c17 0x20d2307c0370c1d 0xdc30c4835806e)))) (q (q (q (w 0x184601b86108c33 0x198230bc0370c2d 0xdc32e4661806e 0x71e01b81c68cbb) (w 0x83a3d6c0370f59 0xdc331420f806e 0x2a601b80a88cc7 0x213a066c0370199)) (q (w 0xdc541484f806e 0x21c601b8a9c90c3 0x180a2e9c0370ba5 0x193c0cf4037806e) (w 0x185c33046038c2e 0x22640bf87e6916b 0x188e30586229177 0x22ba481c5a7117d))) (q (q (w 0x1bc248ac5fb0bfa 0x22b400a800b0022 0x24be30c837c9237 0x25361e8833106b1) (w 0x24f4129859f09cd 0x139e37e86f30cf2 0x1d660aa815d0eb1 0x2fc4a9c0b70ed5)) (q (w 0x256e21a84cc92af 0x259e0f681eb0279 0x79e0f581e705f5 0xcd419b80370609) (w 0x261605180c883d7 0x125624b84950d41 0x10324c5c30d125d 0x17b44684445888a))))))))) (q (q (q (q (q (q (q (q (w 0x8f406e82509387 0x129406b84149393 0x232411b87f093cb 0x15341f9858e9413) (w 0x145c5044a378a96 0x8ec46445178a3a 0x17cc4644a098e4e 0x6da51dc2371473)) (q (w 0x1042774a3f82fe 0x27ea526c54d09e2 0x69a529c8cd0b62 0x1a2419e4a678376) (w 0x169446846898d42 0x2a0e2f988cc9503 0x2592543c5ad13f5 0x17d448d4a91832a))) (q (q (w 0x26460ca8990953b 0x42a4e1c5a51385 0x2a1c4664aab82aa 0x2a0c4644a878b4e) (w 0x2a1e54388b89507 0x6d23e1c1950f85 0x2fc4074ab1832a 0x152c55185b1111e)) (q (w 0x5fc12f880e9547 0xbe455189fa9567 0xe141c5838f153a 0x2a442f080709547) (w 0x2ad632888e7127a 0x2ade0ca817f0362 0x99c138882b101e 0x13fc1068aa30ea2)))) (q (q (q (w 0x1982551c7f1150e 0x184c0fd81e50546 0x237449e824909ae 0x6c432986511262) (w 0x65411e88d102fe 0x9cc41585a5101e 0x133c2a0820d04d2 0x23343f88a8709fe)) (q (w 0x17bc46841fb9546 0x184e51d81fa8a83 0x234430985a51199 0x7ec11b88c90bda) (w 0x184e13481b883f7 0x14944e1c9c31191 0x26aa51dc1fb1182 0x19a412449ab8a4a))) (q (q (w 0x19a60bf823d036e 0x28ec2788a4d0c25 0x184e0fd88c10a9a 0x184c4668a371471) (w 0x63419784f29477 0x233451d8a9c949b 0xe141c5838f0c26 0x15411a87269477)) (q (w 0x145c52383610fe2 0x2302543c613119a 0x2a8e2a681fb09de 0x1fc44da818d09e1) (w 0x23241ec8727046a 0x1a6c54383cf0b1e 0x16f437e86fb0cb2 0x7ec460854b041a))))) (q (q (q (q (w 0x233443e85170a9a 0x28ec551832f0c26 0xe141c5838f0d2a 0x124c01e8038936b) (w 0x264c2e381a70f2a 0xbdc0e8818d0376 0x1bcc27b882b01ba 0x23042de86fd0cf2)) (q (w 0xe627c854d03f6 0x1a5430988cd136a 0x28ee1c2838b071e 0x6340dd89b30fe1) (w 0x296421884f710fa 0x1bf432c820d1476 0x15340fd88c10b7a 0x184c46689b509f2))) (q (q (w 0xe141c5838f0d2a 0x215e30c88569367 0x184c46689b31539 0x26ce1c2838b071e) (w 0x1f2c1ea83d71411 0x3320eac87d03aa 0x2ab4085840102ba 0x223c214889f01ba)) (q (w 0x6dc188819302fe 0x154527897f036a 0x147c1ed87f10d46 0xe14106823b046e) (w 0x2304432838f0716 0xa1a1eac4f903f6 0x1c9c11a853f0b6a 0x22b41ea88c907b2)))) (q (q (q (w 0xd9c43e8a8703aa 0x196431b89b3065e 0x1a6c37988e30dfa 0x13e441585bd0df6) (w 0x1a5430988cd136a 0x7561c2838b071e 0x203a1b3c6131505 0xc440bf888f0b6e)) (q (w 0x1a8c02a897f036e 0x8dc28f83db0fe2 0x83443e83670476 0x1bec34d86fd0cb2) (w 0x13e40fd88c10b7a 0x1a5430988cd136a 0xf561c2838b071e 0xf543e5c5271471))) (q (q (w 0x230430988cd065e 0x264a1eac9b503f6 0x12b427b8795031a 0xe446647958a9a) (w 0x81c53340398c26 0xe452c879509ee 0x1bf433c81d107aa 0x7ec460882b0b7a)) (q (w 0x23344da84f90a9a 0xe2c1c786950c26 0x233454e81d5070a 0xe141c5838f0c26) (w 0x7462fa88cc8073 0x6d402c87cb10f9 0x1fc42de86fd0cb2 0x2304106818d0376)))))) (q (q (q (q (q (w 0x13e430988cd03f6 0x1c4455981b68377 0x8ec28f85270d46 0x230410687f106ce) (w 0xe141c5838f03f6 0xe601c89b509f2 0x232443e83d9150d 0x8d411b852d07b6)) (q (w 0x16f437d869b0072 0xcbc27c8613119a 0x1a544da81bb09ee 0x15341c2838b071e) (w 0x16f443181fb1182 0x184c46689b509f2 0x232451b88ac8073 0x145c43e85f30bea))) (q (q (w 0x23320ddc5bd09f2 0x6ee01c81bb04fe 0x28fa0eac5b111a1 0x147c43e86a300ae) (w 0xe2c1c284f90a4e 0x29341b04207871e 0x21f428b8057036a 0x81c2c78a37079e)) (q (w 0xf6c3f881d5101e 0x2324456823b046e 0x23342f585f30bea 0xe142a6820d04fe) (w 0x23042a5838f0716 0x1bf432c803903f6 0xe60dd86fb0d36 0x21120ddc0e10829)))) (q (q (q (w 0x7ee01c81d58bee 0xfe01f803b05d9 0x13220eac1d51199 0x21e45564207890e) (w 0x238c37e867901ba 0x17c454042358de6 0xe442281fb119a 0x87420882548073)) (q (w 0x7840f284d683f7 0x87627f8ab683c3 0x16a1b3c31108d1 0x39c372405b8c46) (w 0x28c412743858676 0xe3e33c893d0717 0x19e40ca81fb0f85 0x7ee379893d0dfa))) (q (q (w 0xf5646c80cf0221 0xd421ecc059036d 0x14242d145178082 0x1aec3698a028a5b) (w 0xe42c889c28b47 0x1502309c54b0a9a 0x26ac30945418b4a 0x227a311c5a511a2)) (q (w 0xcd441587511532 0xd743cd875b065e 0x1c9c36780570d36 0xf3c1fa846902fe) (w 0x14dc2c983110fe2 0x152c2a688c913b2 0x17b430984f90072 0x16fc40786231182))))) (q (q (q (q (w 0x22b42d4888f0b56 0x169446886130a82 0x22e429789c28073 0x108a01cc6130072) (w 0x5fc124435d81de 0xee01d83508a5f 0x294a0e8c03903a1 0x8fc12445378072)) (q (w 0x15062318a5c847f 0x8540db454d8622 0x196c1ee45bf82f6 0x60418c84d887bb) (w 0x188e250837c8c27 0x184232dc05906c5 0x1982369c65d0326 0x4f2167c2d7059e))) (q (q (w 0x9420642d780f6 0x75601c81d4804b 0x1dda372c48d15c9 0x16bc44786e5018a) (w 0x27ec29b880f0a96 0xe446688ad03aa 0x7561fa85928073 0x184201cc1d10071)) (q (w 0x66c1c241d181ce 0x14de0c98616870b 0x5fc267862d0365 0x18b618889048a97) (w 0x6d2388c0c70c21 0x1c9e19e802d0066 0x42430c84170d26 0x64c30747518092)))) (q (q (q (w 0x1c9c3a8868f036a 0x2f405688d90772 0x12ec1fc80dd155a 0xc5c1cf840a8977) (w 0x197c35f8474873f 0xdc41f984508cbf 0xdec23a437186e6 0x295422a80a888a3)) (q (w 0xc444bd83370f46 0x237448383f90eb6 0x2f437d869b0dea 0x153419e40a98772) (w 0xcf630c869306fa 0xcf2347c3170815 0xc4405487a314aa 0x237448388570eb6))) (q (q (w 0xee437d869b0dea 0x212a054c0ad017a 0x1b9a19ec83104be 0x17ac19e46bf8b96) (w 0x682393c5f70b62 0x1d460d981b703e2 0x1dde23e848b1271 0x6ca3cac5eb119d)) (q (w 0x12420b879b8066 0x17dc50047a381b6 0x17ac12f88308f87 0x97c41947cb8b62) (w 0x179c03847f181f6 0x37446c893d03f6 0x7ee2de86f311c6 0x5ec0f9839f0d49))))))) (q (q (q (q (q (q (w 0x9542cf8241036a 0x64c38580490f46 0x196433c81fb0152 0x1bd446e89070dfa) (w 0x37446c83f9155a 0x7ee2de86f311c6 0x64c1068a2304a9 0xc4415f80a90976)) (q (w 0x2954421877500e2 0x236405c81fb0a8a 0x1fc439380dd155a 0x196446e88e3127a) (w 0x1bf437a86f30cf2 0x2a62fb83f90b7a 0x17dc3ee825f0fb5 0x173c3d941fb8152))) (q (q (w 0x103c4d484bb891a 0x2e43af8a8f0926 0x1bcc47180dd11b2 0x101408284d30b7a) (w 0x2e43af82bf0b76 0x17dc05487dd03f6 0x7ee2f9882c8153 0x1f0c3e380dd0f95)) (q (w 0x1c9e2d8884a8a8b 0x65455881890365 0x1dd630b88570c92 0x1dc445384bb117d) (w 0x16ec2f58a3d0b6a 0x124c082840f080a 0x6240da47a38172 0x12643d141898366)))) (q (q (q (w 0x2a605485450f86 0x71e15881c70d01 0xa222a2c5f70ff5 0xa262dd81050152) (w 0x23d2340c0150ded 0x2403d47a38be6 0x134c3d9823b0466 0x4f408f83af0f46)) (q (w 0xb1c0f382fb0272 0x201c40a848d0dca 0xe43c087f905ca 0x37405f897d0bd6) (w 0x2a414487c701ae 0x12ee16384ba8513 0x2852311c49d0c45 0x134c2fb87fb0976))) (q (q (w 0x41420784050b76 0x2fc403897d0926 0x2c00886808f47 0x1fc62d68a148d03) (w 0x2a405f87a31012 0xdc2054c5f50512 0x1c9c3fd42898a4e 0x17cc0b588468f47)) (q (w 0x149c1f9836c901f 0x20b62d887569057 0x5ac50948338e72 0x9c44038983108b) (w 0x20ce26980a91066 0x24ba431c91f13d1 0x19a432c3130662 0x16c419e40678892))))) (q (q (q (q (w 0x21e613387f8867b 0x1972422c8451001 0x11c4497442f885e 0x292a232c0c308ca) (w 0x7c0db44718036 0x151c373401f8036 0x192c3a845478a92 0x2a413889cc8a93)) (q (w 0x1f0e3e185b110fb 0x172c2f485f30ab1 0x17dc4ff437b86f6 0x846108865c911f) (w 0x21940c7824d06f5 0xc4418683350312 0x1b8c38286fd0cb2 0xc430b86490c32))) (q (q (w 0x16f437988e30826 0x253a0c4c7c707f2 0x1f0c2a246498152 0x22b62fb8842913f) (w 0x147c48f896b09e9 0xcd43d78841107e 0x17cc4078847106e 0x12343d4832f07f2)) (q (w 0x79415848b98072 0x79646e84db0e06 0x238c20984091171 0x205c2de86f307f2) (w 0x25c245cc0c50eca 0x102c246880f0b5a 0x1bd448387651172 0x17dc06285bd07f2)))) (q (q (q (w 0x21940f586be901f 0x2cc1fc8311061a 0x16ec125828483d7 0x203c4a342858f86) (w 0x1926324889f050a 0x156235fc8790e71 0x93c2f481950776 0x71416c82410b9a)) (q (w 0x26c23d8680901f 0x260c419844913ae 0x2a143c085d109a6 0x2a440387390d7e) (w 0xe42de86f311c6 0xfcc298836c8d03 0xd5c0c448338892 0x16f437988e30826))) (q (q (w 0x1143ba418987f2 0xc74224837907aa 0x1a3434081891002 0x19640ad80210c32) (w 0x238c20980310dfa 0x20341fc85bd0de6 0x1ce435f87c70146 0x2a43e18649100e)) (q (w 0x119419888448313 0x104c018815b130a 0xfe42de86f311c6 0x1f1c051880d0e72) (w 0x3c37b40a388be 0x259c09c88f9023a 0x83437282c705f6 0x64061801f0ec2)))))) (q (q (q (q (q (w 0x624205845f0146 0x201c35f8a850f02 0x19643e180a907f2 0x238c37a89070dfa) (w 0xe432485bd0de6 0x7e2d6874a8033 0x1d343a880450511 0x25ec37c87b30e86)) (q (w 0x10142dd84d302fe 0x5fc26d830b0812 0x123416388630e96 0x2cc063860f0c96) (w 0x1cbc372854f02b6 0x92c14340a3818a 0x2a420785bb0146 0x237448386fd0cb2))) (q (q (w 0x104c018832f0dea 0xfe42de86f311c6 0x99c41240a38f8e 0x20720c4c5ad0187) (w 0xa2608882670892 0x6dc37c85f31459 0xc5c14480450ea2 0x1b742de86fd0cb2)) (q (w 0x19ec381428989a6 0x5fc144840b0e02 0x1bd446e890707f2 0x192c0c485d10b7a) (w 0xdc05980c70c1e 0x1bcc47184130062 0x1f1c06783f90b7a 0x26402d418982b6)))) (q (q (q (w 0x56c0ee81e3036e 0xb642e685e88133 0xeec1de80990562 0x184433f871d10ae) (w 0xc443d741e382b6 0xc6c12481e30513 0xeee11e85d102fe 0x2140bb80990491)) (q (w 0x2a4416d82d90cba 0xc741bc839510ae 0x189c01b868d03d6 0x56c05980c70c22) (w 0xc761fc823d0a8e 0x61a1dec5f3101d 0x29921eac23d02ee 0x1e442b5872511f2))) (q (q (w 0x15c1c985ad0f82 0x6541bd81e308ea 0x7740db81b1049a 0xac42ed81d90386) (w 0xef41ea8249053a 0xeec18e840b08be 0x2a1411e81630a8e 0x1b8c321867f0312)) (q (w 0xdc30886930d82 0x28c06280c70166 0x19e43e180a902b6 0x1bf4314861f0cb2) (w 0x1c1449e86f5120e 0x1bcc47184130062 0x17443e383f90b7a 0xe400c864905e2))))) (q (q (q (q (w 0x1d2413388228147 0xdee0bf83d48313 0x4440f18355089d 0x6dc0d88045032a) (w 0xdec12482b103ba 0x2a1411e83bd02c6 0x1b8c321867f0312 0x2cc01b86110d26)) (q (w 0x22ac3a480c5018e 0x192417880190146 0x103c20285bb0ba2 0x19e406780a902b6) (w 0x1bf4314861f0cb2 0x238c20980310e0a 0x1f1c1fc85bd0de6 0x643e18a148033))) (q (q (w 0x62613388308147 0x223c2f583bb8eae 0x172e2e586a087ab 0x2a400c828507a9) (w 0x1b1c0438042850b 0x4e409e811d00e6 0x15c205872d08be 0x6340ca81e306ae)) (q (w 0x7740db81b1008a 0xa1417881630562 0xa742f587990ef6 0x19fc1de837b0492) (w 0x184434986e30c86 0x38406280c7006e 0x1e541ea8a85047a 0xcbc01880190146)))) (q (q (q (w 0x241c47187050826 0x19e432c861f0c52 0x1bf437a86f3019e 0x56c1fc85bd0f8e) (w 0x197200cc5f50152 0x1a82021c2190426 0x842039c46f08c6 0x160c41e40a3842e)) (q (w 0x78e151823e823b 0xbea108c37908a1 0x30c3a5423f858e 0xcdc43240c3907e) (w 0x38c01b4285861a 0xc34142837d082e 0x2aa2142c0b307f2 0x127c14243578892))) (q (q (w 0x12340b542858946 0xef6016879a86f3 0x105c017802b0365 0x16b4453402b877a) (w 0xdf41cd868e805f 0x30e2d680c2877b 0x30e06183bb1095 0xdc24e84a10779)) (q (w 0x30c0bf8a2f0056 0x2a40ad83f90bee 0x241c37e86590032 0x1bcc47186f511ba) (w 0x65442b40c38b7a 0x128c142841704a6 0x2cc11e83f901ca 0xb642e68292850b)))))))) (q (q (q (q (q (q (q (w 0x8f40bb8247030e 0x2a442f384ea830f 0x21404c43bb832a 0x1b9c14882b10386) (w 0x924042c3bb060a 0xdf41868395030e 0xc7424e84a10232 0x24f4471828502c6)) (q (w 0x3141fc823d0a8e 0x182c33e8641006e 0x183c31280030c76 0xfea04cc15b0166) (w 0x94c12881950bca 0x10441ac80848387 0x4640c382490386 0x8441cb84a502c6))) (q (q (w 0x264205845508ea 0x18a432c86790bee 0x1a6c49e86f5120e 0x31437985470df6) (w 0x19f432080370d82 0x1894001863b0c16 0x31c00c80b30c1e 0x8f438586fd0c3e)) (q (w 0x56c06183f90b7a 0xe00c84990152 0x2161cd845508e9 0x21420583170c45) (w 0x5fc1fc823d0a8e 0x56c01b86c1018a 0x1254230868e8133 0xdc3088099092e)))) (q (q (q (w 0x151c38580030166 0xfe4061823d018e 0x1bcc00c80a902b6 0x16f437a88dd120e) (w 0x20f41ab88368007 0x17ac00140998e7a 0xcdc026835e8007 0x1d242e787528187)) (q (w 0x58e24c80188233 0x61e40685b1119d 0x70e2d885ad1011 0x22fa058c0b108c9) (w 0x217a142c8150b6a 0x6c1b1429181c2 0x75e01c81d68563 0x23e2182c0391295))) (q (q (w 0xe448c430d8072 0xaee01c82ba863b 0xaca15cc0390571 0xe415a42b38072) (w 0xef601c8974856b 0x2a1eac039142d 0xe4113400b8072 0x4601c8010844f)) (q (w 0x8ca00ac0390029 0xe41a342338072 0x88e01c8222868f 0x1a72112c0390449) (w 0xe442e43fb8072 0xe601c81e888a3 0x197c06483970561 0x3260ad80c30162))))) (q (q (q (q (w 0x16c0d786a90145 0x70a02dc15b0c22 0x58a0d7c1ab0006 0x17ac14241638356) (w 0x6be0d781ab0006 0x1a220e1c00b0ded 0x26442341e9893a 0x1e8c19e86be8133)) (q (w 0x17ac0d580a90006 0x6541dc81e8850b 0x407087bf082e 0x1a92000c15b07f2) (w 0x90412a817b05b6 0x39c38581930056 0x127425086a10c22 0x102c18c83170002))) (q (q (w 0x196448388e312f6 0x1bf437a86f30cf2 0x641fc828506b6 0x6bc0d580a902b6) (w 0x16c40d5887c8003 0x197c0d6839a83d3 0xd8c06480b10f7e 0xf3c40089830186)) (q (w 0x1ce426384c90892 0x56c00181e9100e 0x17ac26984930152 0x19e4000845508be) (w 0x1a6c37a88dd0dfa 0x6bc142835b0df6 0x6ac00c84a102c6 0x17ac0d580030f46)))) (q (q (q (w 0x2c00a86ea8003 0x62fb80008033 0x2c064c0150d8d 0x58e1f483df07f6) (w 0x2c00a80110dd9 0x17ac0c38000835b 0x1cda000c1ab0006 0x1c2a001c0010152)) (q (w 0x14e413b40a9847a 0x440e1418780d2 0x25f20e1c015035f 0x7a620288070976) (w 0x9de00580150d05 0x1cea142c4cf09ad 0xc5e3fc82b1817e 0x98613182610005))) (q (q (w 0x32600580110191 0x19820b6c44902d9 0x201a131c29f054a 0x1da218cc749017e) (w 0x105a19ec44900d2 0x11240c343b9866e 0xfee26784d8830f 0x25f439780c50e71)) (q (w 0xee607383b8882f 0x118e008800b0d05 0x75a232c55109b5 0x205a174c2eb05d2) (w 0x1fea130c26104de 0x98613087f904ca 0x5a23ac0dd0f8d 0x125600580150022)))))) (q (q (q (q (q (w 0x165224bc9bd0e75 0x2c224fc3f30a72 0x60c12440b18662 0x4413b42a5854a) (w 0x66008801884ef 0x67a251c2df03ad 0x1f0c3ec458383ee 0x16b40f445e58002)) (q (w 0x9bc39341e98e72 0x1fec0f488148bcf 0x103c24985eb0bce 0x179e2fa85e50b76) (w 0x17ac3e584751059 0x982311ca010bce 0x179c311873908ea 0xb8c25142618bca))) (q (q (w 0x17962fa88068947 0x986000827504c1 0xd7a0cfc1f9033d 0x262a0fcc3130036) (w 0x2f430c42758626 0x1a6c0fc4313815a 0x133c1cf41f98df6 0x9821cfc8dd120e)) (q (w 0x2fc08c42618bee 0xf8c2644119880a 0x2fc2fb89088bcf 0x22d2311c2610002) (w 0x211a312c0b3018e 0x1d943d48841044a 0x189e2f985f7111e 0x105c25dc5ad0975)))) (q (q (q (w 0x9ec41e4629880a 0x5b413d88368c77 0xebc34a463b8c76 0xb1c25784a9027a) (w 0x1d5c314848d0dca 0x1d24398873d082e 0x259c16b46298c76 0x1b9424689d70046)) (q (w 0x8e163844900ce 0xd6430c839706f9 0x1bec34d827503f2 0x1fcc0b587e883f3) (w 0x46431482d78fc6 0x16ec207845f03f2 0x3ec05482450002 0x17ac2fb875d0496))) (q (q (w 0x127424985f50be6 0x272414883f90942 0x178c1288411019e 0x16f437e8679047a) (w 0x1fa20fcc2610c46 0x26400187f70046 0x31431487e30ebe 0x33c0fc840b04ea)) (q (w 0x178c14882511392 0x103c249849d0942 0x8f412280010b76 0x92c07d83f90152) (w 0x19e43ae86f5120e 0x188c13085bd0dfa 0x17d42f985eb0bee 0x25940cf85e88047))))) (q (q (q (q (w 0xb6c16c865c833f 0x136c2cc8183033e 0x153c2ad883f09aa 0x17dc4478627108e) (w 0x183c325827b0be6 0x406384090c22 0xcd422f870511ba 0x238c4b986f50162)) (q (w 0x3841fc80a90de6 0x92c07d80230f8e 0x9842de86fd0cf2 0x182434a419f8c46) (w 0x1d4c08c84af0952 0x1cc439e84170eae 0xbea08cc2450e92 0x4e4186811f0466))) (q (q (w 0x1d7c16386e50ac6 0x1f743fb87f30fd2 0x4640cf879d0efe 0x42dd840f0162) (w 0x92c07d83f90152 0x17dc37e86790eba 0x11d42fa85f30bd6 0x16f437988e312e6)) (q (w 0x117c31182610046 0x46612286288163 0xb5c001419f881e 0x16ec22f80b1033e) (w 0x1bf433c875d0002 0x17d42f985eb0bee 0x1f1c06785bd08ea 0x2c631182610046)))) (q (q (q (w 0x1fcc3f483790fc5 0x4643af80030fee 0x2c420580c503d6 0x11d44b987c7019e) (w 0x17ac2f985f50046 0x241c471875d0bee 0x1bf437a86f30cf2 0x8f42de80a901f6)) (q (w 0x103c13086230496 0xe00085bb07f2 0x8f42de85470de5 0x20a413288ac8047) (w 0xc3f782610046 0x13d2000c3f90002 0x2e43aa40039312 0x17c446b40238ef2))) (q (q (w 0x2c62bd84f08153 0xf8c08cc47d0e29 0x67e26584c70e42 0x7ae1f283ef0e29) (w 0x13320fccaa11559 0x12bc38a426187ea 0x104625785e685af 0x11d623e848b0029)) (q (w 0x2ab22a3c1210e29 0x2984085462393a2 0x1b5c38688f08c4f 0x15cc20986b90c3a) (w 0x2122314c3390942 0xc1231dc8d30bf6 0x61e0c3833d07e6 0x27f208cc48b0231))))))) (q (q (q (q (q (q (w 0x447b800104de 0xcf62ea84d4860b 0x22ba182c5ab0609 0x204a2eac8b30bda) (w 0x17c43fd800104fa 0x11f423a81ae8c83 0xc143208814835f 0x11ec24481c28c83)) (q (w 0x204c2d286408c87 0x1c52182c001060a 0xb544e4464187d2 0x19ee00080a88c93) (w 0x132409083e30e29 0x19fe39087d30072 0x19ee000867b1091 0x2432340c2eb04b9))) (q (q (w 0x417886898356 0x464399467b8cf6 0x67c25484af0e2a 0xc1405f867a833f) (w 0x1a362f8873c8cf7 0x1a52347c5f1106d 0x2fc346469d8916 0x1a9633d8281060a)) (q (w 0x1d5a354c4471551 0x19ec14086bf817e 0x211a352c6a5060a 0x1bb62f886e78bda) (w 0x24e209bc121026d 0x17ec46a46f787d2 0x17c42f7883c8e17 0x19ec13e86a48e3b)))) (q (q (q (w 0xcec19c892e8cf7 0x1a9614087568673 0x52a392c74111b1 0x43433f47278a8e) (w 0x12942fd879711a6 0x3143bc848d098e 0x124c3aa867b060a 0x1c523a0c0011162)) (q (w 0x1c523aec47b0912 0x275c263809b08f6 0x1a223b4c88111fa 0x2652344c0010e82) (w 0x1a220cdc19b0676 0x8f431f46898932 0x18fc135882e8c7f 0x1a2446c86bd0cf2))) (q (q (w 0x1d060008755060a 0x275a3bac34f09ed 0x1e56458888111fa 0x40d587411219) (w 0xdf417a86b68e83 0x133c19a862912e6 0xe4c2b08225118a 0x104433f84a90e2a)) (q (w 0x1e5c01b85fb11a6 0x8f407282d501ce 0x21ac1fc826b105e 0x19ec24686890fa6) (w 0x5b444080c50ef2 0x1d544588741019e 0x6ac4868001060a 0x12a438a416d8002))))) (q (q (q (q (w 0x17e4469426b8136 0x6ac2fe890c85eb 0x19ec50c816d0002 0x1da4458416d8002) (w 0x18a43ca826a8c53 0x9ae458888111fa 0x5b2174c2e904b9 0x5120b6c305017e)) (q (w 0x112c265411b8236 0xc1649e831a828b 0x10521bdc17d06f5 0x1b6402d462992f2) (w 0x87455a81b30636 0x16e0ca823d02fe 0x104a0cdc0e70335 0x239c471893d0776))) (q (q (w 0x176c2a787008777 0x2652204c45f0812 0x265233dc193066e 0x13c4277818d065e) (w 0x1adc33e81e48d13 0x1c9446c860b05b2 0x31411e83f90cf6 0xc440bf80b3018e)) (q (w 0xf5e1eb89f683cb 0x1b4436486590609 0x8f4267817f09ae 0x19f64ac8a74860b) (w 0x1c9213ac2ff04e9 0x1fe217fc4a505ba 0x13ca3a0c27304d2 0x279c0eb47698af2)))) (q (q (q (w 0x1e6e2bc85948f2b 0x1e8e1af88e512e5 0x1c9457282cd0b11 0x15e438a84990902) (w 0x182416383f90d12 0x1ea62bc858e8b13 0x12042eb871514d6 0xbec4f382328baf)) (q (w 0x158c3e1c30d0f5f 0x3943cb85d715ca 0x1de416386090b12 0x204c11e87d3018a) (w 0x175e133882f04e2 0xd5c38a83c314e9 0x5ac244847b00ba 0x175e13385d71162))) (q (q (w 0xec41af89610b91 0xd453a834f065e 0x33c0738111008a 0x101425c8589089e) (w 0x99c417823d081e 0x220406287790622 0x9c440983f902da 0x161c51345898002)) (q (w 0x151a344c689082a 0x3942a3c7970822 0x1c0436488e30d12 0x123437281390a9e) (w 0xb1c30485891162 0x220418880c50ef2 0x8f40ad83f90bae 0x9c44098267105e)))))) (q (q (q (q (q (w 0x40b687f50eaa 0x6dc51687008b13 0x1abc1e986590d9a 0x11842e484030d66) (w 0x11436e87a30662 0x33c0738111006e 0x12e424c844f03ca 0xc440bf840f080a)) (q (w 0x40b687f51102 0x1d9c3cb41e587f2 0x1324166830d0926 0x16342b1858b05f6) (w 0xb1c3e9848d0dca 0x113c0f288b0889f 0x162429380c50ef2 0x204c0ad85d10b02))) (q (q (w 0x1d54133882f04e2 0xbd20f2c5a50002 0x3143bc444f8002 0x31436d87788b13) (w 0x9c4409844f1162 0x79426980010eaa 0x28642d28001118a 0xbfa0f2c5a50002)) (q (w 0x64c31442ff81ca 0x8f417f444f81ce 0x22042eb88c48b1b 0xbd42d2875504f6) (w 0x175e2d281e509f2 0x1e5c133858d105d 0x16943aa85d704d6 0x243428a8a1884d7)))) (q (q (q (w 0x143450c45d78b4a 0x175c135450d91a6 0xf427a426b83ca 0x9ae1358926807b) (w 0x175e39b8513003d 0xc34344c3d505f5 0xfcc24f822f0af6 0x163439885f50e92)) (q (w 0x8dc0d587351212 0x1d0c2eb84f913d2 0x175e0f2826b0e9a 0x1b6e18685631549) (w 0x1fa23b3c791114e 0x1d9c28989170db6 0x1a8a36dc4f905f6 0x11240b584890136))) (q (q (w 0x1d9e3c888a70252 0x5ac244809b08c5 0x1fa409381290892 0xa6c3b38513122e) (w 0x163436d82f70466 0x26c1c8429b8b5a 0x11240b5848908f6 0x163414d87bd0efa)) (q (w 0x642ad87a88537 0xfcc244847b104a 0x2424411851302d6 0xa6e13384f90536) (w 0x118e3f185ad0e0d 0x118c2eb85f50535 0x229a14dc1e504d6 0xfcc2ad87e90a26))))) (q (w 0x164627c85950b22 0x1ef40b585d91549 0x17d42c8857b07aa 0x175c27c829b05f2) (w 0xa6e0f2826b08c6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,8560329699376321839238),(3,963870386419851397),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,981897982156128310),(14,886396201694690895436865437737),(15,139098422280216),(17,1116978479696379989),(18,990910679572619397),(19,108313439240333),(21,846840451219166216171825692679),(23,139103254118496),(26,127558852092039),(27,1842018981268332550),(28,67103500285674912744685718),(29,1035941177416278159),(30,1044962120431755399),(31,67102725657544451289243783),(33,14610330271413866733609),(45,1182081070102621284282944857290382678790553604),(46,8892371098750474723463),(48,65289853509024612403519621),(51,1013420427345838225),(55,900812294652559497),(56,13208364209366676987945),(57,119688268305299409180672066),(59,990895283725639813),(63,62871669684270893469147278),(64,389300641935207681905832873525591345864708),(65,1720435537103798323),(66,59157704398011392666285937046048768028),(74,113260906135695),(76,67102467042792163320004632),(77,1013428677307343007),(81,14610298719827592028177),(82,10404368998033204142103),(84,138555109081153),(88,1085495069048692902),(97,99135754523020228232028167),(100,1135026966690889852),(102,25389877416327517323706372),(105,12617996332616565071891),(116,689133764974657566),(118,1013428127551529110),(125,1491011),(129,1080943079768596521),(138,130857387212871),(139,9187518998432269648040),(140,9150598491985956544632),(141,389329884951174371177438964367626783047694),(142,9335047902374241239068),(145,7674768869354344947848),(151,9150634525732254580777),(153,8892362091551219982469),(155,990912325216346252),(160,232751467765222564116929134614),(161,136905305260084),(162,1121520017173250201),(169,131955623436372),(171,10330568530181138620424),(173,548888),(177,9298172442926567202940),(179,9335137996365679403184),(180,1040449724912705686),(181,1085491220020011161),(182,9150346227178059522133),(183,123709823844559),(184,1026919682631073957),(195,8892344072204908306585),(196,1135013219238117430),(197,13429788193594314162220),(200,2150190453584585897409895756611588),(205,3800421137435417001991),(206,10846928735012546469894),(207,74962293160179210921418872),(208,10847144912193109417990),(211,819750800968704134),(212,1035925232349929606),(214,1035947774888738918),(215,68010231742057156204273716),(220,100067437764742),(221,12617996332616565317651),(225,981897982156111924),(227,307041168638452088749129302044),(232,119989097627488584571437060),(234,8892402629996791070865),(235,102266259734690),(240,13134550210374361653293),(241,1387177408666705956),(242,5131927506619408376014766806138904),(243,130305081458861),(244,42041865953989732190160205869883236404),(245,9150598490336890331256),(250,886458763716739078921877053478),(252,2109625644049759195788039638269977),(253,131953610137654),(256,106115489980583),(258,131404995559591),(259,1013431976244936861),(263,14905446628855839596585),(264,12839492374438441771036),(270,3800484172986658979881),(273,869296994543542434),(274,626470506366937855769185632413),(275,869296994543485073),(277,8892267488468435869836),(279,9335137996364538290345),(281,1085473625552068770),(282,13909236883231651323929),(287,1139516821348941981),(299,15975159621249294188566),(304,1085491220020134033),(305,14905446628856040955950),(309,5131927510850722531642263755816984),(314,262470492295739760873408970758),(315,981897982156013608),(322,13134568226422474448932),(324,626434233611070915574023757865),(328,1396163717401862163),(329,124826092160020613624643610),(330,8523409192380991725769),(333,23112682194544303402237060339597669316995282542616),(338,11363649248705133297709),(344,819738700769837109),(345,869298644079460514),(346,869298643609600157),(348,851279847053607069),(349,1139514621251829917),(350,1085498367650930864),(356,999920078253449373),(359,1819512527936544812),(363,74961702855362755492569208),(372,6752283041383941660822),(374,67102467358087024028598414),(377,8855504633851362640029),(378,136355548954721),(382,1139534415481462938),(383,391859900516810783),(386,267426484357436292723412115460),(387,887298196832829572),(388,896305396087570564),(390,869299742987010207),(393,1842018981268103174),(395,819754098429173814),(396,1008905282778824789),(397,59488956659663841706005026728650768388),(398,76171219038349435975631020),(399,11953940565911115702276),(403,123709822853201),(404,1026937276964864197),(405,1026932878649892996),(406,1026937276964839556),(412,2150190460839210870385628521054212),(414,107599010100150317097918532),(415,12027736550504854511622),(419,65894390187793823386845316),(420,1121523315305422983),(422,1139534415280054460),(423,963883583378350214),(424,1035941177416278150),(425,1035950524204638342),(427,1085491220154228889),(429,206716307021865),(430,999917878961758361),(435,881444743842984925567394422825),(440,41210956504515735694680840013048119432),(443,1008928926910234782),(444,9335137992515777699993),(445,51509734935509093791522631834990166022),(446,15053020595190753755202),(448,923326993851793540),(450,108211478896886720403791879),(451,932334193106534532),(453,886458763716739087169086742566),(454,986377388634980484),(455,1072180899449401205105204060198),(456,119860593524899),(461,13134550210374026240036),(463,126034354081518715711144013),(466,1400686560898859058),(469,113260906021007),(475,13208337187768711651407),(476,12617964804669790674951),(477,8376892688969361202066576552402985),(478,76171219038349435975893196),(480,1085491220020109513),(486,8892371093253319286929),(490,1139516821281816738),(491,99135754568056224505733137),(492,89464347903039054343864345),(493,981897982155816976),(494,2271892347914856037619194541916176),(499,1080983771162443888),(509,13134550211474074664996),(513,257522056942897136030431387656),(516,7221164273383223972913918572404777),(520,1085491220020060319),(523,98966516727893),(534,122060287959175),(535,262474118076966323544475885574),(546,990909029500354713),(550,977365239832690760),(551,28412966863738020437499911),(552,1013429776952729733),(560,123314344747336099095494722),(562,107599010140684363212816420),(564,107598235332395619655786537),(568,1333122667058085893),(570,1013431426018943123),(571,12147720276),(583,9335169515514481582200),(586,981897982155915292),(587,819740904289640502),(591,8892402623947866505385),(593,869299743725289634),(601,1085495069048758447),(602,586853704731496090487578239174),(605,5132063715993626837453504102244504),(610,103374594981762691779313686),(616,1040449724912705683),(626,108202919607636519910301769),(627,113945317250806005604073494),(630,11275083816),(645,8855464068462723014696),(646,9335169525954070257737),(651,1035941177416278183),(652,13208413752811003355174),(662,255046176864326375480163336233),(663,11363649245956354228265),(667,122406174453919455710953476),(669,41210733388109899868707539066578862216),(670,981901280825409620),(672,1531292598890307652),(674,105565196853300),(675,5030634336814744657967389025959966),(676,7951437456570546440298380358909958),(677,589428548463732511108972005697780283940902),(678,12544348975607361216585),(681,153825742729892264042935279349066809622534),(682,107599010100150317097787465),(684,13503521126143398363182),(693,1080994217999302828),(694,1135037413527748780),(699,13208332683068834390054),(702,131957436039342),(703,131407076245678),(705,10847144917140509089798),(708,1116978477548609589),(710,391859900516835359),(721,272378244514577812723161440294),(735,89464348029149190027550728),(739,15237433991081509568534),(740,462801633332184016474644802302622160035846),(741,14610375307411482837058),(743,614091105568215151004958228632),(745,262470492037476332793527459884),(746,138554573062240),(747,344397826032576769994569828611963960598552),(750,1071984270166843593),(754,123157382897716),(755,1085491220154384591),(769,252559716987521837668862312452),(772,1139543210634780829),(773,1751936540138848260),(774,136897519853593),(775,1769950938648330244),(776,1787965337157812228),(777,107598235323386772274356229),(778,1396149423549374502),(779,1823994134176776196),(780,1842008532686258180),(781,126034501659974905484714052),(782,3514711),(783,3547445),(784,1860016886029533206),(785,2109586025132282222282367259844616),(786,262468980437398884796770648070),(787,257515709381282286892631638024),(788,28412966863738020437475350),(790,107598235323379625314820132),(794,3514649),(795,3547417),(797,136355549544568),(798,3514655),(799,1396151622304178198),(800,74961702832839809687953528),(801,9335065932723052249140),(802,3350817),(803,8302039248048467902494),(804,11437373174605322559513),(806,3252519),(810,3481897),(812,3547433),(813,99135754491495030840434713),(814,1783483730447679532),(815,2515281263158786803703400460992540),(816,1819512527466643500),(817,277330607695589446404865884176),(818,3350833),(820,257522055762161382530610438152),(823,886458763938104537795170590758),(824,2548009),(828,3547447),(829,215426352508430627962171342855),(830,591805464999309062231362437254),(831,5030634336814818517002377548185720),(832,824254950217605270),(833,756685010740740136),(834,3252549),(835,108202919607636520111628361),(836,9334921800490532847778),(837,16913399929),(838,105563317837848),(839,109964048703560),(840,1026900988382969956),(842,981897982155882520),(844,3481929),(845,3514697),(846,68010231796101449700802584),(847,103374594981762692249214998),(848,14610298737421724516418),(849,1026940575633997924),(850,1135044006637436952),(851,900800198816596040),(852,1121528813467713737),(854,2810167),(856,267426484283608800526548410404),(858,15237433991081979469849),(861,89464348029142593159110694),(863,1134990677303271477),(865,954843394345042004),(866,864771401797632064),(867,1134987379439861884),(869,89464680070542517336350758),(870,3481957),(873,17613609726801645310645872814238875652),(875,3481959),(876,2941239),(880,1080944183911415920),(882,1139540463197888669),(883,131954281259072),(884,963850593599782998),(885,819735405523927094),(886,16107700349),(887,684627416702812184),(888,1008886589873487968),(891,68010121075104613750276160),(892,544994935452770340),(895,657604719426961424),(896,107598382910851808959569961),(897,126034354072493372836585513),(898,3383679),(899,1026930674324283433),(901,138554572243009),(904,14647097636781151109126),(906,1117012568181407864),(909,8855301925678172479529),(910,15033958525),(911,11437373174605322534943),(912,1085491220154261661),(914,28412966877252667945926678),(915,5030587289350263811487800436637816),(916,136899465838632),(921,1085491220020134093),(927,1013430876867518665),(928,136902150111284),(936,6004321182859828938078344638955526),(940,711654505246302225),(941,99135643833552435346219033),(942,9335169517714511872120),(948,8892375605649039999142),(954,71939609626716073085943942),(955,8302030241949530955840),(963,1139543211977146573),(964,711649014467035166),(966,7895918079571503816727),(970,57430913191187504625344669),(973,8892375605649107181744),(975,15385147564608570695757),(978,1013428677710053533),(979,1035953266741813289),(982,983027757818548728225922727940),(983,72844901930781153829314717),(984,1080989268317249641),(985,9335133490566693093533),(987,1085491219550249117),(989,1697891148070535190),(991,1396163716931960851),(993,72844901921765158481551517),(998,138551887667272),(999,8412670170691841892436),(1000,138553900974177),(1002,138553498476640),(1007,18858582120),(1008,8892344075504718643407),(1016,125906161967156),(1023,8412616116501197168692),(1036,31133566520765789206003734),(1037,9298185943824139755625),(1045,72846304040972138493558980),(1049,72846230253987597116801177),(1050,262468981064678267941168398340),(1062,1396163716931960863),(1063,14647012062339038109700),(1065,12617982821817683009561),(1069,1139531116677685405),(1072,3456759802610970293228846808983953707041439748),(1075,107598235323386772274618404),(1076,1117018059497611305),(1078,1116972980930379896),(1080,465523892125557326400555437718122614956036),(1095,16913006713),(1117,8412679160296561352741),(1132,1540282755446382614),(1133,69823140833611887920095368),(1134,3416421),(1135,1860038328989564950),(1136,28412966809682178847457288),(1137,3383639),(1139,3383607),(1140,2029313002488157380616),(1141,1540282755446104086),(1142,1396149973036736534),(1143,11437373172956055117855),(1145,84120693112872),(1147,12147720312),(1149,13208364209916567396422),(1150,977347096280104984),(1151,12618036865012607475737),(1152,977365238222078024),(1153,138555176222820),(1155,3416405),(1157,1040450275608436886),(1158,65974992961560),(1159,123709487833241),(1160,8006751703237483102272),(1161,8412724170455587283040),(1162,16107962433),(1165,1008926177124515936),(1166,16711122996),(1168,139104864895060),(1169,16979525716),(1170,16979230772),(1171,16979525684),(1172,138555109081185),(1173,108202698242201285109932073),(1174,1540340480276619346),(1176,3416373),(1177,92919001186358),(1178,1139543210634739869),(1179,3514709),(1180,981897982156210240),(1181,8302007728899599098006),(1182,3383655),(1183,2941285),(1184,131956428709984),(1185,131954281226304),(1186,136355548954689),(1187,123158188204128),(1188,4464580470438883541014),(1190,99135754568063921825587268),(1192,968358042658701342),(1193,954848888547090457),(1194,136902620119112),(1195,116558701961241),(1197,1013430876867526809),(1198,8301967182757513912470),(1199,1387141674270367780),(1201,11437229051169969717255),(1202,1396149973036736550),(1204,1396151622304178214),(1206,136899399000088),(1207,107598124629397786098835497),(1211,1400671166997774358),(1213,12544240884268099321929),(1214,98966516178969),(1215,99135643779503741924089881),(1216,8191210155471250104470),(1217,8412616116498780954676),(1219,99135754459968184181399577),(1222,1481701871268839432),(1223,990895282651799685),(1224,93695551328666361425813529),(1225,1396146123605008409),(1226,26297162157928486757777430),(1227,138551351017569),(1228,10330424401798990340103),(1229,1121513960731312182),(1230,6715326459403781218327),(1231,1396146124611698710),(1232,138549740183592),(1233,138550679707702),(1234,89464237222577360865640456),(1235,89464237222577360865640473),(1238,1135024764445753439),(1239,990912327162519709),(1240,136899667066905),(1243,131953475952692),(1244,11437260579116744433689),(1245,124825649627337670324174870),(1247,138555109081201),(1248,1121523316177813670),(1250,1013430327178879174),(1251,972895730301067411),(1252,11437373172956055117849),(1253,1121495273731162137),(1254,138548666638360),(1255,136351589531748),(1257,131951596904472),(1258,1013430876934611145),(1259,1139534415280054473),(1261,1085491220154351823),(1262,1013428677844271263),(1263,1085491219751690447),(1264,1013428677374484637),(1265,1013430327178879133),(1266,1540278906819698713),(1269,990895284665180317),(1270,138552693170260),(1271,138551887863880),(1272,138553901129830),(1273,138550679904310),(1274,8892375604549595537584),(1275,99135754491495030840434705),(1276,1080989263015518249),(1278,136352327770232),(1282,99135754595085519187116040),(1283,8855391997672062066729),(1285,138548666179608),(1286,131951596412952),(1287,16912769145),(1288,12148039800),(1289,131953475919924),(1290,138550545686580),(1292,139104864895076),(1293,12618036868861838114889),(1294,16710639668),(1295,9297978755151536250903),(1296,9298185943824139460677),(1298,7969961827575153287318),(1300,307042983687519092713074475052),(1301,1040453574210543817),(1303,1603340298196131876),(1305,1396146124343336982),(1306,11437229051170506792998),(1310,869298644079050780),(1311,89464348029142593159110664),(1312,4464580457792821968904),(1313,13134568226422474448964),(1314,1071984270166909129),(1315,99135754491495030974652441),(1316,1040435979809579158),(1320,8191322747112812363911),(1323,8892262985418564313228),(1325,972895730502393991),(1326,1531274456948449348),(1327,16644571233),(1329,89464348038150891455676424),(1330,1085473625820594321),(1332,70126220906306276918108296),(1333,9150670547930928717944),(1334,138553766740065),(1335,122060220317767),(1336,122060219670551),(1337,16913399905),(1338,8560329690579020873862),(1339,8560262142083443769477),(1340,138551350796352),(1341,574473094970082798742581878982),(1342,767589927709886204974876516390),(1343,15053002578593220976646),(1346,12617996332616766644255),(1348,9150566960191495512184),(1349,136905305161768),(1350,131952670613544),(1352,11437445230550093045801),(1353,138549739921448),(1354,99135754586077220420763656),(1355,12618036868861838041110),(1357,136904231419944),(1359,272378244514564324466885181462),(1362,8892393620598513279152),(1363,8302025743849005637833),(1365,10330316306611169271816),(1366,12617964804669589348377),(1367,3088695),(1368,89464348038150891925479432),(1370,10957829906074121445417),(1377,10330505461644010897425),(1378,990910679573143685),(1379,8892344075504718635209),(1382,1013431976446255249),(1384,1085491220154384529),(1388,118761685901462),(1389,1396146124611641369),(1394,1139540462862344349),(1395,15385134050509878386741),(1397,206716306792489),(1398,1396146124410314774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c2d689f90a15 0x175c13d81e504d6 0x1fb42d687a68537 0x9ac0f2829b04f6) (w 0x144c3ec429b8bae 0x16b42d884639012 0x142e14d826b03ca 0xa6c2d8827b0e71)) (q (w 0x9ec39a429b8a16 0x16462d687ea8a17 0x16442d6827b0e95 0xa6c28e85110b23) (w 0x22da0f2c26b03ca 0x1fba135c5130b5a 0x43a7826b04f6 0x7960f285a51196))) (q (q (w 0x66c23880b300b5 0x20bc55a823d032a 0xfe413882671026 0x232c0b687f50eaa) (w 0xc6a02dc5ad117a 0x237432a86d70c26 0x5fc26786730cea 0x13fc50c419b847a)) (q (w 0x16940f2805b121a 0x141c27d859080b7 0x16e0f2805b0002 0xeec36483671431) (w 0xcd41fc8267105e 0x16c0f2890d0a12 0x9ae49385a50eaa 0x16c13585050001)))) (q (q (q (w 0x249c05f805b83ca 0xb04163897c83cb 0x169405f881284d7 0x16b4231429b80b6) (w 0x405f85b10356 0x2c00886a68583 0x20c39243bb802a 0x187438682fb059a)) (q (w 0x15bc3fc80dd11b2 0x201c11b849f04ca 0x2fc3ec88011022 0x20e2d882c10bea) (w 0x20a160c0bf0f41 0x2fc0f440838be6 0x20c2498499020a 0x16c0f285b1081e))) (q (q (w 0x20e02d826b0b4a 0x405f85ad0ffd 0x20c1aa805b0536 0x16b441f405b8b62) (w 0x61a0f2c5130107 0x17d441b883d1222 0x1cf400081e50fba 0x250c02d85a51092)) (q (w 0x79602d85a51092 0x24e20f4c3430ed1 0x1fea135c47b0912 0x79402d829b817e) (w 0x794288808283cb 0x16c2d288490002 0x20e1f0879a80b7 0x17f402dc5b100b5))))) (q (q (q (q (w 0x1494293888083cb 0xba407c834e88c7 0xaec0d1841109e6 0x48403c871481f3) (w 0x177203cc139027a 0x66c54842e98af2 0xa1627f82848933 0x3143aa83790ef1)) (q (w 0x204c0f288b1017e 0x1ac22c8c5a51102 0x15ec07c45d782fe 0x172207cc2bb0596) (w 0x1a6c49b894d0186 0xb2e188851507f2 0xf4c0c6811506b1 0x1b74107818b0d76))) (q (q (w 0x15e401580370c2e 0x1abc38a88e30d32 0x176c4bd84810d56 0x16042e889350812) (w 0x3143bc80b3018e 0xd9c462865707f2 0xa9428a84db0a9e 0x167c124829f053a)) (q (w 0x19b418886cf12de 0x5fc465886b0596 0x1294496411580b6 0x15ec3cb86b709e6) (w 0xaec07c87030346 0x12343e9840f053a 0x179c1e184ee81f3 0x75c09287150af2)))) (q (q (q (w 0x176c09c85630966 0x12343e980f9126a 0x104c198855881f3 0xb3c2e684930bd2) (w 0x1cac10a820f15a2 0x1d440d080570d76 0xdc30b86e30c9e 0x1a5c35b87090186)) (q (w 0xaec38181ef0ca6 0x21ac4658581053a 0xc440bf85150fa6 0x22c424680b3018e) (w 0x16c0628779022a 0x83a10ac24b07f2 0x68c35d81d70516 0xcbc30b84f7031a))) (q (q (w 0x196447184130056 0x132436886c90926 0x158c2c585850e02 0x3e410a85db0a9e) (w 0x1f4c43588cb06aa 0x31c188817f0a2a 0x454458848d0166 0xfe402d80c50ef2)) (q (w 0xb542f4402b89be 0x166404282110ab2 0x25bc4bd86c10dc6 0x30c3668937006e) (w 0x1a5c384866b0cda 0xaec381824903de 0x1f4c43585d1053a 0x1de4188817f0a2a)))))) (q (q (q (q (q (w 0x137c1fc805b018a 0x1c7c2a34085847a 0x153c38086d10cf2 0x21449a85db0272) (w 0x1604015882f047a 0x22c424683110a2a 0x16c0628779022a 0x104c19383588057)) (q (w 0x1b2436788e30d36 0xac462833506ce 0x1de408a88b1091a 0xfe428a8311018a) (w 0x16940f288b08057 0x1fd40158a18810b 0xae2c885a51026 0x63c365867112c9))) (q (q (w 0x1ab420a40c385a2 0x126024810a81f3 0x1a0208ac44b0999 0x5dc12441e58346) (w 0x16c015894483df 0x39c33d402b8b4a 0x2341048774841f 0x10c414a408d8122)) (q (w 0x7a629381e88413 0xba2108c4ff08d1 0xc0c41a42158a4e 0xa7e1ff8852852b) (w 0xd9a165c5071561 0x11240c342cf8a2a 0xb461808338830f 0x7d2046c2030119)))) (q (q (q (w 0x13fc2d141f58332 0xba627f83048407 0xc6a182c5430aa5 0x13f4343431b82fe) (w 0xce6188852c864f 0x197a0cdc4ff0335 0x1424461436788aa 0x195418d44098a36)) (q (w 0x12a416b4455927a 0x11a62fe88b085af 0x8f416980e50e49 0x13de2e888f689e7) (w 0x14b61f483df0015 0xe3e359838f0d55 0x18ba274c6d909d1 0x99c42445478c42))) (q (q (w 0x7e42cf89948aa7 0x14dc13141f981ba 0x2132061c0c30d96 0x3e625280e501f2) (w 0x14de40480c50ee1 0x276a015c5b10055 0x1616244875d05ae 0x133426383ed05ad)) (q (w 0x13222c2c5850b23 0x1b5c1c5459985ae 0xe2e35e86b90cf2 0x16c44083791289) (w 0x1d5404280c50ef2 0x8922d1c5a5017e 0x13f416b88c50ac2 0x16b408688bd0cfe))))) (q (q (q (q (w 0x89624687d30b0a 0x161635e86790c7d 0x16343cb82251289 0x1de4465816d00b6) (w 0xac4998085018a 0x168c2d280bf0eaa 0xae27b85a51026 0x16a042c7070fc5)) (q (w 0x1faa02dc02b0bee 0x21638380850a22 0x1f120b6c9131151 0x1b0a112c7c109f6) (w 0x169444944f78b52 0x17262d488908b47 0x53a2e6c57b0b29 0x14f2045c4af0116))) (q (q (w 0x1daa2ecc47b0912 0x173a2eec485091a 0x1982309c53d0952 0x180a310c2a10556) (w 0x171c20a82db0802 0x92c07d88e30d6a 0x8ec2ca460381ba 0x152630785488c9f)) (q (w 0x13bc10a85230f65 0x5bc1e183c908a6 0x4f422d83af0a7a 0x177437284bb0272) (w 0x12210ac76b058e 0xcc20c404981b6 0x238c06e85c70c06 0x12ee06e899c81b7)))) (q (q (q (w 0x148e24e83ff0829 0x56c305862b0195 0x184407187ac8197 0x6ee20081ba81c7) (w 0x171e16d818f12c9 0x180e10f80570369 0x185a305c0e712c5 0x14f2315c0af0182)) (q (w 0x18ac31046578242 0x182432b81388c43 0x18842ee876b0822 0x14ba208c29d111a) (w 0x19e4548462b847a 0x7649e801c8caf 0x197e13f82790ff5 0xc6a17ac5f505e9))) (q (q (w 0x19d432a86d70182 0x6544a44671847a 0x19fe11e85070cf7 0x23ba340c50b0f39) (w 0x1a1e16e80e512ee 0x1bcc33c88e30d3d 0x16f234fc5bd0dfa 0x73417744e789ce)) (q (w 0x196423846ad8392 0x5fc17482850da2 0xd82142c19509fe 0x167427442e9931a) (w 0x1684238c99504a6 0x6542bb41f983f2 0x129416e869e89d3 0xc5426c46af81ca))))))) (q (q (q (q (q (q (w 0x27220c0c5150302 0x57456143158bc2 0x1366252868682bb 0xcd450d85df11f5) (w 0x167427245df89fa 0x3740fc44e59436 0x7e2343c19503f3 0x250a0fcc195066a)) (q (w 0x18bc0ab46b18bee 0x245441e41578d6a 0x1b062bf85928d73 0x102443f850310f5) (w 0x1f8c28087ec8813 0x1cf2204c4090fe6 0x17d44914501941a 0x1b2e2d7805b110e))) (q (q (w 0x1be418781e11451 0x14440bf82110a5e 0x97c401430f899e 0x15cc2d083ff061e) (w 0x13a419385df103e 0x187c3f288510ba2 0x238c37a88dd0dfa 0x14442de86f3127a)) (q (w 0xc3e02d85af1112 0x8f4124860b0821 0x16c428817f0b8e 0xf8c25784ca864f) (w 0x103c05b82148823 0x85602d85af0e8a 0x1f9435783270f15 0x1bf430f867900b6)))) (q (q (q (w 0x99c10a43278b7a 0x222c4928327103e 0x22244398511061e 0x1b2c2d7805b1126) (w 0x17dc41c430f8b02 0x16c449830f0bbf 0x17cc448430f8b5e 0x16c449830f0c17)) (q (w 0x17844dd430f8b5e 0x1bcc06e8335046a 0x178c05d80da8db7 0x1bcc36d86791392) (w 0x200c3a285bd0dfa 0x17dc41c826f04f6 0x6ac288805b0b5e 0x17dc13288388db7))) (q (q (w 0x16c2d786db103e 0x22244398893061e 0x55a187c05b0b5e 0xc3a36dc2d5094a) (w 0x14240fc430f8b4a 0xc3e2d6830e83f3 0x152e32c81950a95 0x222428983270d95)) (q (w 0x24942d7805b0fca 0xc9e02d892300b6 0x1be42a786e512a5 0x5fc36585a51126) (w 0x1b8e2d7805b0fca 0x1d1437182151115 0xc9c40f85a504ce 0x16bc02d88890d96))))) (q (q (q (q (w 0x8562d6805b124a 0x85444885f31125 0x177c2d285af00b6 0x16c491805b0b5e) (w 0xc9e16c8660842b 0x2844e481990c2e 0x19413286c3103e 0xcbc19d837100be)) (q (w 0x135428c88fb0616 0x61433c88dd127a 0x1bf437a86f30306 0x214420785bd0df2) (w 0x153c29c85bb111a 0x222427d84cf0e8a 0x17c137880280bf 0x127c2b78539154a))) (q (q (w 0x17cc4488187046e 0x1b2c10a85f71072 0x17e02d85af061e 0x4ec46d809d004d) (w 0x13d409281bd012a 0x136405b832f0ed6 0x99440f86130f16 0x176429e83d503ae)) (q (w 0x16c4041857b1006 0x61c3a2805f1116 0x14e424f8167045e 0x20e4448823707e6) (w 0x103c2dd85f70be6 0xc3c02d85af0f6a 0x16c49182150d96 0x28bc2a540278b5a)))) (q (q (q (w 0x149c041405f82fe 0x20e0f3856a80cb 0x25618083030825 0x2762b8819509cd) (w 0x2863d680df01c5 0x74206fc3230889 0x2ac30c40e381c2 0xcd44c3413b8176)) (q (w 0x6661f68694830b 0x13aa069c40101a5 0x6f649e89bb049a 0x74606b81510215) (w 0x13ba10ac429083d 0x17bc443422f8af2 0x9a441c4303912a 0xc8e0c786d2861f))) (q (q (w 0x1a8403984670195 0x104a039c15b0c22 0x32e1db83b50b3a 0x2ec191884f04a5) (w 0x69a19dc23d0156 0xdc627884ef0082 0xcf21dac4a51509 0xcf6188897b0a2a)) (q (w 0xbfc409859f139e 0xfe401588d70b1a 0xed435b88dd120e 0x20bc3cb85f1121a) (w 0xed6082802b11ae 0x4b2222c50f09b5 0x17cc45041d383a6 0x13562fb883a88cf)))))) (q (q (q (q (q (w 0x2212273c5ad0ad5 0x143e2d784eb804e 0x131a28cc0271075 0x10c4275454b88f6) (w 0x152c1c1838907ee 0x42c53883608ad7 0x1bf437d86370d36 0x173c43980550b7a)) (q (w 0x16ec1e7856b07e6 0x1d14391815508f6 0x177a2b5c47b0992 0x16b43d945df858e) (w 0x1e2c2b58ad10bbe 0x216c275456b88f6 0x16b43e7456b8ad6 0x9c44284310bbf))) (q (q (w 0x15ae2d7854b0ad6 0x145a309c5af1109 0x2dc40141e583ca 0x10a43a2876b0b62) (w 0x145e2a5856b0a1e 0x145c220843509d5 0x99c26a45178a96 0x145c02d854b086a)) (q (w 0x176c2d6808289ab 0xb941ea85cf0ad7 0xe0c3dc85f71076 0x16c20285bb08f6) (w 0x20a2e7c4d50a2e 0x20e2b186b105ca 0x176c162829b0e79 0x11ec1c185f70106)))) (q (q (q (w 0x75c2d684d50a2e 0x173c17e81290b62 0xa6e2d882c08107 0x135428b80830e6a) (w 0x109c0f2825c8107 0x796175843101fa 0x1d1c40280b70ed9 0x16c422e812103ca)) (q (w 0x16c2a5847b0712 0x20e04184d50a2e 0x29420e9c01303a5 0x5c4014838d01fe) (w 0xa6403e85ad0652 0x74c1c1812d039a 0x128c52481d682e3 0x158c16285da83cb))) (q (q (w 0x109c1a881e50533 0x5c400680a70256 0xe0c1c483f700de 0x13c41a8406f8b62) (w 0x16b400682590a7e 0x8c42be812d05f6 0x29e0e481cd058a 0x3409581e506a1)) (q (w 0xa5c2b5400d8712 0x128c006812b825a 0xe0c1c4841d014e 0x9940378ad10866) (w 0x10d421484310992 0x129c23d82fd0a96 0x3dc12d812a801b 0x1bc568800d084e))))) (q (q (q (q (w 0x10a421a82fd0706 0x11ec264854b0862 0x1a22006c265094e 0x972037c089044e) (w 0x3f40a7806f0756 0x1be1c4812905ca 0x8cc2b184a305f5 0x1b9409285ad05e6)) (q (w 0xbf4037800d058e 0x1ea006c4a708f6 0xb1c3d9813d15a2 0x1f4c04185ad03a6) (w 0xe0c00681cb0012 0x152c21982fd08f6 0x16c402400d894e 0xac491406f9006))) (q (q (w 0x154439402b9146 0x2fc3a340838e46 0x99c2d8806f00b6 0x16bc275800d0b5e) (w 0x174423b400d801a 0x2261a0841e80df 0x179a053c5af0f69 0xebc29e80fd8956)) (q (w 0xb1c372813d05e6 0x6da094c0b70ed6 0x5fc02c89a503e2 0x4a405b85dc8257) (w 0x16bc44287451006 0x16b4006802700de 0x4a61888a4280df 0x4b605f85b11009)))) (q (q (q (w 0x1bc02d874700b6 0x12ac218808882e3 0x29ac21884cc8113 0x21a428a88d31102) (w 0x72e3fa85ad117a 0x74e03785b1082d 0x12b426441e5891a 0x1a5405f81c283e3)) (q (w 0x4f43d983af01fa 0x16c40e982c70dca 0x5c4037800d03ca 0x14c555400d8b5a) (w 0xc1c1a3882a80df 0x5400583e7035a 0x275a07ec4310022 0x144c44c41718862))) (q (q (w 0x320e9c7e71146 0x2abc4b2400d84ce 0xefc008835083cb 0x1bf416e8256844f) (w 0x2bac11e8951032a 0x2c13b81ad0032 0x12243ae86430776 0x1caa118c0cf08f6)) (q (w 0x102457588d30c06 0x95c2de888084af 0x19d447386550de6 0x8f4204819504a6) (w 0x2bac16e87ba84af 0x95c462887b0f26 0x2a344794257847a 0x7ec417425784ae)))))))) (q (q (q (q (q (q (q (w 0x274405425784ae 0x1fe43ec88131022 0x8c44ef840904ae 0x33c13f800d05e2) (w 0x132c113842101de 0x27621a848908f6 0x2c118806d0221 0x3404e84ab0022)) (q (w 0x9fc23d8489086a 0x254433c8aec813b 0x16f408886fd019e 0x64036851d047a) (w 0xeec008800b04ee 0x10d4006875d0c86 0x1b613f847b0912 0x89e255834b083d))) (q (q (w 0x1b621a809d00da 0x19a404ec5ad1111 0xa744488a070a36 0x207c1a683ed00ae) (w 0x14f43f287231006 0x5bc4ad800d10e6 0x8c621a84c7094e 0x1d7c29785ad0a6d)) (q (w 0xa74163823d018a 0x27dc18886a284af 0xeec13b83db0ab6 0x95c2ed834d07ee) (w 0x1bf437d861f0d36 0x95e1e7816f0b7a 0x95e12b85ad0109 0x131c253827f0395)))) (q (q (q (w 0x19a450c41cb886a 0x15c14e88d3043e 0x1cac440834d07da 0x95c0e587f50e2a) (w 0x129c0b7895b0b4a 0x72e1188435098e 0x6441783ed03f5 0x5bc2d2800d0396)) (q (w 0x10d426384a712b6 0x70c1f68a128397 0x5bc25381cb1026 0x10d4036895b098e) (w 0x70c1f7806d8b4a 0x131c253816f12b6 0x17cc1f3421f886a 0x72c13081eb07de))) (q (q (w 0x131c0b784a7043e 0x10142d2843512b6 0xe44184841e8397 0x13042288011002a) (w 0x11ec244843507ca 0x12ac062849483d7 0x123424484350996 0x7ac036421f88f6)) (q (w 0x190a0f5c1cb080a 0x7ac265821f0956 0x1b20e5c4350396 0x12142ec84ab159a) (w 0x14f2036c1cb086a 0x8c20f5c3ef0b5e 0x5bc25381eb0b5e 0x72c036895b098e))))) (q (q (q (q (w 0x12ac566406d886a 0x1b62d8806c8397 0x1b20f5c4a70a95 0x17cc38a406d84f6) (w 0x22421a81eb13ae 0x275c1f385a500da 0x1b4044843503d6 0x19c416e8964843f)) (q (w 0x1a8c0ca87890386 0x125413b84ad0b62 0x61c1ab883301fa 0xc1c10f858106f2) (w 0x540088019068e 0x275c04483910016 0x3421a81eb00da 0x109425681008033))) (q (q (w 0xd1c00c800d083e 0x42036c43103d6 0x10c40f5806d0112 0x1b4044839080db) (w 0x10c44eb843103d6 0x10c40f580150016 0x9c494406d8112 0x3fc07b83068203)) (q (w 0x8c600d810a843f 0x1b120f7c2ad03dd 0x17dc36242578be2 0xa5e254851684b7) (w 0x2a7a160c5f11129 0x9c16042c58ade 0x127450d42c1861e 0x5cc27a42eb87fe)))) (q (q (q (w 0x2012187c7b9068a 0x4c12b434d804e 0x1f5a12bc00f0012 0x13a212bc2570b4a) (w 0x1f4a1d5ca910db2 0x3c001425784ae 0x2412d400382e6 0x5ce12b8013001e)) (q (w 0x95e1db833306b1 0xd42199c0b30e21 0x10841e3809300ce 0x3c21a84ad029e) (w 0x9fc3e94067839e 0x19c3de85f50127 0x5cc3be84df059a 0x3a400780130dd2))) (q (q (w 0x1e72033c7350012 0x19c54880e984f6 0x5ca033c1730e6a 0x141c2de41cf8a16) (w 0xedc2d387d2876f 0x73c341819b0f82 0x4c03388e70de6 0x892033c009001e)) (q (w 0x53a112c4df0b66 0x17c07443db878e 0x237449e85b30d22 0x16f437e86f50de6) (w 0x5cc2d4886d044a 0x3c00980090e6a 0x2400980670d86 0x18043de4067801e)))))) (q (q (q (q (q (w 0x17c0e7879c81d3 0x24f437a88dd0dfa 0x17e11285bd0de6 0x7bc16581f5064d) (w 0x44434180451522 0x18043de844104f6 0x5c05780c10c2e 0x1eac00780090026)) (q (w 0x196433c81730f92 0x1bf430f86f3127a 0x8f43eb82250b7a 0x281435340178e6a) (w 0x103406f80450616 0x4c22084870222 0x5c074800f0012 0x1a6c1c2805f0f82))) (q (q (w 0x1bcc37d88e3127a 0x9c11287d70b7a 0x5cc39a80930e6a 0x1a0c112867a802f) (w 0x4c13f827b10da 0x5cc39a800f0012 0x19c11e8017019e 0x42838680802f)) (q (w 0x5c3da809302e6 0x5e0b9873500ce 0x17e39a827f02e5 0x19e4033c2dd1521) (w 0x9ec34183b70dfa 0x21b400b81730e6a 0x3c009800900be 0x17e24189d4802f)))) (q (q (q (w 0x4c00b82670dd5 0x5cc39a800f0012 0x24e2d887a0802f 0x1e840498a0f1421) (w 0x11543354017802e 0x1032049c23d0cce 0xe8c26340df890e 0x7d623c84c681d3)) (q (w 0x11e41c84225894e 0x3bc49d43858906 0x17ac36343e5886a 0x10262f9886c87ef) (w 0x107605680bd0c2d 0x10242d285ed0d8d 0x10862958a748813 0x10b206fc44101bd))) (q (q (w 0x16c0544427894e 0x9c054442d9126 0x9c46b44519092 0xa444e480cc88ab) (w 0x102a066c24b01f6 0xa4648388dd0c5a 0x11c2117c34b045d 0x298a238c195066a)) (q (w 0xf453a447780b2 0x12562418732807b 0xf62151c2a30645 0xe5418f43d98a3a) (w 0x13062538422863f 0x286226ac3451055 0xd0400544e98b4a 0xfb43234347868e))))) (q (q (q (q (w 0x1fea275c4c7099a 0x287432f450b8be2 0x14de2f6891c8a37 0x129c29fc7330385) (w 0x10041d2454b8956 0x14fa1d2c2430f7e 0x10060f589df0c86 0x14fe1f183ed0385)) (q (w 0x131a2b5c48b0385 0x6be4ef8721035e 0x15aa2a5c54b098d 0x277c0d7854b094e) (w 0x146c39c89cb035f 0x20440d784168a97 0x10cc2d488030a6e 0xe9c27541af8a36))) (q (q (w 0x3e4197836d14f6 0xfcc3a081950d0e 0xfe428d8739088e 0x20243ec84ff1006) (w 0x20040fc87408ad7 0x146c39c87d90ad6 0x169c13e81430b82 0x6bc402880b0b52)) (q (w 0x6be1a68a148287 0x15ae2c782290afd 0xbea2bec5ef1239 0x904191457f856a) (w 0x3640c985468b1f 0x165a2a3c5a11332 0x15ec18e456b8ad6 0x204a2e7c2b50586)))) (q (q (q (w 0x1040dc457d8afa 0x2002020c4ef09e2 0x122c4bd86470d52 0x13ac40489b108be) (w 0x241c1fc87390b4e 0x200c28d88d90d6e 0x7642c741b98b52 0xb34186825104aa)) (q (w 0x20442e181b889d7 0x201c409891d0bda 0x1d020dcc13f0afa 0x146c39c81b901ba) (w 0x1d0440941b99026 0x6342b784f08bb3 0x176416e89930bd2 0x1af430e86790e1a))) (q (q (w 0x6e43c080d711b2 0x200c28d87390b8a 0x17b440885250b52 0x201c4098143123a) (w 0x15e40e141b98afa 0x201c219854a8bbb 0x24744db88130afa 0x14dc409454b9026)) (q (w 0x17741de45379022 0x132420b872108fa 0x14542498403079e 0x100e39c80591012) (w 0x176431183370625 0x164201846f06fa 0x174440687fd0a2a 0x128424e8739123a))))))) (q (q (q (q (q (q (w 0x20241fc88010a36 0x6e424986a91306 0x16a4401854b100a 0x204c0a185370a4a) (w 0x1f620a1c57d100e 0x169c409814304fa 0xfac4fa41439026 0x14402586108373)) (q (w 0xcae2d9832a80a3 0xdae20683a106d6 0xd720a1c1430a15 0x181c409435d8876) (w 0x17dc4094403923a 0x142e30288068943 0x70a201c5d10805 0x7ac2468aa713ae))) (q (q (w 0x200a28dc34d0862 0xd3400c85af082e 0x142c20187fb0a36 0x100e2e8891d1026) (w 0x174448e85f51025 0x100c20088108a17 0x142c1a688070862 0x158c18687948807)) (q (w 0x8ba15dc2bb15ca 0xb419f422f8a3e 0x102a016c35906c6 0x75214ac0bd052a) (w 0x17ac0a141d58476 0x285219fc403102a 0x16ec0a144038806 0x17944094143923a)))) (q (q (q (w 0x11fc164450b8286 0x129c25581c28593 0x4de23f81368387 0x32a28dc6a50fed) (w 0x57438b40cb8766 0x152e25480c88a6f 0x1b822b1c4691091 0x1a2c46944098812)) (q (w 0x1d1402d87468afb 0x40e081871a8bb3 0x1776449805b1145 0x95411880330199) (w 0x18dc33c80dd046a 0x129c26540cd8dfa 0x120c38a4231886a 0x1694015423588f2))) (q (q (w 0xd76258835c8c03 0x6e2258c4490135 0x10c426a41b98a62 0x180e220811089ab) (w 0x5ba302c5111529 0x14240c24607886a 0xc6e11e831a830b 0x11da07ec39101f9)) (q (w 0xc4414844778a12 0x186604a87ac8523 0x11c204ac0950141 0x141446340a18a12) (w 0x13ec45f44719106 0x16c34544fb918e 0x1d5c05f88148c5b 0x17ac02d82670c87))))) (q (q (q (q (w 0x191e2da805b111e 0x26c26684750d8d 0x1124099805d0ef6 0x18b41f98643018a) (w 0x191c418858d0f32 0x4ce2f5805b102a 0x4ca23ac271111d 0x115c0b541338b6a)) (q (w 0x12a4264464786ae 0x9bc447467b88fa 0x428387f70c86 0x1fdc316818700b6) (w 0x231c02d80010a0e 0x4ce2f5805b0266 0x402d85eb09f5 0x144c3fb44fb8266))) (q (q (w 0x17ac0c38507917e 0x18b4000805b139a 0xbbc0f341878266 0x7360e6867b04ca) (w 0x132417d830d096d 0xeb42b283830b9e 0x2e43bd41e78b2e 0x1f5c20781e705df)) (q (w 0x8dc03283f309f2 0x141c0c384fb111e 0x17ac31680010266 0x73417741e780b6) (w 0x15ec0f380c90ada 0x8dc2cb849f00ca 0x16c2f5888f0a0e 0x18b41f9800109f2)))) (q (q (q (w 0x4ce0c384fb0266 0x190a0c3c00b0811 0x16c2f5888f04f6 0x14743fb41cd8b6a) (w 0x4cc0e685eb1106 0x206a0e6c00100b6 0x402d81cd0bd6 0x17ac23840018266)) (q (w 0x1ec411b80848267 0x82419080fc810b 0x160426f84d5045e 0x42c06c831281fb) (w 0x7340258312839b 0x73651a81b08097 0x79e07580f10de1 0x8be147828d04a1))) (q (q (w 0x257c0d9801b0125 0x5fc0ca801b956a 0x12b407489dc8127 0x225400088a481d3) (w 0x7d2146c441086a 0xfb438541f58952 0x12b43cc428f8192 0xbbe3248adb114a)) (q (w 0x2364190c5a91129 0x19dc30e849301ba 0xbbc178888f11ae 0x2252177c757102a) (w 0xe8c2654471817e 0x2fc28d449f898e 0x13ee2d48895123a 0x55a283c0550e59)))))) (q (q (q (q (q (w 0x24720abc2d300b2 0x1e642d4889509e6 0x145433442d38926 0xcbc4e088bf09e7) (w 0x25a42098263031a 0x233c47388e30b8e 0x28fa209c21b00ae 0x1944481851b8a2a)) (q (w 0x13ec02b821b0826 0x86e48e83f90926 0x122c2fd826111a9 0x86c39680c50ef6) (w 0x12bc064844b118e 0x38430b82d30952 0x31c4378493089e 0x13ec1fc891d047a))) (q (q (w 0xcd41c58a1a8437 0xb4e1fc81950a12 0xb4c10d858511b1 0xb5424984fb123a) (w 0x8ac385421b8642 0x1d4245813d0572 0x324396877b07de 0x12a4257816102be)) (q (w 0x55c31787990216 0xbbc06e80590d6a 0x124c16a821b0eae 0xd9a0abc4fb0fae) (w 0x233c45f897b0172 0x247210dc3f910de 0x57c3bd422b848a 0xae624384c682bf)))) (q (q (q (w 0x1c04061839b0315 0x1c0c1488655054a 0x19cc33a893111ba 0x145411e886f119e) (w 0xd7a061c31102fe 0x1a5c02284f5065e 0x63438181110b82 0x18fc4b48263019e)) (q (w 0x185c36e80c30b8e 0xc4446380b3006e 0x31c48185150756 0x8ac40a823d041e) (w 0x233c1fc860d0eae 0xc8416a84fb10de 0x21c0d282ec8187 0x1cb453a803d1382))) (q (q (w 0x42c5568161065e 0xbc412586350c3a 0xfa01ec52101ba 0xd3c2fd88d50162) (w 0x6344e084f1078a 0x148401e867704aa 0xb54178824b081e 0xf636d879901ba)) (q (w 0x5ec32988dd10cd 0x167c12083230b7e 0xfe28a825104aa 0x1d6c46c83970435) (w 0x241c34c861d12f6 0xfc33986750cee 0x188c05e80ad0662 0xf445f8a210a2a))))) (q (q (q (q (w 0x7e402c83f9118e 0x10fc3ab889501ba 0x233c16a80c30896 0x13ec0d584b910de) (w 0x1dea01ec15706aa 0x21e245803f818a 0x112c0b180c9099a 0x1c2a061c279102a)) (q (w 0x212c06184a90d52 0x30e225809b04fe 0x58c06484830999 0x26c061889503ea) (w 0xefc06440c38896 0xf941ae80e913ba 0xf442541118896 0xf6136827f1062))) (q (q (w 0x30c08888a51106 0x231c1a484208187 0x6ac2d388bf0336 0xfe420d832f1062) (w 0x220c50f89ad0896 0x23bc33b861d007a 0x13ec13c8815114a 0x20c4061879905ba)) (q (w 0x32201ec32104da 0x51411884ab010e 0x20542d48895007a 0x30e22584cd04f2) (w 0x181c26384a7051d 0xf413f884b0896 0x278c01f41118186 0x3241f1870a807f)))) (q (q (q (w 0x30c08883a3007e 0x205401e85a9112a 0x112c13f82791096 0xfe2b783bc807b) (w 0x30e1b683a714f5 0x19d402786d70635 0x5fc55a82530366 0x2ec18d411189fe)) (q (w 0x51633a86d70caa 0x1d5c2d484711239 0x18343ab403d807a 0x5861fa87a482af) (w 0x11720b1c4871589 0x1e620c5c12108fa 0x654101418d85ba 0xf42fc88b2834b))) (q (q (w 0xf400088d68407 0x86c2fa88b28437 0x9fc0ab422b91ae 0x86c45989970456) (w 0x86e13f884a82af 0x235a115c62112bd 0x882118c4750b56 0x76c51980970bfe)) (q (w 0x12c0c981b50366 0xdf4308884f0cca 0x1d6c4bf83b30d42 0x241c3cf869b0a9a) (w 0x1bec33c86370cb2 0x20841ad86fd0dea 0x22942d588a304be 0x145444e88550b62))))))))) (q (q (q (q (q (q (q (q (w 0x2b405e80590622 0x12e41d80bf100a 0x12c2f8812d1149 0x2b61898a7e8097) (w 0x4b60f683af0ad9 0x28520f6c51d148d 0x50c2504221801a 0x9e606b841884c7)) (q (w 0x1fec0a182211025 0x50c40985e504c6 0xd3421a84008443 0x151440942638a16) (w 0x1324285428f8286 0x75429b8760854b 0x17a42b086090ade 0x26e42f5859b102a))) (q (q (w 0x70c3c082dd01aa 0x1c141528493095a 0x1bf437986790c6e 0x1fe4147850b0b7a) (w 0x6bc0a188130442 0x6ba0e1c1431026 0x142c0a18813094e 0x145c2d68982835f)) (q (w 0x285428581431026 0x16f437d869b06c6 0x14fc38b8055035e 0x20040e183cf07ea) (w 0x100c0a188130a16 0x1ffa0d7c1431026 0x6bc0a188130fe2 0x12344be41af867e)))) (q (q (q (w 0x285440181af0a16 0x28520e1c1431026 0x204c0d781c3090a 0x28520d7c50b0286) (w 0x204c0d7873904c6 0x50c4098a130286 0x1540aa8a408287 0x3bc1ed826a80ab)) (q (w 0xf1c01d41af8032 0x70e1c883468077 0x63c33c86590399 0x8861598142839b) (w 0x98e4c88aaf076d 0x184a0f2c1e50b79 0x1d1a135c76d018a 0xc4405f887502d6))) (q (q (w 0x153c38085af110a 0x2374135848d0dca 0x22640e9835b0dea 0x74e2dd87e70b5a) (w 0x9ec3a380bf1109 0x50a0e9c5af03a6 0x22940e9826b8b62 0x17d42f5883b112e)) (q (w 0x22120e9c4670bee 0x10a4112404b8096 0xa3e23f89ae844b 0x50a121c2430b1d) (w 0x55c44a42a58b56 0xb4e2f782b3914a 0xa94176c0bf0b91 0xc4e13f875305df))))) (q (q (q (q (w 0xd241a2826914e9 0xc86223827d0a56 0x442029c0530cc5 0x9c1594111832a) (w 0x16a405f88850bde 0x1854029433f854a 0x6cc2a181df0b8e 0x87455a81450126)) (q (w 0x6540bf84ff050a 0x268c1788a6d00a7 0x5160a28a9083bf 0x9a42d385a503bd) (w 0x9a408b85a50fa2 0xcfc2d289a104fa 0x1f320efc2a504fa 0xbe42e7433f8b4a))) (q (q (w 0x77e0ef833e85f3 0x1d1219fc5a70e95 0x77c4b6434d8b52 0x122c20b41df84fe) (w 0x134c06183c30d2a 0xfcc2668457048a 0x1aa429a833f0e8a 0x1d243a188fd0b52)) (q (w 0x169c1de433f8b76 0x14d405f853d0792 0x111c1f984cd08ae 0x16ec2d486010d52) (w 0x120c2458956869f 0x111c1f984cd069e 0x15ac1d681c2869f 0x169c19085a90186)))) (q (q (q (w 0x133422b834f0112 0x14d422383f30d52 0xd3e05f88868387 0x77c19f81c30b52) (w 0x70e13f82a50626 0xc4c19f80bf12a9 0x77c0e1827f054a 0x77e2f788968387)) (q (w 0x6ca088c23d0221 0x19e432c837b0212 0x1bf416c80d101b2 0x6542de81e50cfe) (w 0x62e254818a8213 0x7ac4eb808907cd 0x22bc01388a10862 0x21fc469868b0bea))) (q (q (w 0x97c0a141e58386 0xcfe1d6856c8627 0xd6e293834514ed 0x12ac39f82150921) (w 0x1334245800a842b 0x8521aec9e313be 0x8561bf83890682 0x17ac1b3c4710ead)) (q (w 0x1334253800b0906 0x97c0a182670996 0xfcc218835d042a 0x25f44a94215801a) (w 0x17ac159435d8286 0xe6e0068215072f 0xf021d1c00d072d 0xe6e1cd83ab8906)))))) (q (q (q (q (q (w 0x10f400584791589 0xd0e1a1882a875f 0x132a1dfc5eb0f31 0xd0c00283f306a6) (w 0x1621e8325075e 0x74408587590e25 0x1bf431b83bf01ae 0x74c4e680450b7a)) (q (w 0x13e4031809b001a 0x1453b806106de 0x10f40b18325075e 0x115c266400587e6) (w 0x141d140618996 0x160f282150736 0x322031c0b70285 0x18c3bd41638bd6))) (q (q (w 0x1edc00685eb0b6e 0x99c3ab40638746 0x18c00685eb03a3 0xc241b6406383ca) (w 0x85607f80f7043e 0x4400a830706d9 0x22410a84c1068e 0x72c03542158862)) (q (w 0x10c44e283750722 0x1841c8421f801e 0x99c10f8341060f 0x10c41f98265042a) (w 0x87e0e58306842b 0xd0406784c10721 0x1ac37f853b00de 0xedc37e8637043e)))) (q (q (q (w 0x1e743be87c50dde 0x2774009800f04ce 0xd1a10fc32d0862 0x10c407b89c70982) (w 0x109c0768010860f 0xfda076c43101fe 0x3b6076800d060e 0xe14183c4a7158d)) (q (w 0x87a184c0890722 0x85429885390a4e 0x70c03180ed0612 0x18e00281e507e6) (w 0x283a076c527061d 0x10c452d4215801a 0x8cc2b286c0843f 0xdfc16f84a305c6))) (q (q (w 0xeb420685b885bf 0x6e415e859306ca 0x271c00681a9040a 0x10c416f825f04ba) (w 0x87c1c080f707e6 0x6a6132821509be 0x10c4485800d13e1 0x3fc07b83808373)) (q (w 0x3de10a81a90372 0x18c07b83ab0745 0x160f281c3000a 0x16002800d13dd) (w 0x8a411982b513d5 0x3de2db82b280c7 0x1f5207fc2310ead 0x91418c41a98bea))))) (q (q (q (q (w 0x79601381d28373 0x221a102c027112d 0x17c440b42158b5e 0x8c601e88b2843f) (w 0x133212ec5f11079 0x12342ed425f87de 0xaf62d28830856b 0xb7e13682690e79)) (q (w 0x17b4171c5a50079 0xc3e05f88388613 0x221a18cc5a51165 0x17c411843258b52) (w 0x20f42f88318865b 0xcb218cc82304d2 0xc3c39e43418b4a 0xb0616088848687))) (q (q (w 0xf218bc273062d 0x2fc377421f843e 0xd4e2f8803c868f 0x16a413685a50686) (w 0x9a418c85ab0286 0xd4e2d283528687 0xd96030869d0999 0x207c1b7c0bf0285)) (q (w 0xdd62d583430b52 0x1cec13f85a5043d 0x17bc18c834306ea 0x1d5a15ec2bd043f) (w 0x87c44a80bf04da 0x16ac0a185a90b4a 0xcdc20c421f857a 0x9fc41c40e781ce)))) (q (q (q (w 0xb4e2d282d2857b 0x8c218cc27f0e8d 0x169450543438b4a 0x9f439e43758502) (w 0x6ac1ba872906ea 0x134199804286eb 0x78c19189a50d76 0x1b4432c861f03de)) (q (w 0x154422280b3018e 0xc4411e824b01f6 0xd92021c51502fe 0x10c3a989df0332) (w 0x1d2c062872f13c6 0xc842d381430e86 0x1d3c39b87490b56 0x10e1ba821f04fe))) (q (q (w 0x10c21d84330e91 0x66613f87488087 0x15e400883ed06c9 0x1ebc17383710cfa) (w 0xbe42c687310316 0x1d4c06285250e5e 0x92c13f87350e8e 0x134c1ba85d1043e)) (q (w 0x17b415281c306aa 0x10e2e181990086 0x10c2d3827f0e95 0x10c13f834c8087) (w 0x1d5c34680438686 0x94412182548333 0x662121c24b01f6 0x6bc26341998b4a))))))) (q (q (q (q (q (q (w 0x112c28c83e5095a 0xfb437341af907a 0x13340b784a91272 0x7bc3124321898e) (w 0x238c1dc865f047a 0x25ec35986ab0c3e 0x3ec41b832108be 0x20fc421821f0496)) (q (w 0xc861fc844b0b4e 0xd363bb80c50ec9 0x131c26684a90ded 0xc84258865f069a) (w 0x16a441c43218896 0x20ec3ee8321069b 0x1e140d78231121e 0xb6416d82dd107a))) (q (q (w 0xdd4166821f05aa 0x9720d7c1990086 0x64c312425d8086 0x97612e834285b7) (w 0x1041b881c90639 0x7bc0f182da8083 0x19e430f85c712ca 0x5fc11e824b01f6)) (q (w 0x1d943bb84c68393 0x1c3c2f48493018a 0x1042b785790392 0x211c29285a91072) (w 0x6bc12584d30bda 0x87c2e888430896 0x9741ba83410fba 0x20fa020c0430332)))) (q (q (q (w 0xd0402081998b4e 0x10615285c50086 0x1040d7c5a51095 0x50a020c0430682) (w 0xab415140438b6e 0x29e20e4c24b01f6 0xa8e020825d8b4a 0xab61eb82910d2d)) (q (w 0xa8a190c0ef1449 0xa8e020896d04fe 0x45e10f824b022d 0x10602085fd0545) (w 0x1e32151c52d14ed 0x440c3434381ba 0xd962f68230830f 0x61a025c04b1131))) (q (q (w 0x278c0e58187802a 0x10dc44141cb84be 0x110c441425f8566 0x41c129425f84be) (w 0x8f44d2865111ce 0xd2453a437180b2 0x14ac10f824b04fa 0xd14169834e8693)) (q (w 0x8c2169c041054a 0xdd62d2884b0bfa 0x16a42d281170565 0x45e38e837504fa) (w 0x45c2d482d30691 0x1041a9830e822f 0xb4e2d482a5022e 0x70a1a4c3e9030d))))) (q (q (q (q (w 0x45c16983550612 0xb4e05f87e4822f 0xd4e15280bf0081 0x111c02085ef069d) (w 0x169408b825f0886 0x10208bc2a506aa 0x11c212fc2a5016e 0x16a415280410b4a)) (q (w 0xc921bac5ef069f 0xfb40a9438586a6 0x89c29e848b099a 0x89e21989e30b52) (w 0xe1411385a90ed5 0xdd42d2823106a6 0x9f43f3422784be 0x21d402085a90096))) (q (q (w 0x12e2d38117044e 0x20ec2d285f11149 0x1972025c2270096 0x63c12580fb0676) (w 0x8f406e88e704a6 0x16942f68202844f 0x16a405f888c8407 0x4b212fc041054a)) (q (w 0xfd42cb809f0b4e 0x1043f280830472 0x1142d481170b4a 0xa9402080bf00b2) (w 0x239c27582fa808b 0x18ac3348667041a 0x3ec44482f90a2a 0x7241b840838496)))) (q (q (q (w 0x1f942d388890106 0x42c2f8883904fa 0x2ac05d835d008a 0x16941528245017e) (w 0x97c020821f01ba 0x103c08b8003069e 0x89a001c5a90096 0x1f92022c23d03de)) (q (w 0x11405f883904fa 0x239c4e4864905b2 0xc318862f1262 0x10410f82a50b52) (w 0xe14025834f04be 0xbbc020400386ea 0xbb2001c0030406 0xa9400180458a4a))) (q (q (w 0x1a3a001c2030082 0x80c08b80030386 0x15bc2774003869e 0xcbc38780838bd2) (w 0xb7425284d90cf2 0x16a42e2878b15b6 0xa94025834f0006 0x10405f821f0082)) (q (w 0x1041528045054a 0x139c2ed40038406 0x11615f81428083 0xb4a025c2730285) (w 0xbc42dd890d080a 0x9da04fc2730286 0x1dfc0fa84950822 0x277c24a8276822f)))))) (q (q (q (q (q (w 0x23fc3af87e713c6 0x2b6c33b861d016e 0x27c3f2843f022e 0x243413987db0286) (w 0x1fb42dd82f104d2 0x2a6c2c081c30006 0x8ec091409f9516 0x15606a8054822f)) (q (w 0xa3c09b82c300f5 0x1e1c13b407b8706 0x12ac3f0412393be 0x1f742d28a92826f) (w 0x7ac091409f813e 0x17ac2f987f70fe6 0xdba091c09f0fea 0x10d439b81c98b62))) (q (q (w 0x1f9c09184290fca 0x1fd42f587f7004e 0x13b43f4409f813e 0x9c40a1409f813e) (w 0x80e2da81428247 0xa1a10fc26f0285 0x9141414227848a 0x97e47b81428473)) (q (w 0x105a137ca3d0285 0x3fc0a14245848a 0x3de07b814281ff 0x50e44980031115) (w 0x9c645183b51101 0xdea139c5bb0c01 0xb64430427785b2 0x6cc10c8213009e)))) (q (q (q (w 0x11dc0e185030362 0x19ac32a8855113a 0x239c12980d112ca 0x654025823d0cce) (w 0xc44d827d0fce 0x1372027c2f11336 0x13a0d8c5970742 0x94c06880d904ee)) (q (w 0x227433388e712ca 0x654025823d10aa 0x9f43f382f11336 0x6c2027c0031136) (w 0x7432840d18aba 0x226445d89a703c6 0x1f9c11e81ef032a 0x9cc452804f0b4e))) (q (q (w 0xc44d82f11336 0x7613e81c30096 0x7413985ed1149 0x12e1ef8348803b) (w 0x1332027c43114d1 0x10c408c89e30c82 0x1a2c4df41b18112 0xf042d485af0afa)) (q (w 0x2240b182348427 0x121423c84830b52 0xfcc4ee41638426 0x167c49542138862) (w 0x1bcc33c893d049e 0x7940a142198dfa 0xbe01788b284a7 0x29f20abc05b02ad))))) (q (q (q (q (w 0x862139c32f09c6 0x99c4174219832a 0x277c3ae84cc84ef 0x20ec00e83188507) (w 0x1db415a88a4803b 0x6c14e82a70552 0x13fc0ca82850a9e 0x6c13688208037)) (q (w 0xc44d87e71176 0xa9445182811132 0xc6441d401b9146 0x169c45181050036) (w 0x22940ef801b9146 0x169445241df8c02 0x844010831a850b 0xa1e01381de8423))) (q (q (w 0x22c2147c2f51161 0xaa60d482a79252 0xad625d83431041 0x6a215fc1011145) (w 0x12409d42d38ab6 0x4ee19a81bc8093 0x10cc4e2842706a1 0xbb62f88156837b)) (q (w 0x6f600183890379 0x1812123c2470521 0x74a177c3630766 0x16c00d82f580b6) (w 0x16943aa401b8a1e 0x1b60b8806c8633 0x16942ee417183ca 0x1b62d7806d02e2)))) (q (q (q (w 0x5c64408a971145 0x79213dc27b013d 0x179c179433b8032 0x91424686e5058e) (w 0x12ac3a2801f09a6 0xd0e2d7833b0bb2 0x6414343498632 0x4c2143c3430692)) (q (w 0x2444ae814d01ea 0xbec11f82b707aa 0x224a048c4ab0712 0x4c62d780f5817e) (w 0x1b0a0a6c5a5050e 0x47c093807d0052 0x6fc11181c1011e 0x53c0a5808b045a))) (q (q (w 0x1ed4257837f0122 0x123415d860a8053 0x33c01482e712ae 0xdfc26983290f6a) (w 0x53414385af00da 0x24411b860a8053 0x1ed401488ed059a 0x16f437e86790b5e)) (q (w 0x5340f2814d0a22 0x92c11385af0f16 0xa1c0a685bb020a 0x16f437e867915b6) (w 0x2740a682870a22 0x2fc14340298b5e 0x2fc43940298052 0xa1c2d7806d0052)))))))) (q (q (q (q (q (q (q (w 0x1ec404281668053 0x10a40f585b30776 0x1f627c802710ea 0x1f603e85a51101) (w 0x21d400c80bf0e85 0x1b403e887300b6 0x2fc2ef405b8052 0x14440368019003e)) (q (w 0xbd4129401f80b6 0x16bc02d8505003e 0x1c5400181ac803f 0x21605f875480fb) (w 0x13f40a1807d037a 0x16c00f85af0032 0x8dc0b3806d0052 0x13a428a809f09f2))) (q (q (w 0x143203ec01f00b6 0x7c02d807d0b4a 0x16c00f860080b7 0x16e2538714803f) (w 0x6403ec0f50ea9 0x2dc3bc408b8c02 0x16942d7808a811f 0x255c12287448117)) (q (w 0x2b6c3c540918c12 0x27629e8745052e 0x4a410080b10e99 0x4942a7858b03ae) (w 0x91437282c70992 0xbf414c85ad0e96 0x1cd434a847b094e 0xa403680bf0e86)))) (q (q (q (w 0x7c2de86f511ba 0x24404e82f50116 0xa42de86fd0cf2 0x22c19d808b003e) (w 0x1694098401f8b5e 0x314397406d8632 0xbcc122408b858e 0x12242ed85670123)) (q (w 0x16bc3a2808b003e 0x1042b48090813b 0x2740c3847b0bb6 0x7c01487450116) (w 0x1b430580bf0b5e 0x6a00fc5af003e 0x6e135801f0032 0xff401883051451))) (q (q (w 0xa4452e83630732 0xc4430d897b0c0a 0xf542ed401f920e 0x1062938a448053) (w 0x16f2019c03306bd 0x1f12036c5050432 0x3c44364017802e 0xc44156408b81d6)) (q (w 0x413840918a2a 0x24f418d4001881e 0xb3c55a86c9018e 0x122c1f6895a813b) (w 0x3ae2af85928163 0x1c0a078c5ad02d9 0xc4437a8407048e 0x27c28985bd0512))))) (q (q (q (q (w 0x3400d86ea823f 0x29e05386c6824b 0x21b4076811f0d4d 0x48c13f8017039e) (w 0x10242d68691020a 0x5c14d86ee802f 0x1b1c0b980a702ae 0x29e092825a802f)) (q (w 0x1bc2076c539013d 0x29e36385f5014e 0xe3405385a50e29 0x5c1c383810d8e) (w 0x12e1f9804a814f 0x40200bc013002d 0x10f402f41018bea 0x45e1f8811680bf))) (q (q (w 0x2b208fc5150255 0x9a418b40ad8602 0x24e27f8092824b 0x29a093c51105dd) (w 0xa0404f41298bd6 0x4c611b809e8257 0x27a0a1c533013d 0x9f404f414b8a52)) (q (w 0x53e132809e829b 0x27a0b3c21f013d 0x6ac0d3406980d2 0x1ae0d5806a813f) (w 0x8e20b9c1ab044d 0x4a443641878356 0x10e40348372834f 0x20fc2d9883880d3)))) (q (q (q (w 0x15dc49f88668357 0x187c4af41ad899e 0xb7447641bf8dfa 0x1b142f880a68383) (w 0xd1c094886d04fe 0x4c2053c1a709ee 0xa920d3c20d0a36 0x4a6094886d014e)) (q (w 0x152a0e7c12d0b25 0x8ec39641d7895e 0xf8c2bc815d0b2a 0x11e424380c90ef6) (w 0x121c0af884b0906 0x196c25e816482bf 0xf6405a8021042e 0x1bf437d86590d36))) (q (q (w 0x5e428e8a410b7a 0xb5416e85d30b06 0x1ad430c8051066a 0x6ec07384c50832) (w 0xdf432286a10c9a 0x374291824b01f6 0x178c128402191ce 0x8447380dd0b42)) (q (w 0x8ec0e78a568043 0x32428f872d0af2 0x120c23c815f02ba 0x14610384c90ef6) (w 0x1cb40ae818b0ef5 0xf8c1f683f50192 0x1e6442588b300a2 0x2902028c9ed118e)))))) (q (q (q (q (q (w 0x1f7c02840b581ba 0x235c0ab8493094a 0x32645280dd0462 0x55c45981d700a1) (w 0xe4c0808799114a 0xb7416a83310042 0x238c35a8419082a 0x17cc46a85bd0de6)) (q (w 0x1f7c2dd88cf03f2 0x36c3794021914a 0x237a028c5bd0176 0x16f402886f3066a) (w 0x86452802101ee 0x2ec30b88cf064d 0x16cc45f405190de 0x576159818301b7))) (q (q (w 0x34c0ae80510d3d 0x22942de86f311c6 0x6740bf80da80a3 0x183c32582b300a2) (w 0x238c05d80d310de 0x14645285bd0de6 0x22fc1fd839d09ad 0x229446782d10b66)) (q (w 0x78406d415d8566 0x5740d0822f0cba 0x19e415988cf0492 0x167420c86f511ba) (w 0x192c308841507fe 0x2ec069886f0c1e 0x187c37988e311d6 0x14445285bd0dfa)))) (q (q (q (w 0x13e1f9804e80a3 0x23ea0aec1c3035d 0x9fc420415f8ae6 0x297a0b2c0030e9a) (w 0xcc0d9417985e2 0xce34b8653009a 0x4da026c4ab00b5 0x50c2cb405b8866)) (q (w 0x50e1f6855d0262 0x208a0cec1f10f31 0x68606780f30382 0x20e29383450105) (w 0x1042bd85870051 0xa63de85f7107a 0x1c3c04185c51166 0x19e4249837705ba))) (q (q (w 0x3cc0d0841f1046 0x4fc1ad83e1084a 0x1064a083450872 0x10602081e702d1) (w 0x512017c5eb005d 0x4e2029c05305aa 0x7fc04f4083853a 0x1a6c12b8072813f)) (q (w 0x60c26b4073927a 0x9c0d440f38aae 0x24040dc8166827f 0x16bc1aa888714f6) (w 0xb4c0b683450352 0xea441e813f03a6 0x4c42fb84f90b2e 0xba09fc5f7107a))))) (q (q (q (q (w 0x72444341458a26 0x1a41b687490856 0x8142ad816d068a 0x4c42cb813f0352) (w 0x13e42fb883d028a 0x9ac0dc8886827f 0x3c41a280690b5e 0x51427c81a9040a)) (q (w 0x28ac22b802880d3 0xf841f5891b040a 0xda40d480f10352 0xba034c13f00d2) (w 0x250403488770a22 0x1a60e48214805f 0x240419080410f1d 0x246c148834b10ee))) (q (q (w 0x221c013845f0902 0x12d2020c2050b5e 0x24041a285270052 0x153c26d831110ee) (w 0x5fc45480410bb6 0x24d4443827b0422 0x196410280270b5e 0x24f437a88dd0dfa)) (q (w 0x16f42d688a70de6 0x48c01782671046 0xa64a080690e92 0x1aec0d980470cc5) (w 0xa8411580af0646 0x18ac0bf81cd0556 0x8f430f80c10cb2 0x229c014876f04f6)))) (q (q (q (w 0x208c2de86fd0b5a 0xbc455885904ce 0x48c17889410b02 0x852014c0690e92) (w 0xb1c3b78123018a 0x6a403487490052 0x3c00b4029928e 0x6fc2de40178012)) (q (w 0xa62fa8028805f 0x1bf433c81950cdd 0x4a2020c6f3127a 0x2e0058011002a) (w 0x207a008c48908f6 0x5641c801b001a 0x1ac400d800d03f5 0xfb449c40478052))) (q (q (w 0x10d40f589df099a 0x9c0e98019008e 0x1cf2034c0290bee 0xa42fb80150392) (w 0xac413540af80d2 0x1a4057801b001a 0x1a601485f7002a 0x44023843513bd)) (q (w 0x46014802703a6 0xb7410c82730081 0x1a2023c6fd0cf2 0x2e439e40118022) (w 0x5425c811d0022 0x4601480690bee 0x6c00c800d092d 0x74c034848d0022))))))) (q (w 0xa42fb8015004e 0x141c1b040118b5e 0x223a00ac3cf07ea 0x441b340698022) (w 0x20c41318798815f 0x20c2078c8c70eae 0x8ec8c703f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614086268942419310728731877461),(1,2040039),(2,8301904128510815764552),(3,963870386419851397),(5,14631420108),(6,139103321989303),(8,2072697),(10,54503459591156779734207065915163983897),(11,1335420),(12,1139534415212847257),(13,139103321989175),(14,136903559659584),(15,2556448012231256444227451022830745407526379710123874639880),(16,343040185220511621448535602385297124565014),(17,1116978479696379989),(18,990910679572619397),(19,2072663),(20,1835129),(21,139104865665144),(22,6653437518339196800118881595760708),(23,4464580473187998277668),(25,125732122491488924701327367),(26,127558852092039),(27,1842018981268332550),(28,67103500285674912744685718),(29,126457260597391),(30,138555177050236),(31,76171219011325637846204527),(32,113945317250806006073974825),(33,1744948),(34,106115556941876),(35,7647018131244049286242829273997343),(36,1012719580152844824450391343129),(37,123709689569481),(38,9150598493086072537208),(39,72846340961486832418758792),(40,2810185197326431202906402916830061997943078918),(41,33853723433382603550695449),(42,36573843294902875569987601),(45,9187564039927376830671),(46,8892371098750474723463),(47,123709353992393),(48,123709756735696),(49,72845898068465885713260701),(50,1085494517682479280),(51,11437445226701668032543),(52,1572985),(53,5608458792079585214505),(54,36573806401422976568713257),(55,10330361345906179227665),(56,13208364209366676987945),(57,2630071402835252347068176785925259132178731208925130047492),(59,990895283725639813),(60,614084758006532751171282772088),(61,66196547806158497378336900),(62,1117009266021957685),(63,62871669684270893469147278),(64,389300641935207681905832873525591345864708),(65,120956816408637),(66,1116976278525354037),(67,76170628665963033217638453),(68,123709488226505),(69,9150553418602596302968),(70,8523359642336978264207),(71,1116978477548347417),(72,250093207781356225952919879697),(73,3800484175735572308009),(74,119998505593084561550729220),(76,67102467042792163320004632),(77,1013428677307343007),(78,31133566480225694770438185),(79,819752450168766505),(80,31133049917338539434254358),(81,14610298719827592028177),(82,10404368998033204142103),(83,80273342496821),(84,138555109081153),(86,30830781623002576042795014),(87,954846692208746549),(88,8892344071655420829849),(90,36573843357953270420283400),(97,574473095154568256077478568134),(100,23021338319060455129677749655524807247829766774809),(101,108211478896886720404004943),(102,933433086857085603257308643353),(104,8892375604549393973412),(105,1540282755445891091),(109,138552760303716),(111,1013427027301343385),(113,14647106643980540108804),(115,12617996332615961337863),(116,1013428677844246687),(117,8892402626147359522989),(118,132506789158952),(120,5111736727550246869969401790578729),(121,107599010100150317097590829),(122,1117009263873925145),(123,138552827412532),(124,391858251249270815),(125,1491011),(126,8892371100951109099721),(127,138546787024920),(128,16643792983),(129,1080969473349263401),(132,2454434036766052258443254263259161),(136,31133566345106709893292054),(138,1121520017039032473),(139,8892253987565024190600),(140,9150598491985956544632),(141,389329884951174371177438964367626783047694),(142,623991299749632836744430034969),(143,89464237222577361268318233),(145,12953264180),(146,1121502420288577590),(147,812125239503877955159625072648),(148,9798992004),(149,16711360552),(150,138554371768461),(151,9150634525732254580777),(152,132504104607784),(153,1135033563357323369),(155,8892344074404938571983),(157,1022571721747150195295842197559),(160,232751467765222564116929134614),(161,8892362091551488745512),(165,132506789404712),(166,16711688232),(167,12953509928),(169,131955623436372),(171,8322211925),(173,548888),(174,1121464484452958272),(175,13208337187768912961606),(176,8892344072205713514641),(177,123709488275657),(178,136896043286552),(179,12952436776),(181,1085491220020011161),(183,123709823844559),(184,846825948168123464490605592598),(185,1116992773346992169),(188,16643792961),(192,13134536697924534214661),(194,99135717629532080812924953),(195,864791194214244393),(196,1135013219238117430),(197,123709756268701),(198,1134993975837974583),(200,2150190453584585897409895756611588),(204,136902083379264),(205,93997782959226897801060393),(206,76170628661464936785870878),(207,74962293160179210921418872),(210,33249260523575288963399721),(211,732933348158817309264225673224),(213,105559827841088),(214,257522661737848336671320621092),(216,9150598488687086116984),(220,1008889885857849397),(222,1121520016971981000),(225,136902150586440),(227,307041168638452088749129302044),(229,72543851202621599487598737),(232,1135013221251383320),(233,14362288214),(234,8892402629996791210129),(239,117658012811350),(241,1387177408666705956),(244,1085494517682479270),(245,1139534415481471191),(246,99136381680793537099407385),(247,11363757328498919055401),(250,1013430327178862751),(252,3800421132487614603289),(257,1876020),(260,1040455223679312073),(263,26297162171439285639913479),(265,1085491219684466847),(269,1135044005563695168),(270,3800484172986658979881),(272,869298643609600052),(274,123709756727509),(280,138555176222816),(281,1085473625552068770),(282,9150598491986426708088),(289,767554863178799545422083964932),(302,136902083354688),(303,8322482228),(304,1085491220020134033),(309,2072628),(311,869298640253255708),(314,262470492295739760873408970758),(315,1116998820728602678),(316,12617996332615759814681),(317,12953264168),(321,626472622171562598313636790392),(322,136903559970902),(326,9298172442373052661881),(327,136355549806712),(328,126034354072506568654004260),(329,124826092160020613624643610),(330,6896281736338326593711902633959430),(332,1139543211641413805),(335,1540281106178498585),(337,70125999554385140944257157),(338,2039860),(339,138555109933176),(340,16913465568),(346,963870386418819095),(348,1013431976446304413),(350,1121512865716142144),(351,136353804124257),(352,1121513969188003924),(354,591766774650192435390859231254),(356,999919528094982301),(357,89464975227449398050234376),(359,107598198429891477224464425),(360,262474421489161483201370275844),(363,9150598493085333971064),(365,17613995112392062347396651654813392935),(367,136901479104536),(369,16711950460),(372,257515709381291294091886379016),(373,1540287703517159497),(374,5839167553),(380,5111763977345377460464585245212829),(383,391859900516810783),(385,138553499222100),(387,8892344074405139898569),(388,16711950449),(390,869299742987010207),(391,954868678414213145),(393,12953509940),(394,11437481273091007356953),(398,76171219038349435975631020),(399,11953940565911451246596),(402,136904230830164),(405,959378884239335556),(406,138555175993409),(409,1787975785739886598),(412,31133566511758590756855849),(414,7221379655909367276171702131302441),(415,1135037413527888044),(416,16710893633),(422,136902083248192),(427,1085491220154228889),(429,72846304000439192561197189),(434,138555176132704),(435,1135023664531472437),(437,8117540287063729971332),(444,9335137992515777699993),(446,15053020595190753755202),(453,103669226418631032005124134),(455,103064763508823717417771046),(459,138552828133497),(463,126034354081518715711144013),(466,4501446954581060010003),(478,76171219038349435975893196),(480,1085491220020109513),(486,8892371093253319286929),(492,89464975092337560468619289),(494,2271892347914856037619194541916176),(498,1013428126947205273),(526,1824004582758621190),(534,1117009263874203713),(535,262474118076966323544475885574),(550,977365239832690760),(552,136352327729239),(554,136347764326487),(560,123314344747336099095494722),(561,1085495618804056136),(562,107599010140684363212816420),(564,136354475212865),(571,89464311009554755215458329),(583,9335169515514481582200),(586,1085491219751674061),(588,257522661737839316826474324009),(591,123709958062285),(593,869299743725289634),(601,1085495069048758447),(608,1013430327178879126),(616,1040449724912705683),(618,8892371098751414640836),(620,391851654179627039),(626,886468435344661454830715985993),(633,250085953045711798476992749576),(640,131954281480216),(653,89464237222577361335427080),(663,11363649245956354228265),(672,1531292598890307652),(675,3062407236757427003399),(676,402911604467305548626650698080924291088388),(678,12544348975607361216585),(681,1116993323170463808),(682,107599010100150317097787465),(684,13503521126143398363182),(689,136354475802744),(693,72846488539945770031890625),(703,7121298993149788831901),(708,1116978477548609589),(712,74962293160181413769896056),(716,74961702841846459052318840),(721,139102448975956),(739,1396146124611772457),(741,14610375307411482837058),(742,8892375605649106927791),(746,138554573062240),(747,2190757759251323293913484578168873),(769,1013427024415604872),(772,1139543210634780829),(782,3514711),(783,3547445),(785,2109586025132282222282367259844616),(786,262468980437398884796770648070),(787,257515709381282286892631638024),(788,28412966863738020437475350),(789,11363649245956488470569),(795,3547417),(797,136355549544568),(798,3514655),(803,1085491219952902297),(807,8892402627796627103889),(810,3481897),(811,15975344272682642743337),(812,3547433),(816,1819512527466643500),(817,277330607695589446404865884176),(824,93997782959210404992327709),(828,3547447),(834,3252549),(835,31435871731111196889522201),(837,16913399929),(838,105563317837848),(844,3481929),(845,3514697),(848,14610298737421724516418),(854,105015575683230),(855,544992735355396127),(858,15237433991081979469849),(860,131956429291616),(863,1134990677303271477),(870,3481957),(886,16107700349),(906,1117012568181407864),(910,15033958525),(912,1085491220154261661),(915,5030587289350263811487800436637816),(921,1085491220020134093),(941,99135643833552435346219033),(955,8302030241949530955840),(975,15385147564608570695757),(983,72844901930781153829314717),(987,1085491219550249117),(993,72844901921765158481551517),(1036,31133566520765789206003734),(1037,9298185943824139755625),(1069,1139531116677685405),(1075,107598235323386772274618404),(1078,1116972980930379896),(1080,465523892125557326400555437718122614956036),(1132,1540282755446382614),(1134,3416421),(1136,28412966809682178847457288),(1137,3383639),(1140,2029313002488157380616),(1141,1540282755446104086),(1142,1396149973036736534),(1143,11437373172956055117855),(1145,84120693112872),(1151,12618036865012607475737),(1155,3416405),(1158,65974992961560),(1159,123709487833241),(1168,139104864895060),(1169,16979525716),(1172,138555109081185),(1176,3416373),(1179,3514709),(1182,3383655),(1186,136355548954689),(1197,1013430876867526809),(1198,8301967182757513912470),(1213,12544240884268099321929),(1216,8191210155471250104470),(1223,990895282651799685),(1231,1396146124611698710),(1234,89464237222577360865640456),(1244,11437260579116744433689),(1247,138555109081201),(1252,11437373172956055117849),(1254,138548666638360),(1257,131951596904472),(1261,1085491220154351823),(1263,1085491219751690447),(1264,1013428677374484637),(1265,1013430327178879133),(1266,1540278906819698713),(1270,138552693170260),(1271,138551887863880),(1273,138550679904310),(1278,136352327770232),(1293,12618036868861838114889),(1296,9298185943824139460677),(1314,1071984270166909129),(1327,16644571233),(1330,1085473625820594321),(1333,9150670547930928717944),(1335,122060220317767),(1337,16913399905),(1341,574473094970082798742581878982),(1348,9150566960191495512184),(1352,11437445230550093045801),(1359,272378244514564324466885181462),(1362,8892393620598513279152),(1384,1085491220154384529),(1388,118761685901462),(1389,1396146124611641369),(1394,1139540462862344349),(1395,15385134050509878386741),(1397,206716306792489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bcc47180e700a1 0x3744cf89c903ee 0x1462de86fd0cf2 0x132a073c0110d15) (w 0x3c053413f8882 0x2ba053c0130012 0x4409941458bd6 0xa42f5828c8267)) (q (w 0x11c3cc41698022 0x442f588c71062 0x441cb40478b7a 0x60e00889ec82db) (w 0x5120d0c01113dd 0x1e620a2c06904f6 0x19e463883100ce 0x2bac37e86790bd6))) (q (q (w 0x1a20d4c4ad028a 0xec0a441af84f6 0x116402383e501de 0x277c263849f0016) (w 0x5b409980e702d2 0x1d5a01dc029028a 0x233c46388310212 0x440a2803b0bd6)) (q (w 0x5b40d480fb0266 0xee0d080110052 0x1d5c023c0b70ef5 0x52077c5eb0022) (w 0x17ac4638757066a 0xae4264842903a6 0x1bec34d80ef090e 0x39c00880290b7a)))) (q (q (q (w 0x5601d81330342 0x2a077c0111399 0x12ac2538109892a 0x14441841458852) (w 0x124c0a281d30bd6 0xa413d80ef002a 0xec09981a10022 0x2a0a4c06901ce)) (q (w 0x125426383e308f2 0x2a09fc441027e 0x10a407481f513be 0x5a600889f281d3) (w 0x39c014813f0029 0x178427240158076 0x24f42f588c71522 0x1bf4379867911c6))) (q (q (w 0x4cc0d080110b7a 0x6a40a281d28353 0x5a407380290292 0x5600a84930076) (w 0xee3cc80550e59 0x9ba02ac16700d1 0xb2c10682fb0172 0x1bf432c8183118e)) (q (w 0x15402c80110b7a 0x3bc0d0813302d2 0x17ac03480150246 0x52600a8054828b) (w 0x76c120841d0cc1 0x93c12a80310aea 0x11dc03680410596 0x196446788c7032a))))) (q (q (q (q (w 0x1642de86fd0cf2 0x51416681490bd6 0x684008818301f6 0x5409180ef0266) (w 0x3c2018c16900d2 0xc2020c5eb031a 0x1a200ac0150086 0x17ac057801504ce)) (q (w 0x540e880688063 0x894084406d8022 0xc7a057c42913be 0x25c1ec851b02fa) (w 0x1a841ee80490d0a 0x7b41ca80cb06fa 0x74c19a82eb030a 0x1a6c0a78059015e))) (q (q (w 0x18dc32c88e3127a 0x16f437e86f30df6 0x21bc46788c700da 0x1a400880290972) (w 0x4cc0d080e70b02 0xc60188405002a 0x286c1ff80bb10e1 0xc62f580308093)) (q (w 0x1a401883130029 0x147c068800a802b 0x1dec0ba88bf13c6 0xa74062802f0c56) (w 0x277c00a806905f6 0x187c28e802901ce 0x440d08aeb0dfa 0x6d40bb82da805f)))) (q (q (q (w 0x1cb41458057036e 0xbc106823b0466 0x1474467815b014e 0x19e40b485c70cb2) (w 0x6840c18aeb0dfa 0x44146816d035e 0x3bc014806901ce 0xfb4043895a805f)) (q (w 0x23b406784c10016 0x19e40b4802f059a 0x277c0d78aeb0dfa 0xa4073828d02da) (w 0x440d0818301de 0xbe077806904ce 0x2a018c5b31035 0x622036c1f5095e))) (q (q (w 0x147403687990d5e 0x2bc24a81d3035e 0x44146802f027e 0x1a407781a101ce) (w 0x2c4005402f8052 0xba043c9df13c6 0x53c418402f8bd6 0x41435f81828163)) (q (w 0x332065c011005e 0x16f42f180c9016e 0xbc401484b900a2 0x5426f80e700d2) (w 0x32c20280110342 0xc4028c02f03a6 0x32c0088029015e 0x4403480b101ce)))))) (q (q (q (q (q (w 0x12cc12c857e8063 0x5fc45f851f09ea 0xcbc19b823b0a92 0x1dec05d80d30e5a) (w 0x35c252806f04f2 0x5426f8069016e 0x74c02c886f014e 0x238c37e86590c6e)) (q (w 0x1444188aeb0de6 0x39c065802f015e 0x684018851d0052 0x23410540b18022) (w 0x29c2bf857b0346 0x2bc023808d85ca 0x69c06d40479062 0x19640588799008e))) (q (q (w 0x2bac05786fd00a2 0x32c018851d00b2 0x39c03480110052 0x17ac01781a1002a) (w 0x90a018c055005f 0x60c433818102f6 0x74c4dc80af0b3e 0x233c35780d505ba)) (q (w 0x22fc073831302d2 0x1bd446e86fd0cf2 0xc428e80110b7a 0xbc09180ef0052) (w 0x90a023c1a100d2 0x67422f801f017a 0x28843ad8127079e 0x16407380e90306)))) (q (q (q (w 0x19e445f88cf10de 0x1bec34d86f50dfa 0xa4018851d0b7a 0x684017812301de) (w 0x1e6418681d9059a 0x7e00b80690022 0x74c05a80c90d69 0xbc425c82cd003e)) (q (w 0x16400a84df01ce 0x147400885bd0de6 0x48c07780290062 0x7e0d08069005e) (w 0x37405a80c90041 0x39c17884b903a6 0x1474014801509be 0x3bc0d0803100b2))) (q (q (w 0x44034802f0246 0x7c13782fa802b 0x2bc0c180470172 0x39c1898169002a) (w 0xbc09180ef0052 0x7e017820300d2 0xb8405c87af0ef5 0x8ec11982210076)) (q (w 0x2bc0c1801f0452 0x39c1898169002a 0x684018851d0052 0x1a4017812301de) (w 0x562f58011002e 0x132c26384790095 0xeb40054017887a 0x10c40448061099a))))) (q (q (q (q (w 0x1841e4800a803f 0x5b421e805f002e 0x4c42ca8aa5003e 0x1a2c1f9806901da) (w 0x8600a80290022 0x19c463819b117d 0x13542b585310bd6 0x184266800b074e)) (q (w 0x10c41098089003e 0x1a2c1f9816d0306 0x442f9800502d2 0x1a400a83550052) (w 0x19c445f401f8042 0x17ac3bd8067118e 0x2c1e483bd0a4e 0x1edc2d9806100da))) (q (q (w 0x7c21e805f002e 0xfcc00281690042 0x44014868b0be6 0x5e00a835500d2) (w 0x1a2c0b682130081 0x442f9800502d2 0x48c00a83550052 0x160108069002e)) (q (w 0x30c130803500d5 0xd6c07e8345009e 0x10c401080050a4e 0xa4345816d07e6) (w 0x5c09180150022 0x17ac07b400580d2 0x5400b800502c6 0x4a2002c0290022)))) (q (q (q (w 0x260098009001e 0x7ba007c3ed0015 0x5fc1484011847a 0x562d988bc8027) (w 0x3c00bc3070379 0xd02007c05b022a 0x2a4490801f8bfa 0xfb41414021803e)) (q (w 0xa60f581370e2a 0x7c010c0850041 0x10d401480a8805f 0x17f4458802f0053) (w 0x7c4a2801f08be 0x49404e874c805f 0xc0a018c003017e 0x212a01ac5a50b52))) (q (q (w 0x6e201dc83d08d6 0xd4202836708d6 0xec41c40358b4a 0x1060a7882e8077) (w 0x2414c82c70f85 0x12e2d7807c808f 0xd44588929006a 0xbec03b830c806b)) (q (w 0x20ba027c00905f2 0x26fc006c01b001a 0xbc02ac84900a3 0x3d202fc8d3006a) (w 0xd43aa8061815e 0x2fc4e9405f80be 0x169401e85a902a6 0x2a033c03500be))))))) (q (q (q (q (q (q (w 0x19c02d80170e66 0x117c01a805f0866 0xd622d8a6e802f 0xec41e8871506b2) (w 0x94401b80cf08c2 0x4e433c869b0066 0x136c36886cf11ba 0x103c22685150622)) (q (w 0x232c082815b08be 0x5c236877902fe 0x116c38a405b847a 0x1caa02fcad90846) (w 0x22c0a0898f02b2 0x4e4089805f019e 0xb7424d823d00b6 0x99c2a78797105e))) (q (q (w 0xb1c3048ae5008e 0x22f4491846d0ef2 0x235c147827b0b5a 0xbc424801708be) (w 0x11e45885ef1162 0x16e01788f3002d 0x1b3423280af11a5 0x14bc28a817f0cd6)) (q (w 0x16cc185823d117a 0x2204133840d105e 0x11cc157889302c6 0x6446b843508be) (w 0x16c0178849002e 0x10d4043405b808e 0x6600c89be80bf 0x1a602f806791a6)))) (q (q (q (w 0x2124023805b0ef2 0xea023c017005e 0x11c13f85a90b4a 0x66201dc02f002e) (w 0xd3202dc571034a 0x1d942d2803d08e6 0x40c02d403d84fe 0x9b440b88470396)) (q (w 0xec095803d001e 0x11c21d827f02ca 0x117c0178017020a 0x5e02582a6801f) (w 0xc32017c8d300aa 0x24119403b8012 0xe60048038807b 0x18a023c0090945))) (q (q (w 0x2417c404b8012 0x16e00487ae80ab 0xba004c0090afd 0x5e3aa801700c2) (w 0x1de4017c0b70ea9 0x5e010801680c3 0xa3c4a2884900ce 0x6600c88488043)) (q (w 0x248a031c8f3002d 0x22c44948779018a 0x2bc2c4889280cf 0x224a033c0670042) (w 0xb640e3406b818a 0x126404981f303ba 0x16b445e821d09fe 0x232c46b85af1126))))) (q (q (q (q (w 0x2124133882f026a 0x17bc031801700ce 0x1de23488c51162 0x1a600b806700d2) (w 0x277c08c40858c76 0x1a442480850052 0x5c0338077086a 0x22c40bc80628053)) (q (w 0x5fc048872a80c7 0x16b438a88bd079a 0x19c007860910b6 0x24a42d788930052) (w 0xa3c03188b11102 0x172c2f440698ac6 0x1b7c016855907a6 0xd6401a8138805b))) (q (q (w 0xec41e8848f0e2a 0x94434980cf005a 0x1c2419980370b8e 0x4c01986730d2e) (w 0x126c0bf85150622 0x20bc45e823d05ba 0xb1c30488930b5a 0x3c20785af04ce)) (q (w 0xa426f88cb10d6 0x24a400b80670b02 0xa3c03487971092 0x11a444088b100c6) (w 0x234c00b8019001f 0x5c007805f128a 0x161c522400f80ce 0x29ec535848115ca)))) (q (q (q (w 0x10e42d786090b5a 0x235c52f8527068a 0xa401080670bde 0x4e4588017001e) (w 0x82402e82a310d9 0xd1401085270026 0xa4007843909a2 0x4e2d2800f802e)) (q (w 0x16a4007401794e6 0x8605f88908033 0x5c00982310bda 0xd92009c019001e) (w 0x1d24134873b0036 0x5c00985010ea6 0x5c35c4013801e 0x5e007801304fe))) (q (q (w 0x12e4118827f0dd9 0x4c00780170b4a 0x1cf42d4830e8027 0x66007814d002f) (w 0xc0b280bf1115 0x1d2c05f88888037 0x14c04e87448053 0x9a441240298052)) (q (w 0x2fc134881e805b 0xcc01887448067 0xa400d402d805a 0x16a42c081c30b4e) (w 0x6c2d3802c8037 0x16040e180190b52 0x3c00b800f0026 0x5c00f800e802f)))))) (q (q (q (q (q (w 0x16042f7815c802f 0x17f413f825c8033 0x27413688168037 0x210441c85a7107e) (w 0xd0413f8003106e 0x6e095801b0b52 0x17f400d83550031 0x1e1416e84988033)) (q (w 0x9b448784ff102e 0x169c0958839107e 0xc420883d02c6 0x6c00c834104fe) (w 0x3e0078013002e 0x1444584013857e 0x5e42488d30026 0x6600784551145))) (q (q (w 0x5e46985fb002d 0x166200dc00f0055 0x1c52014c37f07c6 0xb61f682d70592) (w 0x4bc18e84cf0589 0x132424985b3117a 0x14243bc8487066a 0xb0c0168881118a)) (q (w 0x3c451804b05f6 0x5c3bc84870052 0x20bc172802f029e 0x19e418a8a9e8063) (w 0x22f435e84cf09fa 0x1664249814302e2 0x22c419a80170992 0x22043aa81f90202)))) (q (q (q (w 0xa4016800f1146 0x5c05b8779090e 0x228c08088b10eaa 0x4044588031001e) (w 0x228c462801b1092 0x16cc027401b801e 0x1c52016c14b0262 0xa43908ad100f6)) (q (w 0x4b409e4031890e 0x16cc1f680550b2e 0x121c016803105ae 0x9c3aa80b70ef2) (w 0x52c098800f1146 0x12a016c173002e 0xc6007808d090e 0x4c458802d011e))) (q (q (w 0x1d5442480170036 0x1c9a00dc75501ea 0x57c024402d8e42 0x135c36488e3127a) (w 0x133c0bf856b0a9e 0xfb42d988bd025e 0xb424982d70726 0x142403084870052)) (q (w 0x232c43588c5066a 0x1d5400788811146 0xc4030402d802e 0x4c458814f005a) (w 0x20bc17280cf002e 0x228c3aa801b01ba 0x6e03e8849001e 0xf0421e809b0469))))) (q (q (q (q (w 0xb63aa801701ea 0x22c2018c5cd0011 0x6e00d8013005a 0xcd400d84d90f2d) (w 0x104440800f1146 0x46a016c849118a 0x1b7c2ac81c503fa 0x34c2f480950c72)) (q (w 0x187438780bb053e 0xcc433b86790c7a 0x136405b82dd15b6 0xce25285c501ae) (w 0x228c01684df0082 0x1e5c2c08755001e 0x3446b80170036 0x220442480131162))) (q (q (w 0x20bc0fc8032805b 0x228c00d87970b02 0x235c00b8755001e 0x212400988b1001a) (w 0x64201ac02d1102 0x5fc40c80f303c6 0x2ac2d988bd099e 0x1adc30f88dd0176)) (q (w 0x21ac25288ff0d7a 0x2fc44985091196 0x22c400688d71102 0x1e5c06b802d0026) (w 0x1d5400788a30036 0x2201bc8c51092 0x147c27a84b304b2 0x22f428a85548083)))) (q (q (q (w 0x2ec438859d0082 0x2374471829f082a 0x18c4317832f0662 0x232c435810b11c2) (w 0x3446b80d7002e 0x16442480131162 0xd43aa8881005a 0x12940178779006e)) (q (w 0x3c451801b0f2e 0x165c2af80468083 0x10ba018c51f0062 0x269408f833703de) (w 0x19540f1841911d6 0x18bc319893111c6 0x11e0bf80590c62 0x1054438859d0aa9))) (q (q (w 0x194446e88e3053e 0xcc419b85490ca6 0x12628a805901ae 0x198c0f7859f01e5) (w 0x237408f851b03c6 0x1af435b86590c3e 0x2ec055804904f2 0xc445e817f0a2a)) (q (w 0x1040aa872b07ea 0x1604465886b094a 0x228c00d8797002e 0x22c400688d7001e) (w 0xb402c88490026 0xd412587551102 0xbc3bc803709be 0x11c00a88928063)))))))) (q (q (q (q (q (q (q (w 0x1cac03784a5017e 0xdc26f80310476 0x220401680350496 0x1e5c06b80171196) (w 0x1d5400788a30036 0x4c458800d11ae 0x1edc07a40159092 0x5c3aa802f0ef2)) (q (w 0x5600a80131162 0x6200dc3cb0469 0x5600a80198be2 0x52016c36b0999) (w 0x5bc544402f91e6 0xba018c1f5099a 0x16bc05440198032 0xd60908038805f))) (q (q (w 0x984075801b00fd 0x1cac2b7823b07ea 0x4404085e9117a 0x24c431e870f0c56) (w 0x19cc33b86790182 0x1e5c07282dd11de 0x1714157849305ae 0x3424a88d7027e)) (q (w 0x3c45188cb10d6 0x4c45884410032 0x212200dc779002a 0x20bc017c01b005e) (w 0x121c012802c806f 0x22c422080370c06 0xcaa012c0150026 0x110424a8031000e)))) (q (q (q (w 0x9401780df090e 0x22c400b882f001e 0x1c52003c0150026 0x1892012c2d7006a) (w 0x187c128801105b2 0x10540c786bd0cf2 0x55c1fc823d0c52 0x231432b870e8023)) (q (w 0x165c2b7851f0bd2 0xfb400c855d0b26 0x292016c0131162 0x19b414989370a9a) (w 0xb445e852f0cce 0x18e417f85c505b2 0x1c84249801101c6 0x83c0ab80c50ef2))) (q (q (w 0xfe4063886b1196 0x22c400c800f1146 0x1942017c23d0026 0x147c0da88c50276) (w 0x165c126856f09f2 0x228c2ae802d0b26 0x22c41f68019001e 0x13cc45e402d8026)) (q (w 0x171401780a3005a 0x124c00880e300ae 0x55c06287790e42 0x31c43588cb041e) (w 0x6400788a307f2 0x4611e80131162 0xa74041814705f5 0x12c01287210022))))) (q (q (q (q (w 0x212406287790052 0x22c400788a305da 0xbdc4c040118026 0x175c45e402d807a) (w 0x16542a784f90a3e 0xfe400c85790b26 0x9d2017c00f1146 0xe3c1c5840b05d6)) (q (w 0x22018c33507f2 0x38401882cd12ba 0x231428481950142 0x130c1d8802d005e) (w 0x232c22f8119097e 0x3143bc83f9041e 0x8f400988b10032 0x1caa004c00f1146))) (q (q (w 0xa40088025022e 0x3143bc810f0012 0xbb442480131162 0x43400788a3002a) (w 0x5c00a8001033e 0x22c444080c50ef2 0x1c449882f0026 0x27f2000c00f1146)) (q (w 0x17c42a9400784ee 0x3c451802711ae 0x1aa000c001002a 0x1de42f888490036) (w 0x3c00b802b11ae 0x3c01588d7000e 0xd5c4584007802a 0x2600a80010026)))) (q (q (q (w 0x112400489e105ad 0x4c458800707e6 0x2600a80170002 0x1740f4809f00c9) (w 0x106c2f484e1118a 0x19e4573861d0e1e 0x23bc1fc86730cee 0x20bc44980e505ba)) (q (w 0x191c13387b7096e 0x12941ab85f11092 0x235c2e280090f2e 0x5400b800706f2) (w 0x400988b10032 0x1694000c00f1146 0x1c53985d4800f 0x1d3c13f88428013))) (q (q (w 0x4e10d87568023 0x563a5827f107d 0x200bc2bd0e89 0xb8c00040198612) (w 0x960ef87468037 0x1d4a004c0190011 0x20da00cc84704fe 0x1cc2015c74304fe)) (q (w 0x2017c78504fe 0x2401080318b52 0x8417680188043 0x3c45080311122) (w 0x72004c0010012 0xa142f88001001e 0x200cc001001e 0x70c38e401d829a)))))) (q (q (q (q (q (w 0x400e834c8043 0x17f4192401d817e 0x7201ac01d0002 0x6c01a40378be2) (w 0xbb400e401b806e 0x47200dc01b0032 0x6c00080030b4a 0x6aa00ec5ef0032)) (q (w 0x205c06e80bf0222 0xc00e81c31082 0x6400485810002 0x1b415c401d8036) (w 0x1e4c3b9843f092a 0x2fc01980b71116 0x242c088a9104e 0x6400e8007023a))) (q (q (w 0xe00d80010006 0x124c1e7843f0995 0x2fc47082e9103e 0x208c19a850900b2) (w 0x276c005400783f2 0x10fc24a81f500da 0xd605f881e8067 0x3c00382b50066)) (q (w 0x6400d81f91046 0x1c62003c0010012 0x5440aa876302c2 0xd421f80330f06) (w 0xc0fc8823000e 0x400c801b0012 0x70c0c34003803a 0x242c080010006)))) (q (q (q (w 0x2001c01b020a 0xb02001c003003e 0x3c0018001017e 0x169400940038062) (w 0x17f400180010bde 0x5c2d1832c800f 0xc00080070062 0x4e2d38000800f)) (q (w 0x1c17680031219 0x5e0078003004a 0x1b24367819700e5 0x11bc05980c7035a) (w 0xc440bf82cf099e 0x142400980150672 0x55c000801102ca 0xc00b8025000e))) (q (q (w 0xbb40124011801e 0x1c008800f0006 0x440e1868c8023 0x55c00080090b02) (w 0x3c0018025000e 0x160400880208027 0x940ab80090002 0x56003800f0006)) (q (w 0x18a404d80e5005d 0x2640b584930eee 0x8f40ca80c50eca 0xac0b282df102e) (w 0xc012800707f2 0x160400881c3001e 0x4c095844b0972 0x17c400a80090002))))) (q (q (q (q (w 0xc012800702ae 0x6d2000c005001e 0x41524003812e 0x26000826a800f) (w 0xc4a007c0010405 0x402140118002 0x56000825e8027 0x11200bc00101fd)) (q (w 0x409140198002 0x600081668037 0x193a00ec00511a5 0x17a4395856f07ea) (w 0x1874317870d00de 0xb7425289e50d6a 0x8c446b401f81ba 0x9600387548043))) (q (q (w 0xaa2015c579025d 0x5a017c0070012 0x65447440178be2 0x1400388bc8063) (w 0x17c400a4033801e 0x1c4244035800a 0xd400280250036 0x560028014804b)) (q (w 0x58c44981b10045 0x2b201bc105005e 0x18cc34c835f0766 0x42c01886270326) (w 0xc4406a805911d2 0x4f403a804c8063 0xe600c83f50992 0xcfc0ea802b0b2d)))) (q (q (q (w 0x299435680390232 0x8ec01783f50032 0x5543958023001e 0x1e5c00988930062) (w 0x412585d1020a 0xdc44080351092 0x140198025002a 0xc601480788057)) (q (w 0xe6483879f0529 0x137c038812f007d 0x1a5c36a835f015a 0x4641d883e30072) (w 0xbec01d803108be 0x174406780d9005a 0x220418880591196 0xb600787210032))) (q (q (w 0xecc4bd85470071 0x1a64264835f08be 0x18c431983cf120e 0xc4402c810b0c4e) (w 0x8c4658881005a 0x62c005402d820a 0x2e25687210052 0xf72014c01900b5)) (q (w 0x15040c9875b0006 0x1e7c01c86550d32 0x90c3398675120e 0xa4166803b03b2) (w 0x4641d880bd020e 0x3ec25c800b08be 0xc4402c88cb0496 0x3a44498881005a))))))) (q (q (q (q (w 0x3a44498023095a 0xd442480010056 0x414019802f006e 0x1c00a8005004a) (w 0x17c400888488007 0xc00a8005105e 0x14544404003800e 0xbc4fe80010362)) (q (w 0x140018033002a 0x600088488017 0x8c449402b8be2 0xac28a888102c6) (w 0x940058105005e 0xc0198015000a 0x1c4514003800e 0x234a001c003000a))) (q (q (w 0xe0028003000e 0x6c42485af002d 0x6c424842d0eaa 0x2e00180050eaa) (w 0x82004c0090151 0x17c401784b9004e 0x140008003000a 0x2600280088003)) (q (w 0x1b24462833d08c5 0x1ad40ca859f0d56 0xfe400f80f905fe 0x129416e80131126) (w 0x400180330f2e 0x235c2e2882f0016 0xbc0048849001a 0xec02d4017800a)))) (q (q (q (w 0x2f433c824303b2 0x37446588d90d7a 0x2f416840198032 0xe9412a8673073e) (w 0x133c27f8687032a 0xef200dc3f901ba 0x6c46285270af2 0x127426487210232)) (q (w 0x400180190926 0x1714417800b1196 0x24424800d11ae 0x4c44980170066) (w 0x3c01783f3000a 0xcdc01c8672801f 0x188c22f82430662 0x1641888591017a))) (q (q (w 0x76444084530a2a 0xa4166803b001e 0x232c000840f0066 0x235c41780dd020a) (w 0x244248017001a 0x4c44983f9005e 0x8c0058003000a 0x41400280131126)) (q (w 0x4422840018016 0x1c00280030002 0x52000c007003a 0x10bda) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h44 h59 h63 h64 h80 h92 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u64 Z3276 64)⟩,⟨⟨Z305,Z4111,Z305,Z305⟩,(R u92 Z1440 92),Z2365,Z3602⟩,⟨Z559,(R u37 (R u1 Z1672 1) 37),Z2653,Z3868⟩,⟨Z899,(R u101 Z1890 101),Z2859,Z3964⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4055,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1206,(R Z2218 u105 105),Z3341⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,Z1506,(R u63 Z2399 63),Z3665⟩,⟨Z648,Z1750,Z2675,Z3906⟩,⟨Z962,(R u101 Z1932 101),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),Z2262,Z3469⟩,⟨⟨(R u10 Z476 10),Z4149,(R u10 Z476 10),(R u10 Z476 10)⟩,Z1539,Z2463,Z3749⟩,⟨Z747,Z1796,Z2700,Z3927⟩,⟨(R u92 Z1032 92),(R u101 Z1986 101),(R u122 (R u92 Z3093 92) 122),Z4002⟩⟩,⟨⟨⟨Z180,Z4089,Z180,Z180⟩,(R u92 Z1422 92),Z2330,Z3524⟩,⟨Z528,Z1582,Z2606,Z3823⟩,⟨Z794,(R Z1843 u44 44),Z2793,Z3944⟩,⟨(R u21 Z1081 21),Z2043,(R u64 (R u63 Z3220 63) 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),(R u10 Z2135 10),(R u64 Z3283 64)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R u92 Z1446 92),Z2369,Z3635⟩,⟨(R u10 Z567 10),(R u101 (R u65 Z1698 65) 101),Z2657,Z3882⟩,⟨Z908,(R u101 Z1895 101),Z2889,Z3968⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4059,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1217,Z2250,Z3399⟩,⟨⟨(R u10 Z460 10),Z4134,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1513,Z2412,Z3689⟩,⟨Z660,Z1759,Z2680,Z3914⟩,⟨Z985,(R u101 Z1937 101),(R u122 (R u121 Z2975 121) 122),Z3988⟩⟩,⟨⟨⟨Z149,Z4076,Z149,Z149⟩,(R (R Z1310 u28 28) u58 58),Z2267,Z3495⟩,⟨⟨(R u10 Z480 10),Z4155,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1543,(R (R Z2485 u80 80) u128 128),Z3775⟩,⟨(R Z772 u80 80),Z1801,(R u37 (R u21 Z2720 21) 37),Z3931⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R u57 Z3112 57),Z4007⟩⟩,⟨⟨⟨Z187,Z4096,Z187,Z187⟩,(R u92 Z1427 92),Z2340,Z3564⟩,⟨Z539,Z1591,(R Z2618 u59 59),Z3835⟩,⟨(R u21 (R u1 Z836 1) 21),Z1855,Z2797,Z3948⟩,⟨(R u85 Z1110 85),Z2048,(R u63 (R Z3237 u59 59) 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1188,Z2188,Z3321⟩,⟨⟨Z346,Z4120,Z346,Z346⟩,(R u21 Z1456 21),Z2380,Z3645⟩,⟨(R (R Z613 u74 74) u80 80),Z1726,Z2661,Z3895⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),(R Z2907 u128 128),Z3973⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1222,Z2254,Z3433⟩,⟨⟨(R u10 Z466 10),Z4138,(R u10 Z466 10),(R u10 Z466 10)⟩,Z1524,Z2421,Z3713⟩,⟨(R Z669 u69 69),Z1770,Z2685,Z3919⟩,⟨(R Z1011 u28 28),Z1958,(R u122 (R u121 Z2979 121) 122),Z3994⟩⟩,⟨⟨⟨Z156,Z4081,Z156,Z156⟩,(R (R Z1364 u28 28) u59 59),Z2272,Z3508⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,Z1558,Z2511,Z3783⟩,⟨Z778,Z1814,Z2764,Z3935⟩,⟨(R u85 Z1068 85),Z2016,Z3158,Z4011⟩⟩,⟨⟨⟨Z193,Z4100,Z193,Z193⟩,(R u92 Z1432 92),Z2347,Z3572⟩,⟨Z547,Z1606,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),Z1867,(R u63 Z2811 63),Z3953⟩,⟨(R u21 Z1130 21),Z2053,(R u64 (R u63 Z3268 63) 64),Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,Z4051,Z35,Z35⟩,Z1195,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z377,Z4125,Z377,Z377⟩,(R u85 Z1487 85),(R u63 Z2388 63),Z3656⟩,⟨(R Z640 u5 5),Z1732,Z2665,Z3902⟩,⟨Z954,(R u37 Z1908 37),(R u57 Z2923 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1227,Z2258,Z3445⟩,⟨⟨(R u10 Z472 10),Z4143,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1532,Z2435,Z3721⟩,⟨(R (R Z720 u74 74) u80 80),Z1782,Z2692,Z3923⟩,⟨(R u92 Z1020 92),(R u37 Z1969 37),(R u122 Z2998 122),Z3998⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,(R u92 Z1372 92),(R u101 Z2311 101),Z3515⟩,⟨Z520,(R u63 Z1566 63),(R Z2565 u58 58),Z3792⟩,⟨Z786,(R Z1839 u44 44),Z2777,Z3940⟩,⟨Z1076,Z2030,Z3204,Z4017⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,(R u92 Z1436 92),Z2356,Z3579⟩,⟨Z555,(R u92 Z1643 92),Z2647,Z3862⟩,⟨Z895,(R u37 Z1873 37),Z2838,Z3958⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),(R u64 (R u63 Z3272 63) 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),(R u57 Z2083 57),(R u64 Z3280 64)⟩,⟨⟨Z308,Z4112,Z308,Z308⟩,(R u92 Z1441 92),Z2366,Z3613⟩,⟨Z564,(R u37 (R u1 Z1677 1) 37),Z2654,Z3875⟩,⟨Z901,(R u101 Z1891 101),Z2863,Z3965⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1213,(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4130,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1507,Z2400,Z3666⟩,⟨Z651,Z1752,Z2676,Z3907⟩,⟨Z980,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩⟩,⟨⟨⟨Z139,Z4073,Z139,Z139⟩,(R u57 Z1251 57),Z2263,Z3471⟩,⟨⟨(R u10 Z477 10),Z4150,(R u10 Z477 10),(R u10 Z477 10)⟩,Z1540,Z2472,Z3756⟩,⟨Z749,Z1797,(R u37 (R u21 Z2710 21) 37),Z3928⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u122 (R u92 Z3094 92) 122),Z4003⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,(R u92 Z1423 92),Z2335,Z3545⟩,⟨Z530,Z1584,Z2613,Z3825⟩,⟨Z800,(R Z1844 u44 44),Z2794,Z3945⟩,⟨(R u21 Z1084 21),Z2045,(R u64 (R u63 Z3221 63) 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,(R (R Z2138 u44 44) u58 58),Z3317⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1447,Z2370,Z3639⟩,⟨(R (R Z590 u28 28) u44 44),Z1712,Z2658,Z3883⟩,⟨Z931,(R u101 Z1896 101),Z2897,Z3970⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1218,Z2251,Z3412⟩,⟨⟨(R u10 Z462 10),Z4135,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1517,Z2413,Z3707⟩,⟨Z663,Z1761,Z2681,Z3915⟩,⟨Z989,(R u101 Z1938 101),(R u122 (R u121 Z2976 121) 122),Z3991⟩⟩,⟨⟨⟨Z150,Z4077,Z150,Z150⟩,Z1341,Z2268,Z3500⟩,⟨⟨(R u10 Z481 10),Z4156,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1546,(R (R Z2486 u80 80) u128 128),Z3776⟩,⟨(R Z773 u80 80),Z1808,(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨(R u85 Z1061 85),(R u101 Z1999 101),(R u63 (R u57 Z3117 57) 63),Z4008⟩⟩,⟨⟨⟨Z188,Z4097,Z188,Z188⟩,(R u92 Z1428 92),Z2341,Z3568⟩,⟨Z542,Z1596,(R Z2619 u59 59),Z3837⟩,⟨(R u21 (R u1 Z842 1) 21),Z1857,Z2802,Z3950⟩,⟨(R u85 Z1111 85),Z2049,(R u64 (R u63 Z3265 63) 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨(R Z349 u69 69),Z4121,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1470,Z2382,Z3651⟩,⟨Z618,Z1727,Z2662,Z3896⟩,⟨Z944,Z1905,(R Z2909 u128 128),Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4065,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1223,Z2255,Z3436⟩,⟨⟨(R u10 Z469 10),Z4139,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1527,Z2426,Z3715⟩,⟨(R Z670 u69 69),Z1771,Z2686,Z3920⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122),Z3995⟩⟩,⟨⟨⟨Z158,Z4082,Z158,Z158⟩,(R (R Z1365 u28 28) u59 59),Z2273,Z3509⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,Z1559,Z2541,Z3784⟩,⟨Z779,Z1817,Z2765,Z3936⟩,⟨(R u85 Z1069 85),Z2022,(R u64 Z3162 64),Z4012⟩⟩,⟨⟨⟨Z284,Z4103,Z284,Z284⟩,(R u92 Z1433 92),Z2348,Z3574⟩,⟨Z548,(R u64 Z1610 64),(R Z2643 u113 113),Z3858⟩,⟨(R u85 (R u65 Z868 65) 85),Z1868,(R u63 Z2823 63),Z3954⟩,⟨(R u21 Z1131 21),Z2054,(R u64 (R u63 Z3269 63) 64),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4052,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1199,(R Z2196 u59 59),Z3328⟩,⟨⟨(R Z403 u80 80),Z4126,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1496 u89 89) u125 125),(R u63 Z2392 63),Z3658⟩,⟨(R Z643 u5 5),Z1734,Z2666,Z3903⟩,⟨Z956,(R u37 Z1910 37),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1228,Z2259,Z3446⟩,⟨⟨(R u10 Z473 10),Z4144,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1536,(R u64 Z2443 64),Z3722⟩,⟨(R Z721 u80 80),Z1785,Z2695,Z3924⟩,⟨Z1022,(R u37 Z1970 37),Z3052,Z3999⟩⟩,⟨⟨⟨Z163,Z4086,Z163,Z163⟩,(R u92 Z1373 92),(R u101 Z2317 101),Z3517⟩,⟨Z521,(R u63 Z1571 63),(R Z2567 u58 58),Z3810⟩,⟨Z787,(R Z1840 u44 44),Z2790,Z3941⟩,⟨(R u21 Z1077 21),Z2031,(R (R Z3208 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1437 92),Z2358,Z3589⟩,⟨Z556,(R (R Z1656 u80 80) u128 128),Z2649,Z3863⟩,⟨Z896,(R u37 Z1879 37),Z2839,Z3959⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),(R u64 (R u63 Z3273 63) 64),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2117,(R u64 Z3281 64)⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 Z1442 92),Z2367,Z3620⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),Z2655,Z3880⟩,⟨Z903,(R u101 Z1892 101),Z2886,Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4057,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R (R Z2220 u105 105) u123 123),Z3384⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1511,(R u63 Z2401 63),Z3668⟩,⟨Z654,Z1753,Z2678,Z3910⟩,⟨Z981,(R u101 Z1934 101),(R u122 (R u121 Z2973 121) 122),Z3986⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1288,Z2264,Z3475⟩,⟨⟨(R u10 Z478 10),Z4151,(R u10 Z478 10),(R u10 Z478 10)⟩,Z1541,(R Z2482 u128 128),Z3763⟩,⟨Z750,Z1799,(R u37 (R u21 Z2716 21) 37),Z3929⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R u63 (R u57 Z3106 57) 63),Z4004⟩⟩,⟨⟨⟨Z183,Z4092,Z183,Z183⟩,(R u92 Z1425 92),Z2336,Z3551⟩,⟨Z531,Z1585,(R Z2615 u59 59),Z3830⟩,⟨Z801,Z1847,Z2795,Z3946⟩,⟨(R u21 Z1085 21),Z2046,(R u63 Z3227 63),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R (R Z2165 u74 74) u105 105),Z3318⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,(R u21 Z1449 21),Z2371,Z3641⟩,⟨(R u92 Z601 92),Z1723,Z2659,Z3885⟩,⟨Z936,(R u101 Z1898 101),Z2898,Z3971⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4061,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1219,Z2252,Z3417⟩,⟨⟨(R u10 Z463 10),Z4136,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1518,Z2415,Z3708⟩,⟨(R Z665 u69 69),Z1763,Z2683,Z3916⟩,⟨Z992,(R u101 Z1939 101),(R u122 (R u121 Z2977 121) 122),Z3992⟩⟩,⟨⟨⟨Z151,Z4079,Z151,Z151⟩,Z1358,Z2269,Z3501⟩,⟨⟨(R u10 Z484 10),Z4157,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1553,(R (R Z2487 u80 80) u128 128),Z3780⟩,⟨(R Z774 u80 80),Z1809,(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨(R u85 Z1062 85),Z2009,(R u63 (R u57 Z3118 57) 63),Z4009⟩⟩,⟨⟨⟨Z190,Z4098,Z190,Z190⟩,(R u92 Z1430 92),Z2342,Z3569⟩,⟨Z543,(R Z1601 u127 127),Z2639,Z3840⟩,⟨(R u21 (R u1 Z847 1) 21),Z1865,Z2804,Z3951⟩,⟨(R u85 Z1112 85),Z2051,(R u64 (R u63 Z3266 63) 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨(R Z352 u69 69),Z4122,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1475 85),Z2383,Z3652⟩,⟨Z619,Z1728,Z2663,Z3899⟩,⟨Z945,(R u37 Z1906 37),(R Z2910 u128 128),Z3976⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1225,Z2256,Z3437⟩,⟨⟨(R u10 Z470 10),Z4141,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1529,(R Z2432 u127 127),Z3716⟩,⟨Z671,Z1773,Z2690,Z3921⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122),Z3996⟩⟩,⟨⟨⟨Z159,Z4083,Z159,Z159⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3512⟩,⟨⟨Z518,Z4163,Z518,Z518⟩,(R u63 Z1560 63),(R Z2562 u58 58),Z3786⟩,⟨Z782,Z1818,Z2770,Z3937⟩,⟨(R u85 Z1073 85),Z2028,(R u64 Z3172 64),Z4013⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,(R u92 Z1434 92),Z2353,Z3577⟩,⟨Z551,(R u64 Z1621 64),(R (R Z2644 u113 113) u123 123),Z3859⟩,⟨Z883,Z1869,(R u63 Z2824 63),Z3955⟩,⟨(R u21 Z1133 21),Z2057,(R u64 (R u63 Z3270 63) 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4053,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1200,Z2205,Z3331⟩,⟨⟨(R Z404 u80 80),Z4127,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1500,(R u63 Z2394 63),Z3660⟩,⟨Z645,Z1735,Z2667,Z3904⟩,⟨Z957,(R u37 Z1911 37),(R u57 Z2926 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),Z2260,Z3465⟩,⟨⟨(R u10 Z474 10),Z4145,(R u10 Z474 10),(R u10 Z474 10)⟩,Z1537,(R u64 Z2455 64),Z3724⟩,⟨(R (R Z723 u74 74) u80 80),Z1788,Z2697,Z3925⟩,⟨(R u92 Z1023 92),(R u37 Z1971 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4000⟩⟩,⟨⟨⟨Z176,Z4087,Z176,Z176⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨Z522,(R u63 Z1572 63),(R Z2590 u113 113),Z3817⟩,⟨Z788,Z1841,Z2791,Z3942⟩,⟨(R u21 Z1078 21),Z2035,(R u64 (R u63 Z3214 63) 64),Z4019⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4109,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1438 92),Z2359,Z3598⟩,⟨Z557,Z1659,Z2650,Z3864⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R Z2856 u127 127),Z3962⟩,⟨(R u21 Z1145 21),(R u57 Z2074 57),(R u64 (R u63 Z3274 63) 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u10 Z2124 10),(R u64 Z3282 64)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,(R u92 Z1444 92),Z2368,Z3632⟩,⟨(R u10 Z566 10),(R u101 (R u65 Z1692 65) 101),Z2656,Z3881⟩,⟨Z906,(R u101 Z1894 101),Z2888,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1216,(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1512,Z2409,Z3670⟩,⟨Z656,Z1754,Z2679,Z3913⟩,⟨Z983,(R u101 Z1936 101),(R u122 (R u121 Z2974 121) 122),Z3987⟩⟩,⟨⟨⟨Z147,Z4075,Z147,Z147⟩,(R u10 Z1305 10),Z2266,Z3488⟩,⟨⟨(R u10 Z479 10),Z4152,(R u10 Z479 10),(R u10 Z479 10)⟩,Z1542,(R (R Z2484 u80 80) u128 128),Z3774⟩,⟨Z766,Z1800,(R u37 (R u21 Z2719 21) 37),Z3930⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u57 Z3111 57),Z4006⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,(R u92 Z1426 92),Z2339,Z3563⟩,⟨Z532,Z1587,(R Z2616 u59 59),Z3833⟩,⟨Z830,Z1852,Z2796,Z3947⟩,⟨(R u85 Z1106 85),Z2047,(R u63 Z3231 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1187,Z2170,Z3319⟩,⟨⟨Z344,Z4119,Z344,Z344⟩,(R u21 Z1452 21),Z2375,Z3644⟩,⟨(R u92 Z611 92),Z1724,Z2660,Z3886⟩,⟨Z941,(R u101 Z1901 101),(R Z2906 u128 128),Z3972⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1221,Z2253,Z3432⟩,⟨⟨(R u10 Z465 10),Z4137,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1519,Z2417,Z3712⟩,⟨(R Z666 u69 69),Z1765,Z2684,Z3918⟩,⟨Z995,(R u101 Z1941 101),(R u122 (R u121 Z2978 121) 122),Z3993⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,(R (R Z1363 u28 28) u59 59),Z2270,Z3505⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u63 Z1557 63),(R u57 Z2490 57),Z3782⟩,⟨(R Z775 u80 80),Z1813,Z2753,Z3934⟩,⟨(R u85 Z1065 85),Z2011,(R u57 Z3124 57),Z4010⟩⟩,⟨⟨⟨Z192,Z4099,Z192,Z192⟩,(R u92 Z1431 92),Z2346,Z3570⟩,⟨Z545,(R Z1605 u127 127),(R (R Z2641 u113 113) u123 123),Z3841⟩,⟨(R u21 (R u1 Z849 1) 21),Z1866,Z2806,Z3952⟩,⟨Z1129,Z2052,(R u64 (R u63 Z3267 63) 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4050,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨Z373,Z4124,Z373,Z373⟩,(R u85 Z1481 85),Z2387,Z3653⟩,⟨Z621,Z1729,Z2664,Z3901⟩,⟨Z946,(R u37 Z1907 37),(R Z2911 u128 128),Z3978⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4067,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,Z2257,Z3439⟩,⟨⟨(R u10 Z471 10),Z4142,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1530,(R Z2434 u127 127),Z3718⟩,⟨(R (R Z719 u74 74) u80 80),Z1774,Z2691,Z3922⟩,⟨(R Z1015 u28 28),(R u37 Z1961 37),(R u122 (R u121 Z2982 121) 122),Z3997⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3514⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u63 Z1562 63),(R Z2563 u58 58),Z3789⟩,⟨Z783,Z1822,Z2771,Z3938⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2029,(R u122 Z3201 122),Z4014⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,(R u92 Z1435 92),Z2354,Z3578⟩,⟨Z554,(R u92 Z1637 92),(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨Z894,Z1870,Z2829,Z3956⟩,⟨(R u21 Z1140 21),Z2060,(R u64 (R u63 Z3271 63) 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4054,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1201,(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨⟨(R Z405 u80 80),Z4128,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1501,Z2395,Z3661⟩,⟨Z647,Z1737,Z2674,Z3905⟩,⟨Z959,(R u37 Z1913 37),(R u57 Z2927 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),Z2261,Z3467⟩,⟨⟨(R u10 Z475 10),Z4146,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1538,Z2462,Z3746⟩,⟨Z724,Z1791,Z2699,Z3926⟩,⟨(R u92 Z1026 92),(R u101 Z1985 101),(R u122 Z3092 122),Z4001⟩⟩,⟨⟨⟨Z177,Z4088,Z177,Z177⟩,(R u92 Z1421 92),Z2329,Z3522⟩,⟨Z525,Z1580,Z2594,Z3821⟩,⟨Z789,(R Z1842 u44 44),Z2792,Z3943⟩,⟨(R u21 Z1080 21),Z2042,(R u64 (R u63 Z3219 63) 64),Z4020⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4110,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1439 92),Z2362,Z3601⟩,⟨Z558,(R u37 (R u1 Z1666 1) 37),Z2651,Z3866⟩,⟨Z898,(R u101 Z1889 101),(R Z2858 u127 127),Z3963⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R u64 Z3275 64),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
