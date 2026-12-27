import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (lf 876591) (lf 7449731087) (lf 62129655382064)) (node (node (lf 9731907717) (lf 917576) (lf 9731907717) (lf 9731907717)) (lf 97318390276241) (lf 119311441649815) (lf 1153060609606910172)) (node (lf 14429905047) (lf 68723570810909) (lf 15101321431) (lf 3195173)) (node (lf 88255274378863047984037892) (lf 56630151028807) (lf 9076870068535266394278) (lf 92368640737296))) (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 62128917192783) (lf 1859763)) (node (node (lf 11745222791) (lf 15772418144) (lf 11745222791) (lf 11745222791)) (lf 6863008549520194945170) (lf 1843417) (lf 141304358953199)) (node (lf 14496727176) (lf 1432213954964701230) (lf 53332555735073) (lf 3195197)) (node (lf 1368103) (lf 44535120437257) (lf 909419) (lf 11274616860))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 1728595) (lf 141303956185305)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 34638307680279) (lf 53332555816989) (lf 141304224751841)) (node (lf 33537050976269) (lf 17114325167) (lf 15504023779) (lf 3195211)) (node (lf 127004935774343) (lf 1794243) (lf 110016382146554406048989228) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 1597547) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 120960776290500) (lf 16980598971)) (node (lf 1220741) (lf 4228341811) (lf 1826911) (lf 3227913)) (node (lf 417827) (lf 1614019) (lf 1062975421309026468) (lf 3178861)) (node (lf 97318121824421) (lf 14027432077) (lf 110620845065368920025317422) (lf 15302156388)))) (node (node (node (node (lf 286739) (lf 125355600674856) (lf 286739) (lf 286739)) (lf 1433773) (lf 16040730831) (lf 811091)) (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 8191327264458147414166) (lf 1153060608667254972)) (node (lf 12282159239) (lf 12685107381) (lf 140202699612375) (lf 3211559)) (node (lf 125905692598437) (lf 56630687948871) (lf 9076870067985174806694) (lf 9664266256))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 62128917192781) (lf 16712130791)) (node (node (lf 26940249612297) (lf 139653010145376) (lf 26940249612297) (lf 26940249612297)) (lf 32988906012708) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 12550627475) (lf 12819292335) (lf 53332488618016) (lf 3211583)) (node (lf 56628540153895) (lf 43985364615176) (lf 1958123) (lf 1597468))) (node (node (node (lf 2617319431) (lf 136351656640566) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 12470404365078690807826) (lf 136905708339416)) (node (node (lf 12013756563) (lf 16644923512) (lf 12013756563) (lf 12013756563)) (lf 30239925518358) (lf 68725987057693) (lf 1157564759124410592)) (node (lf 14966513807) (lf 17248526513) (lf 59380406698052) (lf 3342667)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 139104127590573) (lf 12214255651))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 120960776175764) (lf 2072701)) (node (lf 47832446984211) (lf 12819341499) (lf 69825498701911) (lf 3227925)) (node (lf 1466531) (lf 1613893) (lf 61029808365607) (lf 3211631)) (node (lf 128104447402121) (lf 15906611405) (lf 140203773452463) (lf 1335403)))) (node (node (node (node (lf 1335429) (lf 11275206696) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 13893165199) (lf 2056439)) (node (node (lf 112161729937549) (lf 15772336214) (lf 112161729937549) (lf 112161729937549)) (lf 3959873587) (lf 9076798001593970114710) (lf 69827243532351)) (node (lf 14563860629) (lf 16980091061) (lf 14967038159) (lf 3162411)) (node (lf 99517413499013) (lf 127008023109831) (lf 136904835899561) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 138550545711156) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 53331750363153) (lf 17114783959)) (node (node (lf 792713258540826760) (lf 136354743648356) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996995749) (lf 6376087579) (lf 9445881518900173848766)) (node (lf 33537319477275) (lf 17114325167) (lf 1013431976714764496) (lf 3195205)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 68727060930661) (lf 15301640220))) (node (node (node (lf 4764917767) (lf 1597512) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 14698602707) (lf 8389615707)) (node (node (lf 29139004465171) (lf 17047576702) (lf 29139004465171) (lf 29139004465171)) (lf 1107989974220161190) (lf 15101305051) (lf 3227907)) (node (lf 122058542629014) (lf 140750240579760) (lf 125909316706469) (lf 3178845)) (node (lf 26940786663461) (lf 7315497029) (lf 1957999) (lf 1597603))) (node (node (node (lf 22541129293829) (lf 17046683715) (lf 22541129293829) (lf 22541129293829)) (lf 62125695672337) (lf 47834326425623) (lf 68726792364093)) (node (lf 1237139) (lf 12550824091) (lf 12913153249393756520526) (lf 3326231)) (node (lf 55528357437477) (lf 11953832472922519257092) (lf 60480052543526) (lf 3342703)) (node (lf 792726454291169416) (lf 1695823) (lf 1144045712696787118) (lf 16644333688)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 136904298930391) (lf 69827176415294)) (node (lf 118757323341960) (lf 1564735) (lf 1843297) (lf 3309867)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 136355080093864) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 12214403126) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 123709085573265) (lf 16577650871)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 846776247694688404) (lf 14967070875) (lf 17249067261)) (node (lf 51129505521685) (lf 17114325179) (lf 1153045214430691536) (lf 3211591)) (node (lf 96218610196615) (lf 1925325) (lf 68727060930605) (lf 917532))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 14161584277) (lf 8255135803)) (node (node (lf 12147925139) (lf 138555109113976) (lf 12147925139) (lf 12147925139)) (lf 9076653868811560468630) (lf 16980386013) (lf 3326211)) (node (lf 158331889221648) (lf 565315) (lf 130307497435301) (lf 3195235)) (node (lf 26391030841380) (lf 3984911095072614285324) (lf 69826572574799) (lf 14362632278))) (node (node (node (lf 9740061023700435124228) (lf 15301640264) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702697) (lf 47834259308566) (lf 68726725247036)) (node (lf 1499287) (lf 68723570860085) (lf 140202833862875) (lf 3211553)) (node (lf 29140078338053) (lf 15369543813) (lf 135805324288167) (lf 3342715)) (node (lf 1044931881915941000) (lf 6375989319) (lf 62129789829200) (lf 17046986878))))) (node (node (node (node (node (lf 155653) (lf 11274879016) (lf 155653) (lf 155653)) (lf 483363) (lf 4058707078566841466894) (lf 1007715)) (node (node (lf 11342520453) (lf 16643981384) (lf 11342520453) (lf 11342520453)) (lf 11879686289) (lf 135804653068487) (lf 1153060609606910140)) (node (lf 12282159251) (lf 68723570745373) (lf 140202833862863) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 43435608825863) (lf 8781695141208057757862) (lf 98965710602256))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 53331750395977) (lf 1728691)) (node (node (lf 13892706439) (lf 15033303136) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 2040025) (lf 141304358887647)) (node (lf 1269787) (lf 12819325111) (lf 53332622934096) (lf 3244349)) (node (lf 30239724216359) (lf 43985364631620) (lf 876643) (lf 12080021532))) (node (node (node (lf 7231862348606289805445) (lf 12214689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 6107619411) (lf 1153058410315186392)) (node (node (lf 5570224147) (lf 917611) (lf 5570224147) (lf 5570224147)) (lf 34638307581975) (lf 68725718605853) (lf 17249050873)) (node (lf 51131384569877) (lf 12819341489) (lf 1876069) (lf 3244363)) (node (lf 127005875364007) (lf 1925339) (lf 110016824881924623630434348) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 1925315) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 120960776290452) (lf 17114816731)) (node (lf 1482901) (lf 4228341787) (lf 53332690034775) (lf 3178765)) (node (lf 811043) (lf 1630403) (lf 1062977070777794724) (lf 3309933)) (node (lf 92919941079177) (lf 14832738501) (lf 110621361578709332567638062) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 14027448463) (lf 811059)) (node (node (lf 95117487743109) (lf 125358687682646) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 9076798002144061571222) (lf 2089087)) (node (lf 14429642887) (lf 16980091067) (lf 14967070935) (lf 3227943)) (node (lf 99517145063557) (lf 56630687883271) (lf 136904835916005) (lf 117657408552976))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 7315234829) (lf 53331750395921) (lf 16712130775)) (node (node (lf 2951623176328392572936) (lf 126459138850916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 32988906012692) (lf 6241869907) (lf 9445881521099734106302)) (node (lf 14698111123) (lf 1564855) (lf 123710025179345) (lf 3277119)) (node (lf 56627600613383) (lf 647245) (lf 1925347) (lf 589852))) (node (node (node (lf 4764803079) (lf 138550679928886) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 1761491) (lf 140754200363224)) (node (node (lf 14161240211) (lf 16912449643) (lf 14161240211) (lf 14161240211)) (lf 34088551759894) (lf 68725718491165) (lf 3162371)) (node (lf 14966841495) (lf 12752224432) (lf 59380406698020) (lf 3178833)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 130307497500845) (lf 12215148598))) (node (node (node (lf 22541129293831) (lf 16644595832) (lf 22541129293831) (lf 22541129293831)) (lf 62125695688745) (lf 1761367) (lf 68727732019293)) (node (lf 47832446984199) (lf 12685107355) (lf 69825498701903) (lf 3277077)) (node (lf 1859747) (lf 55530505183301) (lf 56631493189671) (lf 3244399)) (node (lf 97318121808009) (lf 14832738445) (lf 131407143362735) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 16040845519) (lf 2023651)) (node (node (lf 112161729912964) (lf 14362214486) (lf 112161729912964) (lf 112161729912964)) (lf 3691405331) (lf 15101272279) (lf 69826438225983)) (node (lf 14563860617) (lf 16980091053) (lf 17114587351) (lf 3195179)) (node (lf 125906229502117) (lf 118211393151111) (lf 136355080093924) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 139650057355316) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 62127843385361) (lf 17114783927)) (node (node (lf 936845489248256140) (lf 138553766936676) (lf 936845489248256140) (lf 936845489248256140)) (lf 103366241173668) (lf 4501428942933745877018) (lf 9408965512754617893054)) (node (lf 33537051025429) (lf 2089151) (lf 1153045214564942040) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 62129722662989) (lf 15435874332))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431820814) (lf 14430134419) (lf 8389615675)) (node (node (lf 29139004465157) (lf 16643981424) (lf 29139004465157) (lf 29139004465157)) (lf 1107989974220161174) (lf 139103322218715) (lf 3252619)) (node (lf 122058542629006) (lf 17181425840) (lf 130307766132933) (lf 3277149)) (node (lf 22542605918217) (lf 5167947789) (lf 69826572574823) (lf 589859))) (node (node (node (lf 40133315338245) (lf 17047249022) (lf 40133315338245) (lf 40133315338245)) (lf 62125695639569) (lf 52232641372183) (lf 68727664902236)) (node (lf 12282159251) (lf 16845856923) (lf 12913288357932669026382) (lf 3277083)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 56631426072614) (lf 3252619)) (node (lf 1044931881915957412) (lf 5436465223) (lf 62129856946257) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 1712209) (lf 2056403)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 15101272279) (lf 69826371108926)) (node (lf 14496743572) (lf 69823216705591) (lf 53332690051153) (lf 3326251)) (node (lf 8412490009117514285188) (lf 1035941177349128326) (lf 136355080077480) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 123709085556881) (lf 2039929)) (node (node (lf 1543675923) (lf 15435956326) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 14698569883) (lf 141304358969569)) (node (lf 33537319477261) (lf 12819292335) (lf 1859683) (lf 3227975)) (node (lf 127005338443943) (lf 1695939) (lf 62129722466349) (lf 16643981340))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 14832836805) (lf 114248139091603012690067514)) (node (node (lf 1220755) (lf 139654620758136) (lf 1220755) (lf 1220755)) (lf 1531963) (lf 139103322218701) (lf 3350935)) (node (lf 1335331) (lf 581699) (lf 1062977070778040516) (lf 3228003)) (node (lf 22542538801160) (lf 14027432133) (lf 69826572574767) (lf 15033172003))) (node (node (node (lf 9740205138888510980100) (lf 15435874376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318524493969) (lf 51682885550102) (lf 141304224653533)) (node (lf 1761431) (lf 68723570860061) (lf 15101321435) (lf 3244321)) (node (lf 55528894341157) (lf 1026932878448541828) (lf 128108608413863) (lf 9663905808)) (node (lf 385069) (lf 7449731143) (lf 62129789829168) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 117659019165736) (lf 286725) (lf 286725)) (lf 876603) (lf 14027448519) (lf 1007699)) (node (node (lf 11342585993) (lf 16912449608) (lf 11342585993) (lf 11342585993)) (lf 11879653521) (lf 122609976533143) (lf 1153060609606779068)) (node (lf 14429642899) (lf 11658617006051033448476) (lf 15101321423) (lf 3309861)) (node (lf 99517413531813) (lf 56630687899719) (lf 9076843046387410583718) (lf 100065222246416))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 62127843418185) (lf 1126035161941164210)) (node (node (lf 13892968591) (lf 136354475212896) (lf 13892968591) (lf 13892968591)) (lf 33538661834789) (lf 16711950553) (lf 141304358887615)) (node (lf 32437539397651) (lf 1564859) (lf 53332622934048) (lf 3277117)) (node (lf 56628003282983) (lf 40136872591368) (lf 1007723) (lf 12214255644))) (node (node (node (lf 1105927) (lf 15772074038) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 5839151123) (lf 140754200477928)) (node (node (lf 3025491222364862709779) (lf 1925232) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551858214) (lf 68725987057741) (lf 17249050849)) (node (lf 3394471143134332141580) (lf 17248542909) (lf 55531981545509) (lf 3260747)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 110016824868412175078228012) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 917571) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 118761350267028) (lf 17114816699)) (node (lf 12147925125) (lf 8254906427) (lf 69825498701915) (lf 3326221)) (node (lf 1351843) (lf 1728707) (lf 1892455) (lf 3342701)) (node (lf 97318121824393) (lf 15906480325) (lf 110621361574202983892762670) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14966972615) (lf 679987)) (node (node (lf 112709673787525) (lf 126458199326806) (lf 112709673787525) (lf 112709673787525)) (lf 3959857203) (lf 9076770979996205891734) (lf 69827243663455)) (node (lf 14429905047) (lf 139100906021045) (lf 17114587355) (lf 3309863)) (node (lf 125906229469349) (lf 98531217785703672605851654) (lf 128108608659625) (lf 123154966773776))) (node (node (node (lf 4630814725) (lf 12080513076) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 62127843418129) (lf 16712130743)) (node (node (lf 2951695242168969052168) (lf 15772450916) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 29140413874196) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 119859250946194) (lf 17114325175) (lf 123709890961617) (lf 3350935)) (node (lf 56628540203047) (lf 745551) (lf 2056427) (lf 14362001436))) (node (node (node (lf 4764852231) (lf 139650191573046) (lf 4764852231) (lf 4764852231)) (lf 7449468967) (lf 1794259) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 16913358972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 279253416822489110) (lf 12839366271999406604316) (lf 3187075)) (node (lf 104463940632718) (lf 140750240579760) (lf 55531914428452) (lf 3162451)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 1067481769849749676) (lf 1597475))) (node (node (node (lf 40133315338247) (lf 16912449603) (lf 40133315338247) (lf 40133315338247)) (lf 62125695688721) (lf 52232641470535) (lf 68727732019261)) (node (lf 1252030384766599174) (lf 16845873339) (lf 69825364451415) (lf 3211543)) (node (lf 1351717) (lf 42336097181701) (lf 61029808136231) (lf 3285391)) (node (lf 128104447385737) (lf 15906480269) (lf 140203773255855) (lf 917539)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 14966972559) (lf 2023635)) (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 12282405043) (lf 16711885015) (lf 69827176546398)) (node (lf 14563844233) (lf 139100905971885) (lf 17114587343) (lf 3244331)) (node (lf 125905692565637) (lf 127007486173319) (lf 128108541542568) (lf 9664593936))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 62128917192721) (lf 16577781975)) (node (node (lf 936845489248256136) (lf 139653278580836) (lf 936845489248256136) (lf 936845489248256136)) (lf 103366241173652) (lf 14967087323) (lf 141304359002361)) (node (lf 51129237069845) (lf 12819325111) (lf 1153045214564942032) (lf 3293509)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 62129722662957) (lf 876572))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 14832836819) (lf 8523833435)) (node (node (lf 1243008891726479364) (lf 16912449648) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1107986125593821334) (lf 16980353243) (lf 3260675)) (node (lf 122058542596238) (lf 17181409456) (lf 130307766132901) (lf 3211615)) (node (lf 26940786663433) (lf 7315628109) (lf 62129856897103) (lf 1335368))) (node (node (node (lf 40134925950981) (lf 14362001480) (lf 40134925950981) (lf 40134925950981)) (lf 11215841098488869093392) (lf 51682885648454) (lf 68727664902204)) (node (lf 14429642899) (lf 1548349) (lf 12913288357382577635406) (lf 3326235)) (node (lf 55528894308389) (lf 15369609413) (lf 60480052314150) (lf 3187075)) (node (lf 1044928033423917192) (lf 6376005711) (lf 62129856716849) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 53331750412361) (lf 2056371)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 16711885015) (lf 141304358985967)) (node (lf 118757323341960) (lf 69823216672815) (lf 53332690051105) (lf 3178801)) (node (lf 8412526037914533249156) (lf 44535120453701) (lf 1925227) (lf 286748))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 123159329751244) (lf 141303956300009)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 1810525) (lf 17249067257)) (node (lf 51129505521677) (lf 140200551833775) (lf 6913040483) (lf 3342663)) (node (lf 100616656707719) (lf 1794255) (lf 68726792429645) (lf 16912449564))) (node (node (node (lf 11208351879) (lf 15436636262) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 14832836757) (lf 17114833147)) (node (node (lf 12147925139) (lf 139654889193596) (lf 12147925139) (lf 12147925139)) (lf 4228358203) (lf 16980353229) (lf 3178761)) (node (lf 303139) (lf 680003) (lf 1062977070778040484) (lf 3309923)) (node (lf 26391030841352) (lf 14832771277) (lf 69826438291535) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 876616) (lf 9731907719) (lf 9731907719)) (lf 11879702673) (lf 122610110881991) (lf 141304224522429)) (node (lf 12282159239) (lf 33538661785629) (lf 123710025162959) (lf 3293473)) (node (lf 55528357404677) (lf 1630279) (lf 131407143297191) (lf 9663963152)) (node (lf 368675) (lf 5302181903) (lf 508967238280806448) (lf 100066832859176))))) (node (node (node (node (node (lf 155655) (lf 123156577386536) (lf 155655) (lf 155655)) (lf 10994736881380318609442) (lf 14966989007) (lf 1007667)) (node (node (lf 756683911430455428) (lf 17046683720) (lf 756683911430455428) (lf 756683911430455428)) (lf 797232803100295312) (lf 9076798002144061571270) (lf 1139548160517701820)) (node (lf 118209782145171) (lf 11658900734477227884572) (lf 17114603743) (lf 3326245)) (node (lf 95119098552453) (lf 47833655336967) (lf 9076870068535266164902) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 44535388905489) (lf 17114800375)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 1794139) (lf 140204578824383)) (node (lf 1270064576834265106) (lf 17114325179) (lf 53332622835744) (lf 3162431)) (node (lf 30239321546759) (lf 43985364631560) (lf 1941739) (lf 548892))) (node (node (node (lf 1543577607) (lf 12214730806) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 6107586579) (lf 140754200477912)) (node (node (lf 10134659219) (lf 16643981419) (lf 10134659219) (lf 10134659219)) (lf 34088551858198) (lf 53332555702301) (lf 17249018081)) (node (lf 3394471141484863324172) (lf 17248542897) (lf 59930162274341) (lf 3293515)) (node (lf 127005875298439) (lf 1679437) (lf 139104127590605) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 1597552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 120960373522580) (lf 9372081034554964132026)) (node (lf 1237015) (lf 4501284810151336230938) (lf 53332690001999) (lf 3178773)) (node (lf 1368227) (lf 1859779) (lf 61029808365639) (lf 3162479)) (node (lf 128104984289447) (lf 13758931085) (lf 140203773452495) (lf 1925155)))) (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 16040714439) (lf 67076786634802)) (node (node (lf 112159850864772) (lf 14362173526) (lf 112159850864772) (lf 112159850864772)) (lf 3557187603) (lf 9076798002144061472918) (lf 69827243663423)) (node (lf 118209782145159) (lf 12685058221) (lf 140202699579599) (lf 3326247)) (node (lf 125905424130181) (lf 98531217821735768159698950) (lf 136904835915945) (lf 125353990062096))) (node (node (node (lf 2508919334607006007301) (lf 136351522422836) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12685025453) (lf 62128917192777) (lf 17114783975)) (node (node (lf 97316511015049) (lf 15301738596) (lf 97316511015049) (lf 97316511015049)) (lf 32988905898004) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 18143888236565) (lf 1564847) (lf 141302345474257) (lf 3178821)) (node (lf 56628540137479) (lf 876635) (lf 1941613) (lf 15033171996))) (node (node (node (lf 2617434119) (lf 589891) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 1728659) (lf 8523849851)) (node (node (lf 1220629) (lf 17046683755) (lf 1220629) (lf 1220629)) (lf 855784546461073558) (lf 12839492372788972978204) (lf 3195139)) (node (lf 122056126677134) (lf 17181425852) (lf 59380406452260) (lf 3277139)) (node (lf 1384489) (lf 6241755205) (lf 1135037413930401964) (lf 1335363))) (node (node (node (lf 40134925950983) (lf 16913031292) (lf 40134925950983) (lf 40134925950983)) (lf 62125695672361) (lf 52232641470487) (lf 68727731888189)) (node (lf 1252047976952643590) (lf 12819325083) (lf 69825364418639) (lf 3277079)) (node (lf 29140078370853) (lf 55530236715013) (lf 60480052543558) (lf 3309935)) (node (lf 128104984289417) (lf 8707854109071898083468) (lf 1076488969238724782) (lf 1335408)))) (node (node (node (node (lf 1335431) (lf 139649252048936) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 16040714383) (lf 2023603)) (node (node (lf 9731956871) (lf 138552827412566) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 1777879) (lf 69827176546366)) (node (lf 10067542152) (lf 1135011022429913260) (lf 9371954918371161194702) (lf 3260715)) (node (lf 125906229436549) (lf 127008023044231) (lf 1117020816129425576) (lf 136349106503696))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 101553901350691461298487312) (lf 16577781943)) (node (node (lf 936845489248239752) (lf 15435915366) (lf 936845489248239752) (lf 936845489248239752)) (lf 99517749035156) (lf 14832853147) (lf 141304359002337)) (node (lf 33537319477269) (lf 140200551866551) (lf 1153045214564909264) (lf 3342661)) (node (lf 100617059377319) (lf 1794253) (lf 68727060930637) (lf 1925148))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 14564352149) (lf 8523833403)) (node (node (lf 1243022085866012676) (lf 17046683760) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1107989974220062870) (lf 15101305037) (lf 3293443)) (node (lf 53328528777233) (lf 1597507) (lf 128108474179749) (lf 3318163)) (node (lf 26940786647049) (lf 7315496973) (lf 62129856897071) (lf 14362001443))) (node (node (node (lf 40134926016521) (lf 15033172040) (lf 40134926016521) (lf 40134926016521)) (lf 11216124826914795126800) (lf 51682885648406) (lf 68727664771132)) (node (lf 1237127) (lf 33539064504349) (lf 123710025195735) (lf 3178785)) (node (lf 55528088969221) (lf 13758931077) (lf 131407277777063) (lf 3219847)) (node (lf 1044931881915957384) (lf 7449747535) (lf 62129722499121) (lf 17046683683)))) (node (node (node (node (lf 873787397950718084) (lf 12080185396) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 62127843434569) (lf 1859795)) (node (node (lf 113811198713999) (lf 15033262176) (lf 113811198713999) (lf 113811198713999)) (lf 12550824083) (lf 16711950553) (lf 141304358985951)) (node (lf 14496743560) (lf 1432179320012849198) (lf 53332689952801) (lf 3178813)) (node (lf 8412526040113556504708) (lf 44535120453641) (lf 893035) (lf 1335324))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 114912791199888) (lf 141303956299993)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 34638307680295) (lf 68725987057755) (lf 17249067233)) (node (lf 51131384602653) (lf 17114325175) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 127005875314855) (lf 1925327) (lf 68726792429613) (lf 17046683676))) (node (node (node (lf 13355835527) (lf 1925187) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 14564237461) (lf 16980599003)) (node (lf 12147925125) (lf 4094124083) (lf 1135030266232520908) (lf 3211529)) (node (lf 319523) (lf 811075) (lf 1044961022799544484) (lf 3342691)) (node (lf 26391030824968) (lf 15906513101) (lf 69826438291503) (lf 15301640227))) (node (node (node (lf 11342520455) (lf 1925192) (lf 11342520455) (lf 11342520455)) (lf 11879686313) (lf 135804250415303) (lf 139104127525053)) (node (lf 14429642887) (lf 68723570810925) (lf 140202833862871) (lf 3178789)) (node (lf 55528894275589) (lf 47834058006599) (lf 9076870068535266394310) (lf 10939924496)) (node (lf 483373) (lf 7449862223) (lf 62129789599792) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11d232dc5a50cb5 0x139c23a48df870a 0xb5a471c38911c3 0xb4a167c2cf0c2e) (w 0x193c34c42d7852a 0xc9c198821a91cb 0x239e3028698864f 0x121a474c6bf0a71)) (q (w 0x11ea475c6310a1e 0x68c16248ed870a 0x604103831d11df 0x1b3436986ff0e2a) (w 0x23c600586cb0da2 0x23ce30b86210b01 0x1aa247ac5d30d2d 0xf1247bc6150c36))) (q (q (w 0x11da47cc50509f6 0x186c23148fb8c1a 0xa2c16348fd8d02 0x240632e868091ff) (w 0x3ec481c6310915 0x3c407b801e920b 0x122430a848e920f 0xa7414d812c8913)) (q (w 0x1b0c36388a6891f 0xc94197821a9213 0x242e29e856e864b 0x1a12486c4a31105) (w 0x118a487c65d0d72 0x1b0c46e491181c6 0x1ddc3a049138d7a 0x245e199814c922b)))) (q (q (q (w 0x243a48cc4a1100d 0x1afc299491b8622 0x21da48fc507123b 0x144c48149218942) (w 0x240e41088330896 0x244c46c86b911b5 0x248e19f82ce9227 0x2496319833f05a5)) (q (w 0x122a493c63905a5 0x181434a49298a02 0x1a0a496c4751257 0x1bb4076492f8cba) (w 0x24ce07187a29263 0x3ba49ac6170569 0x9fc10d49378dda 0x93c12582c49273))) (q (q (w 0x93e14582ac8497 0x12f449dc5af0d0d 0x189c3158898927b 0x250607187fa927f) (w 0x20ba4a1c0e3103d 0x38c419494581c6 0x2526071882c928f 0xec438c87570e8d)) (q (w 0x18ac323494b840e 0x253e3168646929b 0x254606e82990569 0xff61fe84011259) (w 0x1c6a200c33306a5 0x118a38dc2070db6 0x18cc16949538896 0x255e0de82ce92ab))))) (q (q (q (q (w 0xa7416949598656 0x2576305854c92b7 0x9fc4afc6610435 0x144c482496184f2) (w 0x1bc636d86f0920b 0x7a4b1c22d0435 0x149a435c7f110d6 0x18dc2c3496589d2)) (q (w 0xcdc10d4967837e 0x5940b381f4866f 0x25ae2d7868892d3 0x1a624b6c5010911) (w 0x188c16a496f8caa 0x1c6410349718c2a 0x25ce31386468e33 0x14da4bac4bd0a71))) (q (q (w 0x174c34d49778a0e 0x25ee25b853292f3 0x3ec3ec8855120d 0x1f2c31c82d4920f) (w 0x7a4bec16702d2 0x21cc42680fd01e6 0x1324180867692ff 0x260e2d886789303)) (q (w 0x19da4c2c28b0555 0x112c2454987897a 0x262e32786769313 0xaa24c6c64d0ced) (w 0x12e428b498f82ea 0x5540a6840d1323 0x265618082a89327 0x11d24cbc6070ced)))) (q (q (q (w 0x10bc293499989d2 0xec448a87689337 0x12f4291499d8bc2 0x26861b483a2933f) (w 0xb124d1c4bd08c1 0x197435449a58516 0x1c543b986d0934f 0x8dc2e749a98016)) (q (w 0x7e24d5c55b0abe 0x26b62e78231046e 0x119a4d7c17503b1 0x187435949b1897a) (w 0x26d60d082c89367 0x18024dbc3791355 0xa2c15449b98b62 0x26f63b987429377))) (q (q (w 0x19d24dfc6030a95 0x5d42a649c185ea 0x1b6636d86d89387 0x189236dc2990199) (w 0x8cc10d49c58cc6 0xb5c15b82b5066a 0xa6c31249c7852a 0x272e2f986949393)) (q (w 0x273618c864d0d31 0x18924e7c29b0435 0xbd41a849d18cbe 0x20fc2d8884693a7) (w 0x275e217852893ab 0xe9a4ecc6650435 0xa2c16449db885e 0x277e21a852693bb)))))) (q (q (q (q (q (w 0x2a4f0c6290c89 0x2202368c6d30da2 0x19ca369c8790b62 0x273c16949e387a2) (w 0xaca4f2c1670386 0x6ec10d49e7852a 0x26a64d4820693d3 0x157a4f5c5af0ce5)) (q (w 0x10bc1d149ed86d2 0x1c5638a820693df 0x15224f8c60b0589 0x1d0c1d849f38c06) (w 0x27d6184821a8e87 0xa824fbc2330569 0x10d43c440c98192 0x17242ae49f9885e))) (q (q (w 0x27f6303869893f7 0x1b2e36686cb0015 0xd2a366c32b0695 0x1aaa4ffc26905ea) (w 0x16b44ec4a01865a 0x280e28686b293b3 0x118a502c65d0d55 0xb22503c0cf097a)) (q (w 0x157a504c4790c1a 0x183423c4a0b86f2 0x283e24a8648941b 0x1aca508c4df08cd) (w 0x5d40ed4a13867e 0x285e4cb82aa942b 0xaaa50cc0e70591 0x13a42914a1b8602)))) (q (q (q (w 0x287e3278980943b 0xb4a510c4e90a49 0xde42344a238512 0x20142748816944b) (w 0x113c14e8624944f 0x28ae26487a29453 0x1922516c3390d65 0x15ec3148a2f8946)) (q (w 0x1dc13981dc9463 0x28d603483a69467 0x189251bc5b10ce5 0x19d2179c2f305e2) (w 0x45a51cc5b905fe 0x28f60738a3b80d2 0x24561d889150ea9 0x199451644f589ea))) (q (q (w 0x28fe12f80a6945b 0x2492520c60508e9 0x4b24d9c33f1366 0x290e0aa815301e2) (w 0x148a4fac30f13e9 0x176c34a4a458992 0x29263148642948f 0x292e2af83e50ab9)) (q (w 0x1192526c36908d1 0x3e41694a4f8896 0x294e305854a94a3 0x127c3234a55855a) (w 0x2966304856e94af 0x9f44fa4a5b88f2 0xc9a52ec353069e 0x297e1a783550506))))) (q (q (q (q (w 0xaca24cc4991299 0x8c4341861d045a 0x298604d80b4929b 0x295a531c5d30d29) (w 0x15042c24a658d8e 0x86a533c6290b16 0x8bc1434a698bd2 0x29ae1a9834f04b6)) (q (w 0x29b61aa822d0575 0x27d2537c44d0259 0x295a538c311119a 0x141c3564a738c5a) (w 0x29de1b4856094eb 0x1cc253cc53d0ae1 0x66c15947318eee 0xaea53dc20d052e))) (q (q (w 0x103c2f84a7d82da 0x17742ef894a94ff 0x2a0e30485729503 0x15d2542c5410b01) (w 0x2a262e98a878352 0x15c2545c059023d 0xd415b4a8d8ba6 0x28ba547c0df0242)) (q (w 0x38c15b4a918c5a 0x2a5632786949527 0x23e640e882b11f1 0x25f254bc5010a6d) (w 0x106c4ba497d8202 0x95407e81ca92eb 0x2a6616882d302ce 0x162254dc5b10ce9)))) (q (q (q (w 0x2a7e2e88a9d86fa 0x2a8608f80330235 0x484551c03708c9 0x12f42344aa581c2) (w 0x2aa601b8468954f 0x2aae314858b0c91 0xea2556c0e30569 0x2ac603b8aaf8866)) (q (w 0xc94559c25506a5 0xc9255ac30f13ea 0x2ade1a783550506 0xc9413e809b04cd) (w 0x2adc18789f5156a 0x2ae60e182d0956b 0x86a55dca8308f1 0x13643444abd8646))) (q (q (w 0x18cc19682d0957f 0x2b0e24989889583 0x47a562c3690a99 0x2b1e03080590942) (w 0x258a564c4a10235 0x16c2c2496384ae 0xaec14b89629597 0x11924b1c355056a)) (q (w 0x174c54a4acd81c6 0x2b461b483a8959f 0x2b32569c621056d 0xf7c29c4ad58896) (w 0x1b6636c800a95af 0x19ca56cc4f70911 0x1dc1d44adb8c9e 0xca455982d095bb))))))) (q (q (q (q (q (q (w 0x235c139879a9567 0x2b861c2857495bf 0xcda571c09b02a9 0x65c15b4337867a) (w 0x2b9613082d0867b 0xa5416b825d05a9 0x10cc2e985fe95cf 0x2bae31b8ab895d3)) (q (w 0xb3a4fbc9f7056d 0x2bbe0d08aed8632 0x29f2578c5d30bf5 0x17443594a7d85ea) (w 0xb3c12f815495e7 0x9541674af58676 0x2be6219860095ef 0xe1457dc53d0ae5))) (q (q (w 0x16bc326868695fb 0x271e57389c695ff 0x2c06196863305ad 0x2c0e3cc827311a9) (w 0x15d2582c32506a5 0x2c261c28b078ba6 0x2a4a4bec2bd12f9 0x118a585c16502d2)) (q (w 0xc2c10d4b0d89b2 0x96c5024b0f8626 0x2bdc1a94b11961e 0x18545524af78652) (w 0x2c4e19582ce954b 0x1a0258ac0f90235 0x193c34b4b178aa6 0xec44de87329633)))) (q (q (q (w 0x2c6e07c8924937b 0x18642b04b1d852a 0x86c19c86ac963f 0x169c3414b2193b2) (w 0xd3c15a89630c3a 0x184435849638622 0x8d40cd46af8d5e 0x17451f46b18072)) (q (w 0x1ac60b286b0947f 0x199a150c1690541 0x16a42f746678b5a 0xe6e1b1839a8bdf) (w 0xdea1ccc3630731 0x59c0e4437b86c2 0x7360b381cc8393 0x17c20e5c1670395))) (q (q (w 0x169c2e645f18b52 0x173e2d385ce8b9b 0x6620cdc1650335 0x5940ce419982ca) (w 0x67e0b2819e833b 0x1912064c2f10191 0x18ac50742f18c5a 0x2b5624b8ad4941f)) (q (w 0x171253fc5a914fd 0x167c2e145c58b3e 0x17062cf85c08b87 0x6d20d8c15f0361) (w 0x57c0d941b582be 0x11261ae84488367 0xe3a1b9c35906e5 0xd6c1c6438f86b6))))) (q (q (q (q (w 0x178e2d085e2871b 0x17921b8c35906e1 0x16842f045e58b42 0x14fe2d1853e8bc3) (w 0x60a0c0c15d0301 0x4244ac418382ba 0x25fe3fc897e92b3 0x2532528c62d14a1)) (q (w 0x18dc4f2494d862a 0x26b62d389ac93cb 0xff253dc21714f5 0xd2458843fd89de) (w 0x2a062d08a809623 0x2a478c15d11e1 0x1b3c00546d78dae 0x2e36a800a8d9f))) (q (q (w 0x81a36ac711040d 0x1c5c10347118e26 0x1c4e39f83b0840f 0xec238bc7410761) (w 0x1d1c1d8473f8e8a 0xec63a483b08e83 0x11223a2c74f0891 0x1d6c29f44498e9a)) (q (w 0x1d263af853e8e8f 0x14fa3a6c7590a7d 0x1de432d453f8eba 0x1c9e3ba87268cb7) (w 0x1b523a7c7750ecd 0x1dd438946d58eea 0x11263ba84488e27 0x1c82380c7770e01)))) (q (q (q (w 0x1ddc36747218eee 0x1c463bb87108d9f 0x1d3238bc7770e2d 0x1dcc370474d8eee) (w 0x1ba63b986e88dc3 0x1c2a381c7730e05 0x1dcc399470b8ee6 0x1cee3b9873a8e67)) (q (w 0x2a3a3c7730e8d 0x1db4103400b8eda 0x1cfe3b6873e840f 0x1cd237ec7570df9) (w 0x1d5c36b47358eae 0x1d063ab87408daf 0x1bd2383c72d0e0d 0x1cb438746f58e5a))) (q (q (w 0x1b9639686e48e1f 0x7a396c863003d 0xd9400f43bb8776 0xd861b0801e86cb) (w 0x7a3abc7cd003d 0xd5c00f475990c2 0xd8e1b1801e86af 0x7a1b3c367003d)) (q (w 0xf0400f43b5876a 0x1d6e400801e8783 0x7a3aec85b003d 0x21bc00f475f90a2) (w 0x1db6439801e8ecf 0x7a3b9c867003d 0x20dc00f477590aa 0x1de642e801e8eef)))))) (q (q (q (q (q (w 0x7a3e6c859003d 0x1e1c00f4801903a 0x7e3d4801e8f0f 0xf1200ec01d0789) (w 0x4c1e247a98fa2 0x6600c83c48027 0x1cb21e2c7eb0f51 0x5a4064472d8fd6)) (q (w 0x1d5e0ad87568193 0xd5a3acc7e90eb1 0x5ac1b343578f9e 0x1d260b1874886cf) (w 0x1d3229fc1630a7d 0x58c3a3474d82c6 0x1d6e3e1875a8e8f 0x1d7a3aec7e10eb9))) (q (q (w 0x1fd43b347a98faa 0x1db63fc876c8ecf 0x1dd23b9c7ef0ee5 0x1f2c3bb47758fb2) (w 0x1de63f287788eef 0x20023e6c7dd0f99 0x1dfc3c347d18f8e 0x7e3cf801e8eff)) (q (w 0x2c423c3c9e5059d 0x5d452a48018686 0x20de2d78560903b 0x119425e861f0cf2) (w 0x5d42a7485188d2 0x5d44ae82a890ab 0xa3c14689a890b3 0xabc155817310b7)))) (q (q (q (w 0x27dc01a819a90bb 0x744354861856e 0x218e46480130032 0x219e07e80f306c1) (w 0x21be07e80f310d5 0x1612439ca530551 0x29560df89e58c6e 0x2c4627c85030031)) (q (w 0x1734591c23b0d09 0x11a41f2861b164b 0x2c9e26c88fd08c6 0x2ca60fa822d033d) (w 0x2cae0c68299056d 0x1d6a596c33712a9 0x209a597c0db01c2 0x1b42598c81f070a))) (q (q (w 0x11dc23d8445070e 0x20b42e988269667 0x2cde0c582b6966b 0x2c943404b39852a) (w 0x24442278360964b 0xf945924b3b88d2 0x3cc3ad4b3d88c2 0x3cc3e84b3f81fa)) (q (w 0xd4a5a1c0fd1683 0x200658788010662 0xd3c13e82831579 0xca41a94abd86aa) (w 0x2af655e8b0f04fa 0xd3a5a2c36908cd 0x181c4c748019002 0xf41594b479536))))) (q (q (q (q (w 0x29ee53d82971693 0xd3c4a682570436 0x19ca5a5c96306aa 0xea25a6c54b0c06) (w 0x8dc2e64b4f885e 0xacc5a9c3e916a3 0x184430b86830d0a 0x1a14118895e96ab)) (q (w 0x1254323495f8d12 0x6ac4d44b578c56 0x19743564b59834a 0x2d2e1888b4a96b7) (w 0xad401e82370335 0x1a24342861d0566 0xa5c53d82b496bb 0xa0c13e821a94f7))) (q (q (w 0x174c0d4857096bf 0x13944b74b618a7a 0x108421483b092df 0x2d9632a84b296c7) (w 0x29e25b3c5b30bf1 0x24f43004b698352 0x16842fd493d8a52 0x5740ec4b6b8b3e)) (q (w 0x2d7c3cb4b6d82be 0x17125b7c7f11192 0xb1a2e2c7410ec6 0xcac1694b718526) (w 0x2dd6272852496e7 0x21325bbc63116b5 0x17325bcc32b0666 0xb1a5bdc68307d2)))) (q (q (q (w 0x1a40ef4b7d8c1a 0x2e0604e80b296ff 0x2e0e435809702a9 0x1ae4289833316ed) (w 0x2dd62608b7496ef 0x8b40cd4b8596c6 0xf9e1f38092970f 0xdea5c4c3690a9d)) (q (w 0x2e361f28b8b8082 0x1aba5c7c1a90ae5 0xfa43424b918666 0xfa426a88629727) (w 0x2e5632e892f0d0a 0x218a5cbc0e508c5 0x15ba5ccc5110a16 0x1a525cdc53d0ba6))) (q (q (w 0x2bfe2ec85f915fe 0xb225cec6070589 0x643b64b9f834e 0x2d6a5d0c8d10026) (w 0x16bc2fc4ba38d72 0x2e9e1998350974b 0x2ea62cf85a10bf1 0x5740b1854b0fbd)) (q (w 0x2eb62e985f89757 0x167c2d286751195 0x2ec63278a9a975f 0x2d8a182c71f0609) (w 0x81c3954bb38ca2 0x19ca5dac2dd0642 0xa443074bb78b4a 0x2eee28884889773)))))))) (q (q (q (q (q (q (q (w 0xbec5dec6530ced 0x2f0626487ac977f 0x2f0e2eb81a50ae1 0x416082810b10d5) (w 0x2f1612282470d2d 0x170a5e3c6b9125d 0x2f262cf87130ec2 0x9141218b9d1789)) (q (w 0x9dc36a871c973b 0x2f2e015854e84ef 0x1cda3a5c7130e95 0xd6401583710db2) (w 0x2f3e14a82b4979b 0x152a5e8c33f16b5 0x90c1654bd38b46 0x9141624bd5848a))) (q (q (w 0x2ede2cf8bb697af 0x2f660af815d03b5 0x19ca5edc2210cf1 0x2f762de83c913e6) (w 0x29e25efc0510ae5 0x152a5f0c2470486 0xffc2b74be38a7a 0x1ef25f3c3f917cb)) (q (w 0xc445e74be98622 0x2f7e0278bde97d7 0xdc25f6c02b0a99 0x14f42a44bef8792) (w 0x2f2e0bb8bca97e3 0x153a5f9c41d0e85 0x11225fac3cf07aa 0xb62224c4ab017e)))) (q (q (q (w 0x1a525fbc639021a 0x1a625fcc5a50b42 0x1ae446b4bfb8cae 0x14f45ef4bfd91aa) (w 0x300628986b297ff 0x149c601c3f70d29 0x167c5e94c0589d6 0x16fc110867497a7)) (q (w 0x302618d88e4980f 0xe9a605c9f30ce9 0x1041b04c0d883a 0x16fc4df8c06981f) (w 0x304e01481da9823 0x4c00e80190eb9 0x2f6e1118bda982b 0x29c260bc63905ad))) (q (q (w 0x2392538c3110fea 0xc6434c4c1989c2 0x303e0b28c0e9837 0x39c1be84e10911) (w 0x307e3b585e0983b 0x512610c6570d2d 0xf8c26f4c23824e 0x1d8c2e04c2588ca)) (q (w 0x1dc42f04c278e82 0x30ae39d87429853 0x1dd2616c6510ced 0x224400e80130032) (w 0x30c630c86b2985f 0x4160828b990911 0x19ca5ccc4dd10c5 0xf8c1bd4c33879a))))) (q (q (q (q (w 0x37461ac46308ca 0xef426f4c37801e 0x30ee1b483a49873 0x13242924c3d88ca) (w 0xf8c009837a987f 0x1d02620c46308ca 0x1d0a621c4eb09ca 0x149a622c4eb09ca)) (q (w 0x745d04c47883a 0x12542314ba191a2 0x17942fd4c498896 0x313620786b29897) (w 0x2ad452e826313e9 0x10ac2944ab5956e 0x5a40b282b28857 0x314630e82b6989f))) (q (q (w 0x183a629c4bd15b5 0x311434a4c558582 0x3166072801e98af 0x231400e80190ee5) (w 0x31761e4854898b7 0x316262fc6510ce5 0x27441e24c5981ba 0x27461b3836302d2)) (q (w 0x16142bf82610391 0x1a7e34f862498c3 0xad2631c0dd08c9 0x6a40ec4b499692) (w 0x319e13185ee98cb 0x152c53c81d10bf5 0x114e229836498d3 0x2ae2635c09b0165)))) (q (q (q (w 0x6a42f24ab98676 0x14f42e98c6898db 0x31be26487a098d3 0x2f92638c4c90f49) (w 0x16f42a44be58702 0x2f9c2934c7386d6 0x31d60d782c897cf 0x31de1fb83f30add)) (q (w 0x14242434be797ce 0x31ee302867698f3 0x15fc518ca310b01 0xe6263fc62718fb) (w 0x1216031840d090a 0x24a2acc55908cd 0xc605980b50062 0x684640c0e7059d))) (q (q (w 0x321636086469907 0x46a35dc6bb12e5 0x16c42fd4c8781b6 0xc9c1878a6c9913) (w 0x3dc3ad4a6d8d7e 0x138423a4c8b81e2 0x12943168c84991b 0x323e26c8468990b)) (q (w 0x200619686331001 0x2b32648c5531649 0x2a3c01b8c938c46 0xbae175812c992b) (w 0x24a264bc05b0735 0x2b2a494c49b01f6 0x129435d4acb80b2 0x25ce35e89728d77)))))) (q (q (q (q (q (w 0x326616a80590239 0x200264dc1010915 0x15f40e54c9d8d72 0x28122bec06504c2) (w 0x2040904c9f8d72 0x328e36186469943 0x329608089710919 0xe6a653c4350c01)) (q (w 0x32a6246848b081a 0x3c407b80810eb5 0x47a655c11b0242 0x32be03e8cad81ee) (w 0x32c62ea83810add 0x66a659c25b050d 0x48265ac0410aae 0x48265bc11b00ae))) (q (q (w 0x27dc0cd4cb9806e 0x18dc0e54cbb856e 0x8c43434cbd84be 0x176c32b894a997f) (w 0x11d434d869907f6 0x330e54188de9983 0xc6407382cf0342 0x33161c288e511da)) (q (w 0x2b6a516c5d11459 0x15042ae4cc78b62 0x332e04081169993 0x33362c585410ab5) (w 0x72404d82550161 0x2b961318ae4999f 0x1802668c1c714cd 0x9a42fd4cd3885e)))) (q (q (q (w 0x162c2a08c7c99ab 0x162c3224cd78c52 0x1b0c5ab4cd98c52 0x33762ec869499b7) (w 0x100a66fc2310699 0x17641bf83fd87fa 0x338622584608807 0xd2a671c9f71969)) (q (w 0x1af43564ce596be 0x42608482d499cf 0x33a60af81610589 0x1b14438864f10d9) (w 0x33b62998ceb8d7e 0x14ca677c4950915 0xfc2314cf18d8e 0xa646074cf388c2))) (q (q (w 0x119c67ac2bb056a 0x33e6251864699ef 0xd7c1ae828b0c1d 0x33c62528cf099f7) (w 0xcc4357826502a9 0x33fe250891099fb 0x34061ac835b13dd 0x34164328d03909e)) (q (w 0xaea683c4a10a61 0xd6c4cc4d09831a 0x125c4824d0b86ba 0x125c08c49058896) (w 0x343e20d85309a1b 0x34461ae835b08f1 0xd641ad80690749 0x345628186ae9a27))))) (q (q (q (q (w 0x345e00e801306ad 0x14dc205c40b02a9 0xd641ad83a49a33 0x347631a848c9a37) (w 0x347e1af83591385 0x34162508d0510ad 0x345a676c4ff19d9 0x14cc23483db080e)) (q (w 0x345e42f84a10a72 0x1aba690c37908cd 0x14543574d238a0e 0x340e68188569a4b) (w 0x172432e83130d05 0x122c206848c9a4f 0x34ae252811a9a53 0x45a677c62b19dd))) (q (q (w 0xf8c2324d2d810a 0x309423143e388c6 0x34be2e8856e984b 0x192a698c44b1251) (w 0x2922699c4a50d8e 0x135c2344a498b16 0x34de22584869a6b 0x34e624380630915)) (q (w 0x122269dc3e50b99 0x34e21c9c10b0726 0x34f6315844b092a 0x17c269fc66d0a91) (w 0x16142bf81c50826 0x350e20380189a83 0x6626a2c0150259 0xd6c23a4d478b96)))) (q (q (q (w 0x319c3564d4986ba 0x2142354c6270d52 0xaa4155816d019e 0x319e06782aa90a3) (w 0xad26a5c07f03ed 0x2b3423486230cfa 0x353e192834a9a9b 0x118a6a8c61b0d09)) (q (w 0x14ca25dc4bb096e 0xd741ad8d05191a 0x14cc1f28d42991b 0x1a22682c6810a72) (w 0x1b142994d4395ae 0x355668888529aa7 0x25ea6abc28b1435 0x8f42e7497b8972))) (q (q (w 0x356e2a0855e9ab3 0x4826aec0690231 0x38c42784a11a26 0x101c20486ae9abf) (w 0x323467688529ac3 0x11346828d16991b 0xaac0678469161a 0x193c436868505ea)) (q (w 0xa2c42f8c8d10e2 0x12846758cfb0c9a 0x20d46af881b19f6 0x39c6ae8d1a991b) (w 0x2414429884f1a22 0x193c1558871019e 0x323426c886d0602 0xa2c25087a719f6))))))) (q (q (q (q (q (q (w 0x1e9e6af881b106a 0xf7c230861b0d01 0x8ec2e7483587b6 0x32362288d3890db) (w 0x20d2675c58f0c91 0x1ba4391483587ba 0x33b606789848e47 0x1e9e43287a71a05)) (q (w 0x12d467dc39b090d 0x340e1f184df077a 0x3416071849712a5 0x472688c4510915) (w 0x4044c44d1781c2 0x326268dc6391313 0x6842b94c9981fa 0x39c0808d549a73))) (q (q (w 0x340425088569aab 0x357635a86469a03 0xb4a6afc497149d 0x13642304d638c46) (w 0x136435b89009acb 0x35a60df82d49acf 0x35ae01b803f0239 0x18e402c805b1949)) (q (w 0x213c689811e994b 0x213e432884f1a02 0x24ba680c0e317d5 0x35544274d1399be) (w 0x36415b484f8f4e 0x8d40cc4d55831a 0x284e3198a129adb 0x114a6b7c8fb0591)))) (q (q (q (w 0x18d4244848b072e 0x35c612d85f088a7 0x35ce0c682970565 0xb4249cc2791271) (w 0x18bc2bf4d758c6e 0x160c31a83989aef 0x12a41d84d798b02 0x18dc4e44d7b87aa)) (q (w 0xc6c18e894a9393 0x35fe02081989afb 0x15bc2b9824d0361 0x360e2a08a549b03) (w 0x109433983cf0745 0x1c941834d858b6e 0x361e12882dd040e 0x1b6e22780dd0db5))) (q (q (w 0x86a177c2ef0259 0x1a14340823b05d2 0x23140098c5a85d3 0xa436c8d7a98b7) (w 0xaa433b82ab0cea 0x362e07c82ce9b13 0x216c1554d8d947e 0x1afc26488a290b7)) (q (w 0x31e26c7c68b17fa 0x53a63cc63108a2 0x36c23242ef85de 0x364e36189629b23) (w 0x15826cac2ff0ced 0x16346c14d978b96 0x3ac5cf81809b07 0x1c6438a86d70e06))))) (q (q (q (q (w 0x12be257865a9b33 0x17ba32dc2270cf1 0xaa26cdc265082e 0x2aca32dc2ff0cb6) (w 0x14c23c4d9d8c3a 0xe326cfc0eb0592 0x16c42a54da187e6 0x36961c285729b47)) (q (w 0x1d5a6d3c9950f39 0x36a603f80831656 0x36926d5c37d08f5 0x2a326d2c16302be) (w 0x2b32546c16302be 0x16c45d54dad8946 0x4042464bab8fbe 0x119c25e898a9b5f))) (q (q (w 0x36c607182b505ea 0x42259bc0e5166d 0x18449241098c66 0x2db2084c2950212) (w 0x37c59c4db384e6 0x2ae631b8ab89673 0x1d5a6dac2951525 0x2d326dbc0d901be)) (q (w 0x2b142334db98b62 0x132467f87da958b 0x1fcc3ce898b097a 0x18cc3fb861517d6) (w 0x36ee14a82b505ea 0x36f635984e108ed 0x2b9e6dd80f915cd 0x2b9a542c1c31509)))) (q (q (q (w 0x12f44f54ae781c6 0x27d40718bce93d7 0x2b9e57387e702b6 0x47a495c92b08ed) (w 0x38c4b14dbb994a 0x36fe26c868092c7 0x1a0a6e0c623056d 0xd3a6e1c4db0b9a)) (q (w 0x1f246748dc58632 0x371e18886c515ce 0x192a6e4c31919d1 0x38c6844dcb8946) (w 0x24e46e4834c9b9b 0x1f243f3815b1ae6 0x1a0a6e7c31115ce 0xc642d7834d12c2))) (q (q (w 0x373c3ef8ce90a96 0x58c0ae87e702b6 0x25861888ae70f92 0xc646e7c2690699) (w 0x1f046748b6d1ba3 0x2b9c3e4831112c2 0x374e3788b6292c3 0xe8a4b0c6b912c1)) (q (w 0x267c3434dd587a2 0x37660ab89de9baf 0xd2c142879d0efa 0x1fb41888dc70fb6) (w 0x377639f87449bb7 0x2db46efc2690695 0xc643498ddb0f82 0x25843fb831119d2)))))) (q (q (q (q (q (w 0x1df24b0cae70f92 0x9a414285ff086a 0x1df45b687c08efb 0x37243e4477d84d2) (w 0x25843be834b15ce 0x371c3ed83110fda 0x1df45d587f28efb 0x2db62d78cc892c3)) (q (w 0x76a5d5c6bd16ad 0x13a45314cc980d2 0x13a434a4dc78c9e 0x1af43224dc98c9e) (w 0x378626489329bb7 0x2f626f1c62f0d59 0x5840af82c9147a 0x2b9e0718ae70f92))) (q (q (w 0x36a25ecc497090d 0x2b9c3e04de59b6e 0x36a41f289ac9bcf 0x634071855d0abe) (w 0x150457387c10b1a 0x25863be87ed12c2 0x29124d6c3091ae5 0x1f6c2708a45885e)) (q (w 0x1f5c3fb89290d66 0x1df43f98da5151a 0x188c3ce89610fc6 0x36dc15b86170c3a) (w 0x1f4c0c681b904c2 0x1e7603f8de48efb 0x1e740f8825d0ef9 0x56c4d68939031a)))) (q (q (q (w 0x27d46e6425d8fce 0x1fb43f3815b04ba 0x1df6071811684bb 0x2b5212ec25d1bcd) (w 0x58c0ae854d06d2 0x1f4a12ec25d0fbe 0x15cc12e87d7070a 0x58c0af89610fc6)) (q (w 0x1604207839882c7 0x1f140ae8da684bb 0x17e23cec16102c6 0x97452a47df8ba2) (w 0x24a614d82d08fc7 0x19224b0c4a50c95 0xbd44b54a8d8c5a 0x2b9e39c838c92d7))) (q (q (w 0x1f140ae81610559 0x33c5264d7382c6 0x369617a834e949b 0x58c3e2815d0552) (w 0x369e0b08ce90632 0xa7c22781290199 0x20c03f89390eae 0x1f9c0ad81170696)) (q (w 0xc1c39086f8819b 0x266c291813f02b2 0x1f046d987d3085e 0x33c15482f5019a) (w 0x1fdc3f684e91ae6 0x58436286b90fb6 0x1fcc10181fd02ba 0x3360b187c50f3a))))) (q (q (q (q (w 0x369a094c27b14c1 0xb2418c80e7019a 0x3360b0815f19d2 0x128426c8d511619) (w 0xc1c39180d484f7 0x80c0fe8009000a 0x13a440087f6800b 0x140a181370a4a)) (q (w 0x1e743f987e702b6 0x5740b082a9055a 0x3343e481630f8a 0x33620385388013) (w 0x35941f280191aa6 0x36c30d865f0eae 0x9ec55f868501c2 0x136425087e705ea))) (q (q (w 0x58400487db0552 0x1f143ce87f302ba 0x36c3ab400982c6 0x1e7436287f282b7) (w 0x28843fb41fd8012 0x1435c8143026e 0x183a002c79d0fe6 0x133a101c4430caa)) (q (w 0x14154427b8796 0x240fe87db1ae6 0x58c3e2815d02c2 0xfcc3028998800b) (w 0x18dc5424009980a 0x18cc1968c9e82bb 0x11ec54f892a82c7 0xb3c16880e70c42)))) (q (q (q (w 0x4820fec4e90c6e 0x136c6a1429f8106 0x1c861f485ce89b7 0x1c8e00284970fad) (w 0x2a8408f8ca502b5 0x1f5c08087230236 0x39c08d4005800a 0x1c8c0b0815f0592)) (q (w 0x35cc06780050f92 0x56e1af853e800b 0x1d220afc35f0e8d 0xd7c3a6416186be) (w 0x1c8e1f68d588a7f 0x349a3a3c44b19dd 0x189c6ae47498d72 0x1d5e3138dda8e9b))) (q (q (w 0x339a3cec62918f9 0x167c6bd47c18c4e 0x1f260718b3a8f8b 0x32e22e2c59f0b89) (w 0x1b1455e403f807e 0x1f5e10f8c108fa7 0x100a3edc3b31871 0x184c2c3440389de)) (q (w 0xa646aa45838b06 0x1f9e2278c368b0f 0x100a3f6c3cb17b9 0x5d41274403883e) (w 0x1fde29e89c28fe7 0xb7405d8bdf1351 0x76415682a9048a 0x6a414589a50592))))))))) (q (q (q (q (q (q (q (q (w 0x8841544801800a 0x6a4145880103b2 0x200401182ac9003 0x76c15e87a70516) (w 0x16840ba853d0352 0x1ccc1b8480196d2 0x16d42f149a98e86 0x143b585a10e2a)) (q (w 0x270e0b0860e8bc7 0xe1407482c10db2 0x11d423b88e5070e 0x288600282bd0f4e) (w 0xb22530c17f0559 0x6a457e4a858352 0x2b346718a92953f 0x38c32386150c2e))) (q (q (w 0x18cc5e84abd8946 0x1b5c2ed8718957f 0x181c147828d0d2a 0x142da8547055a) (w 0xb7416f82c49677 0x9144f8857096d3 0x155c1bd49f1848e 0x1fc1b24bd18082)) (q (w 0x594311803510c2 0x30161c2856e97bb 0x11045a24c118a7a 0x378a61bc4750746) (w 0x305261cc65d0d72 0x6f40fa4c15915a 0x3d43b64c7d80fe 0x1d542794cb981fe)))) (q (q (q (w 0xe1423c4ce38e2e 0xdac2d9854899cf 0xa4c1644ce98c12 0x9342f24cef81d2) (w 0x60e10f81829a4f 0x46a650c0df1941 0x32ea6a1c0f501b2 0x2bf44444d5181c6)) (q (w 0x341424b8d029aab 0x6ec44e8d5501c6 0x27d449c81f10342 0x44450889b10ee) (w 0xc4414b86170106 0x188c071818b0576 0x12840904d03966e 0x3566071829e9aab))) (q (q (w 0x116c02183eb0121 0x23142748dd88123 0x23443db88910f26 0xd4c35582851272) (w 0x35ce264898a9abb 0x10c46bdc1570a51 0x55c4cd4da78992 0x21fc3db87931b53)) (q (w 0x316c21e80130166 0x138428a850d0292 0x35741a486c90d66 0x23420a4c3110022) (w 0xc9446687b71ae6 0x7c26b9c2f50666 0x16a44fa893904c2 0x10c1bb81489b67))))) (q (q (q (q (w 0xa5c6d9861d0c2e 0xc3c1888b371ae6 0x526008818b0576 0x12dc4fa825f02a5) (w 0xfac26f83c3096a 0x7c40a4803b08ce 0x187430b8d5d0692 0x35cc14b8db30c46)) (q (w 0xaec1878311166e 0x10a0a4c0110316 0x2cde1bc85610e46 0x2cdc6818149022d) (w 0xc446ac84970946 0x20c0c582bb15a6 0x28420a4c0e3001a 0x340e1da83c106c2))) (q (q (w 0x18c2c4859303e9 0xa646d98d0300c2 0x2b4c30b81690c46 0x35661848311056e) (w 0x340a6aec4c90cf1 0x59418880f701e2 0x52425181131ab2 0x3dc1b24d7381c6)) (q (w 0x35640b28d73089e 0x44c251814901c6 0x188c07b8d029ab3 0x161c0c682b702d2) (w 0xc440a480e31ab2 0x340c03f81169ab3 0xadc0b486231ae7 0x5240718587031a)))) (q (q (q (w 0x35ca6d9cd590622 0xadc0b486230532 0x35ce188814901c6 0x119c2278bdd022d) (w 0xee41e1837b09be 0x1df26dbc31101c6 0x2f746814dcd9ab2 0x28425eec16501c6)) (q (w 0x17a42c14a1186f6 0x1a8434e86249bb7 0x10bc21887948d3b 0x1b4c33c46a18a52) (w 0x22c2350c6a1110a 0x16c45f149839306 0x1ec45f487b90f66 0x1e646dc879497d3))) (q (q (w 0xc445f481570f1e 0x37960ab87969bc7 0x1b246ed8de30d41 0x12f4350c31105ea) (w 0x2d3c4424de386a6 0x376c5f484c91b1e 0x119c1b486c90d42 0x28441d983991bc6)) (q (w 0x1b6c095832506a6 0x21403f8bdd089e 0x373403481ed03c6 0x5b46db89f51272) (w 0x35646d98d7302ca 0x38c18783110612 0x1a8625184970292 0x353a5f4c5e90d65)))))) (q (q (q (q (q (w 0x614627821504f2 0x356607186a10576 0x35ce03f80f7022d 0x5246ac821b0e5a) (w 0xad414b8299189e 0x38c35082bb030a 0x61449c8d4e8d43 0x38c15a82bb052e)) (q (w 0x356635087dd1142 0x1f326c7c1b903e1 0x26fc54d4db381e6 0x78c08b49bf8b62) (w 0x1f3414c80f11526 0x228a0dcc0e30372 0x22241c283a70866 0x22746ed86c89b6f))) (q (q (w 0x28441d983991b6e 0x1b6c549812b03da 0x1f3414c844f0b0e 0x44c042807f0f1a) (w 0x125c43b80e300d2 0xc941a984a30622 0x6e41848939061e 0x22843ee8d5913ea)) (q (w 0x1f320dcc1490d42 0x45c508c0f701e2 0x52407186a10372 0x1a860f681208373) (w 0x5240fb8d4b17b9 0x4825eec18d0622 0x1f9c5ee41eb83d6 0x38c0dc81eb031a)))) (q (q (q (w 0x24e46c7821a83d7 0x309468183c300fe 0xc240b486230532 0xaec15b830f0622) (w 0x2f760dc814901c6 0x6e407181e30241 0x32dc1b04c2597ba 0xad4311829908ca)) (q (w 0x5940dc814901c6 0x1a840f5414997ba 0x6e45ee8c250292 0x16a4534414981c6) (w 0x156a0f5c62f0b12 0x1e22350c45b0e42 0x10bc21a887f16be 0x10d421888808e43))) (q (q (w 0x4c00e877e94d3 0x14ca5eec7930032 0x12b429140cd819a 0x9342ff4c258956) (w 0x181466e4d038486 0x35662498d649a97 0x2b0253ac33314e9 0x88c2e24d8f837e)) (q (w 0x1d126dbc5f90bfe 0x13c0774745895a 0x1f9a6e6c2c7058a 0x1222595c0dd1656) (w 0x252a6edc05700b6 0x15342a583d10b6a 0x13b434a4de3800a 0x13bc4a54de78caa))))) (q (q (q (q (w 0x4a6f4c00509da 0x1a026f5c43b0872 0x119a6f6cb250b92 0xf2c2924def8c3e) (w 0x145404df18a4e 0x2176002885c9503 0x1b2a5acc00516b1 0x1400546cb800a)) (q (w 0x1b3e00286ce8017 0x1b4236cc0050db1 0x1436b46d1800a 0x1c6600287188daf) (w 0x1c5238dc0050e35 0x1436a4715800a 0x1c4600287108dab 0x2cca103c005040d))) (q (q (w 0x144a54b33800a 0x9de00282769297 0x2ed25e6c0051799 0x146604bb5800a) (w 0x361e0028d869983 0x216a6bec0051af9 0x146c4485b800a 0x160028d989b13)) (q (w 0x22526ccc5911519 0x21026f9c4a3092e 0x37d654686490c52 0x37de36b870d0365) (w 0x9ec3a9c73f0ea5 0x37e636b871884f7 0x16026fdc8f305a9 0x37f62a081bf0b1a)))) (q (q (q (w 0x37fe44581751009 0x380644284310f31 0x1c1236ec6cb0db9 0x2132701c1810dae) (w 0x381617886450c4e 0x6c638a870b0361 0x47a703c42f0bfd 0x18a44604e0980fe)) (q (w 0x643e64e0b8c4e 0x3836450801d0026 0x15c2707c6d90761 0x2692708c2c90c16) (w 0xab2709c1ad063a 0x16f44a54e1582ea 0x19dc33c86530ca2 0x7dc01a81f29c2f))) (q (q (w 0x386e30e86809c33 0x27a270ec49b0a71 0x32c53749e982ce 0x3fc6ed81188197) (w 0x185408082d294df 0x1d442664e1f8c46 0xe6c2444e218e26 0xa47014e2388a6)) (q (w 0x337a701c2a90556 0xaac4194cdf8476 0x389633b86070c9e 0x176434a83f50bf1) (w 0x13bc1bf84749c4f 0x24c636789309c53 0x18d40e083970b09 0x139c27187429c57))))))) (q (q (q (q (q (q (w 0x2cb40db89ce9c5b 0x37c19e49cf859e 0x38c619b86b29c5f 0x23d26b4c6371ad1) (w 0x5d40ef48f58c9e 0x38d60df85889c67 0x38de2d385ad0d05 0x239271cc6371bf9)) (q (w 0xccc4688e3b89d2 0x10bc4624e3d8632 0x390626487b69c7f 0xe62721c3010f6d) (w 0x390c4c24e4580b6 0xb1c073811b019e 0xc6419588450516 0xd1c1a18e37119a))) (q (q (w 0xd0c1a38e369c8f 0x224471e8e0c9c93 0xefc1dc84970942 0x392672488cd0786) (w 0x115c3124e4b9c8e 0x16b414a8bcf0c6e 0x16342ae4e4d8b56 0x77c51e82c69c9f)) (q (w 0xad4407816d0512 0x9a407181b90576 0x393442283190942 0x39361a18e4b1056) (w 0x32dc15a8cf51925 0xd0c7268c9381c6 0xe3267ace4b1056 0x2d22725c7430e76)))) (q (q (q (w 0x40416a4e4d8c2e 0x394e0d482c49ca3 0x211425081b9101e 0x38c15a8bcf0512) (w 0x33d445c83430632 0x23320dcc3431926 0xa2c72943439c86 0x394e47f884499eb)) (q (w 0x48272ac0f3190d 0x1cb272bc11f018e 0x20aa72cc0f301fa 0x22b20dcc1b91c8e) (w 0x39240dc4e478aba 0x39262e98c888373 0x29da72dc1a903b9 0x169c0ef83a902da))) (q (q (w 0x1dc0ef4a778b56 0x47c07f872c9cbb 0x18ec2cc4e5f9cae 0xa843124e618aca) (w 0x38c07084591cb2 0x18f40908e57023e 0x158473088c90c82 0x7740b680690aba)) (q (w 0x169c10c85ad03b2 0x3962464c80f0b56 0x1664320812101c2 0x10472c4e6180d2) (w 0x16ac2d38e610aba 0x6a442282cf0aca 0x3962730c1a1101e 0x16643208121007a))))) (q (q (q (q (w 0x1a4730855b0ac2 0xb3c2b285ab0b4e 0x68440781a9108a 0x13a40868c2e9cc3) (w 0x383446885d3152a 0x1b0c36386bd119a 0xf0c1df83b90b32 0x5b42ae88c50aca)) (q (w 0x21141678e6103be 0x9a446481a10352 0x22b40dc85ab0b4e 0x112c67d48c9901e) (w 0x262a67dc62b1a7a 0x16642ae4da59b4a 0x2112730c5ab0b4e 0x1aac3198c6598ca))) (q (q (w 0x315a731c5a90b5a 0x34430384290da2 0xabc15485ff0356 0x13640108e0d03b2) (w 0xbd43db882b0332 0x83c71b83110d02 0xf0c1df83b90b5a 0x203c42f85a70b3a)) (q (w 0x369262bc5d302da 0x174c34a85ff0a36 0x16643504da58c9e 0x138420d85370a6a) (w 0x16ac10786950bfe 0x1a86466864f118a 0x23343508da51c19 0x398c46885d318ae)))) (q (q (q (w 0xee41348e6102da 0x15940dc83c3077e 0x232440788ad118a 0x2d5c6e488908d43) (w 0x36962dc894a98af 0x174c35088c918ad 0x6a44ee4c57918a 0x2a2453988449cc7)) (q (w 0x1264448887f070a 0x23244078c571142 0x36fa24cc8c50d42 0x21fa62bc5ad0b4e) (w 0xefc1dc8e0d1c0e 0x23342e98c570786 0x232446282690932 0x315e31386aa8933))) (q (q (w 0x2324350849911a2 0x12660dc85a90b5a 0x20aa350c6bd18ad 0x7640b681751526) (w 0x36c39648c984d2 0x21140d488c898af 0x203c35586170c66 0x12642d685a90372)) (q (w 0x1fac39086009193 0x2334390c5b10432 0x1afc70688c50d72 0x23241e183b9077e) (w 0x72a464c2690932 0x396c42282cf194a 0x203c2b2821500d2 0x3ec0dc8269023e)))))) (q (q (q (q (q (w 0xefc1e18c2f092e 0x2af43254e5b8772 0x23345388e36957b 0x2bf443f4e65842a) (w 0x36c45384e678352 0x36d40cd80411c9a 0x211414a8a990c2a 0x6e410a820f1cce)) (q (w 0x203c24c85430aca 0x232672d88c911a2 0x9a40ec81a11b15 0x203c24c81750372) (w 0x355254cc8c91056 0x2a646324db181c2 0x9a4464882b02ea 0x21fa24cc80f0932))) (q (q (w 0x3832464c5ff0866 0xee426c887f1b52 0x228254cc3c3077e 0x2a643db4c6589b2) (w 0x1ae448086af09c2 0xefc1428bdd0b4e 0x126446283b90786 0xd3a54cc5a90372)) (q (w 0x10d445086bf062e 0x2a6446685b10c02 0x2f7410c820f04d2 0xee41e183bf050a) (w 0xa8c0dc8499118a 0x1afc6538e0c9b53 0xefc1428bdd04d2 0x23142d883b90786)))) (q (q (q (w 0x141c0a44e5b8932 0x6e424c8e5b0d5e 0x396e6d4882b0b52 0x233453886b91c6d) (w 0x20ac72d8e37842a 0x6345494da99b52 0x399e476887e9cb7 0x380c21a85b90c01)) (q (w 0xd3c28382f51c1a 0xa2c73380e901d6 0x22444228e5b1056 0x185c318863309c2) (w 0xefc1dc86ab0d5e 0x22b40e7885f0786 0x20aa72dc5ad0b52 0x252c0a482911c06))) (q (q (w 0x3a407584bf0ce2 0x217c2ce8e670a46 0xee41df8e0d039e 0x35140534e678786) (w 0x86410a815102aa 0xaa26a2c3c3077e 0x39340c0882b05f2 0x3c407b872d0042)) (q (w 0x252c38182911a8a 0x13842718e2d0d66 0x16e42eb85d51cce 0x167430085ff0b6e) (w 0x16b42d481cf10be 0x396c35f8e0d086a 0xee41e183bf17ba 0x16b43188c009a8b))))) (q (q (q (q (w 0x123c1694c018b52 0x363407c89171c9b 0x22446a288450c66 0xd241e183bf1802) (w 0xa145ee82691cb6 0x23141dc83c3077e 0x30066d481b90932 0x2a666008a991199)) (q (w 0x2322600c3850745 0xefc1428bdd04d2 0x23142e983b90786 0x126654c88d10932) (w 0x30a2464ce3f10fd 0x156a54cc71b0b6e 0x38326a2c5ab0b4e 0x1b0c36388cd0e42))) (q (q (w 0xf0c1df83b904d2 0x126445c862919f2 0x5b40ba8e468e43 0x16ac2d381df1b1b) (w 0x15746bf855a9b53 0x16ac2d3820f1aff 0x6846c681d89c7f 0x160c0f0855c9b1b)) (q (w 0x21fc21983a306fa 0x169c2d48d4506d2 0x2f7424c88b90b56 0xee41e183bf050a) (w 0x45c0678a609a8b 0x3ac18d87190dae 0x18bc44888d119de 0xb1442f859d0c6a)))) (q (q (q (w 0x391e14582c901ce 0xda459d80cf1abd 0xe8c349806d00e6 0xdf41cc88d1074e) (w 0x944723857f193e 0x704422828b058a 0x16740d081bf03ca 0x126445c81b910be)) (q (w 0x16d42ff85a90b56 0x10cc30085b1119a 0x9a41428bdd10fe 0xf0c4628d45182a) (w 0x7d20f2c3bf0772 0x35e402d800d033e 0x16a410781e50b06 0x126445c85ab077e))) (q (q (w 0x67e46282a31a8a 0x16ac40785a71b19 0x45c0318d7883cb 0x16ac2c18069077e) (w 0x30543f980cf0b52 0x160431b8e3f108a 0x67c4078da903ca 0xefc1dc85a904d2)) (q (w 0x126445c85ab0786 0x1114307419f8546 0x1c640b086d703cb 0xaa417f82f90e36) (w 0x37a259dc1d300ea 0x2ec51082c70636 0x193c42f859d088a 0x146c48c089a8b)))))))) (q (q (q (q (q (q (q (w 0x262c33a83d51a8a 0xa2c42f859d054e 0x57c3074c098c9e 0xc6c47887150186) (w 0x5bc0b9806f063a 0x7640ee82c9058a 0x126c54b40c38516 0xe9c4ed841b1142)) (q (w 0x16ac2d48635153a 0x22442018c08952f 0x5cc0b78175152e 0x2a5e0e981a70346) (w 0x1a0453b88c918c9 0x9a40e98a97119a 0x261446285a70b5a 0xaa40ba88ad10fe))) (q (q (w 0x126445c828b05ea 0x77451e82c894ef 0xbd44c280cf14ee 0xa2c0dc8269069e) (w 0x126c7038e0c947b 0x33bc0618c2f0d1e 0xc6c08f88f110fe 0x5cc03480e7008e)) (q (w 0x26bc16482c502de 0xefc1dc81d903ba 0xa2c42f859d0786 0x13a44648dd68187) (w 0xee42d68e0d0d92 0x1a2c2d383c3077e 0x193c59d468f8692 0x150c34786c5119a)))) (q (q (q (w 0xa2c42f859d0b36 0x22440d381a3147a 0x93c067811701f6 0x126446280c303a6) (w 0x67c407806904d2 0x1a3c4484a7790fe 0x1a3e06784971aaa 0x111423b86910c1d)) (q (w 0x1c540af80fb1122 0x167407382c70636 0x13840918150952f 0x3a42228477018a) (w 0x38341be89da9677 0x30bc31a849b0b12 0xee42d4868f1676 0x6e42d583c3077e))) (q (q (w 0x2a5c45c887f147a 0x68c0ef817502de 0xa2c13488c50186 0xa2c54b811f0932) (w 0x126446280c30346 0x9a40ef816f02ea 0x183c23787448d1f 0xc6c32b82c70d32)) (q (w 0x1b5c00588f102b6 0x1f4040872c8e8b 0x5cc3a280b90d1e 0x29dc0ef817502de) (w 0x167413480c3034e 0x2314145849910be 0x854107880f050e 0x162c3908c148d1f))))) (q (q (q (q (w 0x22e41e183bf0772 0x33b408b47218932 0x180429180690ce2 0x21fc24288c913b6) (w 0x13841be88cd1c1a 0x1acc0f58c9f0d7e 0x1a3c468862f0d56 0x83c13488c50e42)) (q (w 0x8643f585a90b5a 0x16ac1e183bf0772 0x67c24c88b90372 0x1a3c6c588448d1f) (w 0x39644ad468f8372 0xde42b047218e5a 0x5b40ba88ad0e8b 0x203c2d585a703b2))) (q (q (w 0x71c39082690342 0x126445c868f0af2 0xaaa390c1b9033e 0x23440678c9f0686) (w 0xa2c2d480c3022e 0x7240308059118a 0x6842bc8721108a 0x854134880f0d1e)) (q (w 0x67c24c88b90372 0x33c2a382ac8187 0x39c1be81170746 0x16a472382c90b12) (w 0x148a2bcc28b0b56 0x38343498d870286 0xd3c07386c5058e 0xaa406782f5022e)))) (q (q (q (w 0x11da347c28b049e 0x1114276872181d2 0x18d436787171122 0xdf40d985890e12) (w 0x151c1d483a300da 0x17642bc868f02fe 0xefc1dc85a90bb6 0x217c2d5859d0786)) (q (w 0x16d42d984331172 0x327a2bcc5b1119a 0x73c2bc468f8c5e 0x23442ff81ef03ce) (w 0x18042d888cd0d1e 0xa145ee887f0866 0x163460a88c504d2 0xee41e1819f0186))) (q (q (w 0x6e424c88b9077e 0x3f41cc45798b52 0x18dc16785890202 0x30c0f38579108a) (w 0x16ac1df85a9033e 0x30e24c88b90372 0x6e431b80f905ad 0x30c41584991172)) (q (w 0x45c06c812c833f 0x5440aa80a7015e 0xf0c1df8219042a 0x350c1b141b98372) (w 0x3ec0dc847d1542 0x6e61df83990fd6 0x6e60dc80c31055 0x16c061877d1055)))))) (q (q (q (q (q (w 0x29920dcc1b900c6 0x16408b45798c52 0x15fc0f381c900c2 0x16ac10a85a90b12) (w 0x67c0dc84991172 0x67e061882b01c6 0x12f42648cff1141 0x29c43db864f0cee)) (q (w 0x18bc15a88d105ea 0x38c0cf86150c2e 0x22e410a80c31056 0x18454540c38932) (w 0x67e4fe82c480c3 0x38d20dcc44b1ab1 0x12662d585a90c6e 0x11d23bec0e118ad))) (q (q (w 0x8a42a548c98886 0x146c300495b844a 0x24de3678936947b 0x1ea53bc3851985) (w 0x3ac55d407b8dba 0x6a453b46dd8716 0x2a5e38187149517 0x11d255dc4a1196d)) (q (w 0x4041674bdd8c1a 0x315e07d84889813 0x1dc2632c3191901 0x1941cd4c818e36) (w 0x330e1c2887e80cb 0x252a6a2c16d0551 0x283c4484d598bae 0x35e63168cf89abf)))) (q (q (q (w 0x16c46c3c17517c5 0x36a632786749b1b 0x23443618dc71199 0x16a43ce88b90d7a) (w 0x1b1c45088c50b56 0x33e26afcd5f1b96 0x1b0c67c4dd78c52 0x391e1c28b9a9c6b)) (q (w 0x2c2272dc87f118a 0x231443f8b098352 0x399e6af8591101e 0x22447338e5b1159) (w 0x18b431588d1108a 0x375c45c8e350c4e 0x1f472f4dd78d86 0x397e6a18ca10e5a))) (q (q (w 0x33ea733c4bd1a09 0x39a61df8a6309c2 0x16c43278e410ce5 0x33e435e88d1118a) (w 0x2282735cdd7119a 0x2242735ce6b14ca 0x18ac46888b91cb6 0x396e73586270c52)) (q (w 0x2242570c1a915c1 0x18ac46888451612 0x203c67c86270c5a 0x162c45c88c50b22) (w 0x357c72d88ad10fe 0x237c3048c049613 0x193c3208e689cd7 0x23142e98dc91122))))) (q (q (q (q (w 0x1af446886c71142 0x22b42c588b91612 0x357c6eb88cd1cb6 0x2c262178a1c8c83) (w 0x252a6afc4df08c1 0x19ca6ebc5b50b66 0x32943964e5b897a 0x47a652c11f1542)) (q (w 0x17c1cd4e6980fa 0x16b43198a009cdb 0x5b42b04a018b52 0x39c617a82aa9cdf) (w 0x3312739c4bf0a45 0x39044c54cc589d2 0xa341544e4185ea 0x13ac2ee86949ceb))) (q (q (w 0x110c27684749cef 0x1b543b04e79870a 0x10de3a584368ec3 0x1d2e0d5838b15f5) (w 0x169c2d686c51b7d 0x29e40e88be29b7f 0x39ee12481dc94f3 0x39f638a81a70da1)) (q (w 0x19ca73fc42f10fd 0x19d2740c6510952 0x252c741c65305f2 0x3a1e2ed87149d0b) (w 0x126416780630731 0x17e224cc3bf037e 0x2802744c5ff0446 0xe1c3684a018d72)))) (q (q (q (w 0x3a361b583a29d17 0xd2a747c7110e11 0x3a4e1958e91862e 0x16dc33983cb0bf1) (w 0x3a3e74781b29d2b 0x2b0e31c810d1585 0x2c1a1a6ce410699 0x3992583c8b91986)) (q (w 0x2c1a661c8cd0d8a 0xb5c16786370342 0x2c1e096814e85af 0x22b216bc2d71189) (w 0x39644628a9b1c5e 0xcac1a582d705ea 0xb5e14a864f0186 0x126c0808d431949))) (q (q (w 0x337216bc2d71122 0x16dc2dc8d7d1bd2 0x19dc33a87b70986 0xc741a582f5118a) (w 0x217c2ce83190636 0x2b22652c64f0186 0x29f454d4e5981c6 0x231442f859d1bc6)) (q (w 0xa44126833d115a 0xb2c39682890c16 0x39c07880f7058e 0xffc27680e31cb2) (w 0x193c65288e50d2e 0xb5e66182d7108a 0x47c5508ddb0e59 0x126c6a1850101f6))))))) (q (q (q (q (q (q (w 0x22e216bc2d71122 0x340a652c3a7070a 0x4e43db4cc38866 0x8641078e929cb3) (w 0x399616b8dbf0186 0x35f43a18cf502bd 0x183c5108e290952 0x5d4231844110fe)) (q (w 0xa2c327885f0b3a 0x288601480cf097a 0x48407880830e59 0x2884407811b196e) (w 0x33c11383d50942 0x19dc4c286750552 0x36fc466828b0c9e 0x399442282d71056))) (q (q (w 0x20ac6df88cd1c86 0x2047114a2185ae 0x14c45378119087e 0x19dc4c284bd019e) (w 0x126c1df83b90fd6 0x224428080fb1c86 0x193c73288451442 0xb5c4158dbf119a)) (q (w 0xccc69142d79142 0x228435f85a90773 0xd3216bc2d711a2 0x340446686c90656) (w 0xb5c46885190186 0x30ac6d0434d8c82 0x10a421081a71332 0x67c473897912de)))) (q (q (q (w 0xd2c25e83190a46 0x16742d683110d0e 0x13a4061885f0b4e 0x39041aa48a185ae) (w 0x190406188cd0d92 0x288646882d70a32 0x2284615c4bd1611 0x211451083110d0e)) (q (w 0x23442d385ad069a 0x52440788c505ae 0x15c21a6c2d70a32 0x22862e98a630c06) (w 0x12640d08a771171 0x393224cc46b1b16 0xb3c02e81cb0c6e 0xcac07c815502a2))) (q (q (w 0x1210ac3c3042a 0x93c3f98b3b02e6 0x1b5438f8307026e 0xc64145885f0b3a) (w 0x1eda510c31d0636 0x2e141834b3b85fa 0x1b54510871f0a4e 0x1b243348b3b0e36)) (q (w 0x217c2ce82f506a2 0xb5c27485190186 0xc641a6882b0c82 0x2886468831d0636) (w 0x69c22280211bf1 0xb2423b872d1676 0x288407380f101ee 0xb5c274885f0b3a))))) (q (q (q (q (w 0xc6c1a6882b0516 0x2cca510c8d1063a 0x21fc002871501d2 0xaa4014817502de) (w 0x13a442f859d130a 0xc7418d828b05ae 0x2cec51088c49677 0x28861a6882b11a2)) (q (w 0x1a1c17a8e591309 0x16b4584899b097a 0x2cee16b84e90b4e 0x2394466887f118a) (w 0x145c10a88451442 0x11ac1e183bf0a32 0x20ac16b88d109d2 0x21fa10ac80f069a))) (q (q (w 0xb5c274832b0932 0xd4c59d86c88933 0x1264422887f0186 0x23441a6882b042a) (w 0x288632082d70a32 0x288471e8b3b1199 0x85424c884510fe 0xb5c468834d1056)) (q (w 0x2c747484215918a 0x864107832d1402 0x7aa1a6c2150186 0x83c0d082c31b56) (w 0x12662d582190fd6 0x148a215c4c50855 0x38dc3db84c91cfe 0x280616b882b042a)))) (q (q (q (w 0xb14510c2510bfd 0x147c4a58d0304d6 0x217c2ce8a0109ce 0x16e42db8bbf108a) (w 0x19dc32886070cf2 0xd3416b87b70992 0x30c199834b05ea 0x280641582151c6e)) (q (w 0x18bc0d185711171 0x139c2f986b31296 0x2804292852909c2 0x16dc2dc86030ca2) (w 0x132433c8bbf0cee 0xccc1a582f50f6e 0x217c2ce85a90b5a 0x85471b88450186))) (q (q (w 0x28061a682d71056 0x12660d484991171 0x203a500ca011189 0x14644158a010292) (w 0x138c1d84a0185ae 0x5d473088ac9677 0xd4417a82a902da 0x30c2d486b90d1e)) (q (w 0x1b425c2c80f0c82 0x10d403d4d2381d6 0xb5c42f8e070bfe 0xb5c26480d49b57) (w 0x148c5d986769b7f 0x1b2c36c86e71b7e 0x16746778d6f01d6 0x21fa5d9c2d710be)))))) (q (q (q (q (q (w 0x18bc2c4837d13b6 0x6840d481d31172 0x261415481731766 0xa2c10a85ab0b52) (w 0xb5c500834d108a 0x7640b98daa9b7f 0x9ac12880eb03ba 0x12645da8cef1ade)) (q (w 0x2114500868b0b3a 0x77a24cc215069a 0x5640b9827300e2 0x1c4438c86f90dae) (w 0xb1407580e90346 0xbfc1808499058e 0x217c2ce8dbf05f2 0xd344228a010516))) (q (q (w 0x36ae5da8d8880e3 0x15cc2ba860304a2 0x1b7467782c908e6 0x18bc45c8cf50352) (w 0x139c28e86b30cb6 0x16a42d6807109c2 0xa2c345885f0b3a 0x8541a688451402)) (q (w 0x23bc38d407185ae 0xec417c82ff0932 0x37c46df84bf0842 0x217c2ce85250a4e) (w 0x28041a688450516 0x28e46d5449985ae 0x15cc2ba860304a2 0x1b7467782c908e6)))) (q (q (q (w 0x18bc45c8cf50352 0x126427084e70d66 0xccc5c288cd00e2 0x16742d485ad118a) (w 0x203c145868b10be 0xd3442282d71402 0x1b9c06a4071842a 0x1002477c6cb0933)) (q (w 0x30c5d988cd0d72 0x7ac21a8ca4970b 0x214722879310fe 0x2e140d081f100d2) (w 0xefc10c87eb041e 0x85423580c30b56 0xaa4014816d00e2 0x211414582d70556))) (q (q (w 0x1002107ca01069a 0x390c10747eb8186 0x1fac35c88c5119a 0x1b72107ca01042a) (w 0x385c0c046dd835e 0x252c38a84c50e06 0x167616b885f0b3a 0x19dc0c087070f89)) (q (w 0x1c1e42f8a9b0cea 0x1f1612482510ae1 0x1c1c30186530b3a 0x231427184e7039e) (w 0x22e435786b9119a 0x16b427086b30c5e 0xaac15480290b52 0x30c107834b05ea))))) (q (q (q (q (w 0xb5c03882150666 0x28041a688450516 0x87c51e865a8fd7 0x6b42ce4a3d844e) (w 0x1c1c3f58653058a 0xaac1548029147a 0xbd446288cd1172 0x1acc1a586b90c5e)) (q (w 0x139c27183330d5e 0x1c40e7820f09c2 0xd344228a010516 0x30c2d485ad042a) (w 0x20c686407185ae 0x6f4155872d019e 0xb4c1678289053a 0x373400586ee841f))) (q (q (w 0x13c05d8029042b 0x261447f89a50552 0x125c08d434d8516 0x1c1e155859d819e) (w 0x20ac14480711122 0x40431c8c1705a6 0x1eda3f5c0711122 0x14923dbc2d702ae)) (q (w 0x1ede16b87b71cce 0x1edc3c984971cbd 0x30ea3c9c0711122 0x4642b0837d00d2) (w 0x169c2258497091a 0x2244067887f0b56 0x166471f47b780e2 0x224432087b70c6a)))) (q (q (q (w 0x5d4456879300e2 0x261407d82a902da 0x21143c9882b0516 0x1c444883190fd6) (w 0x14640a44641901e 0x83a3dbc64105ae 0x224418c81010c72 0x1edc415864100e2)) (q (w 0x68404181f0841f 0x3fc07a82c90e5a 0x5b42ce80c301ce 0x211414589850552) (w 0x19040388891041e 0x1232061c7b71056 0x2312032c065092e 0x16241be887f13b6))) (q (q (w 0x68445c81d30c6a 0xa2c4d28cf50552 0x224416b85ab0b52 0x27f4383420f80e2) (w 0x21143f5832d11a2 0x30c0388891041e 0x16763c9882b101e 0x1674080820f1089)) (q (w 0x30c0388891101e 0x192107c7931056 0xefc1678e1f037e 0x2112032c32b0c72) (w 0x224442f8065069a 0x1e4c41580c300e2 0x4047294065841e 0x1c4448806501ce)))))))))) (q (q (q (w 0x1963c9882b0186 0x1802061c16d03e1 0x10bc291420f8452 0x1a1c46284bd069b) (w 0xd0c16b85a70b5a 0x20ac03282f510fe 0x29bc1cd40658f26 0x12242458635077e)) (q (w 0x2244270844b092e 0x53a16bc06500e2 0x36c3be812d00be 0x86424b848905ae) (w 0x138403888910786 0x1c444880fb00ca 0x1961fd85fe80bf 0xe34025805303b9))) (q (q (w 0xffc1fa85fe80e3 0x8661fc8478829f 0x2a5216bc0eb0db1 0x13bc23a834387f6) (w 0xefe6d08474871b 0x76c0ef82430369 0x167602981da8787 0x2d72190c7290641)) (q (w 0x30e22d3c3110d8a 0x193434a45a98666 0x194c33a45ab8d0e 0x19062fc88c28b5b) (w 0x772383c2210c01 0x1c920c1c1db0306 0x884392c307040e 0xe5b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,4685909891720273322016),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,80273342496796),(24,7674764365755724210318),(31,14497128581),(47,235),(48,14496882823),(50,508950743660159024),(56,98531217785703672605704233),(61,21763099804354644795244548),(72,547235087936270808206640480389),(97,792726454290939941),(100,100067639189659),(101,14161494171),(102,1153045214430691535),(130,74961370777932934717407352),(132,140200014946439),(148,936844941103079560),(164,15033868457),(167,62128782958640),(173,222108194734179),(174,8781695141208258961583),(175,218259904036963),(176,224307217989731),(177,140204713033911),(192,10773348923201055662084),(193,88255274414892394825711620),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(207,572008833883758630),(216,262460819745340580137078677510),(217,10847144907794660253702),(218,10847144912193109417990),(220,139103322169540),(228,819750800968704134),(229,1035923583082487942),(230,1035927981531652230),(242,549493036447842323),(245,631419243840446821342454792354),(254,69822476669742844266422359),(257,572011034853433394),(259,1806001728584532012),(263,508950742452011053),(266,212945636320753039272520499204),(268,427889798859579414),(293,30239925592079),(295,30240126828564),(302,609136625549358436973200851078),(315,33853833920188962826453008),(317,2515281262251981717995589676318748),(335,118758598410373),(336,837769598330101906),(359,104465886920854),(363,123615875086332472095555588),(372,633901773896631326170330546338),(373,119859452272786),(375,8191336258459235664014),(376,140754200363191),(377,1108009767241474203),(386,14314948152665208881180),(400,1765480327390117934),(402,128655679652002),(403,1148546560659128482),(411,9408893424920318804130),(414,1031423832416747653),(417,572025878461669447),(422,508960090515800137),(427,80273342496835),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(440,1459208065542299652),(441,1459221259950268420),(445,125358017388676),(454,572025877991931983),(455,12027736550504854511622),(457,999917878962151559),(460,117661570228358),(461,126457663250566),(472,15053020595190753755202),(474,923326993851793540),(476,140754603065569),(477,932334193106534532),(479,807167736690847856388574085126),(480,986377388634980484),(481,88859811120683203371794438),(482,119860593524899),(497,118761350340756),(499,108313439215748),(510,38387453479846891496267846),(512,17181958320),(513,572019280922140745),(517,999914030134444182),(533,563003284902903825),(539,2271892347914856037619194541916176),(548,1751951388109856789),(553,69823657410009289765077124),(578,14966907031),(580,999917878962077846),(583,119859049816219),(588,1747412049991974916),(599,15053110685878018891834),(605,120411020026004),(621,9445872500154570481852),(634,311992929939422362203222278210),(671,216060880781411),(684,8744788136213368578196),(700,16711999713),(702,131404995559591),(705,1071984270166769830),(707,125906229469331),(718,319778115947659271),(723,9335079445721897148584),(724,140204712976606),(725,76473265944723366846775390),(726,68726724984891),(736,13429734148748914294828),(737,13429788193594314162220),(738,307042076661112988414421516332),(742,130307430383788),(743,138554371571884),(752,13503521126143398363182),(753,980486596373007170792585642030),(754,13503584176538181550126),(759,131407076245678),(760,139654017433774),(800,60480388161616),(813,563000534513369133),(819,1144052860663316666),(839,1148557009174192318),(846,9482775003198496850098),(847,77682892857727284460273842),(848,1148555360645005502),(852,77380661420850670529659086),(855,1153061708313116862),(856,125355601207437),(861,17114800353),(869,1751936540138848260),(870,12617965744),(871,1769950938648330244),(872,1787965337157812228),(873,125352715067464),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,99516138307731),(878,56630687752199),(880,3252489),(882,3350797),(884,3252501),(888,3350807),(890,3350811),(894,3318049),(896,3219749),(897,3252517),(899,508966136889974829),(901,3252519),(903,3350823),(904,1769972931565568044),(905,14352044320389790793794),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(912,423386199232012307),(913,16913375373),(914,37480611392548597035008028),(915,3187007),(918,37480611392548597236351004),(920,3219781),(921,3252549),(922,3318085),(925,3252551),(927,14794766178158820032578),(928,14942340130748496445506),(929,14610298737421724516418),(930,1062975421308764293),(931,136904097587350),(932,140204712960173),(933,463926292795170823),(934,140204713124056),(935,3187055),(937,12876304794493026664514),(939,17114800360),(940,80273342496875),(941,756685010740740136),(942,1026900988382969956),(943,729663412976517192),(944,1643872141999194156),(947,1134987379439861884),(950,1143994578694602878),(953,80273342496880),(954,963850593599782998),(955,819735405523927094),(956,1035908187637710950),(959,657604719426961424),(963,8634116662475879710870),(974,1121527164670107874),(979,1491011),(980,80273342496840),(992,1148555360644874430),(994,56631426015279),(996,8117540269468389785732),(998,1008886589873487968),(1000,810728206269186100),(1001,9335106467317178187921),(1003,68726255132717),(1005,138553499295951),(1007,131399223705680),(1009,4990047236500344315675665480597638),(1011,125358822563987),(1014,68726255394893),(1017,454893802491289620),(1019,463926291520200745),(1024,463926290647785513),(1038,486444288650321940),(1050,1153060607324987597),(1051,1031448572636463213),(1063,67),(1064,69218973049151613246545970),(1066,486444289657053225),(1068,454900949786730537),(1069,2150098844208105591415719610859524),(1070,2150098844208105591415721020260358),(1072,8412530547011919970441),(1073,1117012568181407864),(1075,887309742778802308),(1077,1116972980930379896),(1078,138554371571901),(1079,1116993323036344440),(1081,486444289120182308),(1104,572019281996005414),(1124,51683154124870),(1135,463922444504809545),(1136,436896998114320454),(1137,463924093772251215),(1138,69827377741886),(1139,69825297276990),(1140,1148541614803321040),(1141,9408812373322977894598),(1142,463922444504735766),(1143,2435096330065307287556),(1144,1416241616446957777358985134688689933623803908),(1145,1071984270166614182),(1146,572025879736934462),(1147,1153061708313116883),(1148,1013432525396541492),(1149,51682885394454),(1150,9445872506202152960148),(1151,34088551882774),(1152,1153061709319864540),(1153,7969804170247281492020),(1154,2089175),(1155,10134519894),(1156,141303955292256),(1157,60480052568134),(1158,14563606600),(1159,140204712886460),(1160,120960776290485),(1161,141295700902008),(1162,12950091770787864870978),(1163,140198068535438),(1164,119308286689320),(1165,140204712886453),(1166,1148541614937571544),(1167,140202833838296),(1168,14563409992),(1169,140200014823574),(1170,140200014921878),(1171,968378385771675798),(1172,1107989974488637606),(1173,572017632124526614),(1174,572017632124526662),(1175,1153061709319864508),(1176,2435213424755130548228),(1177,9999646748),(1178,135802303979668),(1179,3173137230899041058820),(1180,1053944579265732770),(1181,1139548159443697773),(1182,626473224678613065226743316512),(1183,136905774579798),(1184,92368976379944),(1185,9999810612),(1186,136349442048052),(1187,139647976980532),(1188,10000138292),(1189,262470492037476332793191841836),(1190,1153060604975915181),(1191,140754200232119),(1192,12617949331),(1193,120960776331412),(1194,1148522370866495638),(1195,855784545856962695),(1196,12282306695),(1197,55531914371117),(1198,55529901023268),(1199,633901773306272447823716139170),(1200,140754200363233),(1201,140754468380834),(1202,572010484829126688),(1203,8781695141206178586793),(1204,127554691555464),(1205,1153060607592603709),(1206,1013428677844189334),(1207,69825498669118),(1208,116010759012502),(1209,17114800344),(1210,1153045214161248337),(1211,1153061707440652496),(1212,572019281996005438),(1213,1153045214363582619),(1214,14429905059),(1215,1143997327339405366),(1216,563017030140600349),(1217,74961813094420552090353724),(1218,32989040254996),(1219,121504424476732),(1220,1108007568621101239),(1221,69827377725500),(1222,137997098647612),(1223,454896551270432809),(1224,9371954918370892693659),(1225,76775054650753708889129102),(1226,562979093835186205),(1227,68725651243059),(1228,572010484829143110),(1229,508960090515644448),(1230,2271904730338006202848682145497134),(1231,121502545199184),(1232,108307264643142),(1233,118761350266973),(1234,34088551882790),(1235,9445881522749001547998),(1236,262470492037476336092465086468),(1237,76170960756909156876255428),(1238,125906632220841),(1239,454892702644117542),(1240,115461875466333),(1241,9408947493956987838614),(1242,91812912316438),(1243,76170960756909156876255365),(1244,563012082606932016),(1245,32989040255012),(1246,11990861078954968186946),(1247,563012082606768164),(1248,103912238432364),(1249,15053092659383337893938),(1250,9408947487359716966578),(1251,74357571806784438798565524),(1252,9224412492627606724791),(1253,4686022496006487916625),(1254,138001528119390),(1255,631420149206578397316054794390),(1256,5132058759699407531524040141357188),(1257,140750240481341),(1258,1026920778988101686),(1259,508960090381426720),(1260,1148555905367113890),(1261,508960089106333704),(1262,30240126844950),(1263,508960090515308561),(1264,140754200363239),(1265,563017029805252677),(1266,8560329705973257527462),(1267,103366375415972),(1268,8634116660276118233255),(1269,130306959974522),(1270,1044961022799282245),(1271,508960089106333764),(1272,463901001477644326),(1273,67627213692996),(1274,1053946228801650850),(1275,99517749108884),(1276,79172421296209),(1277,9335097462319832473764),(1278,69825297104947),(1279,12751183921),(1281,9408965512754617868478),(1282,9445881522749001547966),(1283,118761349423125),(1284,391851654179504150),(1285,1044961022799282309),(1286,47833453846550),(1287,16712007895),(1288,123155436830816),(1289,1148555359906676919),(1290,454892702174330888),(1291,563000534983155732),(1292,83016819294246),(1293,562979093835128852),(1294,572010485164728400),(1295,572025878662783005),(1296,508950742586228783),(1297,1107989974219931699),(1298,1031445275443626117),(1299,9371909852130196578344),(1300,1126035161940942995),(1301,810716658913746996),(1302,1148553159809392751),(1303,16712122600),(1304,75264709141079201391853767),(1305,508946892819054609),(1306,75321915809862),(1307,563017031214735452),(1308,563017031214342189),(1309,10067542025),(1311,113260906021007),(1312,67626274054214),(1313,999918976795885710),(1314,4612194978517903548445),(1315,572024230469419055),(1316,1153058409308528856),(1317,1044961022799618212),(1318,120960775135253),(1319,118761685811348),(1320,136901949841586),(1321,59380406312996),(1322,8560329705973257527465),(1323,140754200477921),(1324,60480052420678),(1325,495452589698629654),(1326,9445786912517847793809),(1327,9445881512299748147345),(1328,454892702778163205),(1329,572024230469492830),(1330,16712122593),(1331,1121523316177813670),(1332,6510223377),(1333,1153052908998426768),(1334,77077655090074037624520852),(1336,103915996954748),(1337,140754200305847),(1338,1153061709118619873),(1339,463922444504735782),(1340,4058770141607484596265),(1341,1026924081684324520),(1342,99515734925349),(1343,139654017376430),(1344,314470321470415540720478142508),(1345,56630419439654),(1346,463901001544704022),(1347,495452588557656105),(1348,4685981958109665878057),(1349,3800452665382795665449),(1350,136904768684215),(1351,118759403962501),(1352,16712007863),(1353,12148162724),(1354,69827377872990),(1355,1319612968828518444),(1356,20771439051508284711458845205685714988),(1357,563017031214735420),(1358,9076870067985174544455),(1359,3800484190580187258921),(1360,14496743557),(1361,972892978166177925),(1362,16577659013),(1363,118760410349661),(1364,990910675210543237),(1365,136904701681880),(1366,12617949362),(1367,508946894630821896),(1368,508946894631018513),(1369,1153056756819443887),(1370,1153050159615328401),(1371,1153050160085090449),(1372,127005875388591),(1373,15100706951),(1374,1153058408301502632),(1375,1153061709319749815),(1376,140200014921894),(1377,123709958054071),(1378,8117513229724589768740),(1379,15100862599),(1380,15100723348),(1381,9076843046387410083975),(1382,118761350267061),(1383,572025879736934494),(1384,108307264643080),(1385,124806717800596),(1386,14430011573),(1387,9445800442560801079501),(1388,8302021240249378193558),(1389,69827377856604),(1390,360328106927792145),(1391,1143993478645424169),(1392,4058747614811375722537),(1393,999903582626168977),(1394,1108016912255041711),(1395,14462706763836066160646),(1396,4685981958109867147281),(1397,1040435979809603759),(1398,100616455241791),(1399,100615380787239),(1400,572019282331623472),(1401,9408965512753543889007),(1402,122058073038998),(1403,140749770711190),(1404,508966136420106257),(1405,56631627399206),(1406,463926292795432998),(1407,626464157735029014699749015631),(1408,140200014946454),(1409,1134986279256465449),(1410,1153050159279866018),(1411,8191336255710456594574),(1412,4685981954812607651913),(1413,1482915),(1414,1139534415280095380),(1415,1139539361270186146),(1416,9408893443614701092999),(1417,12282282134),(1418,14497013908),(1419,77380587633865579531305157),(1420,69827377872958),(1421,17114259634),(1422,17114259637),(1423,1130533264211607716),(1424,633902378211967181993612247202),(1425,9445872513899875238061),(1426,9445872513899271258316),(1427,9445872501804441993364),(1428,574473093641759578005508784260),(1429,118759403888787),(1430,77077654900915705845399702),(1431,92368977051688),(1432,1035926876180766772),(1433,119989355976491107170304004),(1434,1035926878865449012),(1435,76170776262411082653565061),(1436,100617462030469),(1437,1010191112170186332089059213378),(1438,633901773896644841369205670098),(1439,824251100920053800),(1440,6752319061932744146996),(1441,824257697989820468),(1442,120960373129285),(1443,4612194980714644938793),(1444,103366241173637),(1445,77380587561805233492656290),(1446,563009333827960868),(1447,508960089106317320),(1448,130307430383781),(1449,130307430523045),(1450,9445872512250003554485),(1451,17181909207),(1452,2150190453584585897409895756611588),(1453,9445881522749001416894),(1454,77380587534779238151790760),(1455,1053944579265675409),(1456,4685981958111746252841),(1457,123314603042287727034376258),(1458,4685896383670841393178),(1459,508967237811044429),(1460,33539064520742),(1461,7584178224),(1462,1044962122512236653),(1463,1116994974048518160),(1464,34088551628819),(1465,135252212596886),(1466,572010485097168925),(1467,17114833111),(1468,12818825270),(1469,77380587633862830215102636),(1470,45633893752854),(1471,75319768064036),(1472,936862533758886028),(1473,614085361878975596496977690744),(1475,1026918033095172228),(1476,108309143920676),(1477,125358017388709),(1478,130307430326437),(1479,463924642386993193),(1480,140754603065566),(1481,9445872513899875115196),(1482,77380661434360918045065336),(1483,990910679371653253),(1484,9335169515515287289976),(1485,572019281996062790),(1486,69822679752751),(1487,247725470047715335),(1488,1144034165945630846),(1489,1148557009710989502),(1490,130299712094288),(1491,140754602655920),(1492,7584178256),(1493,17114800343),(1494,572019282331623504),(1495,16912310332),(1496,572025879736918076),(1498,4649056922774018572332),(1499,8389484636),(1500,549493036112371767),(1501,972895730905170070),(1502,68725651243067),(1503,68725651234845),(1504,963839046244343894),(1505,508963389318750249),(1506,69827176046639),(1507,140204713017532),(1508,307042983687519092713074475052),(1509,486444287844851717),(1510,2804229396311583113222),(1511,103366375415956),(1512,128106796458149),(1513,7181475876),(1514,30239858483222),(1515,247725470584791078),(1516,1108007568553951430),(1517,68725651152941),(1518,51682885550131),(1519,56631425687559),(1520,56631627227183),(1521,59380540940324),(1522,463924644064911433),(1523,463924644199129120),(1524,77078245480481981489201327),(1525,139100503318676),(1526,454917440850272261),(1527,1459210814321369092),(1528,59380540940356),(1529,980480551227314684194674253890),(1530,55531578957860),(1531,968378385771675814),(1532,8523702366),(1533,69825297104955),(1534,141295700902000),(1535,56631627014151),(1536,463918595744276548),(1537,572024229194244175),(1538,495452590436966473),(1539,563017030409003053),(1540,118210252169382),(1541,563009333827764284),(1542,436892599463755784),(1543,108312969494662),(1544,495452590638293065),(1545,184668476852469765),(1546,1026940575633997924),(1548,122604070346814),(1549,105011884277854),(1550,972895723387936791),(1551,14610325770565971460142),(1552,69826370846779),(1553,5719867316400044381368080398434316),(1554,53332421533776),(1555,2271899778577775274351287710793772),(1556,15053047628335000698926),(1557,8154032899861215109193),(1558,68725651497020),(1559,981902380337037398),(1560,9408947493957323702462),(1561,563017029805285453),(1562,1026939476390346884),(1563,66496380738436621734060102),(1566,7969939277133034078216),(1567,563003286043754525),(1568,70730573144656898392965268),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1571,436900846203641888),(1572,136903963369620),(1573,906210194089666827543604756526),(1574,77078245480477032680317118),(1575,12617949347),(1576,138000857333908),(1577,121504558719084),(1578,4501446951832817950743),(1579,122060287959238),(1580,99515802632220),(1581,119860593524848),(1582,486444291670548557),(1583,68726725247067),(1584,609136625549358428175966994566),(1585,972892981387763859),(1586,100616454529047),(1587,81917643235378),(1588,4685981960860659916841),(1589,936845491261546636),(1590,906210194015744717419274641447),(1591,756673463385301032),(1592,819723858168487990),(1593,563005485335814217),(1594,463901001544548359),(1595,56631426162767),(1596,1148538315999994054),(1597,68725651431484),(1598,1044935730206638215),(1599,9408961004756541432034),(1600,1652879341253935148),(1601,104465885880343),(1602,139104932864183),(1603,14496743571),(1604,563012083211083824),(1605,92369111253032),(1606,9076798003793396162695),(1607,1139534415279980692),(1608,633901773896644844117984641221),(1609,14497054901),(1610,118759403626629),(1611,126457663250569),(1612,9076770962401871954055),(1613,9076798002144061571255),(1614,1148557008905363618),(1615,1148557009711120574),(1616,118759403692165),(1617,139104933036248),(1619,508966138030718993),(1620,74357424381469331744276614),(1621,972869888422060072),(1622,14496628871),(1623,14496702599),(1624,508963389319012425),(1625,1076457629264707728),(1626,1049447026616762533),(1627,14496727175),(1628,1144032512986611838),(1629,8412530547011919970436),(1630,9113515823514512384134),(1631,9335178522162772713645),(1632,172882219891445379294602827415091591757868),(1633,508946893221715985),(1634,55313042283370591749333065),(1635,572025879736918108),(1636,75319298277412),(1637,82473305383045),(1638,1121526065091354820),(1639,55012323650655255618715782),(1640,9187519006128649724039),(1641,508966138030923824),(1642,97314363261036),(1643,136905171460325),(1644,140754200355045),(1645,16980582615),(1646,572024230469419087),(1647,140753394712749),(1648,120960776331460),(1649,311992929976338370547801489474),(1650,8633932013791847137425),(1651,463918595878494230),(1652,508962288800735305),(1653,1121531562649387177),(1654,81917643251765),(1655,47832447107091),(1656,136904298971356),(1657,120960776290437),(1658,463904850171043881),(1659,8117513251720191443078),(1660,17181909238),(1661,9187514498681939878094),(1662,1153061707238989974),(1663,123709823795381),(1664,16980041909),(1665,62127776063527),(1666,14765711541),(1667,123709958095056),(1668,1031427680908943508),(1669,69825498636355),(1671,1013431976714764369),(1672,9076798003793396162710),(1673,9445881522745243041965),(1674,9445881514501254799550),(1675,118757323243653),(1676,77379554490087314904563862),(1677,122060287959223),(1678,8523368657784919343254),(1679,55529833930793),(1680,1031445275040972933),(1681,119989097627488584571437060),(1682,1153061708312993982),(1683,13503584176538181550119),(1684,9076770979996205965462),(1685,136904298381460),(1686,92918800089233),(1687,131398552535110),(1688,16510623959),(1689,16712007905),(1690,1013428677173084308),(1691,1108007568621101254),(1692,91816133935174),(1693,130307430326444),(1694,136904097587335),(1695,4612240016713468903485),(1696,628947897455209185317934907527),(1697,118761685688467),(1698,90713736257586),(1699,71637304344289428509073540),(1700,6308945987),(1701,572019281391935567),(1702,9482765983352844886164),(1703,1053945678710276258),(1704,1026920232789540996),(1705,1139534415682830552),(1706,15100706952),(1707,562980193548083220),(1708,18777597050402363529304283675741339692),(1709,1044962122512498852),(1710,563009333559263261),(1711,76170591758970140002713796),(1712,1153061706366836926),(1713,1108001519562055830),(1714,1139534415280095428),(1715,140204713017569),(1716,1040432131183288470),(1717,118760477474949),(1718,810740302977540228),(1719,423386197419933718),(1720,139654017433777),(1721,11342610567),(1722,1040435979809603750),(1723,9408911461862038323398),(1724,17181909175),(1725,436899746758762513),(1726,2576128490155799620174094440783916),(1727,71335183677961894102401192),(1728,88859848212345678522023942),(1729,1040457421293019305),(1730,4612235519709502054470),(1731,486445391383273513),(1732,170161456337575601869779096912309474443270),(1733,12752183462),(1734,4612194981816908029993),(1735,1148544910854865065),(1736,118761350267027),(1737,1139547607070425236),(1738,563017029805056045),(1739,8449626711987856973988),(1740,1121522215793647785),(1741,16040902799),(1742,1153059509826412719),(1743,391858251249369095),(1745,563012082607079460),(1746,20771479616327491572077834781940203566),(1747,563003284634443793),(1748,69827377856572),(1750,136903292125365),(1751,9076770979996205891767),(1752,15100608645),(1753,8264965586775809491040),(1754,12282405028),(1755,2515298598550835422096582739853378),(1756,563012082607030308),(1757,972895729294164103),(1758,631424986976139899957829845014),(1760,116010624778388),(1761,633901773896604307323358773420),(1762,17181409343),(1763,4686036006804967399511),(1764,572025879535558743),(1765,17181909224),(1767,140750240579633),(1768,140750105337905),(1769,84326745359715936150102082),(1770,490936345016475718),(1771,2292182188181463838263381710028846),(1772,508960090515283985),(1773,999917878961578119),(1774,262470492332655769768214151186),(1775,12752224305),(1776,671105070465261620),(1777,18777495625973433720823837405930176548),(1778,9150233644883486449693),(1779,69826371084375),(1780,2576128491667288936085707345477676),(1781,8634089656273022886021),(1782,9445872513898734256301),(1783,124809335308436),(1784,53332622811168),(1785,14563606614),(1786,1121523865060425782),(1787,252559716987521837668862312452),(1788,262463237744553761983627837444),(1789,74357719601440899416244374),(1790,9076870067985376010409),(1791,8412679160296561352741),(1792,1134986279256858705),(1793,2028404386586195586886435954900998),(1794,1153058409374793782),(1795,508967237542551600),(1796,118758598426759),(1797,136905774579814),(1798,1008926177124515936),(1799,262470492037476332790507159556),(1800,495452587550883862),(1801,572013781216305199),(1802,454892702778335252),(1804,1044931881915957381),(1805,1153060608667254963),(1806,1153045214430683344),(1807,118211661512887),(1808,262472305979671133941301526556),(1809,549710667369995814319500083332),(1810,9371756706103030153236),(1811,572024230469533775),(1812,572004986935435337),(1813,8560329705974398263431),(1814,119687567288493311217205314),(1815,125906229543045),(1816,5172633493308538258687149508755618),(1817,454892702644117512),(1818,16980582646),(1820,1071983720276615337),(1821,572025878663061566),(1827,4685981958111746515017),(1828,4686036006804967432240),(1829,2150187984958800258232302042628102),(1831,8707903660214080315556),(1832,1108003718115508390),(1834,14497013907),(1835,14496718984),(1837,121504424476780),(1838,328789163828871185),(1841,463901001746030614),(1844,118757323317383),(1845,495452590168531017),(1846,126457663250575),(1847,1062975421309026341),(1848,103907406004244),(1849,563003286044237904),(1850,32989308690468),(1851,572024229798355023),(1852,572013783632502857),(1853,283753167957860360),(1854,17613609726801645310645872814238875652),(1856,68726725271643),(1857,68726724976693),(1858,20771378196846996932004104412875571244),(1859,119688342123810798424244268),(1860,62129789599789),(1861,119989097659022580941733892),(1862,454907547997511750),(1863,262474118076930293647676858374),(1866,563017031214809165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd522b3c5670c1d 0x25e23bec3110d8a 0x16123c9c8a115de 0x27341a747b7838e) (w 0x306c16947eb8d0a 0x86a407c6110c9a 0xb54191832902ce 0x304a191c05f05a6)) (q (w 0xa40ef43298046 0x1f4033482b8046 0x168c3074067812e 0xfec2fc48458b4a) (w 0x19541d8485f87e6 0x21fe34d869907f6 0x207415782290b85 0xcac1a745c382ea))) (q (q (w 0xa2c0b788f09123 0xb7434c48ad82ea 0x9342fe48b98cae 0x56a2fec26b03ba) (w 0xdfc1c288c58e82 0x23460ad860e919b 0x23c6319832d1409 0x2736137826b0e29)) (q (w 0x6d2500c2f91ce9 0xdfc1c283b10e1e 0x19fe33f8560947b 0x22a4411891b114d) (w 0x2bbe303867294df 0x2e164198beb1099 0x23725d9ca710575 0x105c3594b85970a)))) (q (q (q (w 0x12c2ce4c1382aa 0x13c02381da8b3b 0x18022cec59d08f2 0xe46b64c1787a2) (w 0x305c1d84c1b8ac2 0xcb45d14c1796c6 0xa943074c398c66 0x30ee36288a8854b)) (q (w 0x32960b4816705a1 0x77261dc6b91875 0xbf41574d0d80d2 0x3a40624d6d82de) (w 0x36ae07484789b43 0x6a467a86930ae9 0x6a434889c29b7f 0x1ab24e1c2c9058e))) (q (q (w 0xe926e6c633065a 0x234270bc38700de 0x32f2346c68d0ba6 0x2afc40c48d180ba) (w 0x32f641986b91066 0x76a5b8c0e916e1 0x33bc36c802d004e 0x17c536834e9c6f)) (q (w 0x38f62e4819894db 0x86a193c05f064d 0x17c192421b80be 0x26de02f89b6864b) (w 0x271a3c3c05f0f0d 0x17c4d549c780be 0x27d602f89f49357 0x2ada19bc05f066d))))) (q (q (q (q (w 0x17c5824ab780be 0x2c3e02f8b0e960b 0x2972590c05f1641 0x17c5964a5d80be) (w 0x4e02f8012965b 0x297a5a5c05f1695 0x17c4af4a5f80be 0x2d7e02f8b5e92bf)) (q (w 0x7200cc05f0031 0x17c588401d80be 0x310602f8c409623 0x327255ac05f1569) (w 0x17c6724c9d80be 0x1f4e02f87d299cb 0x24e2174c05f05d1 0x17c6f5493980be))) (q (q (w 0x353e02f8d4e9bd7 0x27a2718c05f1c61 0x17c4e749e980be 0x20cc2d4882680bf) (w 0x273e5db88ca8b53 0x213471fc0f9022d 0x213c05d89309c83 0x179413586009c87)) (q (w 0x3c43b34e458bf2 0x2ee63298bb89c9b 0x552729c0130fa1 0xcac16782d311a2) (w 0x20f2468c29501f2 0x2b043bb4e59979e 0x2d3453e86789cbf 0xc1636a830494fb)))) (q (q (q (w 0x2d2a730cd7d19c5 0x20c2732c311189e 0x743bb4cbd997a 0x643bc4e678026) (w 0x228a73ac013003a 0x16c453e4e7f8d7e 0x3a461458d9e94fb 0xc12749c30f064d)) (q (w 0x647294e978ca6 0x9fc1934e53803a 0xe9a74cc34f06aa 0x9b40ac406d80da) (w 0x3a7602383a69d37 0x4400b81671cbd 0x17a72fc01b02d2 0x3a6c38a405f867e))) (q (q (w 0xc2c49c4e9b8df6 0x3a662008e991d3f 0x1d6a750c6b90f8e 0x3a62751c013003a) (w 0x5c00f4e998d72 0x3a9674c801b0022 0x3a9e6a7818903f1 0x257c4d686611b85)) (q (w 0x1df413c894d1272 0xbbc0aa477d8622 0x3602051c0f70146 0x181c15442ef97be) (w 0x356e2c68d5a929b 0x11e26c0c94d0ced 0x366c0aa4dc3870e 0x18bc19c86af1d53)))))) (q (q (q (q (q (w 0x2fa2590cb210436 0x1aba5f4c62f0682 0x3ab62fc8eab8ba2 0x370a590ccfd1641) (w 0x16c42a74dc381d6 0x3ac607389249d5f 0x255a759c09b0161 0x397c64e495781fa)) (q (w 0x3ad65f0894a993b 0x3ade3e58e991095 0x3ae640a8c390ff9 0xcd619d83350435) (w 0x7a19dcd831181 0x3aee009801d0032 0x3a8a75ec29d1ad1 0x647334ea38032))) (q (q (w 0x79c0f0855e9ccf 0x2dc412481b283c3 0x6fc6ba41e799de 0x1df6362877c9d7f) (w 0xd3c1aa827f0649 0xc2c49c8b049d83 0x1b14761cec10626 0x1df6627877c9d8b)) (q (w 0xe92627c5db0d2d 0x3b1e1c38479008e 0x3b260e0858d03e9 0x18dc6c18a7f1bf9) (w 0x3b2e11382a89bfb 0x2c4a766c5db0bf5 0xf2c1d14ecf82ce 0x97612e85848797)))) (q (q (q (w 0x27b41d24ed18b1e 0x8c0158b4e93db 0x94411483049da7 0x2bce2708af29dab) (w 0x29fa76bcd9b02a5 0x163c4798a5504c6 0x18b416a8621059e 0x3b6e2c789e09db3)) (q (w 0x21aa4fdc18913f5 0x218a76ec0f101ee 0x218a76fc4390876 0xf341d14ee18a1a) (w 0x3b9607887769dc7 0x28da656c07f1959 0x138446f49f393e6 0x3ba603f876c9dcf))) (q (q (w 0x3bae041807f0ecd 0x173a776c0f10eb9 0x38b2777c55d07ca 0x2b5c3404ef18da2) (w 0x2f147664ad7964a 0x33ae3148cea9de7 0x15c277ac21f0bf5 0x369277bc5d7035a)) (q (w 0x3c43e84da58b6e 0x3bee11983549df3 0x2e923e0c3330f81 0x17b43594ba58ba2) (w 0x3b8628a8ee09dfb 0x1a0c1a785c90649 0x3c0607887729dff 0x160a726c0f71c99))))) (q (q (q (q (w 0x9a43004f038ba2 0x5546cd86b29e0b 0x38e435282ce9e0f 0xe1c7074f09837e) (w 0x3b460df8ed09e17 0x1db2772c0f71dc9 0x23ca786c0f701e2 0x6fc6b482cf0d4a)) (q (w 0x732787c58f11e7 0x7360fc81f504aa 0x9562e9838514b5 0x2ed2788c5910c91) (w 0x1702789c2c90492 0x13a446f47618ec2 0x24e41a389289e2b 0xefe1df8522868f))) (q (q (w 0x25ec53a862f1dad 0xf746b088630cc6 0x141c35785330a6e 0x18b476849298666) (w 0x3cc07e87a892f7 0x3b4617f8bb494eb 0xe2e1c583891c1d 0x60276bc37d1e05)) (q (w 0x13a44524a97952e 0x3c0e33489130d8a 0x269a78bc3990b11 0x2afc46d4f198bce) (w 0x1c9278dc4e109d2 0x29fc66b4f1d844a 0x3c7e252853699af 0x3c8628685151ccd)))) (q (q (q (w 0x22b2791c16d0abd 0x36fc23a48ad82e6 0x95e12b895e9b7f 0x3c9623b80e70f25) (w 0xc9a793c43115b9 0x3cae3568f298e92 0x2c3c19385e90d55 0x197418987b30f3e)) (q (w 0x3cbe03b89da9e5b 0x1974355841316b5 0x19845bd895e96b7 0xd445af827d0506) (w 0x77c38589cc8507 0xc4c3c34b7b8786 0x3cce6b6885c9e63 0x25ae157896b1039))) (q (q (w 0x157a79ac2610bdd 0x7da71ec55b1c7a 0x1a3a4b4c9691272 0x17a42c0468f8bd2) (w 0x24e44f481f29e6f 0x15044d6818d13f6 0x3cee07c8af69e73 0x2c3c18983270d1d)) (q (w 0x4c00c87a88d1f 0xcac6524f3d803a 0x3cfe1208f32994b 0x3cda68cc5051a31) (w 0x27a6317821b13d2 0x15726fdc6371bf5 0x68476b4f378466 0x17be2f78a049daf))))))) (q (q (q (q (q (q (w 0x47a502c3350f0d 0x145462d4f4181f2 0x3cf27a1cabf0a1a 0x35fa7a2c50d0a2a) (w 0xaa27a3c6810c32 0x1447214f49915a 0x3d36146894a9e97 0x17ba7a7c3df1649)) (q (w 0x3d3c34045ef96b6 0x35662ea8d589e9f 0xcfc07c8ea91425 0x3aa60b782a89427) (w 0x3c5a7a8c06f03b9 0x28605280a104ca 0x346a01dc03b07cd 0xa547174265892e))) (q (q (w 0x346e07c8ee487cf 0x33ea718c6331c61 0x213c03d4cfb892a 0x24c6427893080f7) (w 0x32726d0c2931b41 0x1ae47964c9d857a 0x392e1ad8e4a9dcb 0x2332536c6bf14d9)) (q (w 0x54051435f86be 0x23362cf8da48147 0xe2a6d2c59f1bad 0x1afc494438b86b6) (w 0x375e2c68f389253 0x2826acc5a11ab1 0x117404840a184be 0x11760d689f08123)))) (q (q (q (w 0x79a407c61d101d 0xe1c51e4007800e 0x21fe1ad887e83cf 0x378a1acc359182d) (w 0x33cc1bd49f197a6 0x11841f2864b0aa6 0x1364340849f0c2a 0x154e3608a570c22)) (q (w 0x1df2360c4451b41 0x168c1af477d8622 0x28e1de80a286bf 0x21fa0f3c35b03cd) (w 0x2dac1ac435b97f2 0x109403a8e0e86b3 0x28f618c8cf490ff 0x305e32f84d315ad))) (q (q (w 0x3686308861d05b1 0x17ea6f1c06300bd 0x21fc1d24f178452 0x2e4c497487f8746) (w 0x3c663178f189727 0x1792573c71115cd 0x10bc3dc4f2d9902 0xc361868a7a9e73)) (q (w 0xd0628a83411df9 0x15042c585e718fd 0x29605281c894f7 0x1a6a0e4c5151ca5) (w 0x13a44cc819f1dae 0x134c27d85329333 0x184c31082d289a7 0x25fa77ec0f918ff))))) (q (q (q (q (w 0x27a24bfc2bd1672 0xcdc6ba86210536 0x98c6fe49e9837e 0x37f607b8ef89673) (w 0x23e24b5c17512d5 0x1240da4ef9906a 0x3d4e32f8680836b 0x3a8a7aac4390a61)) (q (w 0x27827abc4d509ba 0xcb45ad49e18d86 0x138427485a89eb3 0x3d6e2a988228b53) (w 0x11a27aec68f121d 0xde45058f5f807a 0xd4413e895e9ec3 0x1974591890092bf))) (q (q (w 0x1e9479f8b0e9647 0x2c243d54f3f85ea 0x5a40b382d49ec7 0x3d9e00485269ecb) (w 0x131c36c84e90762 0x21944618bfd0982 0x110c5b14f698f72 0xb621dfc523077e)) (q (w 0xaac19a81c30512 0x18dc17a8313161e 0x3db60e1821a9ed7 0x3dbe2d785f30b55) (w 0x16ac38f82510da9 0x16d445c830713fa 0x207415782ad0b5e 0x24c22d5c66902ea)))) (q (q (q (w 0x3d9450249fd8b3a 0x2740aa4f718c6e 0x55420380b49ee7 0xdd42b04f75813a) (w 0x87c3004f778b8e 0x1e9c79f421f844e 0xd5279fc8430f96 0x3b6212bc34f04ae)) (q (w 0x295276cc1bf1e1e 0x25ee2c7897b00c6 0x393a5ccc4d51731 0x18dc3f14e4f8a82) (w 0x10942fc47e3837e 0x3b6e3618eda9ef3 0x3dee2a0818f1415 0x29527becacb0fc5))) (q (q (w 0x38e27bfc36706c6 0x10941ec4b399672 0x2d927c0c5b306d6 0x3de25b2c4ed0886) (w 0x3e0e6f383b10b66 0x3e1617b82fd0e31 0x5fc530836f12b9 0x3e0e2ed8f8292bb)) (q (w 0xa3c0bd86d910b6 0x1d0a42dc2ab055e 0x11dc599844319d2 0x7f2674c4e90806) (w 0x13747904f878656 0x2de43178f5d1746 0xaaa790c7cb109a 0x18846ba4f89851a)))))) (q (q (q (q (q (w 0xdf42e883190b12 0x11dc23d892b11ce 0x2a7423a4f8b8c6e 0x2a7634d88e70ba2) (w 0x2d6a76bced71255 0x340c1294f8d8666 0xc741258b9d0bb6 0x4fc183871f0daa)) (q (w 0x22e42178b091336 0x239c4cc430789d2 0x14c23d471f89d2 0x16224ccc0eb0592) (w 0x17444964f8f8812 0x24b66c18e3906fa 0x21ca71cc4250bfd 0x741b0487382ea))) (q (q (w 0xdd47c8c3c50032 0xdac7854f9386f2 0x3dfa785c3a9074e 0xfec60f4f958206) (w 0x307e23d892b1666 0x3e1a7cbc063059d 0x1cbc1b94f87837e 0x3e6e4cd881e9f33)) (q (w 0x24ac23b825111cd 0x5bc0024c1f983e 0x3b641784f9d82ea 0x8c5a74ed98b1e) (w 0x1e9c1458f9c9f3f 0xa2c4da4f9d857a 0x135426e8e529f43 0x1b6219806c9f47)))) (q (q (q (w 0x13b47d2c44308ed 0x3d2e7a584749f4f 0x213c2768443183e 0x23be42788ee983f) (w 0x18042ff85bb1d0d 0x16ee3a189cd084a 0x23bc743c0290551 0x1c8622287209f53)) (q (w 0x37c42938b7517e5 0x390c222847697e7 0x4dc4c74fab91de 0x3ebe0d189a49f5b) (w 0x131c4a54fb1863a 0x3af60798ebc9f67 0x1b1457b8b0f04ad 0x3d9458787ea9f6b))) (q (q (w 0x354c36284e115ee 0x3dac12b4af78eda 0x2bdc00b84d90d8a 0x38406784a10c6e) (w 0x3d9607c84d901b6 0x326625086371931 0x18dc64c8d6b15ed 0x2c34227862309b2)) (q (w 0x3d9407c84a1191e 0x36c07087cc95ef 0x18dc14e8b729933 0x774139878c9ecb) (w 0x1f3408b80690102 0x6fc40381a11eca 0x228c58981c71932 0x110c59985ba9ecb))))) (q (q (q (q (w 0x3e47b24f6b88ee 0x1f1c7da4af795ee 0x3e457b882309b2 0x3d9636b8f8495ef) (w 0x1faa04cc0990161 0x1b146a982f509c2 0x3ed63bb876d130a 0xbd412bc6c504ad)) (q (w 0x3cfc12b4fb7930a 0x47c03f8fb70ffa 0x2bdc7da8045002e 0x36c06784a109b2) (w 0x3347c94f3f81c2 0x323c26c86c5164e 0x3cfc2508b0d089a 0x354c77c8538991f))) (q (q (w 0x128426c8ef98d8a 0x39c41a74c8f991e 0x1b146a9828b0296 0x36c07080f70eee) (w 0x52e25084d9019e 0x39c23b84e11aa5 0x1284586844109b2 0x3be46478af70296)) (q (w 0x37da0a5c4d90942 0x226c53086d91f06 0x2dc445689191d92 0x227c4278565134a) (w 0x24840b680450516 0x1a4c71c8d7c991f 0x3b2444d4e7189da 0x22b436b891914c2)))) (q (q (q (w 0x3e141348e710e42 0x323c18c831d0696 0x213c08a89210806 0xbd4022828b113e) (w 0x5b44c282f7044a 0x1c6a08ac0cf049e 0x2dc439089c30492 0x22b422280e919de)) (q (w 0x2614112828b0fe6 0x38244034c8f849e 0x3dc17b8115191e 0x32644c287af008a) (w 0x45644f884f019e 0x323c5cfc0eb173d 0x113c2334c8f8516 0x10cc1d487cd06d2))) (q (q (w 0x45c3c680690106 0x1b5c3464e099a5a 0xb1c5b881a708de 0xc6c5b48c211172) (w 0x93c3f98173191e 0x2d942dd4ec98516 0x34409981430da2 0x1ebc099c2f701a6)) (q (w 0x100c44f884f1d92 0x1a3277cc28b173e 0x3084163869908de 0x22b436b831b0cae) (w 0x39c2346c28b173e 0x2dc43908f3f83a2 0xa40b7868d19de 0x3e0e4c789850552)))))))) (q (q (q (q (q (q (q (w 0x213c70488071df2 0x3826201828b113e 0x1804134823f1a9d 0x10cc5578547011e) (w 0x1e3444d80690106 0x34b46ad81170cf6 0x3b240b689191d86 0x213c4c2824f05ea)) (q (w 0x23e49087dd113e 0xe9c026824b1ec9 0x1e3403484330156 0x227c4278d2d022e) (w 0x2e7c099404d8516 0x4dc0a0804d100e 0x34c145889f109e 0x80c785404d81a2))) (q (q (w 0x1a42198aaf0a8a 0x356c08b878d1136 0x5b444f884f1a5a 0x201c4c7868c8157) (w 0x34402682a90156 0x116c3d7808f01a6 0x227c4278e0909ba 0x248420181150516)) (q (w 0x198449d8af8809b 0x1f7414289390f1a 0x1a4c78b408f84d2 0xe1c6fb40ab9ce2) (w 0x5063908f6b08f6 0xc6417a8ddf0155 0x7c41a4808e8157 0x3cfa047c7dd1d86)))) (q (q (q (w 0xa14048420382de 0x24640f8827f011e 0x2ac154816d0406 0xc6c0d080210282) (w 0xb1c16487cd063a 0x13407380f10226 0x213c2b289210806 0x46a026c28b113e)) (q (w 0x23e451804d022a 0x213c20180ab0281 0xc6c18e82c9113e 0x21dc048c28b058e) (w 0x270c39040ab8042 0x5bc7ce871b088a 0xaa414f8807131e 0xc7418d80210156))) (q (q (w 0x39c07882c70f9a 0x227c2b2804d011e 0x13645181150516 0x23e04880e911dd) (w 0x6841be80670f19 0x8c19483a5155e 0x3b24099808f0056 0x3dc022889f109e)) (q (w 0x213c2018f830806 0x201c43b828b113e 0x20f408a804d1ae6 0x52c41188a91146) (w 0x263a026caf70aca 0x33c5a2406794a6 0x2464b58859011f 0x307c714859d1c1d))))) (q (q (q (q (w 0x1834147802b06d6 0x5d44c78859055e 0x293415740ab909e 0x30a208ac17510b2) (w 0x34c36b41338e36 0xdec6b2414181a2 0x80e5bf811e8297 0x4820a0c1411f09)) (q (w 0x8fe03480771242 0x3d622a2c28b131d 0x34c530467b8c66 0x1a3c7c68b949233) (w 0x2f3249dc7f10c5e 0x11824e1c2af051e 0x2402526c4d5089a 0x14547708b990b8e))) (q (q (w 0x2bde07c892294a7 0x2ed25bfc0db0ee5 0x3aac52d4c1f85fa 0x53420a85169853) (w 0x188c168451782a2 0x182423a4d738c2a 0x383e13489ae9c13 0x3a32047c08f10a9)) (q (w 0x18245624e718846 0x26440aa4ac58882 0x264604d8f75029a 0x5941088bb30f8d) (w 0xc442a18b549d1b 0x38440738b2096ab 0x86c4d688110352 0x22ec5aa88af0e92)))) (q (q (q (w 0x1abc31785d10bda 0x3d0c28a8b5b108e 0x246c26a84dd18b6 0x2d56199882d0fde) (w 0x5ac1e2844d0c49 0x10d43c74ef982d2 0xce419f82a09e2f 0x3cfe0d082668673)) (q (w 0x2af24dac9b50b09 0x2d443414abd8946 0x2d4615a82bb0c3a 0x5027a1c36910a9) (w 0xa2c7d8824f173e 0x3d963ee8ec29eb3 0x3dae26a84dd1c19 0xaca7bac3311a29))) (q (q (w 0xace0b281690622 0x52e26c8cf30295 0x21fa5d9c0e31765 0x33bc06785d5168a) (w 0x6a45cf8985150e 0x39aa5a2c3850516 0x30e447884e10ba2 0x227c42b8b45107a)) (q (w 0xbd43ee8f5d113a 0x11342538877121e 0x29bc48085c71c1a 0x201c45486691ed6) (w 0x39c28a8b2094df 0x6a43ee828b0592 0x39ae2e88d24968b 0x208c7c1c3111559)))))) (q (q (q (q (q (w 0x18bc44e8617168a 0x19ec41e880716b6 0x1f7479488a314de 0x3d94537c8a90e92) (w 0x3d9625088e8968b 0x3e3626c865d1e9e 0x3ed64088873115d 0x4c00e83651ac9)) (q (w 0x13e45888f93078a 0x171c26c84a11aa6 0xd842304b119ace 0x36c41a83c50032) (w 0x14e460b861b01c2 0x13642508ad7164e 0x26603e809895af 0x12840664b278782))) (q (q (w 0x359e2f68f74982f 0x16227bac4d9182d 0x3ede2f581c5072a 0x13647b28b111e9d) (w 0x174464f4fb98cba 0x119c5e686151822 0x261436e80cf01a2 0x119a7ddc53d0a92)) (q (w 0x305c56b4fbd8c2a 0x2641b04ad789b2 0x2c3c01d80db04fa 0x1a146f6846319e6) (w 0x218c32f844d149a 0x305c29c8835087e 0x2663f884d90942 0x52a6f6c2691a19)))) (q (q (q (w 0x13647a788350c36 0x197c58b8a4c8297 0x2c5e1e28364949b 0x2f8c1b5895b1791) (w 0x14f40ba87f7131e 0xe145418dbe9e9f 0xc6c38c4dbf8352 0x9345f285e29f7f)) (q (w 0x1b446088afd11be 0x2f4146802b179a 0xbd44c782af0c1a 0x152c1e885af178e) (w 0x14f40ba874b0fee 0x239a05ec68b1a3e 0x29dc47688df0586 0x108c20e83b08bc7))) (q (q (w 0x4e43a5cb650a46 0x1b643688bf3025e 0x213c4c282a90052 0x1fde14589990e42) (w 0x1cb6477872d1055 0x3ec47ac88b90e42 0xa2c5cf884f09d2 0x2f96026889c979b)) (q (w 0x183422185dd1e9d 0x239a608c8df1822 0x237c0d080e715da 0x2bb62748a7711da) (w 0xd4a68fc963103d 0x1d40174f4f865e 0x1b44017c17706de 0x13041bf83870e86))))) (q (q (q (q (w 0x30dc263813d0272 0x131c2944f598a46 0x19a7e1c4231f83 0x1a1448082f50b5e) (w 0xd82033c65d02ea 0x2f444e4fc581e2 0x1c8418d8f489f8f 0x290a7a4c28b173e)) (q (w 0x2fec4564a43880e 0x1c847a482a9173e 0xc25fdcbf90516 0x26f27a4c0b30472) (w 0x14942938bef0982 0x5fc75c84e11336 0x2f8c7dd8be70a92 0x3d743d0880b0a7a))) (q (q (w 0x204440b87fb064e 0x1ffc40487c3101a 0xf1c2d782f50cd2 0x2f9e11d85cd07ca) (w 0x261464f80cf1f79 0x19c478883f064e 0x17e4217887880cf 0x1f8445a80670ba2)) (q (w 0x16bc17a8fb510e6 0x19e11d85cd07ca 0x23c440c8a9f103d 0x20cc3e38f5d104e) (w 0x174453c85fa9f77 0x20cc7ae88271f76 0x19c41688250f8e 0x31aa5f3c5af17ce)))) (q (q (q (w 0x3d763c08c6b96be 0xc2c58787a102ae 0x31ac3c14fbb8f86 0x2c3c3d1815718d7) (w 0x19c7dec7c70616 0xfb41ef8be71f76 0x2c3a033c23b0b9a 0x20444ef830b1eba)) (q (w 0x21e25f3c4e90f86 0xbd47da88731336 0x6d40ec4f5d89d2 0x31ac58741b583be) (w 0x20b43e389df0616 0xf7c2d78be71eba 0x13a411d85cd07da 0x3cec5874be780ce))) (q (q (w 0x2fec3f0883f18d7 0x342c27482f510e6 0x19c5f38fbb1f7a 0x8ec2e683df07da) (w 0x24441940678b5e 0xe621f6c8b5102e 0x166c2c0857f038a 0x298c587880b038b)) (q (w 0x2f9e23587c31022 0x3d7404885f3115d 0x3d76274852705ea 0x2c3a7dacf9b1059) (w 0x24441f87e11566 0x2c3a048c2f517f6 0x2443e38b35038a 0x342c34a85d117ce))))))) (q (q (q (q (q (q (w 0x186c32683ed09d2 0x1a0470d86110c32 0x18ec23580671202 0xc2033c31105ea) (w 0x2ace5af81c5813e 0x149c5f3c7810836 0x386e3e183b313be 0xc4202859b0afd)) (q (w 0x1e047ddcb5f013e 0x202c3d08e1b02ae 0x20445318313161e 0x386e27483b30f86) (w 0xc4c5878ab30f05 0x20b43e3841b086a 0x174470d8f5d0a4e 0x186c1f684e90d2a))) (q (q (w 0x1934330865d05ea 0xecc59286110c32 0x3eec3c14f5d8c76 0xc4c58787a302ae) (w 0x3d7404887c7166a 0x342c34a85d11c36 0xbd431d83ed09d2 0x187430d86190c22)) (q (w 0x2c9432e86610c9a 0x19e03383110766 0x24619885ed1a49 0x1494291815717cd) (w 0xc4c5878091144e 0x1f0c7ab87a10616 0xcc626e84bd08d6 0x2e8405e868f1ce9)))) (q (q (q (w 0x2f660a83c51ca6 0x2c3c19385ed0d5d 0x15143e543ed8626 0x19ec1f687e10f8e) (w 0x9044f845ed85ea 0x263c587860b051a 0x21c441988d702ea 0x2f42f688b50ff2)) (q (w 0x13a427384e305ea 0x14542f6466189c2 0x23ec06989fc8bdb 0xabc306828b051e) (w 0x20cc3df8175131e 0xbd405e85ed116a 0x21cc30389ca817b 0x305462d8e53131e))) (q (q (w 0x23ec01589fc8bdb 0x263c157860d051e 0x272e5fd885902ea 0xc4c1858ab3161d) (w 0x10d43c187c713fb 0x3c5a559c41b105a 0x272c3f088af13fa 0x2f468585ed1566)) (q (w 0xbd433085230836 0x135426e83310622 0x2e9a033c067097a 0xfa405ec5cd0462) (w 0x1e82118c92f121e 0x257c3c089df02ae 0x1a6418c88110f86 0x289c40b86850c9a))))) (q (q (q (q (w 0x200a2f6c46b0462 0x17b4330c4bd1612 0x8c64088231102e 0x20ca047c08f12d5) (w 0x16bc30d808f16ba 0x243c3448685116a 0x17341998cde8bdb 0x10bc443496b925e)) (q (w 0x2fbc0688f3893bf 0xec42ce87330db2 0x2f2c1e486091c5a 0x207442a8bd30a96) (w 0x2ace27184e702ea 0x10d455bcab70f35 0x2c964b587f911ae 0x2de41458fad0fe5))) (q (q (w 0x20cc0ab879b0506 0x25ac45a87f90f7e 0x137425e8b250a52 0x2eca141c2310bda) (w 0x24bc2e682370412 0x17b4141866909ba 0x1fe45a545ed8462 0x14a2141c2830bda)) (q (w 0x207409b85251566 0x13a43f545ed90e6 0x17323f5c0670506 0x3304416496b99be) (w 0x152c2a481750792 0x10a46604ab391ce 0x173410e8ab3115e 0x193430186830b5e)))) (q (q (q (w 0x342c34c896f11ce 0x148c6e284e917f2 0x12f426e8e6509d2 0x19c14182310fd6) (w 0x8c64cd880280cf 0xaa40688ef51c05 0xa2c4c286dd0ba2 0x8c42708eb90d5e)) (q (w 0x202c19889010b5e 0x3ca434787a10ff6 0x1f0c40888170622 0xbd42a186690ffe) (w 0x6a453b88808507 0x33f22e6c8bb108e 0x173416484e101ce 0x22ec423828b0352))) (q (q (w 0xc44347882d1e76 0x17363f788d7161e 0x26145cf80d30db1 0x20e43f5c7210516) (w 0x174447887a716c6 0x149c17a85fb16d6 0x130448085af1336 0x21f45b148f18a4a)) (q (w 0x10023f5c84f0fd6 0x266c40f88f104d2 0x2e7c0b988ee91e3 0x1c8414589850552) (w 0x19ec3d287a305ea 0x1ed413d84a71d76 0x37c4292866911e2 0x171c6a485270842)))))) (q (q (q (q (q (w 0x266c44383111202 0x17e42e88b9084f7 0x2241028c2291e3 0x1b6437186f316c6) (w 0x3440b786cb0016 0x26141548b9f01a6 0x2e21a84290516 0x1abc6cd8b5f1e91)) (q (w 0x3c843e587850616 0x146c21a800b16f2 0x138c17a88f10836 0x138432e8dcd0f4e) (w 0x2a1c2398e10840b 0x3ca40d486af0ba2 0x8143e385a9197a 0x171c18884e10cd2))) (q (q (w 0xec2102c9010b5e 0x34436c88871f86 0xa2c4c28b9f01a6 0x21322d4c871119e) (w 0x2c3c41985a91e76 0xbd410287f90622 0x23ba102c4e309ce 0xa2c5cf81a919de)) (q (w 0x3b9431787b28b53 0x261419485a88dc7 0xc443d145a98352 0x1b8c2d487a48de7) (w 0x1bcc17a865d1b9a 0x9ec27082050f7e 0x9ee4a38b84840b 0x19c14182050b99)))) (q (q (q (w 0x16a62d486e2840b 0x14a417a884f0016 0x399a005c52509c6 0x1b8e61c87cb07da) (w 0xc443e383ed1ca5 0x1384371800b11e3 0x27f43cd400b8a4a 0x10d400587f91742)) (q (w 0x135426e85290836 0xa0c2e68205097a 0x10f47a4400b80ce 0xcc448085c70122) (w 0x55c3c08b5f0136 0x205c1858b0f0f42 0x24600580670f86 0x196467a87c50e31))) (q (q (w 0x110c25983bf0c06 0x148c21787eb075e 0x5bc4c2812f0272 0x1b3c39c86d90dae) (w 0xaa40b9884f0e42 0x16a2097c28b173e 0x28f4357420585ea 0x18042e882470bca)) (q (w 0x139c28f876f0bf2 0x34409786d709c2 0x5cc5cf8985109e 0x23ba097c28b0552) (w 0x4bc2d442838e42 0x4be48085af05ea 0x23ec42e805108e9 0x35b42d082470c1a))))) (q (q (q (q (w 0x4e42fc86010556 0x20e2198cd490a42 0xcc4291842f193a 0x3aea290c9010b5e) (w 0x1e946e6867b0a1a 0x143632e82f50a42 0x138428f8b791d59 0x4bc48085af0a1a)) (q (w 0x10f2097c9010b8e 0x2d7c04d80311ac2 0x1f1c3c18f29161e 0x171c591830b0622) (w 0x4bc37981571202 0x1e6c5af8b048063 0xc2c18987bf02ae 0x19fa018c0310ff2))) (q (q (w 0x4c7c9801d06ce 0x4be26e84d50032 0x10bc28a87d507d9 0x2740a9450d825e) (w 0x5c096877f0666 0x13841f6801b0022 0x5b4097850d0a46 0xa2c10282a902ae)) (q (w 0xc2c26a84bd05ea 0x14540098198825f 0x1b8c27085230a1a 0xc4c26e84d5097a) (w 0x4be1518067025e 0x4bc18881c911e1 0x290a097c4dd09aa 0x1e6c04d89fd065e)))) (q (q (q (w 0x2e841858b0f02ae 0x137409787f90f7e 0x2c033803109aa 0xd42005c0910b9a) (w 0xc635785d119aa 0x2e9c1348e6b0bf5 0x24bc48785af1eae 0x1f0c40888171e52)) (q (w 0xc619980308123 0xa2c45d80e71509 0x211c31785151642 0x316c794867b16b6) (w 0x10bc7a2412f8fde 0xc425e84e10a46 0x1a1449785c70b5e 0x24409780318cba))) (q (q (w 0x19c49785c70b92 0x2c32e868509aa 0x19c005803116aa 0x2b7c653879a8063) (w 0x1724192895f11ae 0x4be3fc86890b5e 0x4bc25e89df0a51 0x2b42048c09111ae)) (q (w 0x55c55b412f885e 0xc404887f90f7e 0x8c2005c0670016 0x1fdc401403189d2) (w 0x72613e8f4e8123 0x1e8401881570f02 0xc63e18811161e 0x8163f78c6b108d))))))))) (q (q (q (q (q (q (q (q (w 0x13a468582f517f6 0x143679d883887db 0x25e453182e5063d 0x342c5fd850c8a43) (w 0x143617a84e91336 0x266c28687d5161d 0x13a47da84e907da 0x7f21f6c3110062)) (q (w 0x181c66e41fd8386 0x13046b682ab0b8a 0x13a426381390662 0x2c2441c43319a16) (w 0x19a479d87a50662 0x8161028b0f05ea 0x1f2c286c0f91625 0x342c5fd820502ce))) (q (q (w 0x1e0a102c2f509d2 0x1f1c0ab8b0f0392 0xc42a182050de6 0x19c00583ed0622) (w 0x7263028f248063 0x816531860511bd 0x2f321f6ca690f29 0x342c5fd8ec9054e)) (q (w 0x211a2d4c4e917f2 0x35d22e6c82d1a02 0x22b45e64659838e 0x266439088b9191e) (w 0x19fe2748bfb0516 0x204446188650cd2 0x1b8c4b1882c8dc7 0x1b8e3f78891108e)))) (q (q (q (w 0x172430083251b9d 0x2c2425e86890b5e 0x1f2e3e18803085e 0x19343008dd10d31) (w 0x12f434486850b5e 0x1fae274842f1612 0x16a43f588911071 0x1f1a3e5c6690f96)) (q (w 0x1fac68f8169155a 0x6a445047cb8f96 0x19c3e586e28fd7 0x1dca005c0310016) (w 0x3f1c411403180fa 0x201c3ee83110d1e 0x1b8e071846680cf 0x29bc00580671135))) (q (q (w 0x2272033c00b1152 0x37a419a8a6315d6 0xa2c14685b5107a 0x21cc1e882890c0e) (w 0x227c42b8859131e 0x3d1a3e5c2410fba 0x159457885af0b32 0xe1443b485d8c76)) (q (w 0x2c12448c57510cb 0x227442e88f184d2 0x1f2c44d868b009a 0x1f7458783111046) (w 0x228c17a80670626 0x1b624afc00b100e 0x76406880d30356 0xec42e2816f1ada))))) (q (q (q (q (w 0x2bc46f385ff079a 0x227447889df8ba6 0x257c7b583f1009a 0x2c3c3d788230f96) (w 0x215c33483130622 0x228c40387dd113e 0x19c34582f50016 0xfa453780bc80cf)) (q (w 0x22a432e8685125e 0x208a3e5c00b00ce 0x16bc30d808f16ba 0x19c40386890d0a) (w 0x2f92047c00b1136 0xa34147802b16b2 0x263c42c82af0b6a 0xa8c44f885710e6))) (q (q (w 0x27c2478c175135e 0x174c29e81a51bce 0x26bc47882f717ca 0xa8c1f8868b10ae) (w 0x9a41aa48f182ea 0x2d42478c8f1125f 0x3dac478882301c6 0x201c44d808f09ba)) (q (w 0x2c3e580671146 0x21746e88696811f 0x1934026889d0ba6 0x228c34486850b92) (w 0x1f2c34580670016 0x1a2c005804c8d13 0x24bc4ef485d8f96 0x3dac1f8885d113a)))) (q (q (q (w 0x215c33482a30d12 0x2c4518807113e 0x19e2a187cb00ce 0x19c41187dd12c5) (w 0x2c3d7800b011e 0x38c07c89c68017 0x23e0718e5880cf 0x200a048c80d0121)) (q (w 0xa2c04882fd060e 0x11ac5138817101a 0x3c94238892a8d13 0x2c3a3e5c5d31736) (w 0x200a0fec34503fa 0x3e4511485d885e 0x4fc09c82ab0656 0x18dc42e85230a4e))) (q (q (w 0x1a243fe87cb1016 0x11ac51388171012 0x2c40886b90cd2 0x16bc5c446898a32) (w 0x188c0b6868708ce 0x250455682bb0c3a 0x1a2433087fb0622 0x204435c88171012)) (q (w 0x19863d085190016 0x4ba344c4291f81 0x3044055412f80d2 0x2fba055c4e90fee) (w 0x170c42c88f181a6 0x257e4cf8f58925f 0x181c1e68c031791 0x258e17e8e15103a)))))) (q (q (q (q (q (w 0x24ba267c753099d 0x119a055c84f0156 0x188c3a9c687171a 0xc4455682bb0c3a) (w 0x267e4168949125f 0x267c2e181430155 0x1d043a187630e66 0x230c4578bfd0012)) (q (w 0x130425e884f0cd2 0x216447882ae8013 0x2b2c05b40ab82ea 0x2d7c358887b19ee) (w 0x24d45b086210c46 0x20e4556830d0576 0x1e2440f8beb0622 0x18ec2cd89430faa))) (q (q (w 0x50c7b7881c8b87 0x1ccc2e180ab05ea 0x213c4438bf90e86 0x21e435c841b097a) (w 0x244cd8421086a 0x37c433085190016 0x2629385250982 0x4c42918b6512c5)) (q (w 0x2ae4e5813f026e 0x2d7c358841b1701 0xc3415d852318b6 0xc4425e84d509ba) (w 0x2ac4168949133e 0x1fbc4578bfd0f2a 0x198428c800b0cd2 0x2ae0048157109e)))) (q (q (q (w 0x50e09f8139055d 0x5d44c789c310b1 0x3b42598dd28ec7 0x181c306828f11f6) (w 0x4dc0988e150fe6 0x26bc0ef80490ec6 0x17b4214842f0bee 0x5d45e981430a46)) (q (w 0x1c844af4137909e 0x213c467827b128e 0xb4c14d8ce48967 0x1d8e31b832b03fa) (w 0x21663c188271032 0x2104310807d18c1 0x2ab449a81170f0a 0x39c42c83111a02))) (q (q (w 0xc390837d19d2 0x19a4746895f186e 0x55c42785190016 0x391c5fc8523097a) (w 0x1c8401786d891e3 0x1f4402280f710b2 0x38c07080db0f8e 0x391c20183b111e2)) (q (w 0x19a42cd84b317f2 0x131c0ab884f0c76 0x148c09c813d0982 0xbe28c800b0d72) (w 0x11634382371a9d 0xaec30e813d96be 0x207c1888aad061a 0x250c3348e8d0f12))))) (q (q (q (q (w 0x2ac09b8157005e 0x148c25e86610012 0x2d7c35880b2805f 0x3cf404e830d0576) (w 0x250c3ea8789103e 0x170c26a84dd0cfa 0x106c21786b9110e 0x14640058137005e)) (q (w 0x2ac00481570cc2 0x2761068ce4805f 0x2284455878703fa 0xcac07c82cf0342) (w 0x2ce35c88b50fc2 0x33942cd83190e3d 0x20944558311061a 0x2cc41f85a90fd6))) (q (q (w 0x1f843c786b9116a 0x240ab80ab005e 0x1464005863b0cd2 0x16d47a640098cc2) (w 0x2c3c439898f0482 0xbe0ba8bd305ea 0xb3c1a581a11c1d 0x2ae4268b7901f2)) (q (w 0x3440698b9f0da1 0x2aa059c7f30516 0x213c35c87f9005e 0x5d45e987430166) (w 0x2ff427184e7109e 0x112017c66909d2 0x14a449e84bd04d2 0x2ab415d842f0c3a)))) (q (q (q (w 0x251c4198311110e 0xbc27486b90ff2 0x19a42748bfd0d12 0xbc2d985ec808b) (w 0x19a42748bfd109e 0x146400580450a3a 0x2ae03e8116805f 0xb1c0c880e70eda)) (q (w 0xa646728319064a 0x2ab418682bb0512 0x20cc13d879b0622 0x19a435c87f9128e) (w 0x1140ab802f09d2 0x146400580090cc2 0xbc35c88b4805f 0x1464005800909d2))) (q (q (w 0x23bc03a8b7a8013 0x11dc2ce87ab0176 0x1ed42d580cf158a 0x12f47b1402f82ea) (w 0x7f44e588b9005e 0x16a43d287cb0f66 0x1ae43df884f0cd2 0x12f43a9402f8f3e)) (q (w 0x188c15d87ab1612 0x1e8c4998aad0c3a 0x1ee43df802f0de6 0x198428c800b0d72) (w 0x1ae43df402f8012 0xbc059c4e9008b 0x146400580090f62 0x352439082d68013))))))) (q (q (q (q (q (q (w 0xbc47d8998805f 0xbe3908d490db2 0x4de21484c70a45 0x233a16bc42115fd) (w 0x111423c44b397f2 0x25e412485208b3b 0x289c11845219142 0x2c408846b0d72)) (q (w 0x3a1c79942318a32 0x18342228f850da2 0x237c47681a5009e 0x319442345ab94ee) (w 0x6840d488e708f6 0x13a453b88df070a 0x9442f045c397fa 0x181447385e18d2a))) (q (q (w 0x1a1c2e48a048bdb 0x17b423b80e7101e 0x16ac42388bb03fa 0x19a45fe884f0cfe) (w 0xaea2d5c7ef1186 0x2ab430e8297027a 0x16ac41689490622 0x4f63f784310f2a)) (q (w 0x1d0c3a087691102 0x2ff44618f670e2e 0x130425e884f0cd2 0x14822d5c5270a4a) (w 0x108439f872b0fd6 0x148629284c10a4e 0xd2c5af82db063d 0x18144738a470632)))) (q (q (q (w 0x11dc0288e4a8cc3 0x7f4330475388ea 0x207c43d85a91072 0x266c33487d50f12) (w 0x33da330c527086a 0x198418880e30156 0x1c423d80e70f12 0x181422086950bea)) (q (w 0x1cac39c85210ea6 0x12cc443873f0e2e 0x266c21a84210d72 0x149c25e84c10b56) (w 0xdca290c84f0a4a 0x10bc4ed83a300ea 0x17940fd85c48b57 0x1da42d583851c8a))) (q (q (w 0x168438987170e5e 0x221a0fdc42f1b6e 0x1fce27486618d72 0x150c2748bfd03f6) (w 0x139c42784e30cd2 0x1ae446745218a42 0x7ee42781fa90e7 0x8c42908f390a4d)) (q (w 0x1eac28c800b0012 0x2c00482310a42 0x2c29080b30a32 0x8c611880090a32) (w 0x13a45fe86890165 0x2c33482311be2 0xa5c67240b38a32 0x14861888aad0463))))) (q (q (q (q (w 0xaac344c3190ff6 0x23c63e1860d11ce 0x1f0c0488689033d 0x2c35c8a27102e) (w 0x55c3c0846b0a32 0x1d8c3fe40918166 0xe1c07381b30122 0x1c34478847508ee)) (q (w 0x36dc3a087810bb6 0x13040ab813f0272 0x242a18669026e 0x20343e1884f0166) (w 0x202c584842f0806 0x289c4088817040a 0x11ac28c800b0d72 0x148441640918f42))) (q (q (w 0x183447382ab0632 0x19fc42346898fde 0x213c18881fd105a 0x7f63f7866917fa) (w 0x45c311807d19ed 0x23c64168949155a 0x19fc155828f01d9 0x39c37781fd11e2)) (q (w 0x11dc39f83871176 0x1a24714847511be 0x130409f8139098e 0x2ff435c84b3109e) (w 0x7f60ab87950cd2 0x1d043a1876f0279 0x4f620e8423109e 0xc6409180e70a2d)))) (q (q (q (w 0x110c4b78b6508ee 0x7f4291813d094e 0x1ae4259851908d6 0x17b209ec66917fa) (w 0x110c3a0876f0b86 0xc20fecbfd109e 0x8455681170532 0x19fc017882d1292)) (q (w 0x2743c34031909e 0xc64118409d8656 0xc4416835b155a 0x39c04e88470cfe) (w 0x11d446f84771176 0x148c211841d03fa 0x1e5409e84bd0cfa 0x1ae4259884f02ae))) (q (q (w 0x1ee43f7866917fa 0x183415589468063 0x7ec1bf8475186e 0x4dc260813f0272) (w 0x1efc2178523097a 0x35f209ec5430cd2 0xb40ef83c304de 0x239c36c8075169e)) (q (w 0x1c341d88205088a 0x9bc66041fd8e82 0xb471b81df0586 0xec40178075169e) (w 0x8c620181fd08ee 0x2162198c13f0661 0x45c071835b8f8e 0xdcc5a780690662)))))) (q (q (q (q (q (w 0x39c11880ed0006 0x16ac1c381fd08ee 0x1c4c39f872f0dde 0x19a409b81570982) (w 0x148c35c84b3109e 0x7f61028403085e 0x1d436886fb02b1 0xf3c70b8b4f1562)) (q (w 0x213c2218445099e 0x1d413781dc8463 0x5621e1c6cf0e22 0xc6c1e186f91466) (w 0xf0e42787210586 0x1c9c18f82e10c1d 0x56437c86f70a7e 0x158c2a0859885c3))) (q (q (w 0xda42d7816d0ac2 0x1dc56e860103be 0xf0c0cf453f84e6 0xabc4998116833f) (w 0x390c37c87111172 0x1a403a819f02b2 0x176c13781d703aa 0xf3c2fc8601169e)) (q (w 0xe1c42784cf07aa 0x8c423b80e708ea 0x12cc21785230806 0xb820cfc6690d72) (w 0x25bc6f382510786 0xe1c29f819f0caa 0x7f4118847508ee 0x148c09e8403040a)))) (q (q (q (w 0x19a42598031085e 0x2cc00485430c76 0x146400586b90122 0x7542b98e448063) (w 0xf4436786010ed2 0x276c1d1807500de 0x13a4304844508da 0x185c7c1413d89ce)) (q (w 0x68406885891066 0x1b3c71b81250d82 0x17443b487710e22 0x17e472285fd04de) (w 0x2d3c1e8836d0c02 0xaa2092c8c1109e 0xb240d181d3183e 0x33920cfc28b058e))) (q (q (w 0xa2414b82c70632 0x67c4198311155a 0x272092c7f9024a 0x21345bc80f91e62) (w 0xdf41c38541024a 0x1fe467384791182 0xaa406b8146824b 0xa445b482c505c6)) (q (w 0x1b2c36886e7139a 0x35e300884f01d2 0x390c49880c10559 0x75c0ea80d704f6) (w 0x1bc1e983d10c02 0x11cc4ed83a300ea 0x138c0fd813d024a 0x19a42a184e909ce))))) (q (q (q (q (w 0x14fc3cd87bf109e 0x147c28e8bfd10e6 0x19a435c803109d2 0x2428c800b0c76) (w 0x562018c0910166 0x1cba048c7130dee 0x28b410d40d78d96 0x18bc2d785c90bf2)) (q (w 0x2202092c65d17d2 0x72441c41478062 0x60a0cfc7eb14c6 0x14c02585230662) (w 0x1c472585f50002 0x1d8c41c4071826e 0x39c290881f0b52 0x1c1439c807108f6))) (q (q (w 0x1a543a087170632 0x18142218d4b11ce 0x1ae4259884f0cd2 0x55c3c487d5026e) (w 0xb5a038c19f10f6 0x130440f87530622 0x60e09b86690662 0x2d9418c81230a2d)) (q (w 0x10843a984a712de 0x12cc28c846b0a46 0x60a091c47701ce 0x67c0388123097a) (w 0x198409b86b90966 0xc440181470a86 0x2cc28c800b0012 0x146400580310fe6)))) (q (q (q (w 0x11ea004c0310f56 0x237c1c2860905de 0x1c65f488ba8063 0x2102059c4411a41) (w 0x3302091c8271a02 0x2720a3c96f11ce 0x1e0c07c8a050626 0x3b0a0c1c7c702ae)) (q (w 0x1fbc761419f8faa 0x10020eac0090393 0x1e7c0ab877f050a 0x6c00880170ff2) (w 0x266c0ea41fb9d86 0x240fd819f03ab 0x4fc09c898483fb 0x266c21785230463))) (q (q (w 0x14942608b6284f7 0x9ec44342d78a4e 0x1ae45fe80451066 0x14640a4866903fa) (w 0x1e7c76141fd8012 0x72413d819e85c3 0x3b0a0cfc00905c2 0x14640a4819f0f8e)) (q (w 0x34c4ae419f8012 0x3da445787b905c7 0x1d2a198c99b0a4a 0x1fdc017813f0262) (w 0x2fe445787b91232 0x5ec18343c38516 0xf4e145824f130a 0xf4c477836f1f3d)))))))) (q (q (q (q (q (q (w 0xcc41e1827b0f62 0x2fe4390884f0cd2 0xa2c4cc819f03fa 0x1ee448c8f688663) (w 0x2e7476643c3915e 0x26140bc8f850b8a 0xbc0698919049e 0x2fe45ba82d70e82)) (q (w 0xb5e6f88f670516 0x213c29283c30f56 0xf0e14589990e42 0x2d8c1df85d31bcd) (w 0xefe2918bf90e7a 0xefc017891910f1 0xa2c4cc884f0462 0xcc41e188810f56))) (q (q (w 0x67e0cf81fd0cd2 0x180c2da8d7d0d31 0x2d3c012854d0a9e 0x13041d8802f06de) (w 0x4dc5fc84031612 0xcc607087d0805f 0x1e8c416802f103d 0x213c0fe819f104a)) (q (w 0xbe00485190292 0x19a40ea899b17f9 0x1f543308ec2833f 0xd2a0eac009033e) (w 0xa140db81fd961e 0x55c5bc879b1b16 0x1ae4022884d0ff2 0x75600481d503f6)))) (q (q (q (w 0x25640fdc0e116fd 0x21459980e7022e 0x211c3ca82e317e6 0x266c21888af0f72) (w 0xefe2938bf9109e 0x1a541b885f30a91 0x183430286091232 0x2dd4389872f0ea6)) (q (w 0x1eac6f8852717f2 0x220441c88790f96 0xefe4278f67077e 0xa14042899103f9) (w 0x1e5407c832b03fb 0x1ee43f7884702ae 0x1445ee43c38a32 0x4e4674885b0556))) (q (q (w 0x20fc3d282e3027e 0x3b21e9c40317f2 0x23ec377847500a2 0xaac39f860d051e) (w 0x4dc09f81390982 0x3e1c3d944cf909e 0x81420183d3099e 0xf4e5fc884f1612)) (q (w 0x22843c88ecf03f9 0xcac58981a1037e 0x1464235815701f2 0xf4c41c87ab0d16) (w 0x2423583bf0786 0xefe01781d50d16 0x1f2c09181831f35 0x173441288190f46))))) (q (q (q (q (w 0x52401781d5077e 0x2612017c0090a32 0x25fc69641239f52 0x21343cd8833128e) (w 0x1e2407c8d2c8307 0x3b4c47741d59072 0x3a9c2c688ba877f 0xf4e0948b0f0bc6)) (q (w 0x1e540cf8285010a 0x1fbc29384310836 0x67e01780091336 0x21420d83d311ad) (w 0x1e542918e99050a 0x55c13d82310fde 0x7dc0dd8b0e87a7 0x209c2c681bb9d4e))) (q (q (w 0xa140428833040a 0x20b43e387831d42 0x2428c814907a6 0x67e0cf8157005e) (w 0x93c11283070f7d 0x12cc3dc83bf130a 0x67c39086691d4a 0xc1e14589990012)) (q (w 0x24cc3798d090f45 0x24017819f060e 0x27ec6f188d6833f 0x16344968d830fc6) (w 0x1c3c01888bb0a82 0x211c3f788c30762 0x37c44cd841d0982 0x73c23585270a4a)))) (q (q (q (w 0x32741e14031909e 0x16842674307908e 0x183423a837f1b6e 0x4e409b884f0556) (w 0x10bc29184c1027e 0x3e4102835a877f 0x1f1c40c81831d86 0x2428c81491d42)) (q (w 0xc40ab8307077e 0x150c004846b0cd2 0x1ee4018c19f005e 0x81449687b28307) (w 0xc1e3d28c9d0f7e 0x60a19dc33b1099 0x67c018802f060e 0xb5c33040318012))) (q (q (w 0x213c334881f1d86 0x1f5428c81491102 0x207a0c1c0090062 0x8740a3419f8462) (w 0x2c3c1a58d4f0632 0x221c04282850252 0x3a6443e8789026e 0x148c20d87d51102)) (q (w 0x60c0ab8149033e 0xc442780090a32 0x11da094c0310f56 0x45c0738a750166) (w 0x7c40c483348167 0x36c3d481bd12ae 0x21414280b301c2 0x20e43ea8a690f12)))))) (q (q (q (q (q (w 0x149c29284bd0252 0xbe004802f0062 0x36c76781fd0efd 0xcac07c895901c2) (w 0x20e464e846b03aa 0xbc3d5851902ae 0xbe00480310252 0x163404282850375)) (q (w 0x2ce0748d228063 0x3c2c094c0490da1 0x92460f898501a2 0x38b405982c9058e) (w 0x138c27384e91f86 0x72209bc2e30516 0x22d20a3c66917fa 0x60e27488cf026e))) (q (q (w 0x3a643f481370fc1 0x11417041378306 0x213c0a3842f026e 0x4de004802f09d2) (w 0x60e0a48ea11065 0x13a40048519026e 0x16843204137805e 0x9c1b9419f8b3e)) (q (w 0xb220ddc3a70746 0x6ec23983851a4e 0x1c5c39987691b6e 0x138c27384e91c5a) (w 0x131c75241c9885e 0x36dc2d081c883ab 0x51c217852903aa 0x139c274884f0cd2)))) (q (q (q (w 0x1efa0eac54309c6 0x233c46b81c91f86 0x13a4427866903aa 0xbc004828b0a86) (w 0x2428c8183026e 0x3b0a09bc02f09d2 0x23020eac6b91cbe 0x362c0d081bf15fa)) (q (w 0x75442688b516f2 0x7f601784e90012 0x1ccc71642d7826e 0xe8c1e782e18376) (w 0x2409b81d4860f 0xc1e183852883ab 0xcee1be83850675 0x213c183842f11ad))) (q (q (w 0x13a419d88cf0a86 0x2409b82d703aa 0x2cc2ce4137805e 0xdbc1b58e2d0da2) (w 0x7561c286dd0746 0x1c5a16bc7e51d31 0x1acc38485d116ce 0xb1c12483190366)) (q (w 0x138423983870592 0x4a416443079752 0x38b438580b3000e 0xe8c1d3836f06d6) (w 0x75416b862f060e 0x213c0e781471752 0x197427184e709d2 0xbc09b851f0012))))) (q (q (q (q (w 0x1f8474c41298516 0x60a094c0090252 0xbc094851909d2 0x11146d541298012) (w 0xc1e03c86df0d9e 0x7241e886010152 0xe9c01381471752 0x19a41c286dd0746)) (q (w 0x13a44278009039e 0x150c01781370a3e 0x26d21adc28b0252 0x4921dfc37d08e6) (w 0xda46ad855b02ca 0x18bc0a383bf0746 0xd6c16b85410b1a 0x147c27484e10012))) (q (q (w 0xa2c094802f026e 0xe9c0138306824b 0x213c1c286dd0746 0x146409281828253) (w 0x49601784e90012 0x307c0a3c0d11309 0xb2416382491bee 0xb5e1458473070e)) (q (w 0x2cc03c80490591 0xe9c1b58e2d0dc2 0x55c17182d70746 0x240e78ec3008a) (w 0x22d40ea828b0ff2 0x147c2748125119e 0x116427802f026e 0xe9c05483d115f1)))) (q (q (w 0x1e61c281290746 0xc43cd81570f7d 0x2ff40e480791182 0x240e786691d86) (w 0x233c09b851f109e 0xbc27481250ff2 0x60c02285430516 0xbc27480090a32)) (w 0x63 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,10847144930335655264275),(4,1139503072822435927),(5,9445872499601592754263),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(23,1139477232688545879),(24,9334597490184097964087),(29,13221855373),(31,14497128581),(38,9372085527155850346583),(47,9408663730893022838934),(48,14496882823),(50,508950743660159024),(51,135252212621474),(54,508946894765039623),(56,9408965499556249600102),(61,2656412220204165152772),(71,1008909682771492918),(72,262470492037476332791513972752),(76,1153060609472602232),(78,8523242539399945306257),(80,9076838540038198648975),(81,14899863687),(82,7637771794018120884358),(85,82473305383047),(89,14647106643980540108804),(94,9445881513951700287676),(97,792726454290939941),(100,100067639189659),(101,14161494171),(102,1153045214430691535),(107,1463706163987136516),(130,74961370777932934717407352),(132,140200014946439),(138,8117540225481078906921),(145,18135916674785815591796742),(148,31133049948873632766033936),(151,887284450722586697),(153,277332120402588641210264829996),(155,9334597490184097964064),(158,18777313069428395580116114567290437673),(160,262463237855265752723526688774),(161,418863904819781661),(163,270246217769000979),(164,15033868457),(165,9445872501804441993425),(167,62128782958640),(173,222108194734179),(174,8781695141208258961583),(175,218259904036963),(176,224307217989731),(177,140204713033911),(192,10773348923201055662084),(204,810742502202318980),(205,1026915284316102788),(206,1026919682362613892),(207,876624),(216,262460819745340580137078677510),(217,10847144907794660253702),(218,88859811120687052333850660),(220,139103322169540),(221,11953940563712092479558),(226,62871780490838325591376017),(229,1035923583082487942),(230,70126183859670450447646854),(234,17614360282432519330074811560467382327),(240,8449626707038779547815),(242,549493036447842323),(243,2150158273491089243907087965470759),(245,631419243840446821342454792354),(253,10000318576),(254,76472970350911793920548918),(257,972859986105671716),(258,4685981958111276752969),(259,1806001728584532012),(263,508950742452011053),(266,212945636320753039272520499204),(268,427889798859579414),(269,102266259734690),(271,62127776047141),(280,418865005472260125),(287,666585524160569353),(293,30239925592079),(295,30240126828564),(298,4685981958110806876182),(299,1139534415548350626),(302,74357498236005668575559814),(306,14899929271),(315,33853833920188962826453008),(317,34155733495842074677125149),(321,28412966742125985145077764),(335,118758598410373),(336,837769598330101906),(338,4501446951832683716645),(345,16980025507),(359,104465886920854),(368,17614299425299583302691257629165535298),(372,77380587633858430155210914),(373,119859452272786),(375,88859848212345678522023959),(376,140754200363191),(377,1108009767241474203),(386,32038784983802034472189980),(390,1139536062601142440),(400,1765480327390117934),(401,1107986125593870486),(402,12819202210),(403,140200551743650),(404,22542538678277),(408,810729856341950516),(410,105015642783906),(411,1148522920622260386),(412,1148522920420991122),(413,628942757195713115469539500086),(414,1031423832416747653),(416,1148555360443424943),(417,572025878461669447),(419,77682560532580239504883874),(422,508960090515800137),(427,80273342496835),(428,123314603001751481291939888),(431,30226798351064124178899015),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(440,1459208065542299652),(441,1459221259950268420),(445,125358017388676),(453,262474421489161483201370275844),(454,572025877991931983),(455,12027736550504854511622),(457,999917878962151559),(460,117661570228358),(461,126457663250566),(472,15053020595190753755202),(474,923326993851793540),(476,140754603065569),(477,932334193106534532),(480,986377388634980484),(482,119860593524899),(485,418877101442646084),(497,118761350340756),(499,125906363785349),(502,79172354187345),(510,38387453479846891496267846),(512,17181958320),(513,572019280922140745),(517,999914030134444182),(533,563003284902903825),(539,2271892347914856037619194541916176),(548,1751951388109856789),(553,69823657410009289765077124),(558,56628540219439),(578,14966907031),(580,999917878962077846),(583,119859049816219),(588,1747412049991974916),(599,15053110685878018891834),(601,17046528094),(605,120411020026004),(617,1153060607929049304),(621,9445872500154570481852),(634,311992929939422362203222278210),(646,1499302),(671,614087476687336513379884146705),(674,454896551404675113),(681,16980582625),(684,8744788136213368578196),(691,4501505510174121058354),(700,16711999713),(702,131404995559591),(705,1071984270166769830),(707,125906229469331),(723,9335079445721897148584),(726,68726724984891),(733,65799361937179488204363274760380432425),(736,13429734148748914294828),(738,307042076661112988414421516332),(743,138554371571884),(752,906210496653181138927253831743),(753,4685936917166730846263),(754,13503584176538181550126),(759,77380661434359820144066734),(760,139654017433774),(812,1040435979809603719),(813,563000534513369133),(819,1144052860663316666),(829,1153061709319626935),(838,1416251145350842234205020179713939033307627524),(839,1148557008704086178),(846,9482775003198496850098),(847,77682892857727284460273842),(848,1148555360645005502),(852,77380661420850670529659086),(855,1153061708313116862),(856,125355601207437),(861,17114800353),(869,1751936540138848260),(870,12617965744),(871,1769950938648330244),(872,1787965337157812228),(873,125352715067464),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(877,99516138307731),(878,56630687752199),(881,120960373522613),(882,3350797),(884,3252501),(888,3350807),(890,3350811),(894,3318049),(896,3219749),(897,3252517),(899,508966136889974829),(901,3252519),(904,1769972931565568044),(905,14352044320389790793794),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(911,70126220505421030774784055),(912,51682885427219),(913,16913375373),(914,37480611392548597035008028),(918,20605184021130399021559871264281214982),(920,3219781),(921,3252549),(922,3318085),(925,3252551),(928,14942340130748496445506),(929,14610298737421724516418),(930,1062975421308764293),(931,136904097587350),(932,140204712960173),(934,140204713124056),(935,3187055),(937,2150187986168168849249794175631432),(939,17114800360),(940,80273342496875),(941,756685010740740136),(942,1026900988382969956),(943,729663412976517192),(944,277331515939669825596911108140),(947,1134987379439861884),(950,1143994578694602878),(953,80273342496880),(954,963850593599782998),(955,819735405523927094),(956,1035908187637710950),(958,139103321890985),(959,657604719426961424),(963,1040435979809554582),(969,6752183940748373975134),(974,1121527164670107874),(979,1491011),(980,80273342496840),(987,74357498236005667501957255),(992,140204511797470),(994,56631426015279),(996,8117540269468389785732),(998,1008886589873487968),(1000,810728206269186100),(1001,1139534413065109649),(1003,68726255132717),(1005,138553499295951),(1007,131399223705680),(1011,125358822563987),(1013,4685981958111276490793),(1014,68726255394893),(1024,463926290647785513),(1031,1130504121851306078),(1038,486444288650321940),(1045,26391030702085),(1050,1153060607324987597),(1051,1031448572636463213),(1058,7181320242),(1063,67),(1064,69218973049151613246545970),(1066,486444289657053225),(1070,756666866315436072),(1071,62129655373895),(1072,8412530547011919970441),(1073,1117012568181407864),(1074,1008862947822985287),(1075,887309742778802308),(1077,1116972980930379896),(1078,138554371571901),(1079,1116993323036344440),(1087,153825243944818340661019213899207897399302),(1096,8264636797612181872678),(1110,21103644531929143198848045331077283846),(1116,69825297096763),(1122,262474119626695511910847709250),(1124,51683154124870),(1126,309519165997544756919495245870),(1128,122058073088168),(1135,463922444504809545),(1136,436896998114320454),(1137,463924093772251215),(1138,69827377741886),(1140,1148541614803321040),(1141,9408812373322977894598),(1142,463922444504735766),(1143,126112335646474244),(1145,77682892794679635771465878),(1146,572025879736934462),(1147,1153061708313116883),(1148,1013432525396541492),(1149,51682885394454),(1150,9445872506202152960148),(1151,34088551882774),(1152,1153061709319864540),(1153,7969804170247281492020),(1154,2089175),(1155,10134519894),(1156,141303955292256),(1157,60480052568134),(1158,14563606600),(1159,140204712886460),(1160,120960776290485),(1161,141295700902008),(1162,12950091770787864870978),(1163,140198068535438),(1164,454892702778236933),(1165,140204712886453),(1166,1148541614937571544),(1167,140202833838296),(1168,14563409992),(1169,140200014823574),(1170,140200014921878),(1171,968378385771675798),(1172,1148554259522584696),(1173,572017632124526614),(1175,1139536064815734932),(1176,243207025469734916),(1177,9999646748),(1178,135802303979668),(1179,3173137230899041058820),(1180,102266461036706),(1181,9445881522749135708280),(1183,136905774579798),(1184,92368976379944),(1185,9999810612),(1186,136349442048052),(1187,139647976980532),(1189,262470492037476332793191841836),(1190,67623992074276),(1191,140754200232119),(1192,12617949331),(1193,120960776331412),(1194,1148522370866495638),(1195,104465886945415),(1197,55531914371117),(1200,140754200363233),(1202,572010484829126688),(1203,8781695141206178586793),(1204,1044937379474096264),(1205,1153051812037230782),(1206,1013428677844189334),(1207,69825498669118),(1208,116010759012502),(1209,17114800344),(1210,1153045214161248337),(1211,1153061707440652496),(1213,75264155684703895750516887),(1214,14429905059),(1216,563017030140600349),(1217,74961813094420552090353724),(1218,32989040254996),(1219,121504424476732),(1220,1108007568621101239),(1221,69827377725500),(1222,137997098647612),(1223,454896551270432809),(1224,5152286701149666042906178862850184),(1225,76775054650753708889129102),(1226,562979093835186205),(1227,68725651243059),(1228,423386197420032007),(1229,508960090515644448),(1230,2271904730338006202848682145497134),(1232,108307264643142),(1233,118761350266973),(1234,34088551882790),(1235,9445881522749001547998),(1236,262470492037476336092465086468),(1237,9298203974172413624516),(1238,125906632220841),(1239,454892702644117542),(1240,115461875466333),(1241,9408947493956987838614),(1243,9298203974172413624453),(1244,563012082606932016),(1245,32989040255012),(1246,11990861078954968186946),(1247,563012082606768164),(1248,103912238432364),(1250,9408947487359716966578),(1252,9224412492627606724791),(1254,14610330271413866733609),(1255,16912310364),(1256,5132058759699407531524040141357188),(1257,140750240481341),(1258,1026920778988101686),(1259,508960090381426720),(1260,1148555905367113890),(1261,508960089106333704),(1262,30240126844950),(1264,139104932921575),(1265,563017029805252677),(1266,8560329705973257527462),(1267,103366375415972),(1268,77077581330114941900103842),(1269,130306959974522),(1270,70126147164337931746328584),(1271,508960089106333764),(1273,4612194984565687418948),(1274,103915996954786),(1275,99517749108884),(1276,79172421296209),(1279,12751183921),(1280,68723436593188),(1281,9408965512754617868478),(1282,1040432130780577942),(1283,118761349423125),(1284,391851654179504150),(1285,1044961022799282309),(1286,47833453846550),(1287,16712007895),(1288,123155436830816),(1289,1148555359369806007),(1290,454892702174330888),(1291,563000534983155732),(1292,83016819294246),(1293,562979093835128852),(1294,572010485164728400),(1295,572025878662783005),(1296,508950742586228783),(1298,1031445275443626117),(1299,9371909852130196578344),(1300,1126035161940942995),(1301,810716658913746996),(1303,16712122600),(1304,75264709141079201391853767),(1306,75321915809862),(1307,563017031214735452),(1308,563017031214342189),(1309,10067542025),(1310,860244157368016937),(1311,113260906021007),(1312,67626274054214),(1314,4612194978517903548445),(1316,1153058409308528856),(1317,1044961022799618212),(1318,77380587557302186238763224),(1319,118761685811348),(1320,136901949841586),(1321,77380661434360919588855928),(1322,8560329705973257527465),(1323,140754200477921),(1324,60480052420678),(1325,495452589698629654),(1326,1153025970359517329),(1327,1153061704957182097),(1328,454892702778163205),(1329,572024230469492830),(1330,16712122593),(1331,1121523316177813670),(1333,1153052908998426768),(1334,9408852890874270728340),(1336,103915996954748),(1337,140754200305847),(1339,463922444504735782),(1340,4058770141607484596265),(1341,1148554809681158351),(1342,6678387956154769383516),(1343,139654017376430),(1344,314470321470415540720478142508),(1345,56630419439654),(1346,463901001544704022),(1347,495452588557656105),(1348,4685981958109665878057),(1349,3800452665382795665449),(1350,136904768684215),(1351,118759403962501),(1352,16712007863),(1353,12148162724),(1354,69827377872990),(1355,262473513614020486333089488900),(1356,20771439051508284711458845205685714988),(1357,563017031214735420),(1358,609136323133165828765366542398),(1359,3800484190580187258921),(1360,14496743557),(1361,972892978166177925),(1362,16577659013),(1363,118760410349661),(1364,990910675210543237),(1365,136904701681880),(1366,12617949362),(1367,508946894630821896),(1370,140749636386961),(1372,127005875388591),(1373,15100706951),(1374,140754199945384),(1375,1153061709319749815),(1376,140200014921894),(1377,123709958054071),(1379,15100862599),(1380,15100723348),(1382,118761350267061),(1383,572025879736934494),(1385,124806717800596),(1386,14430011573),(1387,140754468765921),(1388,8302021240249378193558),(1389,69827377856604),(1390,360328106927792145),(1391,1143993478645424169),(1392,4058747614811375722537),(1393,999903582626168977),(1394,1108016912255041711),(1395,2150187981331801415933833607741446),(1396,4685981958109867147281),(1398,6752080344761731047497),(1399,68726725247027),(1401,9408965512751395758175),(1402,122058073038998),(1403,17114259622),(1404,508966136420106257),(1405,56631627399206),(1406,463926292795432998),(1408,140200014946454),(1409,1134986279256465449),(1411,8191336255710456594574),(1412,4685981954812607651913),(1413,1482915),(1414,1139534415280095380),(1415,139100905914530),(1416,1148557008570163406),(1417,12282282134),(1418,14497013908),(1419,65894242622850078675615876),(1420,69827377872958),(1421,17114259634),(1422,17114259637),(1423,1130533264211607716),(1424,9445881505701604638870),(1425,1153061709319733421),(1427,542270936400149693301561327748),(1428,574473093641759578005508784260),(1429,118759403888787),(1430,9408663734191759048854),(1431,92368977051688),(1432,1035926876180766772),(1434,1035926878865449012),(1435,76170776262411082653565061),(1436,9371986446865275478185),(1437,1010191112170186332089059213378),(1438,633901773896644841369205670098),(1439,824251100920053800),(1440,6752319061932744146996),(1441,824257697989820468),(1442,77380587539285032640970839),(1443,4612194980714644938793),(1444,103366241173637),(1446,563009333827960868),(1447,508960089106317320),(1449,130307430523045),(1451,17181909207),(1452,2150190453584585897409895756611588),(1453,9445881522749001294014),(1455,102266460979345),(1456,4685981958111746252841),(1458,572007736318550042),(1460,33539064520742),(1462,1044962122512236653),(1463,1116994974048518160),(1464,47832917008403),(1465,135252212596886),(1466,572010485097168925),(1467,17114833111),(1468,12818825270),(1470,45633893752854),(1473,614085361878975596496977690744),(1475,1026918033095172228),(1477,125358017388709),(1479,463924642386993193),(1481,9445881522749269713084),(1482,77380661434360918045065336),(1483,990910679371653253),(1484,1139547059999326328),(1486,69822679752751),(1487,391843407506776071),(1488,1144034165945630846),(1489,1148557009710989502),(1490,131407545245776),(1492,7584178256),(1493,17114800343),(1494,572019282331623504),(1495,16912310332),(1496,572025879736918076),(1498,4649056922774018572332),(1499,8389484636),(1500,563003834994483255),(1501,972895730905170070),(1502,68725651243067),(1503,68725651234845),(1504,963839046244343894),(1505,508963389318750249),(1506,69827176046639),(1507,140204713017532),(1509,486444287844851717),(1511,103366375415956),(1512,128106796458149),(1514,30239858483222),(1515,247725470584791078),(1516,1108007568553951430),(1517,68725651152941),(1519,56631425687559),(1520,56631627227183),(1521,59380540940324),(1524,1148555359436914863),(1526,454917440850272261),(1528,59380540940356),(1530,55531578957860),(1531,968378385771675814),(1532,8523702366),(1534,141295700902000),(1535,56631627014151),(1536,463918595744276548),(1538,495452590436966473),(1539,563017030409003053),(1540,118210252169382),(1541,563009333827764284),(1542,436892599463755784),(1543,108312969494662),(1545,77078245480477032680243350),(1546,1026940575633997924),(1547,140752589652175),(1548,122604070346814),(1549,71335072983970160288530573),(1550,972895723387936791),(1551,38085074311364760614322205),(1552,69826370846779),(1554,53332421533776),(1555,2271899778577775274351287710793772),(1556,633902377326325242645168308246),(1557,8154032899861215109193),(1558,68725651497020),(1559,981902380337037398),(1560,9408947493957323702462),(1561,563017029805285453),(1562,1026939476390346884),(1563,66496380738436621734060102),(1564,140204712902839),(1565,141304223744096),(1566,7969939277133034078216),(1567,563003286043754525),(1568,8412697201091672653972),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1571,436900846203641888),(1572,136903963369620),(1573,906210194089666827543604756526),(1574,77078245480477032680317118),(1575,572024230469156911),(1576,138000857333908),(1577,121504558719084),(1578,4501446951832817950743),(1579,122060287959238),(1580,99515802632220),(1582,486444291670548557),(1583,68726725247067),(1584,609136625549358428175966994566),(1585,972892981387763859),(1586,100616454529047),(1587,81917643235378),(1588,4685981960860659916841),(1589,1153060605512835234),(1590,906210194015744717419274641447),(1591,756673463385301032),(1592,819723858168487990),(1593,563005485335814217),(1594,463901001544548359),(1595,56631426162767),(1596,1148538315999994054),(1597,68725651431484),(1598,1044935730206638215),(1599,124807321936022),(1600,1652879341253935148),(1601,104465885880343),(1602,139104932864183),(1603,14496743571),(1604,563012083211083824),(1605,92369111253032),(1606,9076798003793396162695),(1608,633901773896644844117984641221),(1609,14497054901),(1610,118759403626629),(1611,126457663250569),(1612,123155302629472),(1613,9076798002144061571255),(1614,17114833079),(1615,1148557009711120574),(1616,118759403692165),(1617,139104933036248),(1618,16510279843),(1620,74357424381469331744276614),(1621,972869888422060072),(1622,14496899207),(1623,14496702599),(1624,508963389319012425),(1625,1076457629264707728),(1626,1049447026616762533),(1627,14496727175),(1628,1144032512986611838),(1629,8412530547011919970436),(1631,9335178522162772713645),(1633,508946893221715985),(1634,55313042283370591749333065),(1635,572025879736918108),(1636,75319298277412),(1637,82473305383045),(1638,1121526065091354820),(1639,55012323650655255618715782),(1640,9187519006128649724039),(1641,508966138030923824),(1643,9372067512760630042798),(1644,140754200355045),(1645,16980582615),(1648,120960776331460),(1649,311992929976338370547801489474),(1650,855787295776981137),(1651,463918595878494230),(1653,136904701575337),(1654,81917643251765),(1655,47832447107091),(1656,136904298971356),(1657,120960776290437),(1658,463904850171043881),(1659,8117513251720191443078),(1660,17181909238),(1661,1121522765952377038),(1663,123709823795381),(1664,16980041909),(1665,62127776063527),(1666,14765711541),(1667,123709958095056),(1670,75319768064038),(1671,1013431976714764369),(1672,9076798003793396162710),(1673,9445881522745243041965),(1674,9445881514501254799550),(1675,118757323243653),(1676,9445746394416597680278),(1677,10134519862),(1678,8523368657784919343254),(1684,9076770979996205965462),(1685,136904298381460),(1686,92918800089233),(1687,131398552535110),(1688,16510623959),(1689,16712007905),(1690,1013428677173084308),(1691,1108007568621101254),(1692,91816133935174),(1693,130307430326444),(1694,136904097587335),(1695,4612240016713468903485),(1696,628947897455209185317934907527),(1697,118761685688467),(1698,90713736257586),(1699,71637304344289428509073540),(1702,9482765983352844886164),(1703,103365905580194),(1704,1026920232789540996),(1705,1139534415682830552),(1706,15100706952),(1707,562980193548083220),(1708,279808000370424893023302664236),(1710,563009333559263261),(1711,76170591758970140002713796),(1712,1153061706366836926),(1713,1108001519562055830),(1714,1139534415280095428),(1715,1153061707440578735),(1716,1040432131183288470),(1717,118760477474949),(1719,423386197419933718),(1720,139654017433777),(1721,116011228913830),(1722,1040435979809603750),(1723,9408911461862038323398),(1724,17181909175),(1725,436899746758762513),(1726,2576128490155799620174094440783916),(1727,71335183677961894102401192),(1728,563000534983155748),(1729,1040457421293019305),(1730,4612235519709502054470),(1731,486445391383273513),(1732,170161456337575601869779096912309474443270),(1734,4612194981816908029993),(1735,1148544910854865065),(1736,118761350267027),(1737,1139547607070425236),(1738,563017029805056045),(1739,8449626711987856973988),(1740,1121522215793647785),(1741,16040902799),(1742,1153059509826412719),(1743,391858251249369095),(1744,1130507972356915350),(1745,563012082607079460),(1746,279807395833728110513388732462),(1747,563003284634443793),(1748,69827377856572),(1750,136903292125365),(1751,9076770979996205891767),(1752,15100608645),(1753,8264965586775809491040),(1754,12282405028),(1756,563012082607030308),(1757,972895729294164103),(1758,631424986976139899957829845014),(1759,38387195193896963911622697),(1760,116010624778388),(1761,391858252457369607),(1763,4686036006804967399511),(1764,572025879535558743),(1765,17181909224),(1766,1153061709118423223),(1768,140750105337905),(1770,490936345016475718),(1771,9335092958717185171618),(1772,508960090515283985),(1773,999917878961578119),(1774,262470492332655769768214151186),(1775,12752224305),(1776,671105070465261620),(1778,9150233644883486449693),(1779,69826371084375),(1780,2576128491667288936085707345477676),(1781,1013429776952729733),(1782,97315973308454),(1783,124809335308436),(1785,14563606614),(1786,1121523865060425782),(1787,252559716987521837668862312452),(1788,262463237744553761983627837444),(1789,8781695141205171814550),(1790,98966181019700),(1791,8412679160296561352741),(1792,1134986279256858705),(1793,2028404386586195586886435954900998),(1794,1153058409374793782),(1795,508967237542551600),(1796,54432134520902),(1797,136905774579814),(1798,1008926177124515936),(1801,572013781216305199),(1802,454892702778335252),(1803,391853304319385607),(1804,1044931881915957381),(1806,1153045214430683344),(1807,118211661512887),(1808,262472305979671133941301526556),(1809,549710667369995814319500083332),(1810,9371756706103030153236),(1811,572024230469533775),(1812,572004986935435337),(1813,8560329705974398263431),(1814,119687567288493311217205314),(1815,125906229543045),(1816,77078245444448234050519202),(1817,454892702644117512),(1818,16980582646),(1820,508967236200374320),(1821,572025878663061566),(1822,626467786025566774630070681732),(1823,12282134664),(1824,1143995678340399158),(1826,906210194089666827543739220009),(1827,4685981958111746515017),(1828,4686036006804967432240),(1830,138548599619708),(1831,1062976521021759652),(1832,1108003718115508390),(1833,981897982156111924),(1834,14497013907),(1835,14496718984),(1837,121504424476780),(1838,328789163828871185),(1839,17114095670),(1840,17614218290707897049534109230584750124),(1841,463901001746030614),(1842,1153060608130064552),(1844,118757323317383),(1846,126457663250575),(1847,1062975421309026341),(1848,454916893846347846),(1849,563003286044237904),(1850,1035947774888738918),(1851,572024229798355023),(1852,572013783632502857),(1853,283753167957860360),(1854,17613609726801645310645872814238875652),(1855,141304357847136),(1856,68726725271643),(1857,68726724976693),(1858,20771378196846996932004104412875571244),(1860,62129789599789),(1861,119989097659022580941733892),(1863,262474118076930293647676858374),(1864,391858251249393671),(1865,1148522921024987298),(1866,563017031214809165),(1867,309522188201282710365987504156),(1868,140204712468642),(1869,980482667179396270340092207132),(1870,360328107061862407),(1871,1139514621453213858),(1873,981897982156013608),(1876,270245118056177705),(1877,1153061707239112815),(1879,563012082606833700),(1880,140200014921751),(1881,792729751416569992),(1882,17614360282430403082651640159797649452),(1883,1148517971880017974),(1885,119860593524764),(1886,127005875314835),(1887,1040435979809603753),(1888,140750106206370),(1889,140754468282530),(1890,139103321792674),(1891,391858252457476103),(1893,490925348289396781),(1894,572019282331172911),(1896,38085775481295445602770990),(1898,274855635860932423614562992156),(1899,574473998380395573308752715798),(1900,1121523313090568342),(1901,139104932913321),(1902,136349576364152),(1903,9150598490336890331256),(1904,1148554259388268664),(1905,490934695480574020),(1907,1004359347591594057),(1908,9371707178055021658238),(1909,1135000024628928636),(1910,1026903737162039396),(1911,76170886956420411942076580),(1912,2150175607069896720337864199553028),(1913,572024230469533743),(1915,508963389318815791),(1916,1126035160598937763),(1917,140749300932773),(1918,15235268791),(1919,9445872513899338104994),(1920,83022121566320),(1921,9482766000939929952343),(1922,97314363244624),(1923,77078245480481431733387414),(1924,77682892790174936632467606),(1926,139648111247486),(1927,77682892871240829436764310),(1928,1121531562515169449),(1929,311992928758700120052307689494),(1930,4685936918815998361673),(1932,9445881522747994783951),(1933,633901773822614611312606175319),(1934,37480611392548597034950684),(1935,1153058408905818320),(1937,1044961022799544357),(1939,436889300593090577),(1940,1148557008569884834),(1941,633902378470293669817414828194),(1942,311994441502579288907440308268),(1943,4169401049959085973521),(1945,2150098844208105591414070947512326),(1946,131407076245671),(1947,8707908163813707849901),(1950,119860593524808),(1951,8781505959783715422247),(1952,14497013896),(1953,887268506998317097),(1956,7674764372902818226318),(1957,28412966863737468869582852),(1960,328789163828887559),(1961,1153060608667255003),(1962,8302034753247350743185),(1963,1139532215585407016),(1965,1139547607002775604),(1967,990910678431998085),(1968,8560320698775479451781),(1970,140202833838288),(1973,1139533865859792992),(1974,8523233532201361793186),(1976,127005875339414),(1977,999912929481638033),(1978,140754468741327),(1979,1139536614974398628),(1980,508967238280781897),(1981,1044962122512277637),(1982,609136625549358436972127133833),(1983,574474000446768720772995268740),(1984,4169419074803425943564),(1986,14905446626656480772125),(1988,32989308690452),(1989,69822218338743175975985174),(1990,1153061709319799009),(1991,74357461319990176701268134),(1992,981897982156251268),(1993,125908712800453),(1994,574474000446768720773330813060),(1995,896320791733649543),(1996,1747451636101980164),(1998,17614035657403322253988199937570127876),(2000,91812912341014),(2001,1139532215585505332),(2002,51683154124822),(2003,69825095983126),(2005,28412966737622385517707268),(2007,279253417023889449),(2008,571987392802971689),(2009,17614238568165740544017971682778382365),(2011,9076838540037728886919),(2012,1153061709319774414),(2015,122106193731488467680346156),(2017,436891499951816733),(2018,887298197168373892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284c55f80f91e11 0x2433481fd1d6e 0x1974018802f09c2 0xd2c1b481e0808b) (w 0x2c4c58783a31dfa 0x147c0fe833b16f2 0x138407c8af50ff2 0xbc2748045109a)) (q (w 0xc609b80090062 0x2401887d51d31 0xc401784e9110e 0xbe14581228013) (w 0xc601280270a9d 0xcac52d8c830ae9 0x208c6df883d008b 0x21dc2e98385100e))) (q (q (w 0x1e6004800b1876 0x1e41888a87011d 0x201c0058c3b0ba6 0x228c0048877070a) (w 0x2b5c03cc009113a 0xda42208d64811f 0x106c27083a311be 0x136425085390a66)) (q (w 0x3dd45884123870a 0x3cf42d78f52824b 0x14e420d88350bf2 0x22042e98c170942) (w 0x49426c8123110e 0x20d42698e74826f 0x136460b84a10a72 0x1e404781370307)))) (q (q (q (w 0x2b5a03cc0790d8a 0x3a64454408f8d8a 0x1e443b8e47026f 0x24451889b0fba) (w 0x10b42fc41c9811e 0x7f615987c683c3 0x3ba216bcb7d19cd 0x30ec5a242e381b6)) (q (w 0x3dd47dc43078012 0x95c74f83528677 0xc1c26c833b0ff2 0x22a212bc0091876) (w 0x3b12183c7dd1e52 0x95c183833b0ff2 0x72412bc0091876 0xb0c2ba41c980f2))) (q (q (w 0x228c2e9830794b6 0x228c2e980448677 0x241adc877070a 0x1a5c3018c04877f) (w 0x20f419d88a30ba6 0x2443b8385077e 0x1f5476241c98392 0xcec36281228677)) (q (w 0x60a03cc1c900f2 0x1e4004889d0d8a 0x60e35b8f8c8247 0x2409182a30099) (w 0x208c071892e8393 0x54a19dc0090392 0x3184192840d0822 0x28a1dfc00d0322))))) (q (q (q (q (w 0xefc3e683951a82 0x4b43ee863b0b36 0xaec49a86210532 0x38c6808aad061a) (w 0x3dac33e81c91046 0x24091833b09aa 0x72600586b90016 0x240e487dd026d)) (q (w 0x4dc345804c826f 0x72400481230292 0x726142834a826f 0x48c00481830099) (w 0x13642d34183826e 0x4da19dc1370306 0x4de19d81830efa 0x1320c1c0bb11dd))) (q (q (w 0x2400581230d72 0x188c2ac86868017 0xc4455682bb0c3a 0x86c7db87cc8677) (w 0xa6414b8193032e 0x150455689350576 0x48c19d8f6b0fba 0x240058311026e)) (q (w 0x95a005c00b01c6 0x48c6eb804d0d16 0x2c00487dd026e 0x13435c81248017) (w 0x2609b81230012 0x2426c80e30675 0x20ba004c1370016 0x2e45888bd1b0e)))) (q (q (q (w 0x204a026cdcb1105 0x2a7c45e400b8016 0x372c00488b11026 0x812091c009009a) (w 0x220c45e88d31e06 0x49636186691226 0x2a091c0090246 0x263a005c5af0012)) (q (w 0x2e6209bce150282 0x81446d89010cf6 0x21240058f1b11a6 0x48c6e588a5117a) (w 0x16540048125009a 0x13627482048017 0x2a091c6d50e39 0x118a005ce65011e))) (q (q (w 0x192430a89350cfa 0x2a047c0e30946 0x149a005c009024a 0x95e218812582ae) (w 0x10bc58481430a4d 0x20bc0ba814389d2 0x234c4588e650012 0xcee00488130f76)) (q (w 0x2c19d893b11b5 0xcee0048883114a 0xe5600486691225 0x66c11b8c2b0d0d) (w 0x2e6409683be8337 0x66c0068cf709aa 0x187431086230532 0x2ab418689350576)))))) (q (q (q (q (q (w 0x243f88d01128a 0x234c1ca83110546 0x1eea0cdc009114a 0x5d446988a50286) (w 0x244c00488b1105e 0x2c334859b0336 0xcec00488831026 0x2b341f18b8a8287)) (q (w 0x128c15d82b50c46 0x32d4549419b81c6 0x19f448884690c46 0x128c071819b062a) (w 0x204780430d811e 0x32bc0fd81210236 0x50c3148e34862b 0x50e2a9800b8016))) (q (q (w 0x2c3628ad70015 0x195c18d86988017 0x230c217819e8677 0x163c7878e04833f) (w 0x168c2d0856e872b 0xf0e0cf887c877f 0xf4e2258493090d 0x10b62d185a10ae1)) (q (w 0x39f2267c8cd0ce9 0x194c4d284d38346 0x1d0c26188ee8a2f 0x14c2290c84f0da2) (w 0x3d522a4c4fb09a2 0x102c298454d8a0a 0x14ec2ae440b8a0a 0x15660ec857102da)))) (q (q (q (w 0x3822044c3d70111 0xe6a1ebcc7707ea 0x18922b1c48d0a22 0x37322cec16902d6) (w 0x1b1404c45a389f2 0x16240b38f6c8133 0x25f43ec45a78a82 0x16ae31c8dae8b53)) (q (w 0x14e421f8c6b09b5 0x16d63e986c5019a 0x2642da80090b51 0x16a626c8c850942) (w 0x16d620280190735 0x741e283610371 0x6e621d8deb0032 0x13dc0dc8835087d))) (q (q (w 0x136470e8533019a 0x2ed20dcc49b0d8a 0x176434d45c38606 0x16c470145c989d6) (w 0x5f42a545cd8b72 0x15042c5857e82fb 0xcac49345ed8c52 0x3e4c26b84608beb)) (q (w 0x190617f8ea88bfb 0x3eaa330c157187d 0x315423b42838506 0x233438a84ab02be) (w 0x298c19d85d904a2 0x16e43278a9511ca 0x2ee423782c68957 0x23d40af87190522))))) (q (q (q (q (w 0x35f43a18741189e 0x193c25584ef0952 0xec21eac5b907aa 0x3a5c33944ab897e) (w 0x10cc29f467f8cf2 0x1a262c5855e8d0f 0x70c3c382631bf5 0x194446646b78412)) (q (w 0x13245df86770d83 0x1b0632986c08dbf 0x3dfa370cc731295 0x6fc0fa8c7d0106) (w 0x2441046e79d7a 0x1bce2c887e08ddf 0x299a387c44b0b39 0x1c76108816719ae))) (q (q (w 0x17ba393ccf50eb5 0x14da2f7c6270d6a 0x197438747398936 0x59c00b825c8e1f) (w 0xf3c1e5425d82d6 0x16c42fb81ba8797 0x1cf654987c68bef 0xf12278c91509e1)) (q (w 0x1cfe29b853307ba 0xdd43a5c6631df1 0x1d8e2d785611f26 0x1df623484bd0cf1) (w 0x18e4080856304c9 0x1df2132c4970896 0xdea2b1c3690a8e 0x14441e2477d87c6)))) (q (q (q (w 0x1c3e318870e8f0f 0x252a228c4510789 0x2ffc164478987f2 0x1c0c3688181035e) (w 0x1f2e3f487cf0e2a 0xe6c1de8411160d 0x85c00b801b0906 0x1e1e28587868fa7)) (q (w 0x1e1c24487d30915 0xaac18087f51eee 0x6c08d801f019e 0x5ac0b280170022) (w 0x159414584970896 0x140412b87dc8f0f 0x214244877f09c2 0x1ea4654801f0fa6))) (q (q (w 0x1d7440087c3023e 0x159424b844b0f0e 0x241c00b801b0022 0x5c008801b0eea) (w 0x33c50d801e8eff 0x4400d811b0f0f 0x3443e547d3802e 0x26144dd865b177e)) (q (w 0xa2c48c83010992 0x1ea457e81ad0f3e 0x20043e984a10fba 0xa2c00b80110036) (w 0x1f2e2b280790fea 0x1e1a3e9c301003d 0x1e1e00b80110036 0x1c6430187c50a2d))))))) (q (q (q (q (q (q (w 0x196c5df86771c06 0x1b5c14587e90992 0xc044c280d101a6 0x2b243ee45178f9e) (w 0x4400d801f0a2e 0xa2c3fa8787002e 0x159403c86dd0f96 0xc640f787268a2f)) (q (w 0xaac17a834f06aa 0x1e1c3fa86c31b96 0x4400d80170516 0x128c08f811b019e) (w 0x1fe20f7c5170fe2 0x1f54251897304aa 0x5c008801b0ee6 0x1a4c7688d8884ab))) (q (q (w 0x296c23d8605088a 0x6b43d4838519ce 0x1fd416382c90dba 0x6c12a886b00f2) (w 0x1fa43e780170022 0x7bc073828b0aca 0x23342fc40798efe 0x145e35e8cf884ab)) (q (w 0x82c3168d1b0645 0x5c008877702d2 0x319452d47278036 0xb3a3bfc5d311ea) (w 0x1e43bb832b1a36 0x59c00b80110036 0x1e1e58587c680f3 0x5940b480790e79)))) (q (q (q (w 0x1fbc2ea85fe80f3 0x59c0b281f104d2 0x2a1c2ea87728e7b 0xe9c034873d0eb6) (w 0x107400b80110036 0x397c03c87d50702 0x15bc3018e768e7b 0x1fe42ee87d50702)) (q (w 0x1f0a39ec0790e7a 0x1bce543890b0de6 0x13bc3ba89070911 0x5c008801b09c2) (w 0xe043798d328f97 0x1e439e87dd0bba 0x1bcc35d876c8de7 0x1c9c00b80110036))) (q (q (w 0x1bce3ea873d0fba 0x126c27f8c790e7d 0xccc2838c288e4f 0x2a4c3e881ef01ce) (w 0x397c35f87270fb2 0x1cf43ee816502d2 0xe6c00d80110702 0x5c03c83f10faa)) (q (w 0x2a543fa41ef8aca 0x1c9e00484ef0703 0x126c0dc87cb0701 0x1fe42ee87270eea) (w 0x1bcc435839b03de 0x4400d873d0fba 0x1e41f88565002e 0x1afc27f873880f3))))) (q (q (q (q (w 0x5ac0b28a4a83df 0x27421c0c55d0b9e 0x6c2c4839108a2 0x5ac0b380170022) (w 0x1bce264879e88a3 0x1c9e0b3816917ed 0x2b043bc804d0ff1 0x440b4801b1aea)) (q (w 0x1c9c3ec8167002e 0x4400d87770656 0x1f7c2c44169802e 0x299c53d83988e4f) (w 0x1c760b380170e3a 0x5ac0b2820b0701 0x3b6c38e81428703 0x50e23580090fe2))) (q (q (w 0x148a38ec301168d 0x1f940a187f50de6 0x7a39cc42f00f2 0x12f468287d10462) (w 0x5a4217899b0a46 0x6c00887390eea 0x26842b04739802e 0x48c13a473d86fa)) (q (w 0x19342628a368247 0x18bc3b486b30e2e 0x7543f285e50666 0x13840b487e90f9e) (w 0x1ce41ff85d11d02 0x10bc30085f9048e 0x1dd20eac68b0b62 0x6c0ea8275892e)))) (q (q (q (w 0x9d239fc0170022 0x6c39f87f909d2 0x9d639c80170022 0x1d742d886f315b5) (w 0x1bce00b80110036 0xdf41d1836b09e9 0x1dd42258631090e 0x9d437987f903aa)) (q (w 0x16c474085f907fe 0x5c008801b0eba 0x138421787e90f9e 0x1dd20eac7f50e72) (w 0x5c00d8011120a 0xe64208815484eb 0x121e23584e1002e 0x179c2d78f930ac1))) (q (q (w 0x1d8c2fc44f58bf2 0x5542c484170ba2 0x5ac0b38165090e 0x1d2a20bc4e1085e) (w 0x13d2243c3bd076e 0x13d60b581650ba2 0x1bc222813d1de1 0xdf41d3847900ea)) (q (w 0x39c24384f50b12 0x1f942c6875b082e 0x5c008801b00f2 0x1fa43e7816b02ce) (w 0xccc0ea8381085e 0x1de209ec2750e72 0x4f4317827580f2 0x4f600b80110036)))))) (q (q (q (q (q (w 0x2c6418d831d04a9 0x4400d87790ba6 0x1fe43fa87cf002e 0x173c39e858884ab) (w 0x199c1de83b70be2 0x112c12a86350b3a 0x139427484eb0eea 0x82c0ea813d0ff2)) (q (w 0x59400b80110036 0x85c108816b02ce 0x4f639c8169085e 0x18d42288a7f17b1) (w 0x5947bb84e10422 0x1dd4225813d02d6 0x4439c87f909d2 0x6c13a80170036))) (q (q (w 0x17ba0eac0170022 0x240a187f10666 0x50e108870f0fb2 0x3694105c31b1841) (w 0x14f42e98ef70bf2 0x5a421787cf0ef2 0x1d743fc84eb09ca 0x1ce409e814303aa)) (q (w 0x84600b80110036 0x17e418d831d1b49 0x1240d942178d2e 0x73c0fe870d134a) (w 0xdf42cd8c43074e 0x11442c48581078e 0x85c2e885db0d26 0x1f3c0b581670c76)))) (q (q (q (w 0x13940b4842f0fd2 0x15940ea875d09d6 0x84431a859d0c9a 0x1fe427487750896) (w 0x6c00887390286 0x1fc20b4c13d002e 0x13a43ba816919b6 0x6c09e81430ff2)) (q (w 0x4f639c80170022 0x317a0a1c3010f3d 0x20dc3394169897e 0x75631b8ca48367) (w 0x1de209ec13d0fa9 0x18a43ec87f91c8e 0x6c52b8b570c4e 0x4f43ee80170022))) (q (q (w 0x1ea409e87dd0d8e 0x1d7400d80170022 0x7f600b80110036 0x1b1c24f8a4904e9) (w 0x440fe813d0fba 0x14ca0fec01b002e 0x1344299421187ba 0x1de41c2877e842f)) (q (w 0x1ea41ea877703aa 0x59c54d86770cea 0x1fe432787e90f9e 0x7f443580090fea) (w 0x50c00b801b0022 0x243fa8b0b0fa2 0x6c00881fd10d6 0x121c27a4143802e))))) (q (q (q (q (w 0x7562fc85b10fc2 0x95626b84d10789 0x19dc22a864d0b39 0x12f412a85030a6e) (w 0x1fd418086bf1eca 0x10147c742558012 0x75213ac16b02ce 0x9d41cc85890ba2)) (q (w 0x1f9431782550836 0x5ac0b3801f00f2 0x2c2c3e8813d0fba 0x21ac00487f508d6) (w 0x5c00d801103fa 0x18d469841438286 0x1f7403c87e502cf 0x440a18775027a))) (q (q (w 0x25b2008c0170036 0x19ca00bc49b01f6 0x11ac483413d8b6e 0xd941b089a28287) (w 0x3cf421785230022 0xeec1b180171c1a 0x125c00883b50782 0x125c244401789c2)) (q (w 0x441b18143002e 0x50e008875e802f 0x139427588cd0ce5 0x15fc13085f082d7) (w 0x125423241d58b0a 0x9560678aa683fb 0x28e417f817b1299 0x9d619981c884c3)))) (q (q (q (w 0x12f42648c5908cd 0xf162c78a2e8703 0x16444d544178c52 0xd841b28dac88a3) (w 0x1aec6af44558022 0x19a41e083650946 0x121e0088361076a 0x1db472384170ef1)) (q (w 0x19a4228875d090e 0x5c617836106ce 0x441e083b50776 0x3b9c35444878286) (w 0x3c543b6865d0d6a 0x105c3bc85531c1a 0xed41dd8017185e 0x1d9c0a180110782))) (q (q (w 0x127c6b24487890e 0x396c23044f59c1a 0x44302836506c2 0x1d7425187670b62) (w 0xd84243836708a2 0x33e2228c011076a 0x1343b686270d6a 0x30bc22884170ef2)) (q (w 0xf041da83bb002e 0x114427a81430022 0xed41dd83610782 0x1db2228c01106ca) (w 0x1d9c18086bb1316 0x11846b2801f097a 0x441b28361093e 0x1182243c4550fa2)))))))) (q (q (q (q (q (q (q (w 0x13a429184bd0946 0x30bc1b283610eda 0x121c706842f002e 0x441e083b50776) (w 0x128c6af44f58286 0x121c1b283610cd2 0x121e00883c1076a 0x17bc1098d790541)) (q (w 0x38f4312858b0672 0x1d9c005865d0d6a 0x114427a8627090e 0xd941b0836708aa) (w 0xed41dd8017185e 0x252a150c0110782 0x130c17d83031de6 0x6fc2cd43398996))) (q (q (w 0x11d2228c5890afe 0x3aea22ac4431d02 0x1f4c3e844878986 0x148a27ac4a1159a) (w 0x38342cec42f09c6 0x1944243867709ea 0x243b3836506c2 0xed41dd8017185e)) (q (w 0xa8443580110782 0x340c0ec44878286 0xb7c3ad88cd04d6 0xd7c3bc860f0b1a) (w 0x5b40dd838508da 0x38b44d585610e66 0x30542d785b709ce 0x28dc33b86730a46)))) (q (q (q (w 0xd841ab875906ce 0x5c61780090ece 0x441e083b50776 0x10bc24382a110d6) (w 0x132475d41438286 0x30bc00487670286 0xf041da83bb002e 0x50e150886b0022)) (q (w 0x50c70684a108c1 0xf041da83bb06ca 0x19da1abc01106c2 0x1f441ab84bd0fa6) (w 0x50c70684a1159a 0x243b3836506c2 0xed41dd8017185e 0xa8443580110782))) (q (q (w 0x30546a285608287 0xc0433c85af0b62 0x1d9c1b08367003e 0xeec00b8c2f0012) (w 0x21ac00883c1076a 0xd5e0a186070542 0x18045ed82470cfd 0x137a1b3c66d0bf2)) (q (w 0x2b3407184670942 0xd941b083570fa2 0x30bc150886b0012 0xf041da83bb002e) (w 0xd944d883578022 0x1f44633801106c2 0xd5c25e866f0dc6 0x243b381430c0e))))) (q (q (q (q (w 0x5c61782a110d6 0xd841dd83b506ca 0x28a00bc0110782 0x181423c41438a0a) (w 0x1b6c22782f28543 0x2334181867486af 0xce454d43b58e36 0x16c43278adb1c4e)) (q (w 0x3cc07e87748673 0x20403e87748783 0x1fc0418774890f 0xf8c5e8846489bf) (w 0x265c4c744f58576 0x10e421d8ba08bdf 0x22421888868cff 0x1bd43728127028a))) (q (q (w 0x233c29483cd0762 0x19dc3288bbf10e2 0x34c33c8d81044e 0xa8c1808e2501a2) (w 0x205a354c4e70992 0x34b472081a11a1a 0x21345bc80f9059e 0x233c71686d11d22)) (q (w 0x16dc46b46b590e2 0x19e433b86050d6a 0xc0471280d101a6 0x55c3cd84c90546) (w 0x2f7c67346a98d52 0x21c42a18e03110e 0x3ad235ac8c1039e 0x238c35a88b50b7a)))) (q (q (q (w 0x2efc43888cf1182 0x194430286030c0e 0x19e46c082270cee 0xa8c1808e2501a2) (w 0x3b1c77846f38992 0x10bc1b485b70a46 0x1504443856111ae 0x1c362d78871119e)) (q (w 0x2d642b98385110d 0x5d445a870d1182 0x180c43888cf102e 0x89c0b686770c0a) (w 0x1aa423a470d8cf2 0x1bcc45a85bd0716 0x181c46788c10d6a 0x19dc32886050c06))) (q (q (w 0x3443868679044e 0xa8c71280cf01a6 0x13241808bbf1b02 0x1aa62d888d68717) (w 0xe2c3548e4f1169 0x16bc06980d10e1a 0x360433c8e2502da 0xa8c2648301177e)) (q (w 0xf9464886428717 0x11a447e86150c36 0x3c3408e43e588c6 0x236c251808f03da) (w 0x19f468288990012 0xdec6d641ed8316 0x33e41f2861509ba 0x6340c5819b03da)))))) (q (q (q (q (q (w 0x155c186418b8946 0x62c55e808f1a9a 0x13d4324408f8946 0x128c55689350c46) (w 0x128c5478cba8317 0x1db20cdc18b0562 0x7b6251844f196e 0x472186cf0d0235)) (q (w 0x21340d48f0d1992 0x7b46d68cb51522 0x66c55581971182 0x8cc40b84a302da) (w 0x1df46d6411d8316 0x368c46b418b8946 0x33ac45a88c10a7a 0x23c46e811d031a))) (q (q (w 0x20cc0b689470946 0x4761bf8740811f 0x63621184c50a51 0x672047c08f11b5) (w 0x1efa0cdc0410aae 0x1047af41ed8602 0xf961c289da86f7 0x6642aa82330d05)) (q (w 0x66c23280e1033a 0x1b0c30886151b96 0x36020cdc4a31946 0x1efc264819d8602) (w 0xa8c0cd88dd02da 0x6641168efa8337 0x128c3638cf9154a 0x15540cd88a88aab)))) (q (q (q (w 0x142c688419b8546 0x66e0cd88da8aab 0x3c3408f82e30235 0x38401a812085c7) (w 0x190e25182e385c6 0x19f60708f0d023d 0x66e0cd864311b5 0x23a0fec44b03f9)) (q (w 0xa6c10d408f8336 0x12f46c0419b8646 0xc8e250816d06f6 0x2132321c4971b75) (w 0x251c3b68643049e 0x33c01e80db1972 0x32e408d464382da 0x125c23280410d07))) (q (q (w 0x3afa321c6430896 0x1aa60df89690536 0x318a35acb3b0a49 0xbe426946f3889e) (w 0xc0c2dc86788e1b 0x33c15789468e1f 0x8d401d473982da 0xf601e829e846b)) (q (w 0xb1a171c4a105c5 0xe2c3df473d9e26 0x22a40a488330717 0x226400488dd05c6) (w 0x2372171c08f0c86 0x2ad21c5c0090716 0x1efc6d3879b0d92 0x1fe41c58833110e))))) (q (q (q (q (w 0x22a400488dd0c76 0xe2e3218899011e 0x2e8433f827d0389 0x1f2426b84d1010e) (w 0x32dc11989f5006a 0x20cc4a38c931aaa 0xe2c25082e30ff2 0xb8e250830c838b)) (q (w 0xb8c3df83010645 0xb8e44c800911ba 0xb8c3df83010e71 0x2446e838b038a) (w 0x23e04786431132 0x7163a185211859 0x1a40e98a190231 0xc361e4837285c7))) (q (q (w 0x3e4a191c5410d11 0x180c69f438b8a16 0x190e188886c8793 0x15047058a310bd9) (w 0x6a458181dc8bdb 0x24243238629117e 0x1d9c775807d102a 0x46c550806901b6)) (q (w 0x14642a984a5023e 0x36c3b380f70cff 0x482344c55301c2 0x3f1239ccb2b1dd6) (w 0x1a2433f8465196e 0x191c4258aa50c2a 0x154c3fa8909129e 0x394a2a9c4a50a32)))) (q (q (q (w 0x19fe25a840707ba 0x394a344c3751a69 0x27041aa473f89a2 0x193c2d88e4904d2) (w 0x193c51b882486ab 0x2cc454487fa8e97 0x20cc413874b0b22 0x1aec2a986291032)) (q (w 0x2d5c4108cf9129e 0x1aee41684a50c96 0x1d2e21d84391ca5 0x2a223acc59112c1) (w 0x2d5c41988211662 0x2064524882712e6 0x1d643fd84a5129e 0x1aaa3acc6c7105a))) (q (q (w 0x141c41946ab94d6 0x1d7e26b8e528ebb 0x1b1c1aa8629104d 0x1d743ac882514ca) (w 0x1aea3acc553105a 0x12943ac8533097a 0x3fc07a87d08d77 0x1aee36386ba8eb3)) (q (w 0x20c23aec4a312e5 0x2d6a3a6c4a30e9a 0x13a43f547639e52 0x18a42c58a2e8ef3) (w 0x20cc416804d104e 0x209a3bec81f0e9a 0x207c20b882d009a 0x2a3a6c74d1066))))))) (q (q (q (q (q (q (w 0x1d36418874d0efa 0x18ac41884951945 0x37ea3a6c74d1042 0x1ade24086b714fe) (w 0x1d36418874d1eb5 0x207a3bec5b118d1 0x6843bf479f8866 0x2cc43d4c5750eff)) (q (w 0x19d42dc8d7d1032 0x20a456784ef0d2e 0x209c74a881b1bce 0x20c43278b35105a) (w 0x207a3e5c46b0dde 0x724134878315d2 0xc643e582f50696 0x20c432788270d2e))) (q (q (w 0x2cd4416846b0dde 0x20620e4c6bb105e 0x2cc454385750efe 0x20b459a81c90ff6) (w 0x209c23586ef1062 0x20620e4c6bb105e 0x13841fc8a871586 0x6a46ef85588eff)) (q (w 0x19dc17a8ac31032 0x13c474084a90b5e 0x1464414881b0efe 0xc643278e951042) (w 0x1fec56784e11632 0x20b459a88270392 0x13c40dc883089e3 0x20620e4c1c91042)))) (q (q (q (w 0x1df44188b610b52 0x1fec0e48825105a 0x28ac58441c9904e 0x381a278c74d105a) (w 0x358429b455984d2 0x1f2e3ae882e8eff 0x5aa3e7ca2b0e99 0x1a5c18e831b1036)) (q (w 0x2a54416874d0c9e 0x20cc41787cf0e9a 0x20cc2b28b350f96 0x9bc300416b8f96) (w 0x1f4e21785f884df 0x209441687cf146d 0x193c0b588271556 0x20bc3a687cb1066))) (q (q (w 0x1f3e270898882d7 0x12342bd8acf104d 0x2dcc16786230c92 0x1d343e7810d0656) (w 0x206431687cb1066 0x207a0b5c82f02d6 0x20cc0b5882109e2 0x128c416882f0f96)) (q (w 0x1aec417416b905e 0x394a0b5c16b1046 0x1d6424644f18bfa 0x1aee31a87d1072e) (w 0x1d6663c8c8d0735 0x36c0078dfd0235 0x19fc2028c568f97 0x1f3e37784970dde))))) (q (q (q (q (w 0x3e8a3eac6391935 0x1f6c21e47cf8f9e 0x1cfe1ee873e8fbf 0x18042a386871049) (w 0x9cc03b81df155e 0x151e416863b0ff6 0x194c13682710dc1 0x28dc30086030ca2)) (q (w 0x3dec1dd42718b62 0x16342c181c10f96 0x20a440d8271104a 0x10241f8841b0f8e) (w 0x151c21c8783080a 0x14b439f84390f06 0x20c441684bd0836 0xf743ef881f0f9e))) (q (q (w 0x3ec68842718f9e 0x160e47b88ea8a8f 0x23d417a8dd10bfd 0x160c419898b166a) (w 0x134472985b50812 0x19fc25e841b0a5e 0x9c4413882d07ba 0xf743ef87cf1062)) (q (w 0x14b43ef45b58f9e 0x14b63e783dd0b6a 0x35822dacb5f0161 0x14bc2688e530666) (w 0x1f3c1ee87df07ba 0x17fc1368de88a5f 0x2efc3c18a630b6e 0x1e8c3a5882d166a)))) (q (q (q (w 0x8a450e882309a2 0x20cc327898b15b6 0x209c29688210a5e 0x206c3e7883104e2) (w 0x9b625e841b1052 0x9c620484050b05 0x1016315849d0a8d 0x34da136c26d02d5)) (q (w 0x6ea296c62b092a 0x28ac411452f8e66 0x160e2708c568a8f 0x394a33fcbdf18e9) (w 0x1d8a370c50b0a22 0x18c4795473f8c62 0x1ae439f47638d72 0x3ec37084888e7f))) (q (q (w 0x17862f086988f97 0x107434a83fb0745 0x12c1c7469989d6 0x148a1c7c3a30752) (w 0x2a523e7c4eb083a 0x262c16e86731daa 0x208a3efc64f11ca 0x8e404947e1958e)) (q (w 0x2d420d81288127 0x20c46d38783050a 0x125c40f88210dde 0x704413805d039e) (w 0x1f840b581bd1032 0x7063d1806100fe 0x38aa11ccb2903ed 0x207a3f0c5410b1a)))))) (q (q (q (q (q (w 0x1e0c37788311b4e 0x7dc11c82850fc2 0x70403f800d02d6 0x369c41842398f46) (w 0x112c35d47e18dde 0x1aee0068015092e 0x132414280c31699 0x1f8441887830b62)) (q (w 0x209440f86bb0dde 0x5ac41682390b1a 0x30e3d181c100fe 0x8e60b5863b0b25) (w 0x4a419389571031 0x20b4584842f1066 0x7dc0f882390312 0x1f1c3f08783050a))) (q (q (w 0x13240e0807f039e 0x20c406188270f46 0x30e0b588210dde 0x207a0e0cdfd023d) (w 0x125c08f40c38186 0x9b4299423981fe 0x12840e046bb8a6e 0x3411c80c31046)) (q (w 0x2fc6ee40c380fe 0xe5c68e41c1895a 0xa7408382d48473 0x38455144ad8c72) (w 0x1f8e64387d08fc3 0x3ec24b844b0fc2 0x1fce0708aa88fd3 0x13f427885970391)))) (q (q (q (w 0x16c6ed823915b2 0x112c3f480ff00fe 0x20ca0e4c63b092e 0x30f20e4c1c9120a) (w 0x376c1be87d101b6 0x207c3f085110f96 0x1a42258fa309ba 0x36443e844f1892e)) (q (w 0xdf41d287e106d2 0x112c37087cb1bb6 0x20b22cbc069092e 0x138454a85230be6) (w 0x1e0c03e80811c46 0x165c1d987a31b4e 0x240c25e87c715b6 0x20c424b846b01f6))) (q (q (w 0x160c12b44f189e2 0x1f44657805b0f06 0x1fcc4a9893301b6 0x724411881f09e2) (w 0x12d47c841c9892e 0x36c62481fd07c6 0x1234694805b0fa2 0x20bc31587470fc2)) (q (w 0x3ec24b844b0392 0x13c635f86ba8393 0x3ec24b81c9023d 0x1d1c06383628393) (w 0x8e2296c52d1a7a 0x18ec0b5410b8216 0xba413189a682d7 0x3122174c65d0d5a))))) (q (q (q (q (w 0x112c24a8cf30a5a 0x160e268875e8a5b 0x9d676082750d91 0x11f623e847f0d65) (w 0x17c223fcdf308c5 0x1874168459784c6 0x47a35dc6330d66 0x19fc2e646e181f6)) (q (w 0x34433b86790c06 0x1d1e180828b130a 0x12321ebc3f307ad 0x21fa246cd29192e) (w 0xfba3afc443088a 0x94464043ef9836 0x379c47285e11172 0xbba3e5c64f09da))) (q (q (w 0xbbe23d84750c12 0x1fa61cc840d1899 0x5743fbc26305b1 0xe620aec6370386) (w 0x3745e74107820e 0x18dc227862505da 0xae2176c2950a82 0x64c2ae823b01ba)) (q (w 0xa542a081c30436 0xb523fcc2ed0036 0x18dc3fc8295018e 0x157411d82b8818f) (w 0x41c0ae42b98326 0x103c06382b90436 0xbb43fc89e50b02 0x150431b80150036)))) (q (q (q (w 0x443f74015852a 0x157c50583608023 0x71c1b181970037 0x542a085810afe) (w 0x1dca063c63704ba 0x6c0cb8107802e 0xae422c855e85db 0x1a9c19b86250326)) (q (w 0x18c0ae82d914fe 0x150417681c713ca 0x18dc12e8015052a 0x303c56a40c7818e) (w 0x150406380150036 0xe5c3db40158022 0x31c00a801b8c6e 0xcac6ba40158a82))) (q (q (w 0x40c1b140c7852a 0x542bd80c682bb 0x169c0e187f6802b 0x4414a86370436) (w 0xa541ab89f7002a 0x40c2a0863701ba 0x199c1de85f0818f 0x27d40c989e681bb)) (q (w 0x16240088263066a 0x542a08637038e 0x41a00ac2950cb2 0x56063801507ce) (w 0x156a063c32d0695 0x9762e581039f26 0x3e4c0818d470645 0xeea081c58b0a82))))))))) (q (q (q (q (q (q (q (q (w 0x3a8a15cc0db01c2 0x21aa1abc4d109ae 0x28221b0c0db01c2 0x17b2024c04b0092) (w 0x3dc055404b8b16 0xad414c801688b3 0xea22e5c2bb032e 0x370a018c36f0062)) (q (w 0x1b5c16385ed8c1a 0x1c9a312cb710166 0x14ec23c837d073a 0x153e2a7854b0c12) (w 0x19343018d2f0d65 0x2b6c1b68ee28d4f 0x2a0438c83cb0dae 0x15a416247278bbe))) (q (q (w 0x1c9c23782911772 0x23945b882d709da 0xe1415e87a70b42 0x110c39342d78dba) (w 0xc6c349872111be 0x16841c286dd05ae 0xe8a16bc2bd0f4e 0x100c1fb85c106de)) (q (w 0x2a621b7c5a10e82 0x1d9438c836f0756 0x6ea3b9c5a10e36 0xf2c3a083f70062) (w 0x1cd436b877315b6 0x1c9c472831d0e32 0x1e9c2d080eb08de 0x3752018c445057a)))) (q (q (q (w 0x1c9e1e58adb079a 0xdbc1fb8e9d0da1 0x11d422184451296 0x37a43b28a9508f6) (w 0xdbe38c871b0e2a 0x1dce47282511529 0x1ede26884d710c5 0x3dea33dc6b90cf5)) (q (w 0x1afc6b347ef8b1a 0x1fe63168ca28fef 0xf02044c22b0111 0x1594025422b8202) (w 0xf0628584048097 0x168a159c2b31b25 0x4342fa44058cc6 0x9c62878270821b))) (q (q (w 0x169a2d1c4d51499 0x3f46dd45a78c6e 0x4ce2d081328beb 0x27242cc0111641) (w 0x38c0c5409d81f2 0x114631b84508317 0x1a1a1b3cba906cd 0x4c0834687839e)) (q (w 0x2114462860e90b7 0x36a411389ba908b 0x133456d486d85fe 0xec432788cd076a) (w 0x38821dac7130ea2 0x133656d8da90606 0xd8c1b285ab0eed 0x1944254867686c7))))) (q (q (q (q (w 0x16ae5eb81d886cb 0x9442f983f70265 0x239454a85231502 0xb7c16e82c68be7) (w 0x1d4606f82ba85bf 0x1dde26884d71e79 0x4f21a1c3f90685 0xfd454a413d879e)) (q (w 0x2440a43f587ee 0x924128857490e3 0xe9c18683a490e7 0x85e27d821690fb) (w 0x13ee03b8e331165 0x12ba0eac39903a9 0xa7452844af85ca 0x1aa659c86a89143))) (q (q (w 0x98c1cc80631325 0x231653f840f0142 0x8bc3558d9d050d 0x238e1968353069e) (w 0x1b62473c32b14a1 0x13444248f182e6 0x524250873891ef 0x2c0c04a80ac8e73)) (q (w 0x13a446e833302aa 0x55c3cc852709c2 0x1a440a87991c02 0x229c21788d4812b) (w 0xda425e86e2815b 0x2b8a47ec3a90a46 0x2b447e84e1064a 0xa644a889f714e2)))) (q (q (q (w 0x20403e8767089e 0x221408b8069012a 0x1ef43fa8ac9114e 0x325472640958e72) (w 0x23f604a80ad8242 0x1ef43cc8e011af5 0x29c42f486c89207 0x68418c858919ca)) (q (w 0x240c55a82c9058e 0x1fd425e87db0732 0x34453863b08d6 0x22fc14b86210c2e) (w 0x212c40a8289150a 0x16d43cc4903852a 0xda401d80a11e4e 0x33dc2338a71061e))) (q (q (w 0x212c54288bf1206 0x18843118295052e 0x11ac3fa86170512 0x229c44280e7102a) (w 0x2d7c759403b801a 0x2c0c0ef45b58fea 0xe42da879900ee 0xadc538830902da)) (q (w 0x1ce440a803b056a 0x128404a8113110a 0xee04a8e4d11fa 0x1f9c31187e10ecd) (w 0x81445f8aab10c2 0x32dc48988d509d2 0x128c55e89090242 0x1ce4442803b11b2)))))) (q (q (q (q (q (w 0x256056811a8077 0x93a023c0470091 0x1d9a024c9bb0282 0x3542056c08100fa) (w 0x62e555818b0c46 0x81622684d119fd 0xea04ac0e30129 0x25424b889701c6)) (q (w 0x2561898d128077 0x20c223ec57d08f9 0x256c6d4457d9456 0x4c43ef45b58b7e) (w 0x12fc5b285251316 0x13a43b9413189d2 0x1d9e0e488208e73 0x1f7e2918af30bfd))) (q (q (w 0x19cc30286510ea5 0x10bc21484210afa 0x20c441688290c02 0x148c6f08c368853) (w 0x1fd60d285728afb 0x19442db8d591809 0x23f633b86790c06 0x1bba278c4f11045)) (q (w 0x242641889038392 0x1d34481c903105d 0x26a41e4474d9062 0x28dc33c81770ca2) (w 0x1e8a488c5b1169a 0x249e41989158672 0x11d2496ca2b0e99 0x20a448a492f90be)))) (q (q (q (w 0x20ca49dc74d1036 0x1284278853118a6 0x146c48844f19046 0x20a427084f1085e) (w 0x1fb420d85b11036 0xe7423a44f18e9a 0x19e448886050792 0xe763f685b1146e)) (q (w 0xe7425e88e9124d 0x13c421488230942 0x322430083f70836 0x16c4334881b1052) (w 0xb221cec7670e9a 0x31c4e688190166 0x744419865305ea 0x28dc577867902ee))) (q (q (w 0x206c4148b4d15b6 0x20841ce82690b62 0x24b40bbc74d0392 0x247427c874a8793) (w 0x24ec41943f791d2 0xf2441184a107ee 0x9cc3c18177097a 0x12841fb4177873a)) (q (w 0x1df441984bd0a8e 0x32221cec74d02ee 0x207a1e4c5b114f2 0x19443298d5906d6) (w 0x2fc440d839d146e 0xf242d88be302e2 0x18020b8c74d02ee 0x5c43c182730f3e))))) (q (q (q (q (w 0x30320b8c74d0b62 0x2834163417786fe 0xdde1bb8468873b 0x360a1e4c60b171d) (w 0x1a2c15e83950902 0xfde2738c46872b 0x15042c68f7d0d51 0x245441244298c6e)) (q (w 0x11ac40d88290852 0x71c3e844299066 0x2a8416780db09e3 0x128407c832b162a) (w 0x2c24416451b9046 0xde440f8467097a 0x188c0e387d101c2 0xc6451482d3059e))) (q (q (w 0x13a431b88e5101e 0x20c4419851b1042 0x5ac41781c90dde 0x22e409946a98a82) (w 0x1a62099c7cf1316 0x1314233899d06d2 0x38440f8133097a 0x188c14e81c70fa2)) (q (w 0xb4c1678dc90e72 0x5c409888e50632 0x281410e86a9104a 0x159440d88290f8e) (w 0x146c41084e90c6e 0x72437788310c9e 0x3e4419816b105e 0x1fec214882c8267)))) (q (q (q (w 0x1bbc41888210266 0x4ce0b5882f0392 0x8762c681890dcd 0x10a60df89230265) (w 0x8762c6821d13d1 0x146e0df827f03e1 0x146c02b80831681 0x16c4418451b8852)) (q (w 0x20bc41086ef0a9e 0xa743e8810f02d6 0x5b40c3882d1b1e 0x39c0df86370a36) (w 0x10a410e881f104a 0x1aca087c7c70266 0x86c0f585e9090a 0x3afc30e86210536))) (q (q (w 0x18dc3e3810f066e 0x43e21481bf0266 0x1fec0b8c1711059 0x1afc202421d821e) (w 0x3e4c6cb8e528853 0x86c4ec89c8890b 0x11e403a89308a37 0x2e470b875f074a)) (q (w 0x26dc4d587d106d2 0x71c1cc83b307e2 0x20a46bb858106fa 0x1fec09986371036) (w 0x20b408782bd0a82 0x20bc410881f0dde 0x103435d410f82d6 0x874412810f0af6))))))) (q (q (q (q (q (q (w 0x3f4491440d8266 0x43c2bd840d0732 0x43e10e88250266 0x1f44206c29d1249) (w 0x71c099854f9686 0x150431b810f0b12 0x12122bdc21d104a 0x198c4ec8485832a)) (q (w 0x3ac46de46998f8e 0x169c28d829b0882 0x1a643e38821090a 0x43c2c481c30af6) (w 0x87441285410c6e 0x12d423344418266 0x1a643598441089a 0x4cc2bd80e106f2))) (q (q (w 0x18dc08785890386 0x110610e88250a82 0x119c0ca84bd0365 0x1acc30d864d13b2) (w 0x153c3e383790a2a 0x70c0e384410572 0x18dc3e3810f0b12 0x150437788310266)) (q (w 0x874412816b105e 0x198c12e8e52821f 0x71c2bb87d11452 0x4cc2f385410c6e) (w 0x15043e3851b1246 0x43c2f4821d104a 0xb620d9cb430266 0x6cc311844f09e2)))) (q (q (q (w 0x208a0d9c6371686 0x17e47b0842f0942 0xde42ad85af07d2 0x9742bb8ac084bb) (w 0x1504311844d1ca6 0x209440f882d0ba2 0x43c2f381b3043a 0x16bc3e9425d8266)) (q (w 0x65425085611046 0xde412e851b08ca 0x17a441681b301c2 0x150440f810f0ba2) (w 0x4cc3e3821d104a 0x43e099833f0392 0x1bc4027844501d9 0x147c1d88a7711be))) (q (q (w 0xf5c1d840ed8846 0x2cc41e988208267 0x91c2ba41b386fa 0x132c33c421d8486) (w 0x131461985228487 0x1f5430e847c84bb 0x387c49289230922 0xb6619686390202)) (q (w 0x24b4294842f1059 0xf5c22180ec87a7 0x20a429188df11da 0x43c41382bd1036) (w 0x3b60e4882107a6 0x1a9c51b813d05c1 0x20b41d188330c66 0x3b4270851f09d2))))) (q (q (q (q (w 0x20843778b311062 0xcac40d88290392 0x43c413816b105e 0x3b640f892d07a6) (w 0x18742ba81a11581 0x1abc6e681b30ba2 0x43c4138633065a 0x11209ec0ed1046)) (q (w 0x72459a88211662 0x4f2022c10f104e 0x11441985070d7e 0x1662022c0ed1046) (w 0x3b62ad8561031e 0x9ba087cc431529 0xe142f2413d8b72 0x1d04399876f0376))) (q (q (w 0x6ce27384e31c5a 0x16b43b78c6d16d1 0x15f21e9c94b0e82 0x12f425f83d306fe) (w 0x17e412381b30a46 0x4f440d88290c02 0x6ce0228819085e 0x11c03a872101ad)) (q (w 0xdfc0bb84e70376 0x10bc5158522808f 0x381c12882ca81af 0x2ee4466826b0346) (w 0x6ec236835f08e6 0x35c2718e2d0e66 0x206c41481b3008e 0x10bc02287fb1032)))) (q (q (q (w 0xf641b6862481af 0x1c5409d87190b86 0x1804329836704d6 0x16dc29486730cf2) (w 0x10bc09e80d7098a 0x1fec40c881b1052 0x724410882d008a 0x1fec4118171103e)) (q (w 0x176409e8d7c81af 0x16d40234171885e 0x1074304847b0062 0x2a2c4ce8e2906fe) (w 0xcec12e881f02e2 0x1ce46e4813111ca 0x724327882109d2 0x206440d882901ae))) (q (q (w 0xc602287fb1046 0x20c2023c16b1205 0x36a2018c0470062 0x9744668d7d0e0e) (w 0x4c418d831d0806 0x20a4416842f11ca 0x193c274881f1036 0x1bbc41880451032)) (q (w 0x724410816b105e 0x139c29140479046 0x208c41680d78842 0x11ac37788311456) (w 0x5c6411816b105e 0x11ac37785471061 0xcc20bbc16b105e 0xe9c034811701b6)))))) (q (q (q (q (q (w 0x207c217852308e6 0x5dc41180e7105a 0x1e8a0d9c0310186 0x10bc0bb852902ae) (w 0xb32123c823105a 0x1b043ef8d03048a 0x19dc33c86070c9a 0x9d441382f50c5e)) (q (w 0xccc12387830252 0x206c3e3842f0366 0x11c41980451032 0x20bc23586ef1062) (w 0x5dc0b8882302d6 0x207c01881cf105a 0x11e25080318ece 0x9b40b8c91f0061))) (q (q (w 0x160c281853682ef 0xc40bb86bf02e2 0x5c641980310942 0x17e42ff82230245) (w 0xce4499811a8247 0x5c4416881b1052 0x130c3874177808e 0x584344871b1266)) (q (w 0x183c0238177104a 0x110c23b80e70582 0x239419d83c7076a 0x206c41484e111f2) (w 0x176c2b2864f0a32 0x11440c80310bb2 0x1d3441681c91042 0x32bc3c141b382e2)))) (q (q (q (w 0x30c3fd881f0d0e 0x345a061c82d02d6 0x207a123c7e30102 0x38414f87fb0d0e) (w 0x91c3c18c870fa2 0x30e416816b0186 0x185420c80a50b11 0x11a4232826d0b06)) (q (w 0x3dc070829f06f2 0x6cc2e880c31bfa 0x12842a08031008a 0x39c0bb40a58062) (w 0x1804603830505be 0x12f402385310836 0x2ec42d88a370672 0x20a40d980a5104a))) (q (q (w 0x193c02288191036 0x20b40b885db0e9a 0x16e426640478062 0x20846f48de709de) (w 0xc7454a80a58392 0x11c58c8e950636 0x11440c881b1052 0x193c41680310a32)) (q (w 0x292023c1710e9a 0xc428c881b1052 0xc6c3278e95014b 0x20b454a8b19063a) (w 0x11440c8171166a 0x2112023c74d008e 0x39c237829102ee 0x207c393839d076a))))) (q (q (q (q (w 0x206c414882109da 0x11c1be80310a32 0x17642ed864f0aca 0x239441680451032) (w 0x2082061c1c902e2 0x1c9c1da81c91192 0xc428c881b1052 0x17642ed804706fa)) (q (w 0xc6c40f882d02e2 0x11440c80c30d26 0x29454a403182e2 0xc6c18e8171105a) (w 0x193c0188b191d2a 0x20b40b880451032 0xc60b5882f1212 0x180c34b83070ecd))) (q (q (w 0xc44138b350ade 0x20640b8804706fa 0x10447364031808a 0x10f420380a2808b) (w 0x1f405a80b107c2 0x32543e44047812e 0x30e0d185aa814b 0x30ba0b5c9f50061)) (q (w 0x19ec61c84b509ba 0x5de4d6803082e3 0x278a0d9c3110061 0x64c15d41c9879e) (w 0x91e197832513ea 0x195c148831b05cd 0x18bc33186ac84db 0xa462f68b9e84eb)))) (q (q (q (w 0xb94348871b095d 0xb2e4cc82828583 0xdda166c0db020d 0x44c64a42e589ae) (w 0xcbe5af83528227 0x1ee2198cabd0061 0xd9e1458175132a 0x41a1b6c0f1020d)) (q (w 0x29ca06cccbb01b2 0x26043d543778d8e 0x9746be439d8c9e 0xf3e327886d11ca) (w 0x177c0d6845d04a5 0x94a1e9c31d0496 0xbe45de43d7973a 0x101e25e85ee87b3))) (q (q (w 0x12f43388f4308d1 0x246c5a982ba8823 0x532188c311178e 0x79220ac151082a) (w 0xc046d441e5851e 0x16402b82ce8833 0x8ee11d8f36883b 0xc2210c5af0831)) (q (w 0x1ca418f406780ce 0x2b6c12e85f28883 0x262c18182fb0262 0x1d42098c4c90c9e) (w 0x2444641918322 0xc0e004888885f7 0x76a23ec0091115 0x1c44220448582de)))))))) (q (q (q (q (q (q (w 0x1af42f8444191ca 0x15047778322895f 0x2132266c1990b16 0x162c4f044f19b92) (w 0x153e24f883c8a8f 0x2aaa2bac06302a9 0x125441d454f8a9e 0x13c42c587568af7)) (q (w 0x212c55584951076 0x153c3ce85d10a8e 0x3342278c58b0a82 0x3b622a3c1c71f2e) (w 0x40c00e454f92f6 0x28a406e866314f6 0x83410485410c52 0x35fa06ec015099a))) (q (q (w 0x102421e41038b9e 0x153c1ca86b6887b 0x15040df8d991b06 0x3741dd43958b16) (w 0x29fc1d98cd1136e 0x442c58541095e 0x37666c86bd0d86 0x98c53385470731)) (q (w 0x125406e81c30bd6 0x340ea40dd9556 0x26ac11b81990766 0x15043148ccd0646) (w 0x199c514400d8b16 0x40c08383bd041a 0xdd41bc81c70732 0x37400685810afe)))) (q (q (q (w 0x542c585410c52 0x283c66c86bd0d86 0x229a006c4f10b16 0x13e413a40dd8aa6) (w 0x41c14e89548207 0x320ccc01110ce 0x153a006c4f1072a 0x70e3108a550902)) (q (w 0x18a447986a505a2 0x163c1788a8d037e 0xb440e182ce83ab 0x163c54681bf0c52) (w 0x4431483468387 0x8de2c782f1037e 0x38640fb80571f29 0x35a40df8011046e))) (q (q (w 0x98c53f8a550c42 0x15e2c781d50386 0x4411b8e1902b9 0x37ec031858f037e) (w 0x163c0df805712ce 0x13a4638852280af 0x191435e815d909a 0x10bc314858f1096)) (q (w 0x15ec02b883d108e 0x3b6c02b883900ae 0x15946fa4057893e 0x104202bc0570b1e) (w 0x5d45a6881d019e 0x7561f0843c8387 0xd8a0fbc1c3168d 0x8de2258c3501b6))))) (q (q (q (q (w 0x8dc6b580e103f9 0x112c251800d0472 0x57211bc01101f6 0x212c251842f12e6) (w 0x3411b883b0016 0x20e4423883d00ae 0x7da0aec62914ca 0x2fd471042638b62)) (q (w 0x456203811484eb 0xc52168c8e702b9 0x1f0446b42f18946 0x1e521a3c4e109d2) (w 0x1ee461f815705e2 0x187400588d5068e 0x15c2bc88a305a2 0x8dc449400d801a))) (q (q (w 0xcb404a400d801a 0xb3c0e3801680af 0x128c07c88a11542 0x36006815d0656) (w 0x25675781c906e1 0x1eba0aec3011761 0xdfc1b742378602 0x128c6e0846285a3)) (q (w 0xd1e2718fa485e3 0x15721b1c5b110a9 0x15042c5804b174a 0x23c46e8363116a) (w 0x18a46518887085e 0xbc2025c5791152 0x23c0258031128e 0x12e1b484a311ae)))) (q (q (q (w 0x18a402583c5102d 0x244c2d889f28097 0x12f41b4863b116a 0x116c55588d70096) (w 0x12c22d86470096 0x8e43b6404b8c52 0x112c06d80e11972 0x7f602581fd092a)) (q (w 0x205a11cc1f70061 0x237446b85b103ee 0x251c6e08dac85e3 0x2c04782f10062) (w 0x12c19188b519d6 0x128c0fe8899011e 0x7f61b6811a8097 0x3a12178c4031af9))) (q (q (w 0x34cc44443239472 0x3fe07f810686c7 0x201a1b7ca651145 0x4821b8c5b103ee) (w 0x62c0718395992a 0x128c1b880310733 0x162c1b785791136 0xdc620b8629145e)) (q (w 0x18a41b88e3501b9 0x12941088f1e86e3 0xece2f38d148423 0x3663e6829901b1) (w 0x52e26c814b0a71 0x4da07fc0ff08a5 0xaf43d380c3173e 0x1c3209bc1750516)))))) (q (q (q (q (q (w 0xeee15e87a705fe 0x3d607f80f508a5 0xbac08380550299 0x3ec55086e11a86) (w 0x3fc4c2803081ff 0xd2c08d82f5019e 0x127400683c101f6 0x2a8460c80f481ff)) (q (w 0x127418c801101f6 0xf0606d801685d7 0x9a44dc89f9195e 0x7ea1e2c11b1542) (w 0x46c1e2844b0216 0x127417580ff01f6 0x3ec5dd40ff86e2 0x2a841e0811a83f7))) (q (q (w 0xbae22580fb0216 0x127455580ff115e 0x3fc5d5804a81ff 0x3fc17588d481ff) (w 0xc207fccdb093a 0x232c3de88b3026e 0x2aac44b88150076 0x105c00686291946)) (q (w 0x1fca1e0c4a301fe 0x3a4c52e43c59856 0x7dc40143e194be 0x250c1ca818a83ef) (w 0x21e444081f70062 0x7de55584170da6 0xc8a1cac6290a2d 0x16842ec85db0c9e)))) (q (q (q (w 0x101e15e87a71b92 0x24cc0c5803f08d1 0x12fc26284070062 0x13a429184bd0992) (w 0xe540258417001a 0x7dc2d88371085e 0x8e201fc3c10946 0x16c401f88050732)) (q (w 0xf0425180ff082e 0x46c1e28eec807f 0x1e3a0c5c121196e 0x1ec40838661195e) (w 0x13a40c580e101b6 0x2aac07f803f1116 0xe5402584a303ee 0xc201fc3c106e2))) (q (q (w 0x22bc408839906ce 0xf042518aab007e 0x26fa006c417001a 0xfe2d88c0b0ac6) (w 0x7f2025c6db0061 0xc207fccaf1942 0x16c440440e381c6 0x4e0098b168317)) (q (w 0x2e5c072837b1b81 0x7de13981de81cb 0x7600e801910b5 0x160211cc4270761) (w 0x4a1b3c585118a 0x176446640138032 0x135426e801c8033 0xdee3898f9886e3))))) (w 0xd421cac4f90039 0x10ec1ca43519e0a 0x1cac5390a66 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,10847144930335655264275),(4,16979533911),(5,139103523110999),(6,2040039),(8,163),(9,981900731069595794),(10,127008962437301),(11,80273342496881),(12,2576175538829833561149505236582446),(13,8560329705974398378119),(14,14631420108),(15,80273342496796),(23,2213857015963588902918),(24,1474612),(29,16912916604),(30,118758598549637),(31,7969660041314437996604),(34,15436669071),(35,123157114658951),(36,262463237633904823839481896966),(37,84672462872628),(38,4685981958111478079561),(43,1153061709319430317),(47,9408663730893022838934),(48,14496882823),(50,508950743660159024),(51,135252212465716),(54,508946894765039623),(56,9408965499556249600102),(60,1335399),(61,2656412220204165152772),(68,1207024624592855044),(71,17047003262),(72,262470492037476332791513972752),(73,112162870763652),(74,802222928890303891569534861316),(76,139104865755256),(78,1040434880297844881),(80,9076838540038198648975),(81,14899863687),(82,8117540269468389810310),(85,82473305383047),(86,1134987380178100348),(89,14647106643980540108804),(94,9445881513951700287676),(97,247725470450524196),(99,140200350507184),(100,100067639189659),(101,14161494171),(102,1153045214430691535),(107,508960090381541455),(108,68917036674622785361838176),(110,138555176222816),(113,1220660),(114,120960776052869),(118,74962108715263623284949125),(122,8523395679932774629508),(127,118759403716753),(129,9445881510652964200638),(130,74961370777932934717407352),(131,9798992004),(132,140200014946439),(133,1040450275608510599),(134,14429905074),(135,1002769819828112259811612655682),(137,99515936874629),(138,7969556445325311778857),(142,1002763471676183598563062243394),(145,279807698249605407915045617680),(146,436900846270390289),(148,31133049948873632766033936),(151,887284450722586697),(152,2576175536713696800434196635353117),(153,1010191112391524742975638306882),(155,32040260853933970167242781),(158,563012081197359145),(160,262463237855265752723526688774),(161,15101190279),(163,270246217769000979),(164,15033868457),(165,1153060608130425048),(167,62128782958640),(173,222108194734179),(174,4686036006804832821277),(175,218259904036963),(176,224307217989731),(177,140204713033911),(179,15503990999),(180,68726725288027),(181,103915527094324),(184,9408979009807993725014),(187,125906632122420),(190,486444291670253573),(192,10773348923201055662084),(193,126113435359428612),(197,8412471971076014710824),(198,563003284903239712),(200,103366241132677),(204,9408726791184349970564),(205,9076622338665963864214),(206,563000534513254429),(207,7181443145),(216,262460819745340580137078677510),(217,16980090932),(218,88859811120687052333850660),(220,16980386007),(221,11953940563712092479558),(224,262472003489930288054682533909),(225,65286606431652692009328681),(226,539028040540329225041730897541738329587716),(228,68727664648261),(229,1035923583082487942),(230,70126183859670450447646854),(234,131406673617037),(240,508967238280781841),(242,549493036447866899),(243,2150158273491089243907087965470759),(245,631419243840446821342454792354),(246,1143983582973763637),(247,140202833797328),(251,508929300297293832),(253,118761685901510),(254,118757189009540),(257,972859986105671716),(258,15101288629),(259,1806001728584532012),(261,69826370822199),(263,508950742452011053),(264,1153058408905818317),(266,212945636320753039272520499204),(267,140752589643992),(268,427889798859579414),(269,102266259734690),(270,56629546852399),(271,62127776047141),(277,100615448461398),(280,418865005472260125),(282,13221798029),(283,1008875042450677813),(284,1010191111911868859714204352529),(285,1044961022799487149),(287,666585524160569353),(289,563009332217085981),(291,1031429330176327828),(293,30239925592079),(295,30240126828564),(298,118760409899029),(299,436900845800628241),(302,563017030140936269),(304,563012082606710829),(305,7969556451925133008937),(306,126458267099270),(310,571990141984759834),(311,508966136889843753),(312,9445881502405955821775),(314,2150185510892663882269600275267612),(315,33853833920188962826453008),(317,34155733495842074677125149),(321,3468379714419549061124),(328,391853303446970375),(335,118758598410373),(336,67625804152854),(338,4501446951832683716645),(345,139104932503700),(348,113810326331526),(352,37481238784529428497416236),(357,28412966742138080242868228),(358,10000318596),(359,104465886920854),(360,1416267479403036632132161567823651467765858348),(363,314474553005990649944881946668),(364,1148539965200064680),(367,33539064520726),(368,17614299425299583302691257629165535298),(369,65287454743161263509250057),(370,1013428677172691077),(372,77380661434359819607441570),(373,127008090284145),(374,70126147164347283568476294),(375,88859848194340626935234600),(376,172882219891435474867188310754404501741612),(377,1108009767241474203),(381,1139537163924217958),(385,1139533865389334624),(386,32038784983802034472189980),(387,4058747614811174461495),(390,1459221260285812740),(392,1148557008502694036),(394,14496702576),(400,1765480327390117934),(401,170161456479584663999728471862468642512942),(402,12819202210),(403,140200551743650),(404,22542538678277),(407,1153025970695061649),(408,140754199838772),(410,105015642783906),(411,1148522920622260386),(412,38388006967747942472499229),(413,69825297080375),(414,1031423832416747653),(416,1148555360443424943),(417,69827377619015),(419,53332421566486),(422,508960090515800137),(424,9445588753030168019024),(426,9445304991619027361893),(427,1013431426019033128),(428,123314603001751481291939888),(429,8264965573579589288023),(431,30226798351064124178899015),(432,136349442162808),(433,1121523864926158934),(434,68725852823612),(435,628947897455209185318002147494),(438,10134536324),(439,136905707356256),(440,16980353230),(441,1459221259950268420),(443,16711950519),(445,262473514794756239832709087236),(448,63475837468670134038831197),(453,1031446924644434117),(454,572025877991931983),(455,98531217821736868141146180),(457,999917878962151559),(458,77380661308244735987138705),(461,126457663250566),(462,572025878662938677),(472,15053020595190753755202),(473,9445881510652964102334),(474,172884213875445636268416117091897860112430),(476,140754603065569),(477,2535563662182935433296210846433284),(479,7181492294),(481,876641),(484,463909248217538601),(485,51132458672198),(487,21104029996758604189170456233704349749),(489,572013781216280623),(490,21104030014093391959391525982865735735),(491,38387453335714109019439118),(492,68725651234869),(496,1153061704487420049),(497,118761350340756),(498,4169428084752130842632),(499,125906363785349),(502,79172354187345),(503,4787215711312213236697871265726632),(506,69827377635407),(507,436896997912944672),(510,38387453479846891496267846),(512,17181958320),(513,572019280922140745),(514,1153061707440677047),(517,8302025743848468627606),(518,140200014692499),(522,113812205420694),(524,572025879400980509),(526,104465886683271),(528,1067422939064213533),(532,140202833830071),(533,563003284902903825),(534,7181492262),(539,2271892347914856037619194541916176),(544,314474552821482660866946351148),(548,1751951388109856789),(552,74962182506742967994728631),(554,563009333156831302),(556,9933299847),(558,56628540219439),(574,1139536064412590180),(575,990907376675520598),(578,238715522014035976),(579,963850594338021462),(580,999917878962077846),(582,74357424381469331744276617),(583,119859049816219),(588,1747412049991974916),(597,1010196854899879905402200621122),(598,118209782268051),(601,17046528094),(605,120411020026004),(615,2535603291981519605144082547425326),(617,2150098843603716459575852614696964),(621,9445872500154570481852),(623,963863238788849750),(634,8597155631329501946004),(637,623990693146671014605163405329),(646,1499302),(653,631419243840500862888850063522),(656,2535563671855190644012429787316228),(662,1121518367771648162),(663,14647165198473687015494),(671,614087476687336513379884146705),(674,454896551404675113),(676,123709756735696),(678,1013430876934627473),(681,16711950460),(682,1108005919353659542),(684,797199263834316873),(691,4501505510174121058354),(698,999908531435061383),(707,125906229469331),(715,139654017433791),(718,4169401060405856100425),(721,9445872504553489522904),(724,16980385975),(726,68726724984891),(733,65799361937179488204363274760380432425),(736,13429734148748914294828),(738,307042076661112988414421516332),(740,572019281593229374),(741,8449455562004655816817),(742,20771479616315401206964439781539463174),(743,138554371571884),(752,110621398517234025747955790),(753,4685936917166730846263),(754,13503584176538181550126),(759,4612140932571314167849),(762,118761685704839),(763,802222928558244470100425490481),(766,69219305189674169667272909),(800,562979093835259945),(801,130305819648181),(812,1040435979809603719),(813,563000534513369133),(816,563003286043729937),(829,140204712779959),(830,1144033062608240766),(831,463924641380319239),(833,9371918885171397427326),(835,9150616447001911697425),(836,1031448024223162516),(838,1416251145350842234205020179713939033307627524),(839,1148557008704086178),(846,9482775003198496850098),(847,77682892857727284460273842),(848,1148555360645005502),(853,77380661420849018577420432),(855,1153061708313116862),(856,125355601207437),(858,8275485590898055752009130818682912),(861,9408911456361728368806),(864,37783470270965980770877486),(869,1751936540138848260),(870,12617965744),(871,1769950938648330244),(872,1787965337157812228),(873,125352715067464),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(878,56630687752199),(879,2535581007852144903101537122107421),(880,14497276040),(881,120960373522613),(882,3350797),(884,3252501),(889,118760410620051),(890,3350811),(894,3318049),(896,3219749),(897,3252517),(901,3252519),(903,563012082002665501),(904,1769972931565568044),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(910,4612194980714175078429),(911,70126220505421030774784055),(912,51682885427219),(913,16913375373),(914,37480611392548597035008028),(915,572025877320769606),(918,20605184021130399021559871264281214982),(920,3219781),(921,3252549),(922,3318085),(924,572025878663061551),(925,3252551),(926,38085074302354262623354902),(927,9408979014206107541666),(928,14942340130748496445506),(929,14610298737421724516418),(930,1062975421308764293),(931,2535581006038571652189612952322077),(932,140204712960173),(935,3187055),(936,103366241058949),(937,2150187986168168849249794175631432),(940,631423777459952433327488295118),(941,756685010740740136),(942,2089209),(943,153825243883983492761725020421144304754694),(944,277331515939669825596911108140),(945,77078356178959722744570018),(950,1143994578694602878),(953,69827377741871),(954,963850593599782998),(955,123709890871368),(956,38387564200849228427616297),(959,77380661308245835498774718),(963,1335348),(964,2150170653798176453410861072367660),(969,6752183940748373975134),(979,1491011),(980,453124442385416930754709610566),(987,1117016417478754424),(994,56631426015279),(997,21104030011616605038841566175724806188),(998,1008886589873487968),(1001,508967238280945737),(1003,68726255132717),(1005,138553499295951),(1007,5172633493306766826251792895574064),(1008,118761349783685),(1011,125358822563987),(1012,77078245480472634096861318),(1013,4685981958111276490793),(1015,127008962322565),(1017,120960775692421),(1018,463924642386927657),(1019,140202833731759),(1020,139104932790455),(1024,463926290647785513),(1045,26391030702085),(1050,1153060607324987597),(1051,1031448572636463213),(1058,2474706541639984282934696663859250),(1063,67),(1064,69218973049151613246545970),(1066,486444289657053225),(1068,1153061707238965398),(1070,756666866315436072),(1071,62129655373895),(1072,8412530547011919970441),(1073,1117012568181407864),(1074,1008862947822985287),(1075,887309742778802308),(1077,1116972980930379896),(1078,572025875844210733),(1079,1116993323036344440),(1080,756672915240050728),(1081,56629546967087),(1086,11953940559863398596612),(1087,153825243944818340661019213899207897399302),(1096,8264636797612181872678),(1104,136901949841555),(1110,21103644531929143198848045331077283846),(1126,309519165997544756919495245870),(1128,122058073088168),(1135,463922444504809545),(1136,436896998114320454),(1137,9445881518896482418832),(1138,69827377741886),(1141,9408812373322977894598),(1142,463922444504735766),(1143,126112335646474244),(1144,123615100264526885496700934),(1146,572025879736934462),(1147,76167012667224843346518103),(1149,51682885394454),(1150,20771479601467979749581632342684287020),(1151,34088551882774),(1152,1153061709319864540),(1154,2089175),(1155,10134519894),(1157,60480052568134),(1158,14563606600),(1159,140204712886460),(1161,141295700902008),(1163,140198068535438),(1164,454892702778236933),(1166,1148541614937571544),(1167,140202833838296),(1168,14563409992),(1169,140200014823574),(1170,140200014921878),(1172,1148554259522584696),(1173,572017632124526614),(1175,4169450601101000327247),(1177,9999646748),(1178,135802303979668),(1179,3173137230899041058820),(1180,102266461036706),(1183,136905774579798),(1184,92368976379944),(1186,136349442048052),(1189,262470492037476332793191841836),(1192,12617949331),(1197,55531914371117),(1202,572010484829126688),(1205,1153051812037230782),(1207,69825498669118),(1208,116010759012502),(1209,17114800344),(1210,1153045214161248337),(1211,1153061707440652496),(1216,563017030140600349),(1217,74961813094420552090353724),(1218,32989040254996),(1219,121504424476732),(1221,69827377725500),(1222,137997098647612),(1224,5152286701149666042906178862850184),(1228,423386197420032007),(1229,508960090515644448),(1230,2271904730338006202848682145497134),(1234,34088551882790),(1235,9445881522749001547998),(1237,9298203974172413624516),(1239,454892702644117542),(1240,115461875466333),(1241,9408947493956987838614),(1244,563012082606932016),(1245,32989040255012),(1246,11990861078954968186946),(1247,563012082606768164),(1250,9408947487359716966578),(1255,16912310364),(1257,140750240481341),(1258,1026920778988101686),(1259,508960090381426720),(1261,508960089106333704),(1262,30240126844950),(1269,130306959974522),(1270,70126147164337931746328584),(1271,508960089106333764),(1274,103915996954786),(1276,79172421296209),(1279,12751183921),(1280,68723436593188),(1281,9408965512754617868478),(1283,118761349423125),(1285,1044961022799282309),(1288,123155436830816),(1289,1148555359369806007),(1290,454892702174330888),(1291,563000534983155732),(1295,572025878662783005),(1296,508950742586228783),(1298,1031445275443626117),(1299,9371909852130196578344),(1303,16712122600),(1306,75321915809862),(1307,563017031214735452),(1308,563017031214342189),(1309,10067542025),(1310,860244157368016937),(1311,113260906021007),(1312,67626274054214),(1314,4612194978517903548445),(1319,118761685811348),(1321,77380661434360919588855928),(1323,140754200477921),(1324,60480052420678),(1325,495452589698629654),(1326,1153025970359517329),(1328,454892702778163205),(1334,9408852890874270728340),(1339,463922444504735782),(1342,6678387956154769383516),(1344,314470321470415540720478142508),(1345,56630419439654),(1346,463901001544704022),(1347,495452588557656105),(1353,12148162724),(1354,69827377872990),(1355,262473513614020486333089488900),(1358,609136323133165828765366542398),(1359,3800484190580187258921),(1360,14496743557),(1362,16577659013),(1366,12617949362),(1367,508946894630821896),(1370,140749636386961),(1372,127005875388591),(1373,15100706951),(1376,140200014921894),(1382,118761350267061),(1383,572025879736934494),(1385,124806717800596),(1389,69827377856604),(1390,360328106927792145),(1391,1143993478645424169),(1392,4058747614811375722537),(1394,1108016912255041711),(1395,2150187981331801415933833607741446),(1398,6752080344761731047497),(1402,122058073038998),(1403,17114259622),(1404,508966136420106257),(1405,56631627399206),(1408,140200014946454),(1409,1134986279256465449),(1412,4685981954812607651913),(1414,1139534415280095380),(1415,139100905914530),(1417,12282282134),(1418,14497013908),(1420,69827377872958),(1421,17114259634),(1422,17114259637),(1423,1130533264211607716),(1425,1153061709319733421),(1427,542270936400149693301561327748),(1429,118759403888787),(1430,9408663734191759048854),(1431,92368977051688),(1435,76170776262411082653565061),(1438,633901773896644841369205670098),(1439,824251100920053800),(1443,4612194980714644938793),(1444,103366241173637),(1447,508960089106317320),(1455,102266460979345),(1456,4685981958111746252841),(1462,1044962122512236653),(1463,1116994974048518160),(1464,47832917008403),(1465,135252212596886),(1466,572010485097168925),(1467,17114833111),(1468,12818825270),(1473,614085361878975596496977690744),(1475,1026918033095172228),(1479,463924642386993193),(1481,9445881522749269713084),(1482,77380661434360918045065336),(1484,1139547059999326328),(1487,391843407506776071),(1488,1144034165945630846),(1489,1148557009710989502),(1492,7584178256),(1494,572019282331623504),(1495,16912310332),(1498,4649056922774018572332),(1499,8389484636),(1500,563003834994483255),(1503,68725651234845),(1504,963839046244343894),(1505,508963389318750249),(1506,69827176046639),(1507,140204713017532),(1509,486444287844851717),(1514,30239858483222),(1517,68725651152941),(1519,56631425687559),(1520,56631627227183),(1524,1148555359436914863),(1526,454917440850272261),(1532,8523702366),(1534,141295700902000),(1536,463918595744276548),(1538,495452590436966473),(1540,118210252169382),(1545,77078245480477032680243350),(1550,972895723387936791),(1551,38085074311364760614322205),(1552,69826370846779),(1554,53332421533776),(1555,2271899778577775274351287710793772),(1559,981902380337037398),(1560,9408947493957323702462),(1563,66496380738436621734060102),(1564,140204712902839),(1568,8412697201091672653972),(1569,122408425186410819356295234),(1570,119688342092277903713206338),(1571,436900846203641888),(1573,906210194089666827543604756526),(1575,572024230469156911),(1576,138000857333908),(1577,121504558719084),(1582,486444291670548557),(1584,609136625549358428175966994566),(1591,756673463385301032),(1593,563005485335814217),(1597,68725651431484),(1599,124807321936022),(1603,14496743571),(1604,563012083211083824),(1605,92369111253032),(1609,14497054901),(1610,118759403626629),(1612,123155302629472),(1614,17114833079),(1615,1148557009711120574),(1621,972869888422060072),(1622,14496899207),(1623,14496702599),(1624,508963389319012425),(1625,1076457629264707728),(1627,14496727175),(1629,8412530547011919970436),(1631,9335178522162772713645),(1633,508946893221715985),(1634,55313042283370591749333065),(1635,572025879736918108),(1637,82473305383045),(1639,55012323650655255618715782),(1641,508966138030923824),(1645,16980582615),(1648,120960776331460),(1649,311992929976338370547801489474),(1650,855787295776981137),(1651,463918595878494230),(1654,81917643251765),(1655,47832447107091),(1656,136904298971356),(1657,120960776290437),(1658,463904850171043881),(1659,8117513251720191443078),(1660,17181909238),(1661,1121522765952377038),(1663,123709823795381),(1664,16980041909),(1665,62127776063527),(1666,14765711541),(1667,123709958095056),(1670,75319768064038),(1671,1013431976714764369),(1676,9445746394416597680278),(1677,10134519862),(1684,9076770979996205965462),(1685,136904298381460),(1686,92918800089233),(1689,16712007905),(1692,91816133935174),(1693,130307430326444),(1703,103365905580194),(1705,1139534415682830552),(1706,15100706952),(1707,562980193548083220),(1708,279808000370424893023302664236),(1710,563009333559263261),(1712,1153061706366836926),(1713,1108001519562055830),(1719,423386197419933718),(1720,139654017433777),(1721,116011228913830),(1724,17181909175),(1725,436899746758762513),(1726,2576128490155799620174094440783916),(1728,563000534983155748),(1730,4612235519709502054470),(1732,170161456337575601869779096912309474443270),(1734,4612194981816908029993),(1738,563017029805056045),(1741,16040902799),(1743,391858251249369095),(1744,1130507972356915350),(1746,279807395833728110513388732462),(1747,563003284634443793),(1748,69827377856572),(1752,15100608645),(1753,8264965586775809491040),(1754,12282405028),(1756,563012082607030308),(1758,631424986976139899957829845014),(1760,116010624778388),(1761,391858252457369607),(1763,4686036006804967399511),(1764,572025879535558743),(1765,17181909224),(1772,508960090515283985),(1773,999917878961578119),(1778,9150233644883486449693),(1780,2576128491667288936085707345477676),(1782,97315973308454),(1783,124809335308436),(1785,14563606614),(1787,252559716987521837668862312452),(1788,262463237744553761983627837444),(1791,8412679160296561352741),(1792,1134986279256858705),(1793,2028404386586195586886435954900998),(1795,508967237542551600),(1798,1008926177124515936),(1801,572013781216305199),(1802,454892702778335252),(1803,391853304319385607),(1808,262472305979671133941301526556),(1811,572024230469533775),(1814,119687567288493311217205314),(1815,125906229543045),(1816,77078245444448234050519202),(1817,454892702644117512),(1818,16980582646),(1820,508967236200374320),(1821,572025878663061566),(1823,12282134664),(1826,906210194089666827543739220009),(1830,138548599619708),(1832,1108003718115508390),(1834,14497013907),(1835,14496718984),(1838,328789163828871185),(1840,17614218290707897049534109230584750124),(1841,463901001746030614),(1844,118757323317383),(1847,1062975421309026341),(1848,454916893846347846),(1849,563003286044237904),(1850,1035947774888738918),(1851,572024229798355023),(1852,572013783632502857),(1853,283753167957860360),(1855,141304357847136),(1856,68726725271643),(1857,68726724976693),(1860,62129789599789),(1861,119989097659022580941733892),(1863,262474118076930293647676858374),(1866,563017031214809165),(1868,140204712468642),(1869,980482667179396270340092207132),(1877,1153061707239112815),(1879,563012082606833700),(1885,119860593524764),(1889,140754468282530),(1891,391858252457476103),(1893,490925348289396781),(1894,572019282331172911),(1899,574473998380395573308752715798),(1902,136349576364152),(1903,9150598490336890331256),(1904,1148554259388268664),(1919,9445872513899338104994),(1923,77078245480481431733387414),(1926,139648111247486),(1928,1121531562515169449),(1932,9445881522747994783951),(1934,37480611392548597034950684),(1935,1153058408905818320),(1937,1044961022799544357),(1940,1148557008569884834),(1942,311994441502579288907440308268),(1943,4169401049959085973521),(1945,2150098844208105591414070947512326),(1946,131407076245671),(1951,8781505959783715422247),(1952,14497013896),(1956,7674764372902818226318),(1957,28412966863737468869582852),(1960,328789163828887559),(1963,1139532215585407016),(1976,127005875339414),(1977,999912929481638033),(1978,140754468741327),(1979,1139536614974398628),(1980,508967238280781897),(1984,4169419074803425943564),(1986,14905446626656480772125),(1988,32989308690452),(1989,69822218338743175975985174),(1993,125908712800453),(1998,17614035657403322253988199937570127876),(2000,91812912341014),(2003,69825095983126),(2007,279253417023889449),(2008,571987392802971689),(2009,17614238568165740544017971682778382365),(2015,122106193731488467680346156),(2017,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6617f8ecb0ce9 0x35ea1e0c6c706a9 0x21c72b43c58992 0x10e40a18017080f) (w 0x5e299853706ae 0xd5c208cf9308c1 0x105c2828016882f 0x18543258595154a)) (q (w 0x3452b849f042e 0x6ea00bc6c71022 0x200a213c5b10b6e 0x324c018443d93ae) (w 0x32bc5978caa88a7 0x201c3d081570f02 0x33ea240c4a3002e 0x1384513852d0fb6))) (q (q (w 0x1f0c3d084c90a4a 0x120400688070cd2 0x2052240c0170eba 0x200a240c48119b6) (w 0x202c3ae8817009a 0x5c4038811001a 0x269a00bc481100a 0x18c428788eb081e)) (q (w 0x14247c98d3a881f 0x24041748b2308c2 0x18c4225840f1eae 0x1f0c35c8009100a) (w 0x205a174c0171026 0x16f43a14481920a 0x34c6cf86d11c06 0x19e4302865101a2)))) (q (q (q (w 0xc0432d8677130a 0x3fc3c044958516 0xba440a88031b4e 0xc406b8494893f) (w 0x20343ff8811093e 0x33c17488150992 0xc44a0849e895f 0xba440a84af1aae)) (q (w 0x19dc1f98a4085d3 0x20121f9c301092a 0xba640b848105d2 0x148a240c0fb0235) (w 0x2fa224fc4c910ba 0xbd44fa86770c9a 0x4a422c880b0b96 0x20246d3842f0f02))) (q (q (w 0xc44a08a7d1006 0x127c27084e7092a 0x201443884c91022 0x204c3e1880d0ffe) (w 0x205c1748497002e 0xe061c0803085d3 0x1e82257cbd51441 0x31bc40a42e985d2)) (q (w 0x2ddc0048804899b 0x1334278c0171026 0x1ff428982d8899b 0x19e4505818a85b3) (w 0xc0414e82330eb6 0x66c04e81c70aee 0xc4492892318fe 0x234407c8af51e0e))))) (q (q (q (q (w 0x20543e181570f02 0xcb440886b31872 0x62e408843d0c66 0xbd41808b490061) (w 0x19344928677167e 0x30e440a818b0c3a 0x34c7a584768317 0xa2433b82ab0c0a)) (q (w 0x205401889250602 0x13842788b1d01f2 0x201426687fd0316 0x1454609418b85b2) (w 0x8ce28a8f728337 0x205c174818b0f41 0x62c0f788068317 0x14ec4d542d9902e))) (q (q (w 0x16642d88c051012 0x200c1d985fb1016 0x14d426b835708b6 0x204c43886690a6e) (w 0x201c283881685d3 0x274c47e443d8316 0xecc174880b04d2 0x1744401870f177e)) (q (w 0x14d435784bd06ae 0x205c35f87ff087a 0xb6440288710f42 0x5c409818b100e) (w 0xd4a16cc8170666 0x1abc2e885ff04d2 0x14ac20d88170d7e 0xccc0c5880705b2)))) (q (q (q (w 0xd5c48f42e9902e 0x201c35f83331ac2 0x205c17482d90316 0x17d43fe418b9022) (w 0xba619c87a085b3 0x8c416c43b39012 0x180c34b42d9965e 0x5542e9856f0632)) (q (w 0x18d41be80451016 0x138407d848b0912 0xb64018443d8316 0x148c25e8d0508c6) (w 0x200c217843d1336 0xb663d084970896 0x10f659784970901 0x116e1de85090eb1))) (q (q (w 0x32ea14cc2990061 0x3946e086490aae 0x118c311861508d2 0x128407e8e6881cb) (w 0xb92245c7fd165e 0x17fa172c4a101c2 0x232a266c5db178a 0x10bc09e44f18012)) (q (w 0xea21dac94b076a 0x11e227cc1c9084a 0x21cc3af88450182 0x32241cf83a10da2) (w 0x313c26685bb1d2a 0x193c10085db178a 0x213c03a806f0806 0x1384683889e8183)))))) (q (q (q (q (q (w 0x2ea4259819f0836 0x21540b081e4833f 0x174c13783050e36 0x72474a84250996) (w 0x67c2dd83b50da2 0x23346d48adb097a 0x100c327868b0182 0x306427807500de)) (q (w 0x81c059872b063d 0x11dc1cf813d0e2a 0x13b423a88e50ee6 0x1d406083af0886) (w 0xc043d640c1909e 0xbd46498031033f 0x80625086770393 0x722137c30108a5))) (q (q (w 0x225c1b288970942 0x13646a941c989da 0x72625084e10392 0x9c60f786bf04e1) (w 0xc20c2c1850061 0xad401842b7856e 0xc161848030856b 0xc2184c30f0061)) (q (w 0x37c01842bb8576 0xa5614a803081bf 0xc2187c2a3062d 0xa5c01842b18562) (w 0x64e0c98030852f 0x3220cbc1970061 0x2c0401840c98546 0xc7e5668030862f)))) (q (q (q (w 0xc219ec33d0061 0x2b4c01843af94ba 0x12ce4308030876b 0xc2266c7e70061) (w 0x33dc01844ed956a 0x144e67f80308a1f 0xc228bcd010061 0x2a4c01842b38566)) (q (w 0x14ae2c380308a4b 0xc2296c9350061 0x2cac01841498292 0xf9e1f380308a67) (w 0xc229aca6d0061 0x2ab4018454794fa 0x13d627a80308a9f 0xc22b1c6e30061))) (q (q (w 0x32ec01845798c86 0x15f637980308af7 0xc22bfc9510061 0x5401841098212) (w 0xbb61768030802b 0xc2151c2a307dd 0x38bc01843ef8b96 0x81610280308b07)) (q (w 0xc201dc03b0061 0x3704018458798a2 0x163e3a880308b17 0xc22d3cc950061) (w 0x91c01845ab9b6a 0x6460c88030848f 0xc2089c1130061 0xc4401840a5814a))))) (q (q (q (q (w 0x36606c80308623 0xc21f0c3e10061 0x39401840ff81fe 0x112405f84988063) (w 0x112624d845a81cb 0xe9a22dc26b1ea1 0x45a24cc3f50686 0x1a1a2dac3531bda)) (q (w 0x262c44c45bb8c76 0x172e06d84de8b87 0x22b22efccd31111 0x287c44445e78636) (w 0xcb435f877e8bd7 0x18415c45038a06 0x802030c11b059e 0x3846aa87f3097a))) (q (q (w 0x193c3ec80610456 0x80644c85a9112e 0x67e25e819f0ced 0x17b644583390f59) (w 0x214c46684190f59 0x2c522f8c5db0bb2 0xbe414682ab019e 0x16a444b84a10be2)) (q (w 0x224c2e9888d002a 0x8ac6b145f19112 0x747c982e508c2 0x72447283190402) (w 0x540cf85f1094e 0x225c327868b0942 0x174c44686370b52 0x223c2f688891126)))) (q (q (q (w 0x16a444b889310a6 0x1543ba40159112 0x2c540aa8aa101b6 0x138425080f91e82) (w 0x5458c8a950632 0x5644485a9112e 0xe54115805f11c5 0x8bc00e84d705ca)) (q (w 0x140c1a78353080a 0x1284319832d0d7e 0x15400a889880ab 0x118a00ac7d91112) (w 0x1284226820519da 0x113c65b877480ab 0x1284234846306f2 0x6040d3845a80bf))) (q (q (w 0x1d041d887050db2 0x34432885b70d82 0x1eb432d86770cf2 0x17c25e84d9112e) (w 0x150c344801d07e2 0x33c2508853111e 0x261414582a90052 0x17e28c80151076)) (q (w 0xfc44b86c50295 0x261406784a11116 0x17c28c80151076 0x27c13e8f48807f) (w 0x135c0438f930872 0x294266852b0afa 0x46c65b81130eea 0x38c229816b1aaa))))))) (q (q (q (q (q (q (w 0xfe25087d9007e 0x20ec01f84d100a9 0x7201fc519002a 0x15636284db019a) (w 0x148a02fc4c90929 0x169402f84e707e6 0xaf43d384c90cee 0x112c208405f8602)) (q (w 0xfa42b0409f8926 0xdd431182b108ce 0x134c7a886d6814b 0x67e30488de819b) (w 0x285a0d3c0e11449 0x3b5c23d41c98602 0xf2416242019ade 0xe566be8b18845f))) (q (q (w 0x10aa15bc617056d 0x6a411743c982ae 0xc647558a86845f 0x1ae402b43f1845e) (w 0x7bc1ee891c80af 0x27fc2a241ef89fe 0x1a1c44943dd9c66 0xf7444583f38c76)) (q (w 0x8ac18b43dd8632 0x52426f8d548457 0x30ba202c0e30a56 0x81425086890fee) (w 0x2fa4446420581c6 0x1b042918cb109c2 0x180c33c8893085e 0x132443a86770c9a)))) (q (q (q (w 0x8143d688971112 0xbd40b581b30482 0xd2a102c8530fb2 0x16ec43a427d84fa) (w 0xd2c12d86a1112a 0x86c13e878b1126 0x64c30e8297064e 0x1f6410282bb056a)) (q (w 0x816202880501c6 0x9cc12dce5d10e9 0xaec0b6889304fb 0x11643c5442b81c6) (w 0x15fc0cb87750856 0x101440280e30576 0x13242898888880b 0xbd410285c3097a))) (q (q (w 0x10ae0d988970f5a 0x170c2648abb1111 0x188c22785830eea 0xbd410280e30856) (w 0x10140d988970f5a 0x1016483811a840b 0x121c47f83dd0f15 0x48440280e700d2)) (q (w 0x2c5441d829f0236 0x1014102800f10ea 0x16bc01a8560801f 0x222421785f90242) (w 0x21d436388930ba6 0x25cc67c888d1132 0x187c0078895001a 0x10141bc84650c2a))))) (q (q (q (q (w 0xf7615b8646801f 0x20ec1ee80e71cc5 0x201400a86c71a56 0x129401980350106) (w 0xf76006888d1112 0xf7425280e10241 0xf042a943dd8a32 0x222c006888d1126)) (q (w 0x24fc52b43c1912a 0xf0644a86c70782 0x241c1348d0d023d 0x193c34b831906a6) (w 0x6a436383dd094a 0x201428c80151076 0x154c006888d0ba6 0x12944b988991126))) (q (q (w 0x16441b143dd912a 0x225428c83c107ba 0x21d42178bac86c7 0x1af444c83631112) (w 0x224c006888d0b62 0x3c444458cf9112a 0xf0644a84a3112a 0x22541e08e35112d)) (q (w 0x1f643618ec28783 0x16446e543dd912a 0xf7444b83551116 0x24fc006888d1126) (w 0x46a1aac8950782 0xd5431f811f0b96 0x7321eec3c1112a 0x241c07b84df007a)))) (q (q (q (w 0x18b400683dd01e2 0x22541aa863d0c7e 0x128c018403d8782 0x222425e84c91266) (w 0xc644a803d06c6 0x7362598299090d 0xace44a80e30565 0xd5644a84a308a5)) (q (w 0xcc644a803d0661 0x225c32780310ced 0x222a018c8990566 0x1af401842b3840a) (w 0x22541aa82f50662 0xc41b185ea8063 0x225425189731132 0x5342d1812c8663))) (q (q (w 0x80c12c80db1bfe 0x9a4587830b0236 0xc641a9834f120e 0x372c552883b19ea) (w 0x225c3618e350ff2 0x22343ec84a30662 0x225401e8805001a 0x241a018c7ad0062)) (q (w 0x16c4696888b0fde 0x1d1c33c878b111a 0xfc44484c91b4e 0x26143d680cf10ea) (w 0x214c3ec82f502d6 0x9444d2403d839e 0x30942b34203849a 0xfec3a08f2d0d82)))))) (q (q (q (q (q (w 0x109c2dc87190b6e 0x80c198c7190e6a 0x222c2ff81770516 0x223c57c85b10b72) (w 0x21d421a82db10a6 0xa1449c88890f16 0xd3c1a586bf04d2 0x225c1998893007a)) (q (w 0xf644c87d91d32 0xd2c35f830f0291 0x824109827906a6 0xccc3ec8e99007a) (w 0x75c4ed403d9132 0x17fa0bbc14f07f2 0x1eb2187c26b0406 0xd5617a88530dbe))) (q (q (w 0x2d3c1d181d700c9 0x183c29d856106d2 0x148c11880e50cd6 0x16bc1aa81771336) (w 0x5cc0b689851116 0xc3c14582f50552 0x1964028875085e 0x131439a8373169d)) (q (w 0x180433c871903ae 0x10bc18780650b5a 0x2224154817310ea 0xd4c1a586bf05ea) (w 0xa2c3208333111e 0xb6c1984065900a 0x223c1f9878b16be 0x18042ff88530fb2)))) (q (q (q (w 0x355c3d640e584d2 0xc3c0724177819e 0x2224217828b0c82 0x5dc00788750942) (w 0x201444c888b00ca 0x252007c031007a 0x1cd435f82690bbe 0x1c64301834f0696)) (q (w 0x28042a582f51796 0x2d1c70a85b10186 0x223c320800f02ea 0xf440288990666) (w 0x39c2da400f8516 0x26140d480cf13ba 0xd3c17a868f111a 0x224c00788970d72))) (q (q (w 0x201444c83330fb2 0xadc355400f807a 0x5b412d40658b0e 0xf84134878b00ca) (w 0x1f64402833306a6 0x19e42d882b2812b 0x25435f88890992 0xbd40d987ad112e)) (q (w 0xad414b81ea812b 0x18e1f7854100c6 0x222c072cbc10a8d 0x6a408b888d00c6) (w 0x77c0ec80690342 0x5b41168889112e 0xaec29a86b904d2 0x224c199834f0696))))) (q (q (q (q (w 0x224c04a88050fb2 0xf444c800f01c6 0x26141948936801f 0x158411e8042807b) (w 0xc044254063832a 0x13240e440958f4a 0x726731884882ef 0x225a0efc4c11f65)) (q (w 0x8c644487ad02ee 0x198211ec4351af5 0x287c46d425b89d2 0x113400942b38f76) (w 0x10643d74013889e 0xd4e3098c308663 0x1eea1aac96511b5 0x287c46c43638992))) (q (q (w 0xf7618087ba8783 0x11d21f0ca1f0f75 0x139c2ea838914b2 0x4c6274813087f7) (w 0x3ec21e8ddb023d 0x9ba202c4930a02 0xcac030426f85ea 0xf540d387fd1916)) (q (w 0x9bc4c58da9097a 0x62c40883391012 0x1ffc3e1880d0f42 0x186202880510e2) (w 0xf6c215c01308c5 0x355c3d0443d88d2 0x18421f848b01c6 0x33c202880510e2)))) (q (q (q (w 0x1841ab846088b7 0x2022232c45b07b6 0x9bc19c82af1cde 0x1ffc40680e30f42) (w 0x2014438818b1022 0xf7c1ed80cf080a 0x10f4232861f08b6 0xeca137c06106ae)) (q (w 0x11a4231844d1f26 0x1841ab87ff101a 0x101440288711022 0x203417443398316) (w 0x21c4408818b0ffe 0xa8a174c405100a 0x187c3d080e30842 0xba44048375082e))) (q (q (w 0x21c40308357076e 0x62c1378405100a 0x9bc2a442a38672 0x128403082a3003a) (w 0x21c424f881080c3 0x184403818b09d2 0x80c34b418b8f42 0x125c071848084df)) (q (w 0x201c16c88108547 0x1860c5880500c2 0x5e03080171025 0x13e4d2804f11fd) (w 0x3dd2030c6070cb5 0x14c036418b8d8a 0x218c0068e7480a7 0x197c250805485b3)))))))) (q (q (q (q (q (q (q (w 0x15626c86c50d0a 0x2d7c58680db164d 0x10fc049801d0026 0x52c29c81a7106a) (w 0x1541858b0f0942 0x1b140c5801109b2 0x24e2e3801c80ab 0xaf43d380cd0e31)) (q (w 0x52e2228ce6819b 0x10fa0c5c31d04dd 0x14fa137c3bd076e 0x14ba174c1cf0c76) (w 0xff219cc743086e 0xd5e1fa85dd09de 0x121d9ca070ced 0x26ec069813504da))) (q (q (w 0x262c436818b130a 0x16180828b0c9e 0x9b618e886d1f7d 0xfc21dbce830e31) (w 0xf402883710a2a 0x26140d482c901a2 0x214c0b8883b0516 0xbec3d682f50d72)) (q (w 0x148a01ec7d90d1e 0x1abc27085270272 0x21d421785f90ba2 0x17440b140518f5a) (w 0x182c41d81ab0ae2 0x223c15589851e66 0x2c3c12082f510a6 0x1f6434782fb0f5a)))) (q (q (q (w 0x24042d7805082e3 0xc4c193803d02e2 0x15444486b90fb2 0x10bc1a8403d9126) (w 0x1ae43ec8f2910ea 0x16bc02a88891126 0xfa435c80bd178e 0xf601e890f178e)) (q (w 0x392028c00f1075 0x3274115889701be 0x224c007883b002a 0x2f6102888b0d16) (w 0x46c0908113120d 0x2f444c40df81c6 0x222c6638892817b 0x3965e080bd040a))) (q (q (w 0x333c5b083671119 0x73441d86210b36 0x14b422c80170d62 0x38c0a485170a9e) (w 0x224c0d985190c76 0x81444580e5112e 0x2f605e868b0062 0x1e2c0a4827d002d)) (q (w 0x224c28c816d017a 0x2f407182ba817b 0x2f607288970366 0x2f444484a101bd) (w 0x7e400b40bd8546 0x39631082b481bf 0x1ee45df8da704ed 0x44e5ed8669139e))))) (q (q (q (q (w 0x64203cc0790fc9 0x27e41f641718612 0x1ee403b81f68323 0x65c2c741ab8ef6) (w 0x7e603f8106839b 0x6cc3f886c9075d 0x2f412d87ba840b 0x8ae46d81b311b2)) (q (w 0xc9411582050f2d 0x81628c87f10612 0x52422c83ef0015 0x13b446986c9128a) (w 0x81405e85190fe2 0x234c6ec87ba8457 0x1e5c05e88db09d2 0x2272115c8a50456))) (q (q (w 0x17440d0805b0b12 0x2c641628117153e 0x20f444d87cd01ee 0x114c0478e3b1242) (w 0x39429682890532 0x64c0b886cd017a 0x61400b834b0632 0xec15d81651a9e)) (q (w 0x2f45c3854f0012 0x24364405b8576 0x16c12380e5869e 0x52415d8165017a) (w 0x5c419280e480b7 0xaec0b280bd00b6 0x187415a405b8456 0xc447948c9e81cb)))) (q (q (q (w 0x1b4c16f80cc82e3 0x19cc5db822913aa 0x181422284bd0cee 0x840e68dbd0a1e) (w 0x245c07380f7020e 0xa5431180bd025a 0x280c0b8803b0532 0x9a400b80e50a5a)) (q (w 0x8b414382590482 0x59467285350292 0xd2c2a782970576 0x8b465940218666) (w 0x524199834b19ca 0xa5c15d81650a6a 0x13d2010c0210a9e 0x188c2968a2f0946))) (q (q (w 0x128422940cd8a9e 0x394066805a81cb 0x128407f40218042 0x169c65b808680b7) (w 0x16e02d8d550942 0x128429985a703f1 0x8f202dc05b1aaa 0x8fc0fb40cd8992)) (q (w 0x35c36f40e58f1a 0x1eaa0b2c4c90cf2 0x213c07281650356 0x1ee46d3879481cb) (w 0x2f407288a31102 0x16c0d9803b05ea 0x843c3816b0482 0x2d7c032816d002e)))))) (q (q (q (q (q (w 0xc9c20083051272 0x19601083090f0e 0x3360d980cd0075 0x1324066898b0f35) (w 0x3360d9803b05ea 0xc6c73980191b51 0x13a471d8435152a 0x3343df877b0f4a)) (q (w 0xec17a80bd109e 0x440b582410366 0x16c41ea86768033 0x227c41e864f1b52) (w 0x2f442780191152 0x16c0d9803b05ea 0x44276802100ca 0x33610288a48033))) (q (q (w 0x228c46181310f71 0xec05e884f11ae 0x19402d80210366 0x16c0a440198032) (w 0x6cc31d86c880cb 0x1a2c010801900b6 0x4842d3808681cb 0x3fe25180ff196e)) (q (w 0x16c34580e5019a 0x39602d81490042 0x1a43518f3f03b9 0x1c2098c11702aa) (w 0x39c23b8ce709c2 0x193404d81130262 0x31ec6d386770f2a 0x13241a283491102)))) (q (q (q (w 0x1e1c0b5824102ca 0xec00c8065002e 0x2f401082f50366 0x16c3644071909e) (w 0x1c401081b30032 0x19e406b86c080e3 0x11c63041138cee 0x30043bd837d0f66)) (q (w 0x158c1b48add0746 0x1eac00b82b70b16 0x158c25c8f928263 0x113c025823302aa) (w 0x26c02382ed01e2 0x5b44df81ab0f62 0x12e3d580170262 0x65c1c0844f003d))) (q (q (w 0x29475d401f8aae 0x161c29283411406 0x17a43bd8047003e 0x166c2cc82e90c5e) (w 0x12f43d5842f0096 0xbd412080170226 0x15442bd401f909e 0x37bc1da80418082)) (q (w 0x44c25e801f0c42 0x213c03887bf0f72 0x16c0d9803b05ea 0x19400c83450692) (w 0x5ac12080bd01ca 0x10200fc0210f0e 0x234a020c3b50c42 0xe145c7404b9306))))) (q (q (q (q (w 0x24340258541117a 0x187c29d8041063e 0x19400b82f5017a 0xec3dd84c91092) (w 0x10600f80210366 0x5340aa80cb0d3d 0x22f2025c62f0142 0x45c034804b07ca)) (q (w 0x11ac19e88831dba 0x1c44df88b080e3 0x1c617a816d0562 0x1eec26482f51305) (w 0x7c0d9803b11a6 0x2fa42cc40e58042 0x2942bc8ee10aba 0x1c42c3852501ca))) (q (q (w 0xec18280bd0082 0x5ac03283450366 0x16c06688d30f0e 0x3fc00f80190042) (w 0x52407f401f80ca 0x132c671404180b6 0x182433b84750986 0x2a1c2b985d50c06)) (q (w 0x21dc032c1a9070a 0x2f442786c90d16 0x227c0d9803b05ea 0x52444e80170f5e) (w 0x15cc349819e80e3 0x21dc1c28a87045e 0x6a40388e7f1152 0x8405e8019113a)))) (q (q (q (w 0x10441e8149002e 0x30da038c05b003e 0xce2052c4ef07ea 0x16fc11182271cba) (w 0x2944ce8b191afa 0x211415f81d8814b 0x35f42df8223044e 0x267454a8b1908da)) (q (w 0x130c26580a50686 0x193c4c58da9097a 0x29644f8e7f1152 0x16ec57c85b11135) (w 0xa2429240cd84e6 0x2c407380390592 0x12a01cc081022e 0x1f342a0829901e2))) (q (q (w 0x68401c804701b2 0x3343c6809b04ce 0x21dc05286c90bd2 0x52400b80710aca) (w 0xc1417a846b109e 0xd141a481b30076 0x2f441e87af0032 0x843ee816b0482)) (q (w 0x16c00f8041114a 0x39c5728dbc8033 0x23c32683170c66 0xa544c58c7b0cee) (w 0xe142978742803f 0x1eac4df83fb085e 0x131425f87b30f72 0x213c5d7801f0992))))))) (q (q (q (q (q (q (w 0x5b4184833505ea 0x6cc01d80bd0b56 0x843c3816b1572 0xc5a00fc019052a) (w 0x1ea201cc1091b66 0xe1401c88a90ba6 0x26fc44d83e710ee 0x2f42d5816d05ea)) (q (w 0x1e1c0b58ab9113a 0x7c4518019052a 0x16c01081b30076 0x7e03f80168033) (w 0x5a00cc0e30031 0x1b82010c28b150a 0x127400680fb091a 0x235201cc44b0c56))) (q (q (w 0x237400688bf11ee 0xe401884a312e6 0x29da01dc0dd0c76 0x228c46b81a909d2) (w 0xc400688811176 0x2b8443b40418c76 0xc402085d30ef2 0x38d431380170c76)) (q (w 0x12e01c85530076 0x36c192812d0829 0x3bfc08d83130616 0x3ddc5d0802101ce) (w 0x1e400c804b011e 0x189c3098611001a 0xc400585a31c6a 0x372c251863b0072)))) (q (q (q (w 0x1e42025c03b0d86 0xc2c192832f024a 0x13a42178eff0626 0x230444e887b0f66) (w 0x5c00580410096 0xe4018800d00f2 0x189c30885530c76 0x2e01d86c31c6a)) (q (w 0x3b0a020cb3d0d01 0xec361800d00f2 0x20f402688408097 0x2c41c884d108e) (w 0xe4018800d0096 0x1b0c6bc85530c76 0x2e01d8e350c4e 0x36c0708cad020d))) (q (q (w 0x32dc0fe403b8946 0x16e251829f0097 0x107464c403b8076 0x128c41e8b151e82) (w 0x7468d8d1880e3 0x33c41088aa509a2 0x138403886c714ae 0x2c47a8acf0632)) (q (w 0x174c44840718946 0xecc4c240798352 0xd3c17a8615011f 0xc403c86c714ae) (w 0x1c467a83190072 0x193c25180190c76 0xee01d80170016 0xec01c8dc90061))))) (q (q (q (q (w 0xee005863b0ba6 0x1ecc0058a1f0031 0xb32038c00d0076 0x295c552805b195a) (w 0xb6202dc4a30d8e 0x101c08340798bfa 0x141478f80a30872 0x85c02d859500f2)) (q (w 0x1b1c52b8615154a 0xec038889d1a66 0xee251863b001a 0xc543ca86610f71) (w 0xc427484a30016 0xc601d863b0072 0xdbc2518aa50095 0x211a01cc03b0062))) (q (q (w 0x1ee41808377130a 0x6400580311146 0x2e01d8039019e 0x2284550841d0ed9) (w 0x21345bc80f91e82 0xc600584a312e6 0x2b7a01cc3011ab9 0x36c0ee876d1cd2)) (q (w 0x47c550811b00d2 0x2c46080310352 0x5c2518973001a 0xec07380208077) (w 0x2c00c800d1182 0x8601884a312e6 0x128c4b9867d0241 0x3c3464340318016)))) (q (q (q (w 0xc403f80830eda 0x2c25189730042 0x860fa80168017 0xc045dc806502c1) (w 0xc34238887e8063 0xc3c39789dd083e 0x5d47ce86cb0776 0x11141458b9f02e6)) (q (w 0xe9201dc2f90886 0x1d401584f9023a 0x93c06188ef0e32 0x110c01782f90076) (w 0x2e7c4278605088a 0x1d0201dc28b0c82 0xdfc212860f0ca2 0xe941d48eaf02c2))) (q (q (w 0x1d4194802b0352 0x1d042128e448097 0x16e32786510cda 0x16c451b8e8104e9) (w 0xfe402d860f02c2 0x2cc390847919ce 0x1c6c3b8804b0da2 0x26ec50087150e32)) (q (w 0x19045cf824f0186 0x1b04625404b8516 0x1dc40e8860f0c9e 0x1c5438d8cef02be) (w 0x5d40b9828b1f3a 0x16dc254835e80b7 0x2ee44c286770506 0x2e7c17c86531d06)))))) (q (q (q (q (q (w 0xe7c0ee40658516 0x16c18781a304d6 0x1904427838500ca 0x5d40b9803b0516) (w 0x1c616e8c2080cb 0x1c94156860b12b5 0x142c70640799e3a 0x126c138407f8a22)) (q (w 0x28e01481828137 0x243d640a5809e 0x36632e8b92817b 0xe4a06ec0091075) (w 0x140403f40e38a22 0x3962d282c080ff 0x1d8a078c49b03dd 0x18c422440ff8cba))) (q (q (w 0x3d600880f48213 0x1d82089c5a11e59 0x34228411d8b3e 0x4961ae81c0801b) (w 0xbaa096c59f184d 0xe241ab4131892e 0x5360b98f9c8293 0x1f2a0b5c5b70bed)) (q (w 0x70c08a4171875a 0x60e13f8016822b 0x5a0c2c281002d 0x9e400b4187830e) (w 0x65e14280168327 0x5a0cfc58d002d 0x20c00b4085810a 0x6ae0f480168107)))) (q (q (q (w 0x5a0d9c1b7002d 0x62400b41b7837e 0x63e0c780168313 0x5a0dfc1e3002d) (w 0x7cc00b41bd837a 0x5e0f880168383 0x16620e1c1cf0395 0x73c04341cb839e)) (q (w 0x18dc0db8584810f 0x73e1ac8b4e839b 0x38ca0f1c6391ca1 0x2b020f4c07704e6) (w 0x107c0dd41ef836e 0xfe180803e83e3 0x10644c584c31199 0x7d60418db083e7))) (q (q (w 0x395c08f80fd020d 0x7dc20e810683ef 0xe145418ce683f3 0xc643108a9c83fb) (w 0x3e2c07382cf05aa 0x41a102c637036e 0x7ca0fbc1f7003e 0xa40c041f38602)) (q (w 0xa3450082ab0423 0x88e380871105f2 0x5a0e0c18f0381 0x7c3704227830e) (w 0x3de07b836c8453 0x8ae07e81bd1245 0x67c2a0818f1415 0x8be00f811e845b))))) (q (q (q (q (w 0x21e3f08f73010d 0x122411fc04502a9 0xb3c0d9821a848f 0x6ce59683370536) (w 0x2c62033c7dd00cd 0x21dc1c282d7060e 0xc0c453883d10da 0x6400588a508d6)) (q (w 0x6ac0df89ec84b3 0x326444d811700d2 0xb3c0d081bd15f6 0xe1419580f918fe) (w 0x21da0d5c87704b2 0x179c36b81db00ea 0x1b7467a8cef04da 0x6ac1ad883d0352))) (q (q (w 0x229c44f88570032 0x11ac00588a50606 0x860c780208357 0x22740dfc1b70a19) (w 0x18dc03342598356 0x28ea033c1ab113a 0x6840e381db1932 0x6ac44e80f91626)) (q (w 0x19e12c806702ea 0xde42b089eb08cd 0xa743e681951932 0xc0c453864f0c46) (w 0x19c44d854108d6 0x3e458981c71ee2 0x6ac44e800b114a 0x227431b80f916e6)))) (q (q (q (w 0x2dc46c440678356 0x193c19d831b05f2 0xec30742598516 0x96438d81f302c2) (w 0x215c14888a30806 0xa2c43681ab113e 0x193c033883d0316 0x2c4528303114e)) (q (w 0x143d741f388d6 0x7cc1118709000e 0x227c42b886d0316 0x229c033883d0c9e) (w 0x2c452846b0606 0x6443b81ab0a86 0x16c46f485e0800b 0x1c6c3b8864f0b7a))) (q (q (w 0x1444d889f0662 0x215c327818b10da 0x229418188a70356 0x19c41e846b0016) (w 0x29840bf8bec8357 0xd0c304847b0166 0x1c540d5838d09de 0x21b4002889b113e)) (q (w 0x215c327818b0516 0xc0c4538067107a 0x16235800b114a 0x13bc5b8804f1b11) (w 0x1419d831b05f2 0x193c44f88570516 0xc0c4538067107a 0x6400588a508d6))))))))) (q (q (q (q (q (q (q (q (w 0xb3c0e38198800b 0x129c7c9406790ce 0x277443f80e70466 0xde4033883d19de) (w 0xe7c3c6816d0ac2 0x1dc20f81d90742 0x150443b81dd1ea2 0x16bc2d8889b033e)) (q (w 0x215c45185fb0bfe 0xc0c453889f0fba 0x6400288a908d6 0x94412482450632) (w 0x2272033c00b114a 0x924033817f9122 0x9240bf406784a2 0x8d42ad417f84a2))) (q (q (w 0x65c04280b70aba 0x10cc44d878d0a82 0x17fc2d785b10836 0xc0c45388770bf6) (w 0x5b45b640b79146 0x26bc0ec85fb1136 0x19c0bf88a3016e 0x11ac122824904a2)) (q (w 0x19e00c800b114a 0x9ac644824d135d 0x146c0ca8106816f 0x248c6b980fd01e6) (w 0x7640d081a3107a 0x9ac12087dd02da 0x41a0bfc5411146 0x3f407985af0e8a)))) (q (q (q (w 0x68412689230bf6 0x3cc59b810681fb 0x2bdc0e38c99022e 0x9ac07e81dd00d2) (w 0x2dc44d817f0a82 0x3f600c88a3114e 0xccc07e8faf1079 0x14454846b0606)) (q (w 0x6400588a500ce 0x5fe2eb88a281fb 0x3f444e81a51122 0x39c4328a5a81fb) (w 0x5fc44881a11246 0x5fe44e80051152 0x227400c81ad1349 0x62c0bf883c8317))) (q (q (w 0x20c113417f80ce 0xa7428d81070306 0x8ac0db86210c46 0x355c3d7418b83de) (w 0x229c0cac117019e 0x1e320d2c8a50606 0x69404288771986 0x20f44d288ff01ce)) (q (w 0x3f40bf88a30316 0x1f74120801900ce 0x14454846b0016 0xb4015824e80cf) (w 0x17e45da85cc8057 0x1da44d285e51d12 0xe1c01586cf1bee 0x2abc05c83a706fe))))) (q (q (q (q (w 0x21dc3e6878d0866 0x1a400f8083010a 0x1594033889f10ae 0xc0c453828b1146) (w 0x229400c800508d6 0x39c0d240b98016 0x2e4005846b0032 0x5fe388832081fb)) (q (w 0x6ae2d882611d06 0x6ac44d819f0041 0x228c44f81a51422 0x229400c8303114e) (w 0xa2c03380fd058e 0x2c00c800508d6 0x39c0ca40218172 0x2e401081a113ba))) (q (q (w 0x642358303114e 0x7c2010c00b114a 0x1cbc2db852108e2 0x1b647418bbf0062) (w 0x53405188770d96 0x2ed44dd898502e6 0x19c44f88570356 0xc0c4538641173e)) (q (w 0x8400c828b08d6 0x2c45280051146 0x4d45df40b981d2 0x1240a6865305ce) (w 0x12a07ec28b0602 0xbe40a641358076 0x1eba0cac24f130a 0x3a405c819501fa)))) (q (q (q (w 0x2e7c033889f10ae 0xa2c2358303114e 0x2c45280210032 0x12409a88768173) (w 0xc0c453889f10ae 0xa2c5cf806708d6 0x21f207ec00b114a 0x16dc290887706fe)) (q (w 0x23bc7418bbf0e5e 0x5cc0a681d30d96 0x227c42b80fd02ea 0x19c2358303114e) (w 0x22944ee828b173e 0x19443b40fd8016 0x11ac18188a7113e 0x2b9a0d2c00b114a))) (q (q (w 0xfe40d28a010096 0x344390844508f2 0x19c44f885701fa 0xc0c4538641173e) (w 0xa2c235800b114a 0x11140a7805a8097 0x6540e882f90e42 0x2774025824f130a)) (q (w 0xa2c01086410172 0x64033889f10ae 0x11ac18188a70aca 0x86451800b114a) (w 0x23341d88f7910ed 0xfe4258871b0226 0xaac23c847705f2 0xa3c22280c50c82)))))) (q (q (q (q (q (w 0x19c002889f10ae 0x22942358303114e 0x1b04152404b8016 0x32242fd81b502c2) (w 0x6417a80c704d2 0xd9430384ce8173 0x1c2c05c40c58556 0x1c6c38a81130173)) (q (w 0x227c42b80c505fe 0x31600c883d1152 0x11da063c2f91f11 0x228c2b28067018a) (w 0x6400280c70042 0x2c4528303114e 0x44c74a40c588d6 0x110c320894b01fb))) (q (q (w 0x215c062860d0c0a 0x228c2b28067113e 0x229c00c8005018e 0x11ac00588a50606) (w 0xdcc70b8876818b 0x1c640b987370dae 0x190470a82ad0e36 0x31c033889f10ae)) (q (w 0x2c4528303114e 0x86447d416188d6 0x3141d581610c1a 0x6445185650096) (w 0x11e41fc84768097 0x1640408106818b 0x248c08b829d0f1a 0x53c07c892504e6)))) (q (q (q (w 0x22a44518021107a 0xdfc43b4059800a 0x12c067805908f6 0x280447883b08097) (w 0xc8a02cc8cd0b6e 0xe1c02c8e8301fa 0x181422284430c82 0x3f623b88fb08f6)) (q (w 0x53e09e81130bf1 0xe7c4a581e70909 0x3a0c740814f084a 0x44c05c836482c3) (w 0x215c466871b0e2a 0x16e441e88a9113e 0xa341b288448173 0x16c42db80b905f2))) (q (q (w 0x215c23681610d82 0x842b28067113e 0x6400288a310ee 0x22942358303114e) (w 0x1ccc1b940b98016 0x1643a180011c2e 0xc8a02cc5b10b6e 0x110c02c86730796)) (q (w 0x2e423c82a1088a 0x215c025887701fa 0x159400c8067113e 0x22942358303114e) (w 0x12e00288a30016 0x187431087e903d5 0x8ac0db82090426 0xcb4317818b03de))))) (q (q (q (q (w 0x1f3464c8cca80b3 0x248c3c6829d038e 0x21dc07380cd124a 0x8441e80590096) (w 0xc0c45387dd1146 0x22a4235800b114a 0x29dc43b4021800a 0x22442e886b309c2)) (q (w 0x2494491861d0342 0x144548633065a 0xc2025c021113a 0x1b645c788a30c12) (w 0x5cc0a680a3070a 0x2ed44dd898510ee 0x2e7c40080e90c82 0x12c41e828b19ea))) (q (q (w 0x1444f885701ce 0x8444e801900ce 0x22942358303114e 0x7f443b40318016) (w 0x12e0188021113a 0x296c27085d10d75 0x2e643b838508f6 0x20f4196804b0342)) (q (w 0x1445480311cc6 0xc6010889d0032 0xcb449180e70171 0x8444e80051152) (w 0xe646c28e608097 0x13841ff86af1cfe 0x11ec15084430ba2 0xb1c18c8ce7060e)))) (q (q (q (w 0xc0c453889f10ae 0xa2c00288a908d6 0xe1400c800b114a 0x88a05cc021113a) (w 0xf2c63987550cb6 0x183c3288ce309e6 0x229c44f885708de 0x2c452846b0606)) (q (w 0xc400c8067000a 0x336010889d070a 0xc8c6ac82f90b99 0x181422183991b0a) (w 0x215c2ea80cd11be 0x229418188a7113e 0x64033846b0016 0x8444e83850062))) (q (q (w 0x22740d7828b0ad2 0x2e445180e90032 0x12c41e802110ee 0x8dc70140cd8342) (w 0x242c2b786030732 0xe1405c80e9019a 0x20f414581af10ee 0xc0c45388570096)) (q (w 0x6400588a508d6 0x6840188021113a 0x2e6079840c8097 0x33bc6e18bb51c05) (w 0x1444f8857134a 0x182c57d803100ce 0x182400c86031472 0x21dc02583850ae6))))))) (q (q (q (q (q (q (w 0x22942358303114e 0xc6010889d0016 0xc441e86331365 0x237c67384e101ce) (w 0x22442b985d10c12 0xe1402580051152 0x228c010889d10ee 0x2a543e28788800b)) (q (w 0x14f454086971216 0x1ac13b40218c9e 0x34426989af03b6 0x30c17e82f70092) (w 0x24642a281751c2a 0x24c48040318516 0x1cfc07f83710a12 0x7419981028097))) (q (q (w 0x7e2033c09b01e2 0xcb425081f50172 0x7e4172801c80d7 0xcb425080b90a06) (w 0x42400e40938852 0x14da04dc0f10136 0x7d40fb40cd8942 0x2c2078c4a11caa)) (q (w 0x17fc13480b503aa 0x41a058c5d11b36 0x222200fc01f0106 0x8841074083800a) (w 0x94011824e816b 0x2a5a079c02b169e 0x261412780c705fe 0xbdc0a386d081fb)))) (q (q (q (w 0xe207fc94b0e86 0x302402c41038b62 0x1b2084c32d036e 0x1c368406d870e) (w 0x38b44cd41138e16 0x3a6c4dc4147831a 0x31c38282250302 0xa0c36b824f130a)) (q (w 0x3f20b0c05f0e42 0x23fc06a84af0356 0x1ba438580b3000e 0x58c79a8922800f) (w 0x62e12f81c282c7 0x107c0378383074d 0x19e35f8066834b 0x6ae14580c30091))) (q (q (w 0x2dc2d8885f0645 0x6d655081f8835f 0xa2c5cf88ef0329 0x7660b9807a83ab) (w 0x62a03dc07b03b9 0x5545098da100ba 0x2ec164405d81f2 0x56429440bb8526)) (q (w 0x212a0c5c3a100ee 0xa2c32041db867e 0x1142ba839a83cf 0x388432d894a808b) (w 0x3d624b80f483d7 0x4b60ff812d1d05 0x34438c81a50dad 0x5dc01c8bbf0dbe))))) (q (q (q (q (w 0x41a0d2c3010992 0x310c4cd41ef81c2 0x1244209858883e3 0x6dc0f189710c42) (w 0x7ce1c886350202 0x7de1278f1d1309 0x7e618e82030d35 0x32fa038c0710e49)) (q (w 0x41a0fec34b0c3a 0x7fe22580db0216 0xe2a104c19f0ab9 0x10ec00e420f8a22) (w 0xb41b942138872 0x13dc27e809e805b 0x41c6b881c0813f 0x6c25685810722))) (q (q (w 0x18e42a081b7039a 0x8a4166401b833e 0x112c6f9847f19e6 0x73625e81c188d6) (w 0x83c0828a3d0089 0x17d442488bd01c6 0x22c41ba846b1be6 0x17d4424828b1c2a)) (q (w 0x33c06d81ff020e 0x37cc23f8cf308c2 0x73425e846b0896 0x8a40fa82cc808b) (w 0x2c02240e38936 0x92c68183d6808b 0x40c4584105863a 0xbe417f8714839b)))) (q (q (q (w 0x86e008821a8433 0x219a110c011161d 0x4467242238022 0x8d60088e30844f) (w 0x27211bc0110d1d 0x4415c409d8022 0x926008851a8483 0x162126c011065d)) (q (w 0x4402540598022 0x6ce00881b28097 0x236a008c0110211 0x90424041099316) (w 0x7046f9822906e2 0xdc420841c188d6 0x8a62258d290aaa 0x12241b8820f08c1))) (q (q (w 0x7ee07d844b03f6 0xc640fd8483047d 0x8a431a88bd19ea 0x7ee2358df301f6) (w 0x212431c81010451 0x7ee2358df303f6 0xdc46208cf303fd 0x112c31a8d290aaa)) (q (w 0x7fe07d846b1be6 0x22c44698b61117a 0x17d40ff8264841f 0x37cc0fd820f1092) (w 0x103c1b841fb88d6 0x112c6f9804b0082 0x236c489865d08d6 0x10633481c103f6)))))) (q (q (q (q (q (w 0x47c24080db003d 0xf04452404b81f6 0x241446d41c18f76 0x422020c0410382) (w 0x6e446c80450136 0x26c03381088137 0x1140dc88d90602 0x852020c7bb0082)) (q (w 0x11614580d101a6 0x13f404f84d70039 0x26e50f87b280cf 0x10204fca1f0f49) (w 0x150410440418016 0x1041aa88948213 0xd3a0e0c883085e 0x100419981930442))) (q (q (w 0x23640e081fb8d72 0x2a1431788bc83ff 0x2124199828b1746 0x70429384e11872) (w 0x220c21788d903fe 0x7ec46d41c191a6 0x67c10041ff89d2 0x10444a804d117a)) (q (w 0x37dc0be8e8e8403 0xcec2ed8da50c12 0x35bc7d384770e42 0xe1c10088b11256) (w 0x7fc463886906fe 0x225446d804d11b2 0x11ec44188d30082 0x10444a88d903fe)))) (q (q (q (w 0x5f40df884882fb 0x225446d804d117a 0x7ec44188d30082 0x179c4dd417d91b2) (w 0xa2c1c382c70e42 0x231c020889509d2 0x220c274847b10d2 0xd3a100c041112a)) (q (w 0x236c4898333046e 0xa2c54288bd0402 0x1eea0bec17d11b2 0xc4c1a58b6f02ae) (w 0x13445e8f71041a 0x327407c832b11b6 0x236444a817d1092 0x70444188d30082))) (q (q (w 0x4840708edc82fb 0x12dc0a9411f823e 0x1f6c1f58d9b10c6 0x1c8c0768def06a6) (w 0x7340c783790086 0x234c334851901c2 0x8f43cb40ed8f76 0x55406d8107012e)) (q (w 0x13240768edd022e 0x1384076c8d30f76 0xe142178a348243 0x4844418041112a) (w 0x234a090c8d3117a 0x62410d4153839a 0x117c17980a10abe 0x45c0a8815508ae))))) (q (q (q (q (w 0x67c11685411dba 0x2fa430c80a08313 0x54c3dd40a18c5e 0xccc270811f0312) (w 0x54e46d862f0082 0x2143cb83c50f75 0x10bc090815382a6 0x236c19988d31106)) (q (w 0x26f2090c17d07c2 0x18042ff84270baa 0x7061b1834c8313 0x5f4090888311a6) (w 0x131451c82f08243 0x193c472834d1ce6 0x1aca0e6c42f09d2 0x722100c62f131a))) (q (q (w 0x2e0a0e4c8bd00ba 0x44606d80e10222 0x10c104c16d1b01 0x8242b0408d811a) (w 0xde4031808d0b9e 0x1e5c08881171dba 0x47c4588541047a 0x7244698669168e)) (q (w 0x484159833309c2 0x2360be87bb0992 0x2bc064869d0801 0x21ac0aa8151089e) (w 0x1e5c03e80811dba 0x22c42a08201047a 0x132419982bd168e 0x12dc233407d8f76)))) (q (q (q (w 0xcc01b8623091e 0x1074083892502a2 0x1f442480b901f2 0x13840e488d3011a) (w 0x4840be82b30666 0x5f446988830382 0x1f60fd88d88067 0x65c046cdd90f2d)) (q (w 0x11c1b08116815f 0x1eec057808d010a 0x236444a88d303fe 0xcc020851901ce) (w 0x2146f28528811b 0x10bc3dd84c901da 0x220c46982b30666 0xd8c441834d09c2))) (q (q (w 0x10bc0a940af91a6 0x234159868b11a6 0x10bc05785231106 0x2341b1888311a6) (w 0x1d245298858811b 0x264411040af8d72 0x4462398f2e81db 0x157c083812b1f25)) (q (w 0xd4c4dd816d1416 0x2d1c45881cb1b36 0x34c157411f91a6 0x13043a180b302e6) (w 0x21a43dd8403098e 0x10444a8033118e 0x13a41a68883011a 0x48602088951106)))))))) (q (q (q (q (q (q (w 0x22c418581e916dd 0xccc0578401069e 0x39c09088db1226 0x234c441808d0066) (w 0x7f4169412191b2 0x3dc418986370656 0x236c02688bd0257 0x220c4698041112a)) (q (w 0x123c20a415381ce 0x2e6426a832b05a6 0x13445e863702a6 0x234c44a80e711b6) (w 0x58a0a9c0411106 0x54c02b867b1ee2 0x39c46c81211092 0x8cc08f40578066))) (q (q (w 0x5440aa8797012e 0x39c1a684e10222 0x10444a88d31106 0x47e23982e08223) (w 0xf1c00989c510c5 0x54411980c9023e 0x291411e84e10f2e 0x10bc07388c710d2)) (q (w 0x150431782bd1106 0x10444a8b471162 0x326270834c8027 0x234c08880130f75) (w 0x73446d83630666 0x23401988c710d2 0x10444a88d31106 0x324509401380ae)))) (q (q (q (w 0x123a046c8d31106 0x119c48b8155096a 0x45c0408037147e 0x2340e3810701c2) (w 0x18cc49180b90336 0x2494311861d065a 0x4c42482b306c6 0x4e01980e700ae)) (q (w 0x10bc274813f0a4d 0x236c46980130f76 0x2c2402088951106 0x225446d888311a6) (w 0x3e409540338082 0x2bc07381c8806f 0xccc770896b1e32 0x2e545e380d900fa))) (q (q (w 0x4c17a868b1226 0x4c1ee803311b2 0xce06d81ee8027 0x10c0db83790b25) (w 0x61c045801701be 0x10e0c2808501c2 0x15e11780330235 0x22940fa84a11dba)) (q (w 0x21c431407d8026 0x4640a884bb0196 0x33c6ab87ba8103 0x26446c84a10236) (w 0x21e4248013114a 0x4c45284a11251 0x22c44c381a68117 0x193c03e83010e3a))))) (q (q (q (q (w 0x1eec00988a50942 0x4c452809911b2 0x22c46d408d9dba 0x21e04388d3011a) (w 0x22e043832b0369 0x12f430f883715b5 0xde40d380350fc2 0x1c74458808b10de)) (q (w 0x26472a8f4111b2 0x2294250807d010e 0x1eec46988db0026 0x1964137848e806b) (w 0x12ec76f408b812e 0x102c0458033014e 0x5440aa84a10a62 0x1994040408b81f2))) (q (q (w 0x135c0a1819b0066 0x554050808b0f6e 0x3e4283833f00ba 0x18cc250807d0082) (w 0x21c00988a5006a 0xaa40a082ac8027 0x10650f87ac806b 0x3b32005c00b0025)) (q (w 0x10fa009c5c504d6 0x3e40da407d8426 0x14ec79182a88103 0x3f0c0f840878c16) (w 0xd347c08c428117 0x22e045813f0276 0x23614582030209 0xaf43d3808b1f09)))) (q (q (q (w 0x12fc71387408117 0x331c2d88719098a 0x310a04cc64f05f2 0x22c03c40a18e4e) (w 0xa2c15681810132 0x1c0c07982bd0f4e 0x13ac34a40798e2a 0x39ec62740a78bb2)) (q (w 0x16c401640af84d6 0x1c64191838f1402 0x139427487330e76 0x6344cd8c451886) (w 0x22fa016c64f085e 0x2f43de40c985f6 0x31c12a83d8817b 0x16dc74d86008197))) (q (q (w 0x147471683d90cb6 0x1bec0ac806d02c2 0xa2c079805f000e 0x26ea06cc42f109e) (w 0x31423c873d00ca 0x6940ea803b01d2 0x213c14580f3061e 0x1672032c42f027a)) (q (w 0x16dc38b40c5897e 0x1bdc3a786f91c8a 0xeac1bf81ba81b7 0x36e37c873101b6) (w 0x2f840b587d7076d 0x1d040c4837b0e66 0x9e1d380270e86 0xaba070c1290361)))))) (q (w 0x225a082c0b5043e 0x4c4a5405580aa 0x44600488dc8027 0x1ef208dc3010f65) (w 0x11f8012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15033172055),(3,297082179529773031778586823742223603424296449435992068),(4,16979533911),(5,983093),(6,8781690635959162945719),(7,117656200593463),(8,140203236188200),(9,1416266118938182978460531292001439742161158185),(10,117660025880662),(11,792724804889280552),(12,52),(13,9371986446866886090792),(14,14631420108),(15,9799016488),(16,21104029996760417836154294109888528428),(19,11419241678048235239212382135806551175427462283317),(21,37936842579973),(22,11602063196714194265442393479677586396517149016096),(23,2213857015963588902918),(24,277330609060684539955396288541),(25,1220742),(26,262463237560104336745761579014),(27,139103724863671),(28,563009333559205917),(29,20771479608894108680445437068150382620),(30,77078356016770753403199529),(31,557137699821965478834632826909),(32,7895778489426351145013),(33,9150409314409234079784),(34,212945636320753040922526261254),(35,123157114658951),(36,262463237633904823839481896966),(37,14497275944),(38,4685981958111478079561),(39,34088551882759),(40,117659959017558),(41,508946892684664839),(42,123709420437590),(43,14496743464),(44,1148544912935280680),(45,766332336755259649652655858479221937878390495480916549669),(46,9408875427564709404713),(47,37782510923150869070675997),(48,563017579560869933),(49,69219341984059481622904965),(50,20937876514619370448813888009258049577),(51,1031448024693031127),(53,140202833535016),(54,508954591547760647),(56,314474250737655754643588087836),(60,11601929382713600838142993024016215630609765433364),(61,178277874279734295862272114692),(62,1013429776953229516),(63,122609976574048),(64,118760007983250),(65,15034138720),(66,9731907624),(67,8560320682274683584565),(68,1207024624592855044),(69,172882219891462712570256403643339448369181),(70,4685981945464275509295),(71,65289742454717961103401013),(72,262470492037476332791513972752),(73,17114603703),(74,1135007165749575733),(76,172884213875445637779831591975773524049964),(77,8486074299785392431157),(78,127006210973841),(79,6715186868708939579445),(80,8214690364031748017890644839678018),(81,166648580919173126),(82,18740379584585983353610261),(83,572024230469443663),(85,82473305383047),(86,1134987380178100348),(87,4686022496002326732808),(88,72241804233134039834173520),(89,14647106643980540108804),(90,62127776178221),(91,4612194980714175127593),(92,17114259603),(93,30239120072723),(94,117656066662428),(96,314474553079705560948094083081),(97,247725470450524196),(98,4612194978517702336585),(99,68723436593172),(100,1035945570361876582),(101,972885280040640565),(102,140752589668560),(107,508960090381541455),(108,1405117107468385355597493395717268469373534241),(109,26399778441396902345409655691138687550558814355497),(110,1139528365683712054),(111,1044931881580167208),(112,1182079706314271680834369087600010025010069510),(113,123709487751208),(114,4575346525265165926444),(118,42208120870462624979126903740424134792),(120,15100993576),(121,4169401049958079438853),(122,127008492937348),(123,1237124),(126,2535563673969962174541594146013188),(127,1182062010135729149805757042325336450314321924),(129,4612194980717127966749),(130,508950741915115540),(131,9798992004),(132,1062976521021718568),(133,1040450275608510599),(134,14429905074),(135,1002769819828112259811612655682),(136,1143983582907146327),(137,982955222011022847953982242820),(138,7969556449176353939497),(141,1035896640617553973),(142,33853944789819433645621292),(143,68177841807388),(145,279807698249605407915045617680),(146,32040039488516880866050069),(150,2535578529251724983796537707946037),(151,887284450722586697),(152,15503908977),(153,1010191112391524742975638306882),(154,1393950400152230481427185880781303902055464988),(155,32040260853933970167242781),(163,8032143722211948383705734410944544),(164,572025879065714767),(165,463918595274096659),(166,2150150837085366486082543937691666),(167,20937876514619975096159613612529664041),(173,222108194734179),(174,4686036006804832821277),(175,218259904036963),(178,309519165554809381754111377437),(179,15503990999),(180,68726725288027),(184,2576175538527417607280464620920876),(187,563003283292266516),(191,4649056922773817245740),(193,11879686184),(195,95118829854760),(197,713082782474034403370640572425),(198,563003284903239712),(199,125905155432488),(200,9664471121),(201,11879702568),(202,2535563670040953260794049395326994),(203,11879456808),(204,9408726791184349970564),(206,563000534513254429),(207,128108608659496),(210,1393950400152250729172352332620871290178478084),(213,262463237633904821090702827526),(215,170161456479579710728414046813134543822889),(217,1148518521837371432),(218,972881985398816914),(219,127005875298344),(220,16980386007),(221,11953940563712092479558),(222,100616522227752),(223,15503646760),(225,1035923583015108649),(226,539028040540329225041730897541738329587716),(229,136355080093737),(231,1010193227790348134743839997960),(234,20771337584975489112424852647055605764),(236,178279385437004310549113151494),(237,1148556456263385142),(239,2150175606465101724096830399414301),(240,508967238280781841),(241,118209782366374),(242,549493036447866899),(243,562980193548214313),(245,1393940870584299983679428142381370126870364188),(246,1143983582973763637),(249,1040449725315604520),(250,15100583976),(251,307041168417064135518071259156),(252,572008833413980207),(253,17114832936),(257,61026586763311),(258,8523219990610918957096),(259,1806001728584532012),(261,69826370822199),(264,10773348923201055662101),(265,123709689569425),(267,140752589643992),(268,14610384314609596538926),(269,12483674284),(270,56629546852399),(272,16980091054),(273,108314177495172),(275,104466222629009),(277,140200014569512),(278,127008962027560),(280,9298167937119660974100),(282,9408965508355497320620),(284,1010191111911868859714204352529),(285,1044961022799487149),(286,508960090381066257),(289,563009332217085981),(291,8486502191785355755670),(292,77077544414123640489361580),(293,30239925592079),(294,140750240563345),(295,30240126828564),(299,436900845800628241),(302,563017030140936269),(305,7969556451925133008937),(315,33853833920188962826453008),(317,34155733495842074677125149),(336,67625804152854),(357,28412966742138080242868228),(360,1416267479403036632132161567823651467765858348),(363,314474553005990649944881946668),(369,65287454743161263509250057),(375,88859848194340626935234600),(391,4169324478868675223593),(404,22542538678277),(413,69825297080375),(417,69827377619015),(419,53332421566486),(422,508960090515800137),(445,262473514794756239832709087236),(458,21104030006664844438919634463823945772),(460,563017027187785773),(462,572025878662938677),(472,15053020595190753755202),(476,140754603065569),(479,7181492294),(481,876641),(484,563003284902879249),(485,51132458672198),(487,21104029996758604189170456233704349749),(489,572013781216280623),(492,68725651234869),(497,118761350340756),(505,69218898924383906751127569),(507,436896997912944672),(509,508963389251969103),(513,572019280922140745),(533,990910679103406228),(534,7181492262),(544,314474552821482660866946351148),(554,563009333156831302),(558,56628540219439),(574,1139536064412590180),(579,963850594338021462),(588,572025877454987272),(597,1010196854899879905402200621122),(598,118209782268051),(617,2150098843603716459575852614696964),(632,68177841971287),(636,4612235519709502054408),(637,623990693146671014605163405329),(646,1499302),(656,2535563671855190644012429787316228),(674,454896551404675113),(678,1013430876934627473),(682,1108005919353659542),(684,797199263834316873),(715,139654017433791),(736,13429734148748914294828),(740,572019281593229374),(753,4685936917166730846263),(754,13503584176538181550126),(759,4612140932571314167849),(800,562979093835259945),(813,563000534513369133),(831,463924641380319239),(833,9371918885171397427326),(835,9150616447001911697425),(838,1416251145350842234205020179713939033307627524),(858,8275485590898055752009130818682912),(861,9408911456361728368806),(869,1751936540138848260),(872,1787965337157812228),(874,1751958533056086060),(875,1823994134176776196),(876,1842008532686258180),(878,56630687752199),(882,3350797),(890,3350811),(894,3318049),(904,1769972931565568044),(906,1783483730447679532),(907,14499618272979467206722),(908,1819512527466643500),(909,1842030525603495980),(911,70126220505421030774784055),(912,51682885427219),(915,572025877320769606),(918,20605184021130399021559871264281214982),(924,572025878663061551),(926,38085074302354262623354902),(928,14942340130748496445506),(929,14610298737421724516418),(937,2150187986168168849249794175631432),(954,963850593599782998),(955,123709890871368),(969,6752183940748373975134),(1001,508967238280945737),(1007,5172633493306766826251792895574064),(1013,4685981958111276490793),(1018,463924642386927657),(1024,463926290647785513),(1045,26391030702085),(1058,2474706541639984282934696663859250),(1063,67),(1064,69218973049151613246545970),(1078,572025875844210733),(1081,56629546967087),(1086,11953940559863398596612),(1135,463922444504809545),(1136,436896998114320454),(1138,69827377741886),(1142,463922444504735766),(1146,572025879736934462),(1151,34088551882774),(1154,2089175),(1155,10134519894),(1166,1148541614937571544),(1167,140202833838296),(1170,140200014921878),(1175,4169450601101000327247),(1189,262470492037476332793191841836),(1207,69825498669118),(1210,1153045214161248337),(1211,1153061707440652496),(1216,563017030140600349),(1218,32989040254996),(1221,69827377725500),(1228,423386197420032007),(1229,508960090515644448),(1234,34088551882790),(1239,454892702644117542),(1240,115461875466333),(1245,32989040255012),(1258,1026920778988101686),(1262,30240126844950),(1271,508960089106333764),(1280,68723436593188),(1290,454892702174330888),(1295,572025878662783005),(1308,563017031214342189),(1319,118761685811348),(1325,495452589698629654),(1347,495452588557656105),(1354,69827377872990),(1389,69827377856604),(1398,6752080344761731047497),(1402,122058073038998),(1409,1134986279256465449),(1412,4685981954812607651913),(1421,17114259634),(1423,1130533264211607716),(1443,4612194980714644938793),(1447,508960089106317320),(1464,47832917008403),(1466,572010485097168925),(1479,463924642386993193),(1487,391843407506776071),(1492,7584178256),(1495,16912310332),(1498,4649056922774018572332),(1499,8389484636),(1505,508963389318750249),(1517,68725651152941),(1519,56631425687559),(1524,1148555359436914863),(1532,8523702366),(1534,141295700902000),(1536,463918595744276548),(1538,495452590436966473),(1540,118210252169382),(1550,972895723387936791),(1551,38085074311364760614322205),(1569,122408425186410819356295234),(1571,436900846203641888),(1577,121504558719084),(1582,486444291670548557),(1593,563005485335814217),(1597,68725651431484),(1599,124807321936022),(1614,17114833079),(1624,508963389319012425),(1634,55313042283370591749333065),(1648,120960776331460),(1651,463918595878494230),(1655,47832447107091),(1658,463904850171043881),(1665,62127776063527),(1671,1013431976714764369),(1684,9076770979996205965462),(1692,91816133935174),(1707,562980193548083220),(1712,1153061706366836926),(1728,563000534983155748),(1730,4612235519709502054470),(1734,4612194981816908029993),(1738,563017029805056045),(1746,279807395833728110513388732462),(1747,563003284634443793),(1748,69827377856572),(1756,563012082607030308),(1763,4686036006804967399511),(1764,572025879535558743),(1780,2576128491667288936085707345477676),(1788,262463237744553761983627837444),(1792,1134986279256858705),(1793,2028404386586195586886435954900998),(1795,508967237542551600),(1801,572013781216305199),(1814,119687567288493311217205314),(1820,508967236200374320),(1821,572025878663061566),(1823,12282134664),(1826,906210194089666827543739220009),(1830,138548599619708),(1834,14497013907),(1840,17614218290707897049534109230584750124),(1841,463901001746030614),(1848,454916893846347846),(1851,572024229798355023),(1852,572013783632502857),(1857,68726724976693),(1860,62129789599789),(1861,119989097659022580941733892),(1863,262474118076930293647676858374),(1879,563012082606833700),(1891,391858252457476103),(1960,328789163828887559),(1976,127005875339414),(1993,125908712800453),(2000,91812912341014),(2003,69825095983126),(2008,571987392802971689),(2017,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2507515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xdec3a18e8b0749 0x4a635f83b88243 0x16a095c44b011d 0x355c12780c70076) (w 0x3ec420181e7109e 0x3a47d388448077 0x16dc0b9868d088a 0x193c1458da91376)) (q (w 0xc04153813480b7 0x2d1c02d4135909e 0x213c201803b026a 0x2bc6f484408077) (w 0x193c51c80c109f2 0x2304482888c80b7 0x20ec482884c815f 0x237448288968183))) (q (q (w 0x16846e4889e826b 0x2ed474782c48277 0x50648287be827b 0x1eb2010c4470041) (w 0x37442541418282 0x310c623874081bb 0x93a0a1cfc316ea 0xe8a0a8c985044a)) (q (w 0x108c087415388da 0xe941d489dd0ada 0xac01280ef81de 0x9642780030002) (w 0x31cc30780210dad 0x9407e853d0cfe 0x31c38887190dda 0x384c145884f049e)))) (q (q (q (w 0x8c07740218c9e 0xe42780030056 0x15a42b580a11529 0x193c05d80bf0c1e) (w 0x400140238516 0x1c64375802301aa 0x287c709884f040e 0x280405282c68003)) (q (w 0x2001c28b0636 0x8400187110dda 0xb5c1ca4001943e 0x39e41c287270292) (w 0x30141ff88de8043 0xf2c30186050a42 0x3a432d839902f2 0xa2c36e81511376))) (q (q (w 0x19e2011c2ff070a 0x108c26283a307a2 0x8c1508398804b 0x4ca011c3850516) (w 0xe1408e81bb08aa 0x62a050c71b0e6e 0x941d183a70602 0x1bf40508423098a)) (q (w 0x2861c2884f0e32 0x2964dd82111309 0x2ee14682f70555 0x2fe4a58da503c1) (w 0x195434a81250c1d 0x15444440bf817e 0x16cc62e85f881ab 0x22d4482888a81df))))) (q (q (q (q (w 0x43e482888681fb 0x496449890511ad 0x223a01ec03d1131 0x2406a413389e2) (w 0x43e08788748293 0x1ad40b0c4c50955 0x1860308d9482c7 0x28e45a380b70131)) (q (w 0x181c51c40998c9e 0x1bfc052416b8c82 0x1c610580710daa 0x1fac7318c1d150d) (w 0x3d427b8066814b 0x6e44254067845a 0x22ec0b3889281eb 0x5743d641799146))) (q (q (w 0x1420bec88b01aa 0x20c0be889900d6 0x59e0b3805182f2 0x6e445f815d0f65) (w 0x5f6078884082bb 0x5e40b3815d1155 0x7d4341415d80a2 0x24140ae849b01c6)) (q (w 0x61c08340e380a2 0x60c0068017072e 0x3dc43108597003e 0x7cc0f18c09095a) (w 0x3648281b70202 0x14407181311139 0x19c45d405182f2 0x1eb2071c0511126)))) (q (q (q (w 0x35443a803f807e 0x19c02840e381c6 0x4ac0be415d81c6 0x22fc32787b30602) (w 0x38c24d815d0372 0x4ac03380ae8257 0x228c028c05101c6 0x144041889d0262)) (q (w 0x7d407b805680a3 0x14400280678942 0xaa405182aa800b 0x494098889880a3) (w 0x16c409240a383f6 0x16bc0b6810901fa 0x132418080391b02 0x28c09a8565000a))) (q (q (w 0x65c06f40a38282 0x39c7d040af810a 0x2140cb8117002e 0x44c03688d4802f) (w 0x55c12b8fc31c5a 0xa406780170f32 0x213c15482ab02da 0x13c42b280050516)) (q (w 0x1562036c8850016 0xccc09e834b0406 0x14145873d01d6 0xbd446e800b09e2) (w 0x1b417e82f711aa 0x11ac05e88850aca 0x1b600580a30012 0x10bc06c8007028d)))))) (q (q (q (q (q (w 0x1e002884f00be 0x36614580eb00a1 0xaac15480290595 0x3cc00340e38516) (w 0x1cc1d44007800a 0x1c3d540738862 0x28c002805f0f72 0x17c3da806d0aca)) (q (w 0x159400280a300da 0x1e9402c87be800f 0x8b407b811680db 0xe402389d50066) (w 0x369c3c28085032e 0x159400285191072 0x11ac003806d037e 0x237402c884a80db))) (q (q (w 0x2c235800900da 0x6c0064059800e 0x16406080111132 0x1b241a74007800e) (w 0x2394071831905ea 0x1a2c28c863b00be 0x47c006c00b09d2 0x1c0058009000a)) (q (w 0xc7402440118aca 0x213c057871f02da 0x13a45fc828b1332 0x77a00dc565000a) (w 0x1242018b0902f6 0x67c0fc88b311aa 0x213c12b87990036 0xcec5fc828b1332)))) (q (q (q (w 0x22142b2800509d2 0x14003800d0022 0x4600580090aca 0x1c27482050f49) (w 0x287c0088565000a 0x6e2b28005000e 0x4400d82051095 0x1594002800909d2)) (q (w 0x12a008c00b000e 0x443d6801b892e 0xda44d8823c8097 0x2145a7844f0f16) (w 0x1e2a02cc069003e 0x5ec00b8e8f00a6 0x222c04589bb02da 0x277447f822d0636))) (q (q (w 0x16408b80e7120e 0x1c217808d111e 0x442b280050096 0x41405d807880a7) (w 0x23402980cf0556 0x223c43a8893085e 0x440038565000a 0x1600d804b0516)) (q (w 0x4400281bf1075 0x21cc12940058036 0x6b4125845d0406 0x17c3d940078516) (w 0xe8a008c005117e 0x2cc0cb802b0322 0xbd410c873d0696 0xba025c28b109e))))) (q (q (q (q (w 0xbe36e80d90296 0xbc3df83330095 0xe141df80070046 0x2c02f80090022) (w 0x37e2011c05f0f56 0x2ff410d80f305b6 0xd3c07481930306 0x213c17a873d0696)) (q (w 0x38b412b404b8516 0x1b4470187991ce2 0x5b401480d1002e 0xaac4dd802f019e) (w 0x1b74145884f0096 0x23741c28333000e 0x2ff470080b4800f 0xbd41a5834f032e))) (q (q (w 0x55c7e181ba8097 0x1b6470087990e6e 0xa40bd80d1002e 0x12c4dd802f02da) (w 0xccc0038151019e 0x237444286dd070a 0x213c00880230266 0x20a003c00b0012)) (q (w 0x3c003801180ce 0x15cc5ef80e0800f 0x180c15080a9043a 0x3614741860117b6) (w 0xe9c1e884c5031a 0x10bc1fd89ef004e 0x210c4278847018a 0x3e0028841070a)))) (q (q (q (w 0x138463d84bd1239 0x25407388ed19ce 0x3c04184a100ae 0x14420884d1072) (w 0x3e0058009000e 0x18242e88d390d75 0x23b46738a5b09c2 0xde40314017870a)) (q (w 0x60c0c380df0b26 0x41c07c81b318fe 0x2e41968033003e 0x14005863b0456) (w 0x16dc01c87be8047 0x10bc1fd89ef004e 0x221c46b8385018a 0x213c1e180231182))) (q (q (w 0x3c0788083000a 0x7c0738116801f 0x76c05c80170066 0x37446e88850456) (w 0x1c002800f0192 0x8d2007c00b0012 0x63c1bc8b1f09c2 0x16bc1a680430162)) (q (w 0xe4264878b01fa 0x18ec3d68da70206 0x7c115877500d6 0x43c21788990172) (w 0x224c003883b002a 0x5e0058005001e 0x226400b8c9d112d 0x1e00780071076))))))) (q (q (q (q (q (q (w 0xbbc3848e790e2d 0x2a541c285dd0e4e 0x3442088431072 0x44002884f09d2) (w 0x360058009000e 0x15a007c4e90bc5 0x20c25081f51c9a 0x32406e8885001e)) (q (w 0x240038005001a 0x1404d400d8016 0x3c662839c801f 0x3400380f10106) (w 0x20c5768884801f 0x3400780c901e2 0x1c00580050012 0x384c4478000801b))) (q (q (w 0x223443a800710da 0x15a000c005001a 0x222425081f5120e 0x1a000c00d0002) (w 0x441d80150082 0x32c405f4001801a 0x1c40fb853d01de 0x82c14583d3109e)) (q (w 0x55c0a1400f8ba6 0x3a2438c8123001e 0x213c2e9842f0416 0x354449828b07a6) (w 0x2234447800710ea 0x160068001000a 0x224c0198059022d 0x3e428687ad037a)))) (q (q (q (w 0x406a800501ba 0x6c005800d10ea 0x162e980a50003 0x7456d83c70239) (w 0x1c6c288850b02c2 0x10b418c831b048e 0x6a467a88011cee 0x47d881e7109e)) (q (w 0x287c3d980fb0c9e 0x118408e8c52800f 0x1fc44d8f93078e 0x91c28085110a16) (w 0x33d440083190636 0x3ec0008fb103ce 0x2142003c0070896 0x14442858f9303da))) (q (q (w 0x3624b8905048e 0x7426e837519c1 0x3e12385110a16 0x1418c88af11aa) (w 0x3ec0008cf51002 0x74438d81ce8023 0x1240a880bb03a6 0x2694027896f008a)) (q (w 0x47d8884f0b92 0x91c270827a802f 0x22743d980170632 0x22dc45f88bb0372) (w 0x11ac07d801110f6 0x1600280068023 0x14225811b011d 0x1624b80110c9e))))) (q (q (q (q (w 0x11ac09a8497001d 0x39c18c80fd001a 0x23047318cf51002 0x2414235828b000a) (w 0x4bc52740058002 0x1e1402380330232 0x174c703826904e6 0x407a883d108e)) (q (w 0x210441c8905109a 0x2132003c0fb000a 0x1c0028905013e 0xc6447a8846801b) (w 0x3441e8501048e 0x144208905109a 0x1624b800701f6 0x155469483e30039))) (q (q (w 0x42c019863501f6 0x1624b80050896 0x43414e84970369 0x1600281010656) (w 0x26ec12780350e59 0x13a419d8721029a 0x14099884f173e 0x47d8828b0016)) (q (w 0x360028893000f 0x3e00580050179 0x2d3c03781d70091 0x3a246d2801307a2) (w 0x13943498e070fa6 0x5c13d831b09d6 0x3443a842f001e 0x44278fb1000e)))) (q (q (q (w 0x1e00580050266 0x307c17b8b710299 0x744703400d8002 0xc3c67a89a50bca) (w 0x21a008c001085e 0x30040e58b8f06d2 0x431d8565070a 0xf440a940138016)) (q (w 0x4c0ad8e450c1e 0x1b5c3b5801101ca 0x344c280d10da2 0xc3c27384e301fe) (w 0x5cc46a842f04f6 0x6ac459888502de 0x225c5cf800f026e 0xa2c0998001109e))) (q (q (w 0x1400580dd000e 0x34004803c801b 0x1406e8001000e 0x1a4c71c40078016) (w 0x1c847d381d11cc2 0x1a340748cef16e2 0x22140b781730806 0x235400781370356)) (q (w 0x2e7c0a48133109e 0x4145800501aa 0x358403e400d8016 0xccc4bb821709ae) (w 0x444007c6bf123e 0x20c06a84a1001a 0x2c00280dd000e 0xe00180c6800f)))))) (q (q (q (q (q (w 0x142006c0050081 0x4614588ff009e 0x3cc18781a50281 0x344498875085e) (w 0x79c002884f111e 0xd0c1e7400d8002 0xca4161834708f6 0x1c8438a81950da2)) (q (w 0x38ec274813b0006 0x79c4278fb1143e 0x41458b9f0a32 0x9141e4807a8027) (w 0x134c3b289a50b82 0x34c1ec814d0db2 0x132401c81ab01a2 0x213c3d581371aae))) (q (q (w 0xa2c0068b9f03ce 0x1cc13b40178002 0x2cc0ca802b1056 0xbe410c873d01d2) (w 0x40f3828b109e 0xf64262812c8037 0x38c1a3817f09ce 0x213c00d80d90022)) (q (w 0x46009800103ce 0x5640c683f702c5 0x91437b81dd00ee 0x26940b986d90d96) (w 0x440d180c319de 0x41458b9f109e 0x1514061801a8023 0x6e145800102ea)))) (q (q (q (w 0xf3401284730a45 0x134c3b289dd0b82 0x34406983d90db2 0x355c26483010072) (w 0x213c00b801b0022 0x41458b9f03ce 0x1eaa008c00d0026 0x4c000801100ca)) (q (w 0x33bc0ec4017801a 0x68c06181dd086a 0xa2c5cf826b061e 0xc040b2401b8002) (w 0x6c00b801d909e 0x4c000801100ca 0x224a006c3c3001a 0x21d40068083007e))) (q (q (w 0x8e413b4011800a 0x1d441584990752 0x6540ea84430056 0x1c6c0af81e50c1e) (w 0x3ec414580030e2a 0x40f380210c9e 0x12640904003909e 0x262c17184c30996)) (q (w 0x6ac06780d101a6 0x213c0018d570602 0xe000828b173e 0x5c42de82d103d5) (w 0x151401881151402 0x2204010800302ea 0x12840f3828b109e 0x3ec4002800d0106))))) (q (q (q (q (w 0xe46180110002 0x6ac06880d30d19 0xa2c5cf884f1aae 0x8401d40138002) (w 0x79c42780130f56 0x20c250800104c6 0x13846874013800a 0x2edc5fc8ba9097a)) (q (w 0x20c25080030026 0xe0088005001a 0x20c250800f11ad 0x140038003001a) (w 0x1ddc20480cc8027 0x247c28381290d7e 0x1efa00bc4a1110e 0x712007c4a1001e))) (q (q (w 0x90a00dc84f0da2 0x21f41bf801b0b6e 0x34c17186d90e6e 0xc040d580cf01a2) (w 0x213c00b800f1aae 0xc1458011173e 0x1284000801304c6 0x1c002800d0106)) (q (w 0x2ea435f8974801f 0x4c00788cf176e 0x3404184a10006 0x211c001c007000a) (w 0x974048802c801b 0x1ce42748dc7014e 0x5ac427864f143e 0x1c5a007c001018a)))) (q (q (q (w 0x56437c80db07f6 0xd344cd84c50992 0x3142178001109e 0x6c1bd8ec68023) (w 0x3440698c7b0b6e 0x2540bb84c90072 0x314334884f0f4a 0x1a1c007801109ce)) (q (w 0x210c0068839107e 0x2c000863b000e 0x14001883b0106 0x1824470894a8027) (w 0x152c1b5866f035e 0x36e4500883902d2 0x2d1c2d880b71d5e 0x213c041801302ea))) (q (q (w 0x5ac001883b1086 0x40028007001a 0xdd42a6842a8027 0xf6406580cf097a) (w 0x84a00bc4a1018e 0x213435f8977042e 0x1a1c3c2801700b6 0x1284131883f1072)) (q (w 0x210c41d800d0026 0x18ec42780070006 0xe0058001000a 0x70a003c0051125) (w 0x5541108097013a 0x3e4195800115ea 0xdc064400d8a1a 0x13841a68793097a)))))))) (q (q (q (q (q (w 0x1a1c3c580f9001a 0x444b863b10ea 0x3600180050016 0x1a41a580ed0f15) (w 0x26bc50a826904e6 0xcac07c850d0342 0x4345800d08fa 0x20c44b80030016)) (q (w 0x4003803d000a 0x15400288970016 0x143d6400d800a 0x33c2438e3e8027) (w 0x2264118878b0172 0x222c43a898b07e6 0x14642648007168e 0x140058001002a))) (q (q (w 0x4c18086690006 0x1a1c3cc4007801a 0x24000863b110a 0x1e62006c00b000e) (w 0x4e0008b0309f6 0x53c30484e7125d 0x2dc6c68a010a96 0x213c0ba80990b62)) (q (w 0x5621780070002 0x431d86870f71 0x3c003401f8016 0x89c2bb823a801f) (w 0x1743598be90492 0x31fc30e86230536 0x3e4286892509c2 0x1efc319832d0022)))) (q (q (q (w 0x7c3bd87b9001e 0xc3da80bd0a86 0x2c00080070f56 0x1ee2007c0050106) (w 0x1eac00787b1002a 0x1404180bd0f6a 0x5c02d400f8016 0x1ec43df86870ef6)) (q (w 0x1eac3dc82630126 0x3c25080bd0f6a 0xaf4002884f0c76 0x2c00080070006) (w 0x1c0048884801f 0x2240a240118016 0x1bd4372851f024e 0x18cc19687df0ea6))) (q (q (w 0x19441358bc30762 0x16dc443864d0c06 0x8f463d80d301a2 0x745d780d707b2) (w 0x5dc01c8a1f1302 0x220400883010992 0x240008003109e 0x1c0028083001e)) (q (w 0x1fd405040118016 0x3d4400d4015870a 0x35c2db8d0304d6 0x235200bc42f003a) (w 0x6e00580070012 0x1c004800d0025 0x3600d80110016 0x324126820d1ee1))))) (q (q (q (q (w 0x134364832b01f2 0x1c005863b0d16 0x4e00180050106 0x4fc15582891635) (w 0x3c1a6899b0272 0x237400180050106 0x4400d800d0026 0x7600580070012)) (q (w 0x17408b81c70065 0x7427080f90a1a 0x23740ed80b9015a 0x400d800d0026) (w 0x2c0038009057a 0x1a006c0030022 0x662009c001002a 0x15841bc82230156))) (q (q (w 0x1e5446b8541065a 0xc00988bb115e 0x2ebc0088da7143e 0x18418085ef0012) (w 0x16bc0bb80cf07b2 0x5b44c086030072 0x1404184c9033a 0x1c0078001001a)) (q (w 0x34c06880170016 0x13240bb8039175e 0x20c008800d0602 0x1c0048001000a) (w 0x202000c00f0016 0x12840018e550656 0x190002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h12 h28 h44 h52 h58 h59 h64 h76 h78 h79 h92 h96 h100 h106 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4021,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1052 21),(R u37 Z1974 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z178 76),(R (R Z4110 u100 100) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1220,Z2205,(R Z3205 u122 122)⟩,⟨(R u76 Z548 76),Z1519,(R u79 Z2415 79),Z3489⟩,⟨Z906,Z1771,Z2642,Z3900⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u21 Z1078 21),Z2019,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1282,(R u106 (R u76 Z2262 76) 106),Z3242⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R Z1577 u15 15) u32 32),Z2450,Z3599⟩,⟨Z936,Z1831,(R u37 (R u21 Z2716 21) 37),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z2064,Z3095⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1353,Z2333,Z3302⟩,⟨Z688,(R u79 Z1599 79),(R u121 Z2516 121),Z3663⟩,⟨Z972,(R u101 Z1898 101),Z2776,Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R (R u106 Z2164 106) u122 122),(R u121 Z3138 121)⟩,⟨(R u106 (R u76 Z500 76) 106),(R u21 Z1458 21),Z2382,Z3353⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3810⟩,⟨Z1016,(R u101 Z1935 101),Z2829,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1060 85),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,Z2218,(R Z3210 u122 122)⟩,⟨(R u79 Z555 79),(R u96 Z1527 96),Z2420,Z3500⟩,⟨Z922,Z1782,Z2646,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z2025,(R u121 Z3027 121)⟩,⟨⟨Z370,Z4140,Z370,Z370⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3258⟩,⟨(R u79 Z656 79),(R u96 Z1584 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z945,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R Z2086 u42 42),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2345,(R Z3311 u120 120)⟩,⟨(R u79 Z768 79),(R u96 Z1647 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3670⟩,⟨Z983,(R u37 Z1906 37),Z2797,Z3985⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,Z1182,(R (R u106 Z2169 106) u122 122),Z3158⟩,⟨Z528,(R u85 Z1475 85),Z2388,Z3415⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,Z2607,Z3820⟩,⟨Z1025,(R u101 Z1939 101),Z2850,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4128,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1248 57),Z2222,Z3227⟩,⟨(R u76 Z595 76),(R u96 Z1539 96),(R u79 Z2426 79),Z3517⟩,⟨Z926,Z1808,Z2688,Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),Z2029,(R u121 Z3037 121)⟩,⟨⟨(R Z400 u80 80),Z4145,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1319,(R u37 Z2291 37),Z3262⟩,⟨Z674,(R u96 Z1588 96),(R Z2483 u80 80),Z3633⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),Z2764,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4080 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨Z465,Z4161,Z465,Z465⟩,(R Z1389 u92 92),(R u106 Z2356 106),Z3321⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 (R Z1656 u80 80) 96),Z2577,Z3742⟩,⟨Z990,(R u37 Z1911 37),Z2806,Z3992⟩⟩,⟨⟨⟨Z153,Z4101,Z153,Z153⟩,Z1198,Z2185,Z3178⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1490 85),(R Z2404 u15 15),Z3430⟩,⟨Z896,(R Z1734 u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨(R Z1036 u92 92),Z1958,(R Z2856 u120 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),Z2009,(R u121 Z2939 121)⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,(R u121 Z1271 121),Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u76 Z613 76) u80 80),Z1553,Z2435,Z3524⟩,⟨Z930,(R Z1813 u100 100),(R (R Z2698 u100 100) u120 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4053 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),Z2046,(R u121 Z3041 121)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,(R Z1339 u122 122),(R u101 Z2317 101),(R u96 Z3294 96)⟩,⟨Z684,(R u79 Z1595 79),(R Z2487 u80 80),Z3644⟩,⟨Z968,(R u101 Z1892 101),Z2768,(R (R Z3957 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u106 Z2152 106),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z488 76),Z4165,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1393,(R u106 Z2367 106),Z3327⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),(R u37 (R u1 Z1666 1) 37),Z2586,Z3767⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1931 u166 166),Z2814,Z3998⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4106 u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u96 Z1213 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1507,Z2411,Z3470⟩,⟨Z900,(R u106 Z1758 106),Z2629,Z3872⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1053 21),(R Z1983 u167 167),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z181 76),(R Z4111 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u96 Z1222 96),Z2213,(R Z3206 u122 122)⟩,⟨(R u79 Z550 79),Z1520,Z2416,Z3491⟩,⟨Z908,Z1772,Z2643,Z3901⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2022,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z344 79),(R Z4137 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,(R u106 (R u76 Z2265 76) 106),Z3245⟩,⟨Z618,(R u96 Z1580 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z941,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R Z3099 u122 122)⟩,⟨⟨(R u1 Z421 1),(R Z4154 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1358,Z2339,(R u96 Z3303 96)⟩,⟨Z690,(R u96 Z1634 96),Z2541,Z3665⟩,⟨Z980,(R u101 Z1901 101),Z2777,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4094,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R (R u106 Z2166 106) u122 122),(R u121 Z3143 121)⟩,⟨(R u106 (R u76 Z501 76) 106),(R u21 Z1461 21),Z2383,Z3372⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3816⟩,⟨Z1018,(R u101 Z1936 101),Z2830,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨Z285,Z4125,Z285,Z285⟩,(R u57 Z1239 57),Z2219,Z3211⟩,⟨(R u79 Z556 79),(R u96 Z1530 96),(R u79 Z2421 79),Z3501⟩,⟨Z923,Z1785,Z2675,Z3908⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1086 21),Z2026,(R u121 Z3028 121)⟩,⟨⟨(R Z375 u136 136),Z4141,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3259⟩,⟨(R u79 Z657 79),(R u96 (R u79 Z1585 79) 96),Z2466,Z3610⟩,⟨Z946,(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101),(R (R Z3949 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u121 (R u106 Z2093 106) 121),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2349,Z3317⟩,⟨(R u79 Z769 79),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3689⟩,⟨Z985,(R u37 Z1907 37),Z2798,Z3986⟩⟩,⟨⟨⟨Z147,Z4098,Z147,Z147⟩,Z1189,Z2170,Z3166⟩,⟨Z532,(R u85 Z1481 85),Z2390,Z3417⟩,⟨(R u85 (R u65 Z875 65) 85),Z1724,Z2610,Z3821⟩,⟨Z1027,(R u101 Z1940 101),Z2851,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4129 u120 120),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1251 57),(R u106 Z2250 106),Z3231⟩,⟨(R u76 Z600 76),(R u96 Z1541 96),(R u79 Z2427 79),Z3519⟩,⟨Z927,Z1809,(R (R Z2694 u100 100) u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4049,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2030,(R u121 Z3038 121)⟩,⟨⟨(R Z403 u80 80),Z4146,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1336 u92 92) u122 122),(R Z2299 u173 173),Z3263⟩,⟨Z677,(R u96 (R u79 Z1589 79) 96),(R Z2484 u80 80),Z3635⟩,⟨Z959,(R u101 Z1889 101),Z2765,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u151 151),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨Z476,(R Z4162 u120 120),Z476,Z476⟩,(R Z1390 u92 92),Z2358,Z3322⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2579,Z3746⟩,⟨Z992,(R u37 Z1912 37),Z2811,(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z154,Z4102,Z154,Z154⟩,Z1201,Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R u85 Z1493 85),(R Z2406 u15 15),Z3446⟩,⟨Z897,(R Z1737 u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),Z2862,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),(R u76 Z2256 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1566,Z2437,Z3525⟩,⟨Z932,(R Z1814 u100 100),(R (R Z2699 u100 100) u120 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2052,Z3052⟩,⟨⟨(R u1 Z408 1),(R Z4150 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),Z3296⟩,⟨Z685,(R u79 Z1596 79),Z2488,Z3645⟩,⟨Z969,(R u101 Z1894 101),Z2769,(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u106 Z2154 106),Z3129⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4166,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1447,Z2369,Z3328⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3769⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2815,Z3999⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4107 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R u79 (R u76 Z545 76) 79),Z1510,(R u79 Z2412 79),Z3471⟩,⟨Z901,(R Z1761 u100 100),Z2630,(R Z3896 u78 78)⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1057 21),(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z184 76),(R Z4112 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u96 Z1225 96),Z2214,(R Z3207 u122 122)⟩,⟨(R u79 Z551 79),(R Z1521 u32 32),(R u79 Z2417 79),Z3495⟩,⟨Z920,Z1773,Z2644,Z3902⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2023,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1293,(R u76 Z2268 76),Z3246⟩,⟨Z624,(R u96 (R u79 Z1582 79) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z943,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37),(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z429 u137 137),(R Z4155 u120 120),(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2343,(R u96 Z3306 96)⟩,⟨(R Z695 u142 142),(R u96 Z1636 96),Z2551,Z3666⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),Z2778,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4095 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R (R u106 Z2167 106) u122 122),(R u121 Z3144 121)⟩,⟨(R u106 Z505 106),(R u21 Z1462 21),Z2385,Z3380⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),Z2594,Z3817⟩,⟨Z1021,(R u101 Z1937 101),Z2832,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z286,Z4126,Z286,Z286⟩,(R u57 Z1242 57),Z2220,Z3225⟩,⟨(R u79 Z557 79),Z1533,(R u79 Z2424 79),Z3505⟩,⟨Z924,Z1788,Z2677,Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4046 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),Z2027,(R u121 Z3029 121)⟩,⟨⟨(R Z378 u136 136),Z4143,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3260⟩,⟨(R (R Z669 u69 69) u78 78),(R u96 Z1586 96),Z2472,Z3613⟩,⟨Z954,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R (R Z1367 u59 59) u155 155),(R Z2351 u42 42),Z3318⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 (R Z1654 u92 92) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3697⟩,⟨Z988,(R u37 Z1908 37),(R Z2802 u120 120),Z3990⟩⟩,⟨⟨⟨Z148,Z4099,Z148,Z148⟩,Z1192,Z2181,Z3167⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1482 85),Z2394,Z3424⟩,⟨Z883,Z1725,Z2613,Z3823⟩,⟨Z1031,(R u101 Z1941 101),Z2852,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,(R u121 Z1265 121),(R u106 Z2252 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z606 76),Z1544,(R u79 Z2428 79),Z3521⟩,⟨Z928,Z1810,(R (R Z2696 u100 100) u120 120),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),Z2031,(R u121 Z3039 121)⟩,⟨⟨(R Z404 u80 80),Z4147,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3291⟩,⟨Z678,(R u79 Z1591 79),(R Z2485 u80 80),Z3639⟩,⟨Z962,(R u101 Z1890 101),Z2766,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),(R u106 Z2144 106),(R u57 Z3117 57)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4163 u120 120),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1391 u92 92),(R u106 Z2361 106),Z3323⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2580,Z3752⟩,⟨Z995,(R u37 Z1913 37),Z2812,(R Z3994 u100 100)⟩⟩,⟨⟨⟨Z157,(R Z4104 u100 100),Z157,Z157⟩,(R Z1203 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z542 76),Z1500,(R Z2408 u15 15),Z3449⟩,⟨Z898,(R u106 Z1755 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),Z2869,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2016,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),(R u76 Z2259 76),Z3239⟩,⟨(R (R u76 Z615 76) u92 92),Z1571,Z2439,Z3545⟩,⟨Z933,Z1819,Z2700,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R (R Z2058 u100 100) u120 120),Z3083⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1341,Z2329,(R u96 Z3297 96)⟩,⟨Z686,Z1597,(R u57 Z2490 57),Z3651⟩,⟨Z970,(R u101 Z1895 101),Z2770,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u106 Z2156 106),(R u121 Z3132 121)⟩,⟨⟨(R u106 Z495 106),Z4167,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1449 21),(R u106 Z2372 106),Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3773⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1933 101),Z2823,Z4000⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4108 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1216 96),Z2201,Z3200⟩,⟨(R u76 Z546 76),Z1517,Z2413,Z3473⟩,⟨Z902,Z1765,Z2639,Z3898⟩,⟨(R u21 Z1045 21),(R u37 Z1971 37),(R (R Z2882 u52 52) u184 184),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R Z190 u100 100),(R Z4113 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1231 u120 120),Z2217,(R Z3209 u122 122)⟩,⟨Z554,(R Z1524 u32 32),(R u79 Z2418 79),Z3496⟩,⟨Z921,Z1774,Z2645,Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2024,(R u121 Z3026 121)⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2276,Z3252⟩,⟨(R (R Z644 u5 5) u15 15),(R u96 Z1583 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨Z944,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4061 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u57 Z2083 57),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2344,(R u96 Z3309 96)⟩,⟨(R Z696 u142 142),(R u96 Z1641 96),Z2560,Z3668⟩,⟨Z982,Z1905,Z2796,Z3984⟩⟩,⟨⟨⟨Z139,(R Z4096 u120 120),Z139,Z139⟩,Z1180,(R (R u106 Z2168 106) u122 122),Z3155⟩,⟨Z512,(R Z1470 u157 157),Z2387,Z3412⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),Z2606,Z3818⟩,⟨Z1022,(R u101 Z1938 101),Z2849,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4127,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u57 Z1245 57),Z2221,Z3226⟩,⟨Z558,(R u96 Z1537 96),Z2425,Z3506⟩,⟨Z925,Z1791,Z2682,Z3910⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4047,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1104 85),Z2028,(R u121 Z3036 121)⟩,⟨⟨Z385,(R Z4144 u120 120),Z385,Z385⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3261⟩,⟨Z672,(R u96 (R u79 Z1587 79) 96),Z2475,Z3632⟩,⟨Z956,(R u37 Z1885 37),Z2753,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4079 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R Z1388 u92 92),(R Z2354 u42 42),Z3319⟩,⟨(R (R u79 Z772 79) u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3703⟩,⟨Z989,(R u37 Z1910 37),(R Z2803 u120 120),Z3991⟩⟩,⟨⟨⟨Z151,Z4100,Z151,Z151⟩,Z1195,Z2183,Z3168⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1487 85),Z2399,Z3427⟩,⟨Z894,Z1728,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨Z1034,Z1957,(R Z2855 u120 120),(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),(R u106 (R u76 Z2253 76) 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1551 u78 78),Z2429,Z3522⟩,⟨Z929,Z1811,(R Z2697 u100 100),Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),Z2035,(R u121 Z3040 121)⟩,⟨⟨(R Z405 u80 80),Z4148,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),Z3293⟩,⟨Z683,Z1592,(R Z2486 u80 80),Z3641⟩,⟨Z967,(R u101 Z1891 101),Z2767,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u106 Z2147 106),(R u57 Z3118 57)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4164 u120 120),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R Z1392 u92 92),(R u106 Z2366 106),Z3325⟩,⟨Z792,Z1659,Z2583,Z3756⟩,⟨Z1001,(R u37 Z1915 37),Z2813,Z3997⟩⟩,⟨⟨⟨Z160,(R Z4105 u100 100),Z160,Z160⟩,(R Z1206 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1506,Z2409,Z3469⟩,⟨Z899,(R u106 Z1756 106),Z2627,Z3868⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),Z2875,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4038 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),Z2017,(R u121 Z2942 121)⟩,⟨⟨Z336,Z4135,Z336,Z336⟩,(R u121 Z1280 121),(R u106 Z2261 106),Z3240⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R (R Z1574 u15 15) u32 32),Z2444,Z3598⟩,⟨Z934,Z1825,(R u37 (R u21 Z2710 21) 37),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R (R Z2060 u100 100) u120 120),Z3084⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1352,Z2332,(R u96 Z3300 96)⟩,⟨Z687,(R u79 Z1598 79),Z2511,Z3661⟩,⟨Z971,(R u101 Z1896 101),Z2771,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u106 Z2158 106),(R u121 Z3137 121)⟩,⟨(R u76 Z499 76),(R u21 Z1452 21),(R Z2379 u78 78),Z3352⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3774⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2824,Z4001⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4109 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1219 96),Z2204,Z3204⟩,⟨(R u76 Z547 76),Z1518,Z2414,Z3488⟩,⟨Z903,Z1770,Z2641,Z3899⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
