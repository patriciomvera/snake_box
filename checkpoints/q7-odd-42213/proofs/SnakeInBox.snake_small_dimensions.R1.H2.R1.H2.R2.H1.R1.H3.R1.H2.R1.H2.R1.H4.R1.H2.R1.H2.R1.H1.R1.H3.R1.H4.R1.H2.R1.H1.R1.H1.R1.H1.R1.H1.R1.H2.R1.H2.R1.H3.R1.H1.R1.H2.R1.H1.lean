import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087408144) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 5839052807) (lf 62129722499121)) (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605713) (lf 7583965263) (lf 141304224522429)) (node (node (lf 14429708439) (lf 123159530176596) (lf 14429708439) (lf 14429708439)) (lf 11437260579116744491030) (lf 14967070875) (lf 3457321)) (node (lf 417827) (lf 106115691405495) (lf 132506789404901) (lf 3408225))) (node (node (node (lf 4630618117) (lf 116558836432926) (lf 4630618117) (lf 4630618117)) (lf 1532067) (lf 180325276237832) (lf 1007715)) (node (node (lf 26939175854089) (lf 15772057652) (lf 26939175854089) (lf 26939175854089)) (lf 106114751766673) (lf 1008921229322190992) (lf 141304224686305)) (node (node (lf 87970997764232) (lf 125359358771296) (lf 87970997764232) (lf 87970997764232)) (lf 12819341499) (lf 193520556703776) (lf 3359031)) (node (lf 99517413531813) (lf 1441187619047702560) (lf 909419) (lf 3424615))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 7315497029) (lf 1126035161941164210)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 1279055281669701644) (lf 16644882534) (lf 1279055281669701644) (lf 1279055281669701644)) (lf 4362575925) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 30239321546759) (lf 9445602264933595480224) (lf 110016824881924623630630956) (lf 3506545))) (node (node (node (lf 2751537159) (lf 1925283) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 7449747535) (lf 1007707)) (node (node (lf 14295670933) (lf 14362894422) (lf 14295670933) (lf 14295670933)) (lf 1387141674136010772) (lf 9076798001593970114710) (lf 3211543)) (node (lf 53330676293663) (lf 1135012671898730668) (lf 1062977070777794724) (lf 3424597)) (node (lf 8486322024707362447522) (lf 5704818693) (lf 62129856897103) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 125353990062096) (lf 1335429) (lf 1335429)) (lf 1044931881915957412) (lf 98531217821735768159698950) (lf 1657386792527724592)) (node (node (lf 25840603766799) (lf 16644374568) (lf 25840603766799) (lf 25840603766799)) (lf 62125695639569) (lf 62128917192781) (lf 1153060609606779068)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 855784546461073558) (lf 139103322218709) (lf 3195179)) (node (lf 1466531) (lf 106115691307167) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 1679555) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 105565330604086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 5704933395) (lf 141303956250817)) (node (node (lf 6107160603) (lf 131956428636256) (lf 6107160603) (lf 6107160603)) (lf 12819325083) (lf 193520556703776) (lf 3506487)) (node (lf 125906229469349) (lf 106115691421873) (lf 1958123) (lf 3178861))) (node (node (node (lf 4764917767) (lf 14227767331) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 14027432133) (lf 16577781975)) (node (node (lf 3556941843) (lf 117660629778496) (lf 3556941843) (lf 3556941843)) (lf 12148170899) (lf 14832804037) (lf 3391749)) (node (node (lf 7010483411371519295630) (lf 2031723) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 8389140541) (lf 55531981545509) (lf 3457353)) (node (lf 88859811084653856798556166) (lf 581699) (lf 139104396091621) (lf 3424627))) (node (node (node (lf 9740061023700435124228) (lf 2031779) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 12322920481182758518798) (lf 16846119099)) (node (node (lf 30238650327059) (lf 15302418532) (lf 30238650327059) (lf 30238650327059)) (lf 103366241173652) (lf 1843415) (lf 3490079)) (node (lf 53330676293649) (lf 35738356244511) (lf 1612349146651181094) (lf 3359063)) (node (lf 26940786663461) (lf 97926681115943859833552900) (lf 7449927759) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1035945575865442498) (lf 141303419347121)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 62128917192721) (lf 25636585582)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107989974220062870) (lf 1135030266232520908) (lf 3178801)) (node (lf 55528357437477) (lf 864796144299262110) (lf 136904835899561) (lf 3375461))) (node (node (node (lf 10000375941) (lf 138549069316126) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 1794255) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 14295916691) (lf 1157563658807279808)) (node (node (lf 119859250970779) (lf 15301697636) (lf 119859250970779) (lf 119859250970779)) (lf 9224227824150620029082) (lf 15101305041) (lf 3375425)) (node (lf 125905692565637) (lf 141300197744817) (lf 68727060930661) (lf 3211631))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 14832738501) (lf 17249018103)) (node (node (lf 5704425477) (lf 12885778496) (lf 5704425477) (lf 5704425477)) (lf 6863008549520194945170) (lf 188022327492630) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 16644964464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187765) (lf 1603340847750348836) (lf 3195211)) (node (lf 127005338443943) (lf 1630403) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 14966972615) (lf 1711436586065690684)) (node (node (lf 47832447049751) (lf 1925315) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 2040021) (lf 3309861)) (node (lf 106113677910161) (lf 4362592311) (lf 127008828350631) (lf 3490135)) (node (lf 1333091880732508196) (lf 125908377182341) (lf 132507192058031) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 5436399625) (lf 8892402629997261095088)) (node (node (lf 96217938911367) (lf 123157382692916) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 123709085556881) (lf 210014909087806)) (node (node (lf 1237129) (lf 15772336214) (lf 1237129) (lf 1237129)) (lf 8254890043) (lf 122609976598687) (lf 3424565)) (node (lf 55528894341157) (lf 35738356260897) (lf 1117020816129425576) (lf 3506533))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (lf 11879686285) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 10134659219) (lf 12214689846) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1744981) (lf 3195139)) (node (node (lf 4093812749) (lf 138553766936676) (lf 4093812749) (lf 4093812749)) (lf 4094124085) (lf 17248821409) (lf 3506497)) (node (lf 8412526040113556504708) (lf 141300197728417) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 14832738445) (lf 2056315)) (node (node (lf 14295408787) (lf 138551351017536) (lf 14295408787) (lf 14295408787)) (lf 1387141674136125476) (lf 14967038163) (lf 3178761)) (node (lf 4362346527) (lf 139101174472885) (lf 1062977070778040516) (lf 3391821)) (node (lf 127005875364007) (lf 5704884293) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 1155085) (lf 116559507521576) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 14966972559) (lf 141304224768237)) (node (node (lf 12282159251) (lf 2031811) (lf 12282159251) (lf 12282159251)) (lf 1396149973036711974) (lf 1558312547387064346) (lf 3326247)) (node (lf 123708011454609) (lf 4228341791) (lf 8781695141208057757862) (lf 3440987)) (node (lf 1333091880732491784) (lf 1630279) (lf 1076488969238724782) (lf 98965710602256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116557896908816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402121) (lf 6912794631) (lf 1657386792662171728)) (node (node (lf 112161729937549) (lf 11275165736) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446957) (lf 6510223437) (lf 139104127525053)) (node (node (lf 12282159239) (lf 125358553464916) (lf 12282159239) (lf 12282159239)) (lf 105015642841255) (lf 14698569883) (lf 3506473)) (node (lf 811043) (lf 106115691405471) (lf 136904835916005) (lf 3440993))) (node (node (node (lf 2483200005) (lf 117658348077086) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 180325276221448) (lf 1007699)) (node (node (lf 82209907429036952849072136) (lf 131953475846196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607917) (lf 1728595) (lf 141304224686273)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 23623114784) (lf 3408183)) (node (lf 95119098552453) (lf 11806208975238779502624) (lf 876643) (lf 3457383))) (node (node (node (lf 4764803079) (lf 1597475) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 5167947789) (lf 16712130791)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 1531270608053633044) (lf 3326211)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 15504023779) (lf 3375433)) (node (lf 56628540153895) (lf 1153027620231053472) (lf 110016382146554406048989228) (lf 3539313))) (node (node (node (lf 1140924421) (lf 16107044899) (lf 1140924421) (lf 1140924421)) (lf 12819226791) (lf 7449731143) (lf 1007675)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995749) (lf 16711868629) (lf 3293463)) (node (lf 4362346513) (lf 1135011022429913260) (lf 1892455) (lf 3473749)) (node (lf 8486285992611741450374) (lf 6778560517) (lf 62129856897071) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 15771762704) (lf 1597573) (lf 1597573)) (lf 1044928033423917192) (lf 127008023109831) (lf 141303419363565)) (node (node (lf 43432789811215) (lf 138549740404776) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 7584096337) (lf 1139548160517701820)) (node (node (lf 100615985488007) (lf 131955623329876) (lf 100615985488007) (lf 100615985488007)) (lf 1107989974220161190) (lf 139103322218701) (lf 3244331)) (node (lf 1859747) (lf 105015911309471) (lf 136904835915945) (lf 3539297))) (node (node (node (lf 10000343173) (lf 15771877406) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 1794253) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 6107619411) (lf 141303956119745)) (node (node (lf 6107127827) (lf 16644833376) (lf 6107127827) (lf 6107127827)) (lf 16845889723) (lf 15101321437) (lf 3522871)) (node (lf 125905424130181) (lf 106115691421857) (lf 1925347) (lf 3195245))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 14832771277) (lf 16577781943)) (node (node (lf 5704425491) (lf 123158187999296) (lf 5704425491) (lf 5704425491)) (lf 12550856883) (lf 990909030104334484) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 2031851) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4094074925) (lf 1603340847750594628) (lf 3490121)) (node (lf 88859811120685952352403462) (lf 680003) (lf 132507057823949) (lf 3506547))) (node (node (node (lf 9731907719) (lf 16912449571) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 14027448519) (lf 1135045110511911098)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 99517749035156) (lf 2040023) (lf 3522847)) (node (lf 10805829777) (lf 4362592315) (lf 1612345298024710182) (lf 3408215)) (node (lf 22542605918217) (lf 125908377247941) (lf 7449927727) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 963883583311200390) (lf 141303419314385)) (node (node (lf 96216999387271) (lf 13087703092) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 132506252353743) (lf 210014909087806)) (node (node (lf 1237141) (lf 125358687682646) (lf 1237141) (lf 1237141)) (lf 9076653868811560468630) (lf 123710025195679) (lf 3227955)) (node (lf 29139809902597) (lf 860289795624386718) (lf 136905372803241) (lf 3391845))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 1925327) (lf 2023635)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 14698602707) (lf 1157561459784024256)) (node (node (lf 119859250946194) (lf 15772450916) (lf 119859250946194) (lf 119859250946194)) (lf 1548349) (lf 17248821469) (lf 3408193)) (node (lf 125906229436549) (lf 141300197744801) (lf 62129722662989) (lf 3244399))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 15906480325) (lf 16712130793)) (node (node (lf 5704687637) (lf 15772155968) (lf 5704687637) (lf 5704687637)) (lf 1482805) (lf 1540278906820018198) (lf 3522821)) (node (node (lf 8191210140077751713934) (lf 138554572243056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472891) (lf 128108474425509) (lf 3244363)) (node (lf 100616656707719) (lf 1728707) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 11342520453) (lf 105564391079976) (lf 11342520453) (lf 11342520453)) (lf 35737416622121) (lf 16040714439) (lf 208915598884924)) (node (node (lf 47832446984199) (lf 16107044931) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 2040033) (lf 3211559)) (node (lf 123708011454623) (lf 4362592303) (lf 131407143297191) (lf 3539287)) (node (lf 10920688686960707141640) (lf 1026937276964839618) (lf 132507191861423) (lf 9663963152)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 5436383241) (lf 9445818464107209818288)) (node (node (lf 113810124955783) (lf 125356405981236) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766697) (lf 132505178579089) (lf 141304224751857)) (node (node (lf 1319061) (lf 131955757547606) (lf 1319061) (lf 1319061)) (lf 4228341811) (lf 1008928926708973774) (lf 3473717)) (node (lf 55528357404677) (lf 35738221944865) (lf 1117024664621465768) (lf 3539301))) (node (node (node (lf 13221798021) (lf 12214255651) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 1679437) (lf 2056371)) (node (node (lf 10403094675) (lf 15772074038) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 186922681647172) (lf 3227907)) (node (node (lf 10478020867438598586380) (lf 15435915366) (lf 10478020867438598586380) (lf 10478020867438598586380)) (lf 68723570860085) (lf 9445746397716005126304) (lf 3522881)) (node (lf 1368103) (lf 869299194305052832) (lf 62129722466349) (lf 3441009))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 15906480269) (lf 1024123)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125460) (lf 16577716439) (lf 3326223)) (node (lf 6509830175) (lf 139101174472877) (lf 1062977070778040484) (lf 3359055)) (node (lf 127005338427527) (lf 6778626117) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 1140957189) (lf 117659019165736) (lf 1140957189) (lf 1140957189)) (lf 35737416605737) (lf 16040714383) (lf 139105067180221)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 1396149973036711958) (lf 14967087323) (lf 3375401)) (node (lf 1335331) (lf 4228309039) (lf 9076843046387410583718) (lf 3490139)) (node (lf 97318121824421) (lf 5839118407) (lf 1974385) (lf 100065222246416))))) (node (node (node (node (node (lf 1106053) (lf 117657408552976) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 56630687948871) (lf 1657386792662171696)) (node (node (lf 112161729912964) (lf 15771959336) (lf 112161729912964) (lf 112161729912964)) (lf 35737416572945) (lf 7583965261) (lf 1153060609606910172)) (node (node (lf 14429642887) (lf 126458065109076) (lf 14429642887) (lf 14429642887)) (lf 100617327796375) (lf 139103322218715) (lf 3522857)) (node (lf 1351843) (lf 106115691372719) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 4630683653) (lf 123155906297886) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 1007667)) (node (node (lf 82209907429036952849055752) (lf 16644472884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 5839167571) (lf 141304224555201)) (node (node (lf 2080595987) (lf 15033262176) (lf 2080595987) (lf 2080595987)) (lf 16845873339) (lf 193520556703776) (lf 3424567)) (node (lf 125905692598437) (lf 1441187619047604256) (lf 1007723) (lf 3506535))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 7315496973) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 186922681532436) (lf 3350935)) (node (node (lf 10551816850933027127318) (lf 16107044971) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4362575917) (lf 8634112179769926238370) (lf 3408201)) (node (lf 56627600613383) (lf 1153027620096835744) (lf 110016824881924623630434348) (lf 3359091))) (node (node (node (lf 2751537157) (lf 16107462768) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 5302181903) (lf 16980599003)) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (lf 103915996881045) (lf 1761493) (lf 3391773)) (node (lf 6509830161) (lf 1564735) (lf 61029808365607) (lf 3490133)) (node (lf 8486322024707295297670) (lf 55531042086981) (lf 7584211023) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 127007486173319) (lf 141303419363561)) (node (node (lf 9961593105863934074886) (lf 100067638165556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91882494649641645491191824) (lf 6510223377) (lf 1153060608667254972)) (node (node (lf 118209782210711) (lf 16644735060) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220161174) (lf 139103053717709) (lf 3309867)) (node (lf 1351717) (lf 105015642808479) (lf 136905372803301) (lf 3228003))) (node (node (node (lf 11074084997) (lf 131951999451166) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 1925325) (lf 1666398938913718322)) (node (node (lf 7674638256168252850316) (lf 13087719478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 5839151123) (lf 141303419248833)) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (lf 12550824091) (lf 15101321425) (lf 3359035)) (node (lf 99517413499013) (lf 141300197744829) (lf 2056427) (lf 3309933))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 15906513101) (lf 16577650871)) (node (node (lf 46732801122323) (lf 125357211287616) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 1761367) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 16912449643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 1603340847750594596) (lf 3539273)) (node (lf 100617059377319) (lf 811075) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 14966989007) (lf 2072701)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 16711950549) (lf 3178789)) (node (lf 12953329823) (lf 35738356211759) (lf 1612349146650951718) (lf 3424599)) (node (lf 26940786647049) (lf 117111747289221) (lf 110620845065368920025317422) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 5436399685) (lf 9445818464107210014928)) (node (node (lf 96217938927759) (lf 116560312827956) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783057) (lf 132505178595473) (lf 25636585534)) (node (node (lf 10805764233) (lf 126458199326806) (lf 10805764233) (lf 10805764233)) (lf 1531963) (lf 123710025097375) (lf 3375413)) (node (lf 55528894308389) (lf 1581121) (lf 1117024664621465828) (lf 3424613))) (node (node (node (lf 13221601413) (lf 11275624488) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 1794243) (lf 2023603)) (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 14430134419) (lf 3162371)) (node (node (lf 4093861909) (lf 131956697071716) (lf 4093861909) (lf 4093861909)) (lf 35738222026805) (lf 15101304993) (lf 3440961)) (node (lf 6641602578041397330052) (lf 106115557105825) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 13758931085) (lf 17249018089)) (node (node (lf 46732801122309) (lf 131954281152576) (lf 46732801122309) (lf 46732801122309)) (lf 33538661834773) (lf 188022327394326) (lf 3547567)) (node (node (lf 1318945) (lf 16913465468) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 130307497681061) (lf 3293515)) (node (lf 127005875314855) (lf 1859779) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 11342585993) (lf 11274838056) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 13893165199) (lf 1711436586065690684)) (node (node (lf 10256632915856606773254) (lf 16107724912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 30239992635415) (lf 136354475983060) (lf 3227943)) (node (lf 12953329809) (lf 4362592287) (lf 9076870068535266394310) (lf 3359067)) (node (lf 1333088032240467976) (lf 954875284410613892) (lf 131407143362735) (lf 10939924496)))) (node (node (node (node (lf 2483101701) (lf 105563719991326) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 180325276237892) (lf 9445818464106941382832)) (node (node (lf 113811198828687) (lf 126455917625396) (lf 113811198828687) (lf 113811198828687)) (lf 97318390276241) (lf 132506252353681) (lf 141304224751841)) (node (node (lf 1220745) (lf 16644751446) (lf 1220745) (lf 1220745)) (lf 4228341787) (lf 1843297) (lf 3506485)) (node (lf 55528894275589) (lf 11806208975238779502624) (lf 1117024664621449384) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 12215148598) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 5436448837) (lf 1859763)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 1279039888104259596) (lf 15772467302) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 8389107771) (lf 1859683) (lf 3547567)) (node (lf 30239724216359) (lf 1153027620231151792) (lf 68726792429645) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 1925155) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 1695823) (lf 8389615707)) (node (node (lf 12147925125) (lf 14228676692) (lf 12147925125) (lf 12147925125)) (lf 1387137825643986964) (lf 14430036119) (lf 3490065)) (node (lf 35736342749201) (lf 139100905971885) (lf 1044961022799544484) (lf 3375445)) (node (lf 127005875298439) (lf 5167947781) (lf 1957999) (lf 3473789))) (node (node (node (lf 3020038157) (lf 123156577386536) (lf 3020038157) (lf 3020038157)) (lf 26941055115281) (lf 1712209) (lf 139105067049149)) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (lf 1396146124410372118) (lf 16846135515) (lf 3408169)) (node (lf 303139) (lf 4228309023) (lf 9076870068535266164902) (lf 3318163)) (node (lf 92919941079177) (lf 6912860231) (lf 62129856946257) (lf 105562780467216))))) (node (node (node (node (node (lf 1204357) (lf 123154966773776) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 56630687883271) (lf 1657386792661942320)) (node (node (lf 17043571204103) (lf 131952670539816) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446953) (lf 5436448785) (lf 1153060609606910140)) (node (node (lf 14429905047) (lf 14227955796) (lf 14429905047) (lf 14429905047)) (lf 105015642742935) (lf 139103053766869) (lf 3162411)) (node (lf 1368227) (lf 106115691372703) (lf 136905372803303) (lf 3490145))) (node (node (node (lf 78582687194285503361908741) (lf 125354929586206) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417261) (lf 1695949) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 138550545711156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 6107603027) (lf 141303956250849)) (node (node (lf 3959676955) (lf 15772418144) (lf 3959676955) (lf 3959676955)) (lf 12819325107) (lf 193520556703776) (lf 3473719)) (node (lf 99517145063557) (lf 1441187618913386528) (lf 1941739) (lf 3539303))) (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 12249124497688531337228) (lf 16712130743)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 14295916693) (lf 3375365)) (node (node (lf 10551816850933027094542) (lf 16108052592) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 68723839311917) (lf 1876069) (lf 3424585)) (node (lf 56628540137479) (lf 565315) (lf 110016824868412175078228012) (lf 3391859))) (node (node (node (lf 2751602697) (lf 2031651) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 7449731087) (lf 16980598971)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 16711950551) (lf 3522845)) (node (lf 6510092321) (lf 35738356244535) (lf 1612349146651181126) (lf 3539285)) (node (lf 1384489) (lf 55531042021381) (lf 7584210991) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 16644177936) (lf 1335431) (lf 1335431)) (lf 1044931881915941000) (lf 127008023044231) (lf 141303419363505)) (node (node (lf 9961593105864873598982) (lf 105565196386356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783081) (lf 7583965201) (lf 8255299647)) (node (node (lf 118209782145159) (lf 138552693194836) (lf 118209782145159) (lf 118209782145159)) (lf 1107986125593821334) (lf 1008927827197329612) (lf 3326251)) (node (lf 29140078370853) (lf 864796144299327662) (lf 132506789388457) (lf 3342691))) (node (node (node (lf 13221568645) (lf 16644292638) (lf 13221568645) (lf 13221568645)) (lf 3020201997) (lf 1695939) (lf 2056439)) (node (node (lf 7674638256168252850312) (lf 116560447045686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 14698586323) (lf 1157563659344281824)) (node (node (lf 120407194820755) (lf 126459138850916) (lf 120407194820755) (lf 120407194820755)) (lf 16845856923) (lf 17248821471) (lf 3350935)) (node (lf 125906229502117) (lf 106115691323553) (lf 1941613) (lf 3342701))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14027432077) (lf 1117028512710705334)) (node (node (lf 3556941829) (lf 126456722931776) (lf 3556941829) (lf 3556941829)) (lf 12550824083) (lf 188022327492678) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 16913358972) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8389107757) (lf 1603336999258325028) (lf 3162443)) (node (lf 96218610196615) (lf 1614019) (lf 139104396091597) (lf 3449251))) (node (node (node (lf 9731907717) (lf 98967321215016) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715618958) (lf 16040730831) (lf 208915598884972)) (node (node (lf 47830836371463) (lf 1597547) (lf 47830836371463) (lf 47830836371463)) (lf 103366241058964) (lf 1843413) (lf 3227941)) (node (lf 15100813471) (lf 35738356211743) (lf 128108608413863) (lf 3473751)) (node (lf 10920688686960707141640) (lf 125907840311429) (lf 132507192058063) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 4765294601) (lf 9445818464107210014896)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607919) (lf 132506252353741) (lf 25636487230)) (node (node (lf 1319063) (lf 14362173526) (lf 1319063) (lf 1319063)) (lf 4228358203) (lf 122610245099679) (lf 3391797)) (node (lf 55528088969221) (lf 35738356260913) (lf 1080992019110461608) (lf 3457381))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 12685025453) (lf 1925339) (lf 2056419)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 4093911061) (lf 16644866148) (lf 4093911061) (lf 4093911061)) (lf 4362575931) (lf 17248821457) (lf 3473729)) (node (lf 8412490009117514285188) (lf 141300197728433) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 15906611405) (lf 140754200477928)) (node (node (lf 12147925139) (lf 16644571200) (lf 12147925139) (lf 12147925139)) (lf 33538661720085) (lf 1540278906820018198) (lf 3383707)) (node (lf 2214846481) (lf 106115557138605) (lf 130307766132901) (lf 3342667)) (node (lf 127004935774343) (lf 1613893) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 756683911430455428) (lf 13087604776) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688745) (lf 16040845519) (lf 208915598770236)) (node (node (lf 10671546515) (lf 2031683) (lf 10671546515) (lf 10671546515)) (lf 34638307581975) (lf 6107586587) (lf 3309863)) (node (lf 15101075617) (lf 4228341815) (lf 9076870068535266394278) (lf 3391835)) (node (lf 1333091880732508168) (lf 1026932878448541828) (lf 1080995317913600174) (lf 92368640737296)))) (node (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (lf 1925295) (lf 180324605132808) (lf 9445818463007429755056)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 1080987069898670284) (lf 141304224751809)) (node (node (lf 1319049) (lf 138552827412566) (lf 1319049) (lf 1319049)) (lf 94905178124558541550665754) (lf 23623114832) (lf 3522869)) (node (lf 88255274378863047984037892) (lf 1441187619047702576) (lf 893035) (lf 3408231))) (node (node (node (lf 1105927) (lf 12885426211) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 7315529805) (lf 1728691)) (node (node (lf 14161207443) (lf 16644489270) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 186922681647124) (lf 3293443)) (node (node (lf 1279055281669750804) (lf 131956831289446) (lf 1279055281669750804) (lf 1279055281669750804)) (lf 35738221977645) (lf 6913040483) (lf 3342661)) (node (lf 56628003282983) (lf 1153027620231151776) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 5436465223) (lf 8389615675)) (node (node (lf 14295408773) (lf 14362001475) (lf 14295408773) (lf 14295408773)) (lf 11363464594523139899412) (lf 122609976533143) (lf 3522833)) (node (lf 53328528793617) (lf 864795044787683500) (lf 1062975421309026468) (lf 3391829)) (node (lf 6715398561535624495238) (lf 6778691653) (lf 7584211047) (lf 3506557))) (node (node (node (lf 3020005381) (lf 125355600674856) (lf 3020005381) (lf 3020005381)) (lf 62125695672361) (lf 6510223439) (lf 141304224653501)) (node (node (lf 12282224791) (lf 117661971955796) (lf 12282224791) (lf 12282224791)) (lf 1396149973036613654) (lf 14832853147) (lf 3424553)) (node (lf 319523) (lf 4228243487) (lf 9076870067985174806694) (lf 3375457)) (node (lf 97318121824393) (lf 6912925767) (lf 62129856946225) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc424abc3ff099d 0x1e0a184c3090c6a 0xb1418643118f9e 0x256e32d869492b3) (w 0x1294268495d86fa 0x19bc31184ba92bf 0x1b3436787db0ec6 0xf7c2a887950f2e)) (q (w 0x188c34a49618b62 0x25963ec879292c7 0x1d0c4b3c7e50ed1 0x15ac31482fc92d3) (w 0x1b3c36887a30e52 0x70c26a876f0ee2 0x1f9439046cf87fe 0x25b63ec87d692d7))) (q (q (w 0x25c6337896f8f02 0x25d62de89738a46 0x8441bd81bd05f1 0x1af4376870b033e) (w 0xc35a86bb0d6e 0x18d431e85768ddb 0x25e62ef869292ef 0x25ee34a862505f5)) (q (w 0x1b3436887e90e52 0x13424bec76d0ee2 0xae417d497f8c56 0x129425f498181e2) (w 0x35c06e80169307 0x261e3f287e2930b 0x19cc34a89898faa 0x3f400b498b8cb6)))) (q (q (q (w 0x25f4268498d81ee 0x1ee24c7c4a501e2 0xb2c099499192da 0x188434c4993859a) (w 0x1b5c3f18696932b 0x229c2e4889a932f 0x1a7446549999146 0x1aac46c499b8d3e)) (q (w 0x1a124cec99b125a 0xe24112499f8c5e 0x14fc2b349a18706 0x1b963ec86e49347) (w 0x265c39849a58f02 0x1f943ae49a7873a 0x133c25e89a98ed2 0x26542b344bd894a))) (q (q (w 0x26ae3ec8732932b 0x20924d6c7d30ea1 0x1dfa4d7c17702da 0x26ce3f189b18fca) (w 0x1f1431649b58a4e 0x1f8c34a47c58dae 0x1c624dbc7310dae 0x1e0429249b98f9e)) (q (w 0x149a4dec6cb1377 0x1efc3b749bf8efe 0x189c2a749c18f46 0x27163ec875e9387) (w 0x26c43b449c78f02 0x133a4e4c5211363 0x265c3bf49b19362 0x272e3c48786932f))))) (q (q (q (q (w 0x273e29389cd8e72 0x26ac38b49d18746 0x2756326830c93a7 0x1a424dec9bd0ebd) (w 0x6c16e49d78cb6 0x276e3e7876093b3 0x1d94368871d05b9 0x277e311869093bb)) (q (w 0x26d434a49e1899e 0x279639983a693c7 0x8924f3c9cf074d 0x6140d081a91266) (w 0x27ae1b8869493d3 0x1f9439849ed8cb6 0x1b5c39883a493df 0x1f943ea49f18fc6))) (q (q (w 0x1b8637080f493e7 0xbe44fac96b0e61 0x18d417449f7874a 0x27ee14d822493f3) (w 0xbe24fec2a90789 0xd941d249ff8e42 0x4f44d285289403 0x26963f287b6827b)) (q (w 0x280e45280e11219 0x1b8a502c5c90d19 0x18ec34346c18d82 0x228c070890a8dc7) (w 0x1c343be8754940f 0xc3a504c211084a 0xb241744a0b83a6 0x119c4f04a0d81b6)))) (q (q (q (w 0xd64344446788ca 0x283e199868893c3 0x1c3e10886c50e1d 0xc22508c963099d) (w 0x18a42a74a1383a6 0x285e1fc84ce942b 0xe9250cc6670449 0x26cc4ae4a1b939e)) (q (w 0x177c34b4a1d8a4a 0x1b4439c83a4943f 0x8d411247878f0e 0x288e3ec87169443) (w 0x23e643488f9002d 0x1c72512c5cf0d19 0x1302513c7650f12 0x28a615c89dd93ba))) (q (q (w 0x28ae3cb87bf0ec5 0x15f2516c54f0982 0xc22517c1d50c96 0x27bc3f14a31839a) (w 0x27c64f886969467 0x130a51ac9d3074d 0x28de16f84c38c56 0x1d9251cc9bd0989)) (q (w 0x289c2604a3b8f12 0x24040bb88c6947b 0x24440bb88c8947f 0x290e154820e9483) (w 0x29160c281870415 0x1e72523c5af0d19 0x292e3c88a498fca 0xc3a526c6610d29)))))) (q (q (q (q (q (w 0x1a52527c6330c7e 0x1c341084a518c4a 0x26964d287e28e1b 0x295634b8a538c0e) (w 0x295e14d81a1041d 0x29662e8829f0c3d 0x1f8c52dc96309a1 0x5a52ec6d70ed2)) (q (w 0x3ec40ac815103e 0x208a40fc101020a 0x207c42788e1131a 0x297e326830e931b) (w 0x29860c38189107a 0x1f6a4fac9f50741 0x1f3c3ed49b99372 0x26e64dc867294c7))) (q (q (w 0x1ccc532c3710741 0xae416d87170d96 0x247c34f88c894cf 0x27da534c34d0682) (w 0x1a6c48d8371050e 0x196c3ed867293ef 0x196c3394a6b8d9a 0x29be2ad890294db)) (q (w 0xbe2538c5db0c31 0x1cc41d04a7386e2 0x98c12e83ba94eb 0xdc44fa82f894ef) (w 0x59c1a082b913eb 0xe844d587d694f3 0x1bfc3e787349357 0x29f6280851a94f7)))) (q (q (q (w 0x29fe0a8814908e2 0xb62334c6690c81 0x26e632d834d1372 0x2a0636b8769099d) (w 0x1ec2541c62b05b5 0x26b62f68425135a 0x1b443f487711421 0xbe439287290d9a)) (q (w 0x1f3c3b64a8586e2 0x133c544c7e9150f 0x189431589eb1517 0xdd41d24a85950a) (w 0x1f3c3a34a8d82c2 0x1084548c783151f 0x1c9254ac5271527 0x1aea392c7e90f9e))) (q (q (w 0xc3858a978f9a 0x157412085d89533 0x9041074a9b8ab2 0x190254ec5d90476) (w 0xd741124a9f8cd6 0x133c31582dc9543 0x1b5c36587690e2e 0x6540f886fb0dfa)) (q (w 0x2a8e3e786fe8e2f 0x63430481f10f76 0x2a962ac855d0b5e 0xba4550c3551541) (w 0xc54b8752954f 0x1bfc0f74a97884a 0x147a0f7c7830d9a 0x1f5c339497192e2))))) (q (q (q (q (w 0x25bc3394aa98d96 0x2a6a556c5291557 0xae416c4aaf87e2 0x2ace16282ea9563) (w 0x12ec55aca810eb9 0x1f643a24ab787be 0x1b5c4ff4ab98ebe 0x2aee2e9855a93ff)) (q (w 0xe9255ec2b905f1 0x6542a74abf82ce 0x2b0e4d986949583 0xe3a4f1c37513c5) (w 0xe3e0a8814b0652 0x312361c6c50d85 0x189c2a546c58592 0x1b2c3af87930976))) (q (q (w 0xe2c11e82248f27 0xb144ac82eb05d2 0x2b1e1658640958b 0x1fb4564c9cb0a3d) (w 0x1a42566c95d1597 0x1fa428f866f0bfa 0x1b5c366877f0faa 0x2b3e26787690eda)) (q (w 0x1ca4568c7890ee1 0x2b560ca81f095a7 0x256a56bc2cb0449 0x1fa429186730732) (w 0x1b341ccc77f0faa 0x133c3b4876d0dae 0x19ba56cc65b094a 0xdc455e4adb8cb6)))) (q (q (q (w 0x2b7e06984be95bb 0x1b5e3b486d70eba 0x2b8625283f9099e 0x14a2571c1950aa1) (w 0x27341d0496f92de 0x26c42914ae58a46 0x2ba61ef88cc95cf 0x1ff2575c9c70a45)) (q (w 0x12942674aed815e 0x26ae4d5867295df 0xb6c578c9d30741 0x2bd6555852295e7) (w 0x135457bcad305f9 0x2bee2dc867095f3 0x1c0c57ec7890e95 0x122c0fb842115ff))) (q (q (w 0x17fc3384b01850e 0x6340ca8a6e9607 0x12442934a6f85b2 0x2c1e1ef84ba960b) (w 0x1314584c9db0fb5 0x16bc1eb8b0b8cde 0x12fa586c55b0aba 0x1d94587c6730c46)) (q (w 0x1c7436686d10fb6 0x1aec00146d18e32 0x1d8425f46bb8d7a 0xb6c3ed862b0d9a) (w 0x12fa35ec6d10ce6 0x1852366c4a5156a 0x11342ed47198942 0x19a255ac6170c3a))))))) (q (q (q (q (q (q (w 0xf7c44d46698966 0x2c4e38787b49623 0xc3258ac3df1169 0x2c5e0c381d915ae) (w 0x1bfa58cc2c505cd 0xcac32043118622 0x1c1636a87049637 0xbe4395c6d50e55)) (q (w 0x2c7e1648016963b 0x1082590c1d10449 0x1b5438f4b238916 0x1c7e54c82108dab) (w 0x14a254cc1af1631 0x1b4416d4b259522 0x2ca6245841c964f 0x1092385c70b0421))) (q (q (w 0xd4411247538ea6 0xba40d38b1e9657 0x188c3394b1f85de 0x1b2c3af87d70976) (w 0x1ef63df87bc965b 0x14a43048b2f8f0a 0x14a4548841c9663 0x1072599c48b07be)) (q (w 0x2cde2458b3587be 0x1d1259cc48b1471 0xa1c56a4b3b92ca 0x2cfe4b286fc967b) (w 0xba25a0c03705d1 0xd044fa4b43847a 0x1d263df8748968b 0x1302060c0c105a1)))) (q (q (q (w 0x1d7c2624b479572 0x17542ad4b498d96 0x15741eb84c09697 0x1adc35a8002969b) (w 0x1b2c3af84be8d6b 0x2d3e06384be8d6f 0x1c025a8ca7703bd 0x2bdc2694b538f7e)) (q (w 0x2d5607384d495ef 0x1b2c3ebc7d714d9 0x2d5e53286cb8e66 0x15645acc3d70975) (w 0x2d760b883ba96b7 0x9642f6836b1625 0x1da25afc6910d2a 0x19e456349ef93de))) (q (q (w 0x122c48d4b61844a 0x7445508b1e96c7 0xb145534b65830e 0x148a553c18703be) (w 0x2a1443d4b678efe 0x2dae1f8855c96d3 0x29c25b6c37d1315 0xb2400b86b10366)) (q (w 0x29c632b82e905de 0x7d25b7c5110995 0x39c53f4b71832a 0x2dd6312867296e7) (w 0x29fa5b1c40b16c5 0x272426a4b77870e 0x12c4166864096f3 0x2df62558ae696f7))))) (q (q (q (q (w 0x226c20e83d71549 0x1d0c4378b35050e 0x1da444687e503aa 0x223c267848b150a) (w 0x1a6c34f84a51146 0x6ec44a88a7112e 0x13ac278857107f2 0x5542934b7f8ade)) (q (w 0x1f943fd877f015e 0x2c043b4805f00ce 0x22f44388aef0916 0xbaa5c0ca85115e) (w 0x21401989f7056e 0x201405780ab02aa 0x22c4580805f00ce 0x13ac5c0887b1236))) (q (q (w 0x55457649f78d36 0x2c8c293805f00ce 0x1da43f287430efe 0x232446a8aef0916) (w 0x7644fb88c710e6 0x2d94553821304ba 0xfe40dd869b0d3e 0x11d423584270866)) (q (w 0x61c4c284eb0826 0x147a4fbc3d100b6 0x1da43f28aed8efe 0x122c4878aef16cb) (w 0x2a1446c4b8187f2 0x23045c089530d52 0x12da5c0c3f90376 0xc944ac864101f2)))) (q (q (q (w 0xba411e82250642 0x2e0416281d91566 0x2dfc4c289f7123e 0x13ac20984330862) (w 0x16c1e88643030e 0x190c32b84f10ae2 0x30c25b49f78ade 0x2bbc24589c896ff)) (q (w 0x2b9a5c0c8af117a 0x34c3664b8382ce 0x2a25c3c91f170b 0x13ac5c34b8980de) (w 0x2e2e4fb83f9170f 0x156c5a584b716c1 0xfcc1fa803b000e 0x1c25b864087e7))) (q (q (w 0x175411281b50596 0x19e62ac855d0cf2 0x2cf25b0c15515cd 0x23244898b3515fe) (w 0xfe443d891b16c6 0x1a7c1f98679170a 0xb4c0c38b8b0d36 0x104c218842703b2)) (q (w 0x15c4275805b07a2 0x6ec1fc89f703aa 0x48257fc56f0c86 0x149c26a815501ce) (w 0x1f3c3df87830ede 0x1c5c37f8701018e 0xa1c481805f15aa 0x231c33c8b010916)))))) (q (q (q (q (q (w 0x1a6c34f83f31216 0x2bfc48788ff10f2 0x13ac20984270862 0xf441fc81870376) (w 0x7540ec82d300b6 0x190c2b7857113ee 0xfce2b786430cae 0x10cc33cc4eb0825)) (q (w 0x16c1e884f107e6 0x29c227849e87e7 0x1d2c59b46ff815e 0x1c0659e87030f12) (w 0x21c238bc7e50df5 0x2a1445e4aff96d2 0x59c5c04b379236 0x2da61fc81bb150a))) (q (q (w 0x20145c0c075015d 0x59c1d282710516 0x2e2c0aa8b449717 0x2b7439087e50e62) (w 0x2da445882b906e2 0xf44209847508d6 0x6ec1fc8b3700b6 0x190c32b869b09e2)) (q (w 0x13ac1f989f70ade 0x2d161ba89d08e43 0x5540b5881b0682 0x17c03387fb015e) (w 0xa1c5428b010916 0x2a9401a83f49037 0x1c0440289130156 0x13c447f805f00ce)))) (q (q (q (w 0xa1c40d8b631602 0x109c1e883f9166e 0x1872380c47508d6 0x2bfc12e87010d36) (w 0x61c0dd872103be 0x15cc2b8856f07f2 0x104c23583f313ee 0xfce02d83d109d6)) (q (w 0x2bc056806f0109 0x1c861be898e8e03 0x1a7c4648b85118d 0x190c1f984f10cae) (w 0x13ac4fb856f07f2 0x13c45c3890e87e7 0x26f456f481b87f2 0x206c4fb4aa5894a))) (q (q (w 0x34c59343f387e6 0x34c35e481b869a 0x27de57882d88d7b 0x2bd2578c15b0a45) (w 0x196c57fc34d02b6 0x2cde2d8866e964f 0xfcc35ec34d0d79 0x19ac5bf864096d3)) (q (w 0x29fc0a583290182 0x196c5b440c187a2 0x60c5894b6987e6 0x118412c862d0bda) (w 0x8cc2fe833b05aa 0x147c348895b0b3e 0x1fa43e5866f0ce6 0x1f3c3c487d50efe))))) (q (q (q (q (w 0x1da43b687710fca 0x196c2528aef0d9a 0x59c5bb88c68edb 0x11d41a68af502aa) (w 0x13c441084eb0826 0xfcc28e805b07a2 0x5b453c88c69627 0x104c21884750182)) (q (w 0x242441088af09d6 0xf440c381bb09e2 0x306169851d00b6 0x11c402d83d10cf1) (w 0x29e627889088cf3 0x190c58986790181 0xfcc32d866d0ae2 0x13ac47f40c196d2))) (q (q (w 0xb4454f467989e2 0x23fc15c8af8953f 0x208407f8101115e 0x2be607383f90376) (w 0xcb6197832d0c81 0xcb40a783271635 0x3fc07b84b7153e 0x10c423a876d1046)) (q (w 0x2be427581170826 0x190c2b1818709e2 0x15c402d83d107f2 0x30416983f30cda) (w 0x137c2388412864f 0x104a26fc05b07a2 0xc9c219882b0202 0x16c1e880c109be)))) (q (q (q (w 0xc9e241851e8183 0x3060608b2707e5 0xe9a26fc28b0745 0x2b4c2694a9f850a) (w 0x3dc0994af98602 0x2cda589c151029e 0xfe456c4b698fbe 0x225c278889507e6)) (q (w 0x2b3a5bbc0c109d6 0x223c35488a30cb6 0x225c44a84a516ee 0x13ac06083f307f2) (w 0x2c7c0ef40c189e2 0x61c1318387075a 0x4ca567c05b07a2 0x2ba25bbc4b7065a))) (q (q (w 0xba42ac82c516a2 0xccc2d783d7163e 0x1d74339866f0976 0x1da40aa87e50faa) (w 0x129432d84cf15ce 0x16c0c3898507f2 0x3dc5bb4b5187a2 0x5b4567814f02a2)) (q (w 0x26144588acd1046 0x2b3e1e8805b030e 0xba4595c3571655 0x2d8c56782c503b2) (w 0x15c45a888c90d52 0x10cc0c3898509e2 0x104c23a84710862 0xf44321856f0182)))))))) (q (q (q (q (q (q (q (w 0x15c61f9805b09d6 0x2082567c23d06c1 0x5540b68b7901e2 0xb1445781df14ee) (w 0x26141fc8b1f05d2 0x2d461e8805b030e 0x22bc5668b131041 0xee41d6822503b2)) (q (w 0x122c5a8835706a2 0x23fc46386a91216 0x13c41f981870ae2 0x11d423884310866) (w 0x13ac1e880c10826 0x974538457180b6 0xb1400b81df035a 0x2c7c17782e90592))) (q (q (w 0x8741b04a71830e 0xaac5c04b138426 0x2d463c08522963f 0x1f5c3ec8b6382ce) (w 0x2dde05f84b68faf 0xe5453883330fad 0x10cc213846b0ae2 0x13ac06089850826)) (q (w 0x16c1e88643030e 0x19b428e85730ade 0x59457a40c187e6 0x16c432d897087e7) (w 0x242c3ebc48b0ae3 0x190c32b49859206 0x306060856f14e3 0x2dfe34889a50c09)))) (q (q (q (w 0x2e062ae84530ab5 0x1e425c3c5af0c09 0xdd434a4b8b8fca 0x2e3e07f830c971b) (w 0xb745c8c6290a99 0x2e5658486729727 0x2e5e1a680d31306 0x2e661be80f115f1)) (q (w 0x16ac4788b770c81 0x2caa5bbc5ad086e 0x2e6e1e183bf052a 0x2e76343855705cd) (w 0x1a1c31d823505cd 0x2e5425f4b9f8476 0x2ba5d0c65b172b 0x177c3484ba3812a))) (q (q (w 0x49c0948a08974b 0x1f8e5c587e2974f 0x1fa2529ca530d21 0x85c1c84ba98f9e) (w 0x150c2bd4bab8426 0x108a5d6c6430b06 0x298c3ca4ab99572 0x2ebe2a8867114c7)) (q (w 0x7ca5d8c32106c1 0x2d0458c4bb38e0a 0x18843374b41858a 0x257c4d484be976b) (w 0xd644a78b2a976f 0x2eee3c487a49773 0x15b25decae90981 0x27cc3ce4bbf8bbe))))) (q (q (q (q (w 0x14fc2d885690ce2 0x15b44e084d293e7 0x15ac5dd874a9783 0xb1c0db82e68e97) (w 0x1f643cf4bbb842e 0x16402d830e9787 0x2e401b88f8978b 0x2f1e16282e91632)) (q (w 0x28225e4c4730bed 0x15aa5e5c5e90bd6 0x25a420f4bcd8c4e 0x2f462a18576979f) (w 0x18143ddc7cf0f75 0x1fa43484bd38f42 0x70c2b687a10f9e 0x181a5eac5df0cb6))) (q (q (w 0x2f4c2b44bd78f6e 0x177c4f94bd38b62 0x177c5e949f38cb6 0x18ac26b4bd38a7e) (w 0x135e393876f0602 0x15aa5ecca4b0a99 0x1dc431487890f4a 0x2f6e2ef85668ee3)) (q (w 0x28de069834d146d 0x1dc6269877115f1 0x135e1be80f109ad 0x15323cac7cf0f29) (w 0x16fc0c8867514c6 0x28ae515854a8ceb 0x1e8257cc5af0d0d 0x196c5294ba99752)))) (q (q (q (w 0xf1415189a094a7 0x1efc3d14bdd877e 0x1d7e5e1875e8f47 0x2f0e2528b110981) (w 0x29821a7c34f0ce9 0x1c5c3ce4675820e 0x97408181e28e2f 0x1e76185830d030e)) (q (w 0x49404380890e3d 0x55c0a28147024e 0x2262d88670810f 0x2eba530c3f90afd) (w 0x28da5efc3df0b62 0xc3a51bc7630e36 0x1a525f0c1bb01ce 0x1efc3cb4be38c42))) (q (q (w 0xba41908ace97cb 0x1642bf4acf85d6 0x1d1e3dd874697cf 0x26843ddc25d0785) (w 0x26825f4c3571656 0x2fae1df83c50542 0x268414a809504dd 0x2fac1ab8b2b17d2)) (q (w 0x2fa631d82e884df 0x63431d8af90aa1 0x89257cc2ef05d2 0xf141c083850546) (w 0x1c7416f4bed877e 0x1d9456087890c52 0x34c3df84bb0f2e 0x1d960ca83df146e)))))) (q (q (q (q (q (w 0x8923cbc1d90615 0x2a244af47bf8702 0xac01682ee946f 0x2fc62e4868697df) (w 0x2fce48585df1209 0x1da25fac3ff1235 0xf7c269854f1716 0x28825c5c53f07fe)) (q (w 0x28dc4ae4a2184be 0x1442bd4a3781e2 0xbbc1638a2097ef 0x18225fcc3c505d2) (w 0x2e8a5fdc66f1322 0x2c243374bfd876e 0x18f41734bff8976 0x300e24784229803))) (q (q (w 0xa602c63d05d5 0x8ec2af46c38d86 0x30260338422980f 0xc2a605c2971655) (w 0xc3a606c3850f76 0xe145954c0f83ba 0x1dc2608c3c50786 0x3c44164c1387fe)) (q (w 0x28dc4174c15917a 0x30661908390982f 0xbaa60dc3751315 0x1d7425d4c1d8366) (w 0x13443b4c7690fca 0xc2a60fc4a507be 0x98c1874c2184ce 0x269a611c2c512b2)))) (q (q (q (w 0x308c11249a78bbe 0x1082612c62f0cce 0x123c2ef86070e8e 0x309e29f85688e8f) (w 0x2562614c64b0f2d 0x308c60c4c2b8c96 0x2d0c1754c1992b2 0x1c00281109687)) (q (w 0x2d1e5a3841e985b 0xc224d3c375134d 0x2032617c1bb06ca 0x1902618c287050a) (w 0xd2460d4c33864a 0x1cee39e873a986b 0x9940a84c378746 0xc2261cc38d0612))) (q (q (w 0x14fc2b54c3b84ba 0x19643454c3d87fe 0x310654484d0987f 0x3062621c65b171a) (w 0xb141748c23158a 0x311e142880e988b 0x2d3c3b0834914d5 0x177c1ff8bc08ec3)) (q (w 0x13c02980a694d7 0x312605e86409783 0x312e0b989a10785 0x1a5a626c0570615) (w 0x1f3c3d04c4f9752 0x19d617886748f43 0x31461ad83530449 0x314e109821d06c5))))) (q (q (q (q (w 0xf0a62ac5430ae9 0x2eda62bc3851876 0x17742bf4bb7894a 0x316e1ff894098b3) (w 0x2e5a62ec3870611 0xa2446a4c5f8cb6 0x2f7e32d8bde98c3 0x2e32375c73d0dd5)) (q (w 0x1cec1d24c638cb6 0x20c407888c098cb 0x30446058bec98cf 0xd5c15183c49817) (w 0x31a631b855e9823 0x169c3434c6b8d0a 0xefc1748bf90c76 0x3c445b4bf986b2))) (q (q (w 0xf7c49c4c6d9052 0xb14164811098df 0xcc11f81b698e3 0x61c0f04c73830a) (w 0xb460c482d083c3 0x17e2335c5ad0cd5 0xf4420845f98b52 0x15161ea85448823)) (q (w 0x12da209c3d10825 0xf3c1fa44b787a6 0xfde1e783f687eb 0x7920efc18703bd) (w 0x61c0f141e5830e 0x17de2d485f683c7 0x17622ebc5a70bad 0x169c2ed45d98b4e)))) (q (q (q (w 0x6de0c281b68bb7 0x6e20dac1850369 0x191c4ac41b9830a 0x31de323865698eb) (w 0x2f22510c1851441 0x167c2e34bc98b52 0x17162cf85c48b8f 0x17022e1c59f0b85)) (q (w 0x5fc0e545c18b3e 0x7260bf81c88397 0xfa2161c1810585 0xf2420443e9878e) (w 0x17b62d085ec8813 0x67a2a0c5a30a81 0x191c5c7419f82fa 0x2e7e1ae8b9e971f))) (q (q (w 0x2a7258bc64b162d 0x8845dd4a9d8b4e 0x2fae0b88bea9777 0x9ba5e5c5a11795) (w 0x308c562426f82e2 0x1bb60be86ec958b 0xa35fc6bf0005 0x1b2401340038d72)) (q (w 0x1b1e36380268d73 0x842013c6d3004d 0x1c2410846c98e0e 0xb0e38982c28423) (w 0x109218fc72d063d 0x1d4421246d38e9e 0x1c263aa84248e0f 0x111a212c7570849))))))) (q (q (q (q (q (q (w 0x1d6c23444478eb2 0x1c4e3ba84f888d3 0x13e2396c77709f1 0x1de427c474f8ef6) (w 0x1d463c6854089f3 0x18b22a0c78f0a81 0x1f2431647558f8e 0x18b63e5862c8eaf)) (q (w 0x11a218fc7e5063d 0x1f9438944698fca 0x1ae63ec86b88e27 0x1cb2223c7d9088d) (w 0x1f643aa472d8fb2 0x1d5e3e787568eab 0x1ba236ec7890db9 0x1e243a746e98f12))) (q (q (w 0x1b9e39e86e68e9f 0x9a36fc73d0dbd 0x1f4436440278e7a 0x1b4e3e886d28d93) (w 0xa39ec7d30f55 0x1f4c10840038fa6 0x1c1e3e987068423 0x1bd2377c7cd0ddd)) (q (w 0x1f3416146f58f9a 0x1d463e687508587 0x1c2235fc77d0d7d 0x1cbc36d47098efa) (w 0x1be639786f88db7 0x5a397c8f1002d 0xf4c00b442f885e 0xf3e1e7801687a7)))) (q (q (q (w 0x5a3acc843002d 0xf4400b475b91de 0xf561ea801687a3 0x5a214c429002d) (w 0x21dc00b4435886a 0x1dde47480168eeb 0x5a3bcc8dd002d 0x23f400b477b918a)) (q (w 0x1e2647a80168efb 0x5a3c6c8e1002d 0x23b400b478f915a 0x1f1e47280168f57) (w 0x5a3e4c893002d 0x5421c40179002 0x1f2e4238438802b 0x10e2005c00b0871))) (q (q (w 0x21843e540118022 0x1cbe430872e8873 0x1d622a2c18b0a89 0x217c3ad475982f6) (w 0xf560c583d48eb7 0x1d422a0c1830a81 0x20d43ba47518306 0x1dde42b87768eeb)) (q (w 0x1dea3bcc84b0ef1 0x21b43be477b9082 0x1e2643287888efb 0x1e3a3c6c84f0f19) (w 0x216c3d5478f907a 0x1f1e42987c68f57 0x5a3e4c8390f91 0x2c5c18440178fea))))) (q (q (q (q (w 0x1f360b089e28f97 0x2e4a3b2c34d0ec9 0x3e43bd47cf832a 0x285416c47d18206) (w 0xaec38f47d3832a 0xb8416d8193057a 0x2d0c01681b68fb3 0x25943e947e585d6)) (q (w 0x5447c47d39446 0x1fd64a5800b0022 0xf3a400c9650a99 0x23e2421c10301f2) (w 0xb62423c10301f2 0x1b543ca88619722 0x16c433887e10fb6 0x192c2bd4877832a))) (q (q (w 0xbea456c1d51127 0x23763f788c58e56 0x2272470c25f0569 0x100435d48e587fe) (w 0x23a626884d5095a 0x23b645185df1139 0xb14477c1a705d5 0x293c0e983d291e3)) (q (w 0x23f64be895e91eb 0x188438d8be50a99 0x16c40ca887705b2 0x285651a82d893c7) (w 0xefc14a82a10f7d 0xe141e147bf878a 0x1efc6288295146b 0x2c5e1eb84ca949f)))) (q (q (q (w 0x21de43b862513c5 0x19642bf85dd0d25 0x1b6c04749e38c6e 0x97c13480a6811f) (w 0x2e4e01b82e69723 0x8945ddcbbb058e 0xf141df8b9f04be 0x2ed42a64c7997f2)) (q (w 0x2a5a5dac96512da 0x108a54bc4a9094e 0x2c942114c7b8916 0xbbc0c6854e964b) (w 0x131425d80c70c4e 0x31fe12085d698fb 0x31f64e2896518f9 0xb9c640c45718fd))) (q (q (w 0x18bc31a86870d12 0x271426182da9907 0x8ec50c44c39446 0x1c7a50cc68d0d12) (w 0x31e2642c1bf038a 0x9040db4c7986b2 0x18ec17382e9006e 0x7c2643c68d0d12)) (q (w 0xe543594c898376 0xb1c5dd82e89917 0xa8414a82249777 0x323e0e18c26991b) (w 0x1812648c287074d 0x7c2649c59f0b42 0x203a64ac17f02fa 0x325e434894b191a)))))) (q (q (q (q (q (w 0x1fec45d883d1919 0x32663c58526907b 0x326e38487ad0b8d 0x293464ec9b30a45) (w 0x328616082fa993f 0x434651c3870619 0x20bc652c64d058a 0x258c25f4ca7917e)) (q (w 0x1e043bf89c5130e 0x199c3444ca98a46 0x32b60e1856a9957 0x1fd2657c37d0d2d) (w 0x2f6a658c5190a2e 0x70417e4bdb8a7e 0x32d61bc86949967 0x5f40c1854d10a9))) (q (q (w 0x1cac4c3897a996f 0x152a4bdc78b0efe 0x16c45da4cb98b62 0x32ee2d2866e976b) (w 0x197e19e865f0ce5 0x12ea56dc5b115b5 0x171265ec3cb078e 0x10fc369c6d30f52)) (q (w 0x1b4a65fc59f045a 0x1b2438846d38b3e 0x8b42e2428d851a 0x330616282e88e23) (w 0x1c2a661c5a30a99 0x15aa161c31b0586 0x93c17c431b8c52 0x32ee2cf8cba998b)))) (q (q (q (w 0x331e0bf817d03e9 0x309a664c0490ad5 0x3302665c251049a 0x11c6644ccd86b2) (w 0x333e012854e9993 0x2c62668c53f0a95 0x1c3c3d74cd386b2 0x1a42388c59f0e22)) (q (w 0x1a5266ac5a50b42 0x33661b58cd78cc6 0x1a1266dc53f1991 0x11843484cdd8b5e) (w 0x167c6614cdf8a4e 0x338601d83ce9987 0x7d2671c5d1036d 0x443bb4ce58046))) (q (q (w 0x2562673c00b002a 0x21b45dc4ce98c9a 0xd9434a4bb986b2 0x33860c28ce099d7) (w 0x152a3d9c7b30bd9 0x1a4a676c59f0b46 0x2eec1124cef8cc6 0x25c24a80ac99e3)) (q (w 0x33d63da85ec99e7 0x33de139827b0e19 0x33e62f881d90aed 0x5400580110f19) (w 0x2a442114cfb9232 0xe9453d81f69523 0x33fe1998a6c99fb 0xe82680c34915e9))))) (q (q (q (q (w 0x26dc1d04d038e76 0x336666c8a08936f 0x1a2a678caa119e1 0x1c5c0fb4d058cce) (w 0x298e531854a9a0f 0x34262de843d0cde 0x1a42685c37b0e19 0xc945dd4d0d8bba)) (q (w 0x344633386869a1f 0x6da64ecc9d12b5 0x2eba689cb191682 0x2ebe0c883470b7e) (w 0x344a68ac65b15e9 0x306663a8c191756 0x26aa68bc72b0f4d 0x129c25d49ab8692))) (q (q (w 0x27fe4ff86fa9a33 0x15aa68dc9cd0a45 0x341e29f81c31a0e 0x2caa68ec1bb061d) (w 0x2fac1378b9b04d6 0xa5c112426f82e2 0x12345924d1f8546 0x6240c282e69a43)) (q (w 0x18ec64086869a47 0x2a46548851e9903 0x349663e83331659 0x200a3c9c5b10f25) (w 0x212c484882104de 0x15d413381de9a4f 0x271c2624d298af6 0x15162d585449a57)))) (q (q (q (w 0x3182188c31103ed 0xdd44f84c61850a 0x34be4e384be9a5b 0x2e4c1744d318a46) (w 0x34ce4e585229727 0x1a4269ac33315e9 0x2b269bc5231366 0x1e5a69cc299012a)) (q (w 0x26cc4ad4d3b871a 0x2e4c67182e69a7b 0x338e31786350d0e 0x152a69fc46f0bed) (w 0x12ea6a0c3db0b7a 0xbf26a1c7991476 0x117c2b34d45838e 0xbaa230c52708c2))) (q (q (w 0xf1c20e4d47831a 0xa40564d498792 0x7341854d4b815e 0x353e195866a9a9b) (w 0x148a6a8c48d0a4d 0x9a404f4d5382ce 0x10c4289814d0296 0x355e3aa87e69aab)) (q (w 0x2dfe2ef865b16fd 0x8e401884590109 0x2fe26acc0a9015e 0x1a843424d5b8d4a) (w 0x357e2e486849abb 0xd4c6288d1f1469 0x1fb434b4d6197da 0x35963258c0e9ac7))))))))) (q (q (q (q (q (q (q (q (w 0x2fda3a3c3ff0e8d 0xffc54a4bf7809e 0x316662c86969acf 0x1dfc6b4c96709a1) (w 0xffc5734d6b8a46 0x35be1fd8b789adb 0x1f9a6b8c5af0a95 0xd344c54aa99552)) (q (w 0x99c2b981e29ae7 0x1a8c6b04d7580b6 0x35de24886089ac3 0x35e614584911661) (w 0x35ee2f083fd0acd 0x2cbe3038b2f0a51 0x19da641cce31905 0x2d0c0db467792de))) (q (q (w 0x1a2a6bec2eb19c7 0x8ec3454d7f8baa 0x179c3318a089b03 0x133c34b869508c6) (w 0x132a6c1c967130e 0xa841dd4d85895e 0x2f365e689569b0f 0x36262e681af0ab5)) (q (w 0x2eda6c5c0f1176d 0x161c32b4d8d81a6 0x59c5524d8f8c86 0x15d406085769b23) (w 0x177c5688d628183 0x5842934d6392ae 0x255c4d48b069b27 0x365e2a1855a9b2b)))) (q (q (q (w 0x15626ccc58d0cad 0x16bc6cdc5830a86 0x30861358c209b3b 0x31d26cfc1dd1759) (w 0x31361628647189a 0x35a26d0c69b1b31 0x149c3e6877f0c46 0x35a65248c3c8f9b)) (q (w 0x78a6d1c3ff09a9 0x6ec1844da580ae 0x36a656185229b4f 0x36b63438dab8cb2) (w 0x190c2c185430181 0x190c2c186569b5f 0x36ce2f286909b63 0x11a2118c2310da5))) (q (q (w 0x259c2f283fb08ce 0x27042b34467930e 0x36826dac4d508d3 0x32e24cfc5c9133e) (w 0x26943014cb98a7e 0x14fc1ef8a2c9b6f 0x5c464683ba9b73 0x36f609981529b77)) (q (w 0x36fe58c83811441 0x293a6e0ca2b0981 0x1294535417982f2 0x29ae1ef84c4949f) (w 0xbe26e1c53f0a99 0x19026e2c17f0302 0xae416d4dc78a86 0x372e1b882fa9b93))))) (q (q (q (q (w 0x15aa6e6c34310ed 0x12ea6e7c7270f46 0xb246704dd1938a 0x374e26582ef05d2) (w 0x21d26eac37112f9 0x161c2c988eb195a 0xf2420e848b11e6 0x1e8c3a483cd078e)) (q (w 0xe7c58186929baf 0x1f1439987e70faa 0xf2c15c83430eaa 0x2c0e1b8865b079a) (w 0xb6a6ecc5dd1b5d 0x9b40a84ddb944e 0x377e0af8b049bbb 0x3c46f0c15b1ad5))) (q (q (w 0x29960b38a649bc7 0x127429d4de58682 0x6a41774de78d42 0x37ae10980849bd3) (w 0xb6a6f6c65b0f89 0x2a043a14def81a6 0x37ce06984c09be3 0x37d61e683c91959)) (q (w 0x1a1a6fbc3f10995 0x23143b94df986b6 0x37ee39d83a6918b 0xb6a6fec6d50f35) (w 0x38063e28dff8e2a 0x4823f1c7e30a95 0x148a701c16b00ea 0xa141d24e0582c2)))) (q (q (q (w 0x382615c87549c0f 0x156a705c6e90e51 0xfd42ae4e0d8b92 0x238a708cabb1c1f) (w 0x259c5774e1389e6 0x1cac5394e158f22 0x38660e18a849c2f 0x386e1e583c9099d)) (q (w 0x1ffc47982ab0c39 0x11f4246848b0bba 0xf1c1e4841d0ace 0x27b446147ff879a) (w 0x23ec2678a890d52 0x230e1e583c90d36 0xeea70ec06d0419 0x11f428f4e1f9342))) (q (q (w 0x51470582fa9c43 0x388e1a48dc89c17 0x35c16484b50189 0x98c1e14e2581f6) (w 0x17246884e278412 0x91e12385d89a23 0x1302714c5430ab9 0xd1c57d4ddb9bb6)) (q (w 0x2bee15c8dca868f 0x372e145848f0c0d 0x1af2715c2450bb1 0x384c47b46bd8cb6) (w 0x37c46a44e138a3a 0x238c1e583c90916 0xa1c3034d499c26 0x38be27588de9c5b)))))) (q (q (q (q (q (w 0x26d434b4d499a92 0x237c46186569c63 0x22ac6a488f309d6 0x23ac3b789569c67) (w 0xf2c71985871bae 0x35244798e1311c6 0x375e45584eb11be 0x1e8c6fa87ff10e9)) (q (w 0x23ac267876f0e92 0x230c6eb86430ca6 0xf2c1e484eb11be 0x23cc70988e31156) (w 0x79c2cc47ff9a92 0x1ffe3ff88f69157 0x82a461c1670741 0x59c57948eb83ae))) (q (q (w 0x375e0dd81f69a93 0x82a6fac2cd061d 0x32f446d4e1383aa 0xf24540875d09e2) (w 0x1a6c32b4cbd8796 0x38d60ea830e9c67 0x319271bc0e105d5 0x3846664c6586ca)) (q (w 0x38ee2c38e329c73 0xbaa65eccbd1c5d 0x23da717c1a901ae 0x4b41984cbd997a) (w 0x38fe0d48ab29c7b 0x1de2720c97f05f9 0x2424008800b002a 0x35c06e87789c87)))) (q (q (q (w 0x391e13085f69c8b 0x39260d482c705cd 0x8324fdc28f13f5 0xc2a725c1d10526) (w 0x56c5754e4d8c96 0x7ac20f4aeb95be 0x2b1a727cc3d07fe 0xdec5044ac78c96)) (q (w 0x196c4b94e5186ee 0x395601d81b49ca7 0x34da72bc5431159 0x5843f84d378cb6) (w 0x3543614e5982d2 0x36c3624e5b819a 0xca409940db8962 0xcc01482068653))) (q (q (w 0xdc01582068053 0x52e194814a9cbb 0x19ca194c69f17f1 0x149a72fc65b069a) (w 0x1382730c48d02be 0x398e04f840b08f2 0x395a732c0dd1685 0x32cc0cf4e578b0a)) (q (w 0x1c2c35f86ef01e6 0x2b444af46ef8e1a 0xbf4734c7291ccf 0x15ac38b8c949cd7) (w 0x216443183ff050e 0x60c0bf85830b1a 0x21641ff8a849cdb 0x39be2798850950b))))) (q (q (q (q (w 0x39a64c080f11cd1 0x122c25287c515d9 0x13ac278884d1092 0x2bb632d81830302) (w 0x6042528e670c59 0x2bb44314e678306 0x1a7c354885110d6 0x1d5c1cc4e718d56)) (q (w 0x213442484a50f8a 0x60432d84eb09e2 0x20ca1ccc83f0306 0x215420b8e57198e) (w 0x21641fc8b070976 0x29cc57789571076 0x1cac38289c512ce 0x5fc3c587810efe))) (q (q (w 0x147c41f84a50302 0x13c442688490916 0x21ac34d886309d6 0xe667378e710732) (w 0x3252737c731073d 0x29ee14383a514f6 0x1f32699cd330e39 0x12945c54e718916)) (q (w 0x30f44e084d49717 0x1dfc6a949c187fe 0x39d64af89671ce7 0x2d0417480b90eb1) (w 0x313418581cd1542 0xb1442e817b18ea 0x39744784e778c8e 0x21544e088589cf3)))) (q (q (q (w 0x83442685910b16 0x39c0bf804d021e 0x39ec07c87589cf7 0x37460e4e799cf2) (w 0x40c07c8759183b 0x307c4264e7b858a 0x39f627684e71092 0xcc055848d0fe5)) (q (w 0x37423e8ab30fca 0x3e442687590f9a 0x39f442881070206 0x39e473d885502b2) (w 0x97c41f80e71026 0x308c1c6826304d2 0x39e632382c5070a 0xba405c81030eb1))) (q (q (w 0x39e45508b41058a 0x312273ec17b10ba 0x8943ac85450656 0x5ec0d081d303aa) (w 0x1d6632382c510ba 0xba434f811b0789 0x59c6544c49858a 0x13cc07088511092)) (q (w 0x312441f80c706ca 0xc3c3ac8cf1046a 0x2d0417386471cfa 0x217473c8aa105d2) (w 0x29ea3acc2c502f6 0xe04409883f02b2 0x218c11288330716 0x1d646d081af0352))))))) (q (q (q (q (q (q (w 0xd9473c8aa105ce 0x191c162885d02f6 0x1d6473d8c748eb3 0x41c4e0884c94f7) (w 0x76442c80e702fe 0xc2c6268c75154e 0x217453d8855058a 0x44c32387591cee)) (q (w 0x81a3acc75918ea 0xe146a64a7b846e 0x2f943ee866e9893 0x15aa678c5b1196e) (w 0x39de0c1817f07fe 0x160c42a85b10a99 0x292473cce7710b2 0x1fac5d24e7b92ca))) (q (q (w 0x5fc2ef85690f46 0x13c44244e7d8306 0x25942a783df1cff 0x2132740c18302fa) (w 0x1e7c73b8e8389d6 0x218c2c688551d02 0x1d64435865b1cfa 0x2b6441f4e7d90b2)) (q (w 0x213443183ff0d52 0x13c42758aed1092 0x191c42c8e7d0cae 0x13cc428875910d6) (w 0x1d7406389829cfb 0x1aa407387c5188a 0x21344318e67094a 0x13c42758aed1092)))) (q (q (q (w 0x21740bd81810cae 0x21ac32d86470306 0x5ee27988510eb2 0x218c42eccf110a9) (w 0x39f40bd85870b06 0x5ee3ac886b0cb6 0x282a3acc0e311dd 0xf7c2a748ef821e)) (q (w 0x33c60c1817d15db 0x82a733c0dd11e1 0x2f42015c1a70056 0x56c6544bd183b2) (w 0x5ee0bd88669cfb 0x32524efc9df09a1 0x5fc5394e81850e 0x17c6634e858302))) (q (q (w 0x142c2eb8686998f 0x3a1e27988668baf 0x1e9457e8b351cfd 0x218c61e83ff0916) (w 0x162c2c9885510b2 0x3a1c428817f0b22 0x39da744c4eb109a 0xffc577876f0f46)) (q (w 0x3a2e27888591092 0x213474486570c86 0x3a2c4264e8989d6 0x3a2e32b86450c86) (w 0x51a746c1af1695 0x204c3f980f10142 0xd940aa816d02ea 0x20ec1ac83bd078a))))) (q (q (q (q (w 0x2162050c27102f6 0xa1c43185871cee 0x7d464a80a1107e 0x1ca45a987a30dd2) (w 0x20cc0be817f0e4e 0xefa050ce8b1d12 0x20fc1ac87f382da 0x3c41b288131d0a)) (q (w 0x5fc05082fd1b8a 0x3a0c0bd883b0302 0x1a7c43340a190ce 0x219c34d88629d0b) (w 0x1c9c3d185690bbe 0x60c0c0817f14e6 0x1a5a742ce85107e 0x5fc539872b0fde))) (q (q (w 0x1a7c41f83710302 0x3a260bd883b0142 0x29cc4b58731157d 0x3a1c428818102fe) (w 0x17fc0bd883b06e2 0x218c34f883f196e 0x17746d780a10d36 0x32de74388511d12)) (q (w 0x32dc3cd872b1b89 0x20ec34f883f06e2 0x2c1265bc0a102f6 0x32dc4334b0582ca) (w 0x5ec41d8e8510b2 0x313c2b440a18142 0x3a1622983f4996f 0x60c0c084a50ea9)))) (q (q (q (w 0xd9432a83c29d0f 0x1e8c73c4dc59b8a 0x5f4391872712ca 0x27144c14e798306) (w 0x9c44248c950dfa 0x4846e284f1018e 0x3c4409816d01ce 0x20ec0c0817f05fa)) (q (w 0x606275884d02f6 0x7d437e8e7b0df5 0x5fc73c818100be 0x284435818302fa) (w 0x602409c4eb109a 0x1e9c3958705198e 0x218c2c388591cee 0x606275884d1026))) (q (q (w 0x3a042d888010df9 0x284435818302fa 0x218c2c38a849003 0x20fc73688551002) (w 0x5ec41d817f0302 0x39da0bfc4eb109a 0x215442c85b117b2 0x164c2c8858b10c6)) (q (w 0x60c0be817f1066 0x13ac42680a110d6 0x151c32d885c82fb 0x39fa0bfc0a110d6) (w 0x21ac3f3865b1d0e 0x275c275884d0142 0x177c0c0c0a110d6 0x36bc0bf88548307)))))) (q (q (q (q (q (w 0x6042ee818310b2 0x3a2a0bfc4f310a2 0x5f40bf88630d52 0x3a1c3f389ea82fb) (w 0x21340bd883b0cb6 0x21ac0be883f09d6 0x2864338e7f0142 0x39220bdc16d1c3d)) (q (w 0x11cc209417d86a2 0x4820c0c57702ff 0x8320c1c10300da 0x104a400c2a90b12) (w 0x1b5416c481383ae 0x20ee1998a469067 0x133a41fc05f03e9 0xffc73b87a515a2))) (q (q (w 0x2126252858310b2 0xf7c3cc8a3b1be5 0x2136050883719e2 0x219c426884910a9) (w 0xffc5c24849894a 0x195c3218859109b 0x219c05088371092 0x20de1cb82d88143)) (q (w 0x39fc43383990141 0x19843aa40a190ce 0x117c31184ce8733 0x192c5e8484999be) (w 0x215651384be90a3 0xf12050c0a11d05 0x11bc2fc485982ea 0x219a42ec6170c3e)))) (q (q (q (w 0xec1fa40a18142 0x173c24b861e90c7 0x21ae138861690cf 0x15023a8c3cd0ea1) (w 0x116c12343cd879a 0x15060708e44848f 0x34ea060c6430181 0x190c6e34a478c96)) (q (w 0x267e34d899e950b 0x392a477c64d11dd 0x180465f4bd18b12 0x2f662cf8c9a8c03) (w 0x34b24d5c1671355 0xa3c7134c9582c2 0x5e635281789937 0x278a65fc6491cc5))) (q (q (w 0x18c42be49e38c5e 0xb2471745798af2 0x119e24084668afb 0x2b0260cc6471831) (w 0x332438f4ac18a7e 0xb641278317016a 0x2af417e81f105ba 0xae439587050daa)) (q (w 0xb6238fc0a10386 0x1b5438f81f10456 0x1c7e0e182b90e0a 0x332c12c89ff03e1) (w 0x1afa4ffcc8f0386 0xbf40128cc9016a 0x25944b582dd0a9e 0xae437e86fb1446))))) (q (q (q (q (w 0x65429f82f10ffe 0x1c7a663c0a10386 0x1ffc15c86d513b2 0x105c2a7471f85e2) (w 0x7d438fc71f0f36 0x70c2b5870d198e 0x65415c89ff0a7e 0x27660508c8f0b42)) (q (w 0x7d464785a10e3d 0x1c7e29f81c30ad6 0xc5c3858bcb0ea1 0x256c348823304b2) (w 0x1cb43f68cbb0cde 0x1dac568896d0eaa 0xb0407680b712be 0x28425282f10ffe))) (q (q (w 0x8cc18b8d0a816f 0x1fb465d866f12b6 0x2843b58ad112da 0x19bc119870a93ff) (w 0x1f143f387d519aa 0xbcc18b837b0eaa 0x4d43a74c8f8142 0x1fb44b68cbb084a)) (q (w 0xf3464786950fce 0x27fc26783fb07fe 0x3cc35d86bf0d86 0x323e05082f10ffe) (w 0x1794384813509f1 0xdec36487a90b86 0x256c3488233062e 0x25b43f68cbb0cde)))) (q (q (q (w 0x1dac5688a8713fe 0x1ffc05b8c8f12be 0xf841ef84a505e2 0x1f1205bc0a107b2) (w 0x3b417986c3079a 0x13444ad840107fe 0x1ffc4b38987099e 0x12fa27cc0a105e2)) (q (w 0x1f543ae8673016e 0x12941ef83e109f2 0xf342d885ec816f 0x8cc316870f0f6a) (w 0xffc179831706f6 0x3354337867307f6 0x133c268895b0d22 0x28ec4b389870fbe))) (q (q (w 0x129405b84bb0eba 0x2ae425d40b78142 0x13e625283df05e7 0x1884313854917fd) (w 0x12fc51382e08a93 0x38ca2e1c6870666 0x1514320462d8b26 0x2ae63af8c3c93ff)) (q (w 0x2f945ffce4f0a9d 0x1d743b18a490e92 0x323e29f84a5160e 0x323c65dc4eb1191) (w 0x164c43988c715d2 0x16344668587119e 0x331e229868c95d3 0x3902574c4f115d1)))))))) (q (q (q (q (q (q (q (w 0x218a665c96b12ce 0x15642ad8cdf88a2 0x2334678c5c9133e 0x133c3b589c5160e) (w 0x233c46383ff094a 0x2324318864309e2 0x1a6c57484eb0cae 0x342e2c98c7695d3)) (q (w 0x34ee16e8dfd0a9d 0x2e526e2c0dd0fa1 0x19da6e3c6250c56 0xf4a6f9c48b0b62) (w 0x18fc01687e500da 0xffc2b34e1f830a 0x339a713c53f0acf 0x74c1054ce79266))) (q (q (w 0xffc2694e2f80da 0xf6c2d9854a9c83 0x345c17e4e458c4e 0xb0417e4e4b987a) (w 0x338c71b4e4f81da 0x164c4954ce381c2 0x74449189f31252 0x27ec103820f0376)) (q (w 0x249c490892d1656 0xccc16380730012 0x3840d382ef06b2 0x116404149f38eb2) (w 0x247a041c4c9007a 0x135c4134e639a2a 0x1d243d28c3d116a 0x135e1ff841d15fa)))) (q (q (q (w 0x398c26b8d151285 0x99c2ca861b08fa 0x2caa26bc1bb03a2 0x176c26b8e639296) (w 0x132c1eb83f107da 0xee4103820f0106 0x5540ba816d076a 0xccc16280730012)) (q (w 0x69c177835906ae 0x13943ac863f01c2 0x252c4fd408389e2 0x203a26bc3c307db) (w 0x34e44aa8d1502ca 0x1abc2c4861303ca 0x135c1db8207041e 0xccc0d380050012))) (q (q (w 0x26822edcc2d06b2 0x99c1034d399296 0x39b62d48b2b13f6 0x30b469c82c70bb5) (w 0xbbc1ab8759058a 0x53a2edc009034e 0x13ec27f8b2b04ca 0x132c22c8511086e)) (q (w 0xedc10385db006a 0x34e4163863f09ae 0xd643ac82c5185a 0x240d382ef06ae) (w 0xf42c78246876f 0xf61f88b6b0abe 0x27cc04183b70241 0xd6427284f1007a))))) (q (q (q (q (w 0x1cc0d382ef180a 0xf3c5b7403d81c2 0x1652041c429086a 0x15fc103820b0552) (w 0x39b4041805700b2 0x18d40c4863f0592 0xd441ac82eb180a 0xede1fb84ca848f)) (q (w 0xd64335842b09fa 0x2db445f445986a2 0x3f4081882f12aa 0x13c426bc3590666) (w 0x16c40ad867689fb 0x25444aa89370916 0x193c4ff45db905e 0x3452327cbb917a2))) (q (q (w 0x193c417867782b6 0x3e407b85db08b2 0xccc27284fd0106 0x91c171818506b2) (w 0x38401e84f10232 0x12c426b83d285c7 0x384123818505c6 0x91e08c84f1007a)) (q (w 0x20c02b83ed040d 0x6a417581890c7e 0x38408c82470afa 0xd441ac84f1007a) (w 0x81c0e78e62848f 0x20c0368121076a 0x6a417581890c7e 0x13c401e80e10afa)))) (q (q (q (w 0x186a171c24706b2 0x10b421985a70942 0x75c0e785951656 0xed41dc8207041e) (w 0x1b40908e6d02ea 0x62431f82c90106 0x13c401e80e105d6 0x252a1dac35106b2)) (q (w 0x123456643ed89e2 0x255445f880f08b3 0x135e1ac84a1905e 0xc2426b44fd91ea) (w 0x13c427e8083039e 0xf41f68b2b06b2 0x5d417183b5030a 0x91c09083ab02da))) (q (q (w 0x13fc1db44d781c2 0x12c406d81310856 0x4840b684d70263 0x91c1a8803d01c2) (w 0x387c04143b785c6 0x2dba041c18501c2 0xd6435744d787ee 0x186428d8ddc89fb)) (q (w 0x115c22584fd09ff 0x1aba22bc4270786 0x132c229844909fe 0xf0c26b842708ae) (w 0x36c098812f1342 0x81403680830962 0x2cac4fd83b7023e 0xb8c1da818507da)))))) (q (q (q (q (q (w 0xd5c1ac8351048e 0x13c4272803d01c2 0x13c470e88f88107 0xa3c07082e90592) (w 0x13c40e788f88263 0x91e07082e90592 0x10942a783e30d85 0x189c25584ad1c8a)) (q (w 0x122c01f84d11ade 0x24dc45f891d01e2 0x2524417895111f2 0x259c3c08965197a) (w 0xb8e05085230efe 0xeec088826b17cd 0x55417141118242 0x8142ca817b0222))) (q (q (w 0x87c14782470262 0x37a427884e5007a 0x18f431a8cc11a46 0x6840c682e90592) (w 0x446070808305de 0x348c088894b0449 0xbbc0d082e9058e 0x44627880e10106)) (q (w 0x10dc2d3868709ad 0x18ec6f4803d085a 0x4c607082e90c7e 0x132c09886a30a21) (w 0xf4216843707ee 0x20c174863f1bd2 0x83201ec11101c2 0x4c603a8b1f0c26)))) (q (q (q (w 0x13c40708cc10941 0x29dc13481310d46 0x1282098c2a90776 0x3304351813102ea) (w 0xba4163822509e2 0x444154803d02f6 0x348c07082ef0342 0xffc5bc41318106)) (q (w 0x2504407848d01e2 0x2f4441788bf123a 0x27f40aa8175023e 0xf4112817b0262) (w 0xb1c0d081110552 0xba46918cc105de 0x13c427280e10106 0x3c41be8a5a807b))) (q (q (w 0x13c401e892a8107 0x4460e78206807b 0xe140e681170611 0x91e278892a8263) (w 0xb8e07e80f70f8d 0xed60ad81650fe1 0x440058015002d 0xf8454b43b79016)) (q (w 0x2842db84bf098a 0x93412a860687ef 0x115e3118db2849b 0x180c303822d17b1) (w 0x135e4da8ba48943 0x153422085b51411 0xbfa220c0a10a9e 0x1a4217fc37d01e2))))) (q (q (q (q (w 0x2845af44fd8cc2 0x21e050808689ff 0x2f2a288c0a1174d 0x2843ec45db8142) (w 0x1d660508c848c9f 0xa35ac0a10d69 0x28454b40038142 0x1b0e05086c28fb3)) (q (w 0x1afa35dc0a10d75 0x28438646bf8142 0x1c3e050870e8e1b 0x1b22385c0a10e15) (w 0x28410846c98142 0x1fc605088e88423 0x2822474c0a119b1 0x28416148f58142))) (q (q (w 0x26d60508cf68587 0x1c42146c0a10519 0x2846c147118142 0x27fe0508e5093e7) (w 0x1bba504c0a11cb5 0x139448e40a18142 0x164449746ef89e2 0x1a6c4854a978b16)) (q (w 0x13c44854b5f921e 0x2e9e34d8d0a96df 0x1bde35f86f70391 0x2f2e1ba816115c9) (w 0x15aa5f3c6bf0e19 0x2fd449f4c858806 0xc3a5fac5930b16 0x16142bb4cd992ee)))) (q (q (q (w 0x21ea67bc54303aa 0x204269cc913032a 0x122c4a84811891a 0x340c3f74d6f8b1e) (w 0xc3c0e682249a07 0x360e317863b0cce 0x36ce29f85df196d 0x1bc26eec6b50db1)) (q (w 0x29520cfc19f0d7e 0x122c30346f18916 0x2c00887c69c3f 0x19ca728c927002a) (w 0x27144b684bf026e 0x196c69b89d70fce 0x1b0c2124e5b894a 0x2d4024845f1cc7))) (q (q (w 0x257c28f802507ca 0x272c25f84bb099e 0x1fa43f689c5150e 0x26d222fc4a50fce) (w 0xd9e1d083a706ce 0x39b623f83fb0839 0x331a73bc5c90c3d 0x19942874cc788a2)) (q (w 0xb7273cc6870d1a 0xb41044e7b832a 0x61c5904e7f841a 0x18cc083830c9643) (w 0x8c0cf4e818c7e 0xf020cfc2d905b6 0x1582741c2450476 0x28241e64e878362))))))) (q (q (q (q (q (q (w 0x1b82744c3ff0802 0x9442f646e18006 0xc340e68ad684a3 0x37ba56bc6470612) (w 0xf647314def8682 0x38d63258e349d17 0x2582747c0e30995 0xf7c5854e91832a)) (q (w 0xbbc06384f11212 0x10b421b8ce70b62 0x253c32d8db10866 0x169c2d683a90d0e) (w 0xec432b8587128e 0x25844844b0b8c86 0x77c2bf841309c6 0x8640c681b7000a))) (q (q (w 0x190c2d5821f0b52 0x10cc216843719ce 0x253c68989471616 0x1a1c6d885870b16) (w 0x169c2d682190cae 0x2c2e32183a90762 0x22143438e91129d 0x339c2c3858b128e)) (q (w 0x16a42d68daf0182 0x169c21b8433085a 0x13cc4934e938b56 0xec453c8e931d2b) (w 0x2c2e58588a10752 0x1a1a749c1df0afd 0x156a74bc5a70b5a 0x169c216855910c6)))) (q (q (q (w 0x192c67b4e998b56 0x202c15689469d37 0x3a7e02884129d3b 0x15d2585cb0b1295) (w 0x16ac2d4857700b6 0x13c45c589089d43 0x3a96083830e9d47 0x2da753c4eb1295)) (q (w 0x40c3974ea98cb6 0x70c55e472f81f2 0x24642528d629d57 0xd9427884eb1212) (w 0x3abe2ef8e1e9d5b 0x3ac607680f31cc5 0x10b42d482ad0e31 0x251c759c5a70866))) (q (q (w 0x24f41d884f31d5a 0x13e275ac94b1616 0x24640338ce7091a 0x13ac2c689091ca2) (w 0x22144a584f109e6 0x251c15682a9076e 0x3ad421b8433085a 0x3ad4756894a9d6b)) (q (w 0x25e2585cb0b127a 0x13b474c4eb58cb6 0x252c354858d1d66 0x156c32a894a9d67) (w 0x16ac2d381f1031a 0x19542cd4eb7910a 0x156c01d872e9d73 0x158c2d585a71d72))))) (q (q (q (q (w 0x22140e188bb0612 0x3ae42ac472f8376 0x158c2d585a70e5e 0x3acc58582711d6e) (w 0x177c4eb472f9266 0x252c34f894f1d6f 0x251c39786fb130e 0x294a397c9331d66)) (q (w 0x23d275cc2710916 0x13ac67d45b98b72 0x251c2ef8eb89d77 0x252c74a89331d66) (w 0x3af631485669d73 0x1d7436a8a4905b6 0x129406984bf0ece 0x3a5c19985091212))) (q (q (w 0x3afe2d685a70d0a 0x387c2458ac90f81 0x10dc219842d1ca2 0x143a75fc5df1d7e) (w 0x33ec760c4e709c6 0xd6434288a11d7e 0x9c475c894f1d2e 0x10dc219842d0b5a)) (q (w 0x1cbc75989470b4e 0xc2a397c9331296 0x8cc4ec4eb383c6 0xae475582d906ee) (w 0x1bec524896b1446 0x65437e89650a9a 0x369418649d98a7e 0x2f4c4a74da58616)))) (q (q (q (w 0x2f4e354869f128e 0x10b421984371d75 0x3aca75dc94b1d73 0x3ace3238c4d058a) (w 0x3a5a75fc3df191d 0x2ee610f894f1772 0x196c27880b71211 0x22ec0e18bd31772)) (q (w 0x2c2c10f82711d66 0x3aec39788850ac6 0x39c75140b79296 0x19c5d94bb9832a) (w 0xab461e83b70f4e 0x10cc2168271128e 0x3aec442872f086e 0x2ecc2fd85969767))) (q (q (w 0xc240dd8bd30cae 0x9c44a586471772 0x3aec2a385631616 0x221405b88a1032a) (w 0x27640f845978e5e 0x165c45d81c31617 0x9c405b88a1032a 0x143a05bc8850e5e)) (q (w 0x10dc216859789e6 0x1a7c2d685a70d0a 0x252c278894f1296 0x2ece1ff841c8e5f) (w 0xedc2ef848f14a5 0x251c21684370866 0x2dc15482a704e2 0x123474e40b78e5e)))))) (q (q (q (q (q (w 0xfe45aa43b78916 0x304728472f8626 0x16b43424a5389e6 0x15c46734b558b4e) (w 0x2ee6219842d086e 0x1a7c5aa84f10a1d 0x39441db8bb9129e 0x161c2c1894709e6)) (q (w 0x10b42d4894b14a6 0x24f42d584370866 0x39542ac40b7816e 0x3b426843b78ab6) (w 0x16402a8dbc9773 0x127430a4bd3801a 0x30474bc9270d4e 0x252c2d585a70b52))) (q (q (w 0x87c10c82af0562 0xb146714e9d816e 0x3a742c3894a99c7 0x2dc10f82190562) (w 0x3a8e2c5894a9d3b 0x16ac2d480c11295 0x3a8e4938e9d1d46 0x87c49989e90ab5)) (q (w 0x27a62d585a70446 0x3ace4c38a5105f1 0x104a75dc341073d 0x162c750857509ce) (w 0x10cc2d4894b0c86 0x3a767518e9d0b56 0xc22750c73b1d75 0xdd44158ea381fe)))) (q (q (q (w 0xb141854ebb86ca 0x3b1608081209d87 0x191c1628b77061d 0x3b1e279894a96ef) (w 0x253c155869b0e31 0xffc6b18ad9128e 0x16a42758919094a 0x234c2d38433085a)) (q (w 0x249c74e893d016e 0x2dc46983710e33 0x4341844ec99212 0x22ec75d87189d97) (w 0x2dc46989091d92 0x255a38ccec71296 0x3aee4b3898712c6 0x13c438c4ec98e62))) (q (q (w 0x274c1cf47199296 0x1cc44c389ea93a7 0xd0c32d8371073e 0x3b3e1b082e69d9b) (w 0x2c2e0e181951615 0x1dfc34d8e210c29 0x255c56c8967129e 0x242448c84a507fe)) (q (w 0x169c2d484f109d6 0x2dc4698e9d127a 0x2dc10c82b11c43 0x16a474b8719043e) (w 0x1c6415882af0b4e 0xabe10f80b70432 0x2b0238cc19305b1 0xabc4a54e9787be))))) (q (q (q (q (w 0x2f361ff8bcc855f 0xbe2768c0f10d9d 0x1cac524831b8636 0xd0441987ee9da7) (w 0x1dca419c4cf12c6 0x22840ca88331d42 0xc3c1b282b7058a 0x386445d82710612)) (q (w 0x234c74e893d07fe 0x3fc4154833816e 0x13543b9873b151a 0x22ec138883301ce) (w 0x3a7449e83ff1c32 0x163449980b711a6 0x249c70c88bb0c8e 0x86415883ff09e6))) (q (q (w 0x24f444282af043e 0x3ae405b88d31d3a 0x3a8608383089067 0x9c427386f1124d) (w 0x20cc2c989470bbe 0x3b5674e893d055e 0xdc44158ecb1175 0x3b54765c36506ea)) (q (w 0x2c1a76ac0b711a6 0x14262848909094a 0x16c44a7869d16aa 0x1edc70f8605124e) (w 0x159c3cf8a49138a 0x1644499853f04e2 0x20cc2c989470bbe 0xabe74e893d055e)))) (q (q (q (w 0xabe1578ed51231 0x252a419c63505cd 0x1d640f842af855e 0x13c0ff81e296ab) (w 0x259c5248bcc83ff 0x8040fd855a9dab 0x3b5e15785ab0b4e 0x3b6610081fb0ac1)) (q (w 0x3b6e05b816711a5 0x2e9c1ef8b39128d 0x139c1b089271db6 0x131c05e8909096e) (w 0x2c645598641018e 0x8640f28647058a 0x10dc111821f0b5a 0x7ec74e80b70b56))) (q (q (w 0xabc10089e91296 0x234c1b88ca88447 0x88c0e988bb016e 0x252c53c82af018e) (w 0x249c05b88d302ce 0x37ec3d344c79d8e 0x48448c8155187a 0x131c177833309d6)) (q (w 0x9c44f4822300ae 0x6ec49e80b711a6 0x252c10f8e9d03fe 0x7ee15781fb0402) (w 0xaac57e8b29128d 0xffc61e880b0f4a 0x249c499816907be 0x2dc46984f31dae)))))))))) (q (q (q (w 0x24240dd8e9d127a 0x24644a582af09e2 0xe9a100c94b09d6 0x2594260854f05ae) (w 0x1e9c3cf873b138a 0x24cc1ef8c3d0a7e 0x3a9c48c84a51dae 0x9c427889090402)) (q (w 0x3a7449e80b711a6 0x2284157894b0376 0x2cfc56a41fb83f6 0x9c42c689331d2e) (w 0xabc0dd8e9d127a 0x86415888851296 0x80605b81fb043e 0xac43538e21124d))) (q (q (w 0x252c10f81fb0432 0x191c1008657016e 0xabc10f81fb03c2 0x12da05bc94b1d3a) (w 0x16b4162864109d6 0x22840f086470b56 0x78c006894b016e 0x3a74157821f03f6)) (w 0x5bc4b9086e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(19,130868728892618215167950853),(20,792726454290980997),(21,8560104494653659848837),(30,1008923427472842921),(65,1720563079982800927),(67,5801031609882269859949141360254980),(68,14020088513050473963580),(71,15089787958356128948230),(80,28317776298909169624835092882556359134184931999748),(91,15772033109),(96,9187550532977523703905),(109,959366236768223379),(136,6494042136800291520647),(152,869295345141883041),(158,3579028655863773691916),(165,549711270947254738863902572686),(188,76473192180267822683013265),(189,70729281737441757120184479),(190,1031430430090764457),(191,131406002446470),(192,609136625549358436973200851078),(193,824251651279978631),(207,51177306242105847302383458256748167174),(218,810742502202318980),(219,1026915284316102788),(220,1026919682631049348),(228,10847144907794660253702),(229,10847144912193109417990),(239,819750800968704134),(240,1035927981531660455),(241,1035923583082487942),(242,1035927981531652230),(247,13023617511363596025864),(255,1035925232752582793),(264,1769972931565568044),(280,307042983687519092713074475045),(291,15034130528),(294,1657386790648406055),(296,13503521126143398363185),(311,77379886400857008009109649),(326,277330607695589446404865884176),(353,262462330902642123870004674578),(360,837769598330101906),(369,1008893737839919200),(377,382851053672497160),(383,1396163716931960863),(388,104465886920854),(392,1589797059492626440),(397,108210298300744259745538086),(399,124826092160020613624643610),(403,23623114829),(404,76473745438468247414636692),(406,1108009767241474203),(419,14020088513050473668653),(423,4612235513113841344553),(435,1000352269719158943043713048608),(455,549703412597448901392638066830),(460,1878054926790836274),(474,86871083065377),(475,71335183677961894102401192),(486,224307217989731),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(500,11953940565911115702276),(502,1925333),(505,563017030140657681),(506,116561924366468),(507,56494725401866777075387826720672481286),(516,12027736550504854511622),(520,126458200178887),(521,117661570228358),(530,15053020595190753755202),(532,923326993851793540),(535,932334193106534532),(538,986377388634980484),(540,119860593524899),(544,484580867991042345405566264820243863289892),(547,15385070990219155111948),(555,210014304886863),(556,563003283426500625),(559,948294110353500279782905651266),(560,108211847827261846859669536),(563,227056735150159),(564,1544795152240623686),(592,61147003104704680988997221355635703874),(603,981902380739747986),(606,391859901523591188),(609,15384967400829514850324),(619,4501514517374382506016),(623,96718234826099057001496593),(636,454911396825137160),(638,25636487259),(639,945823066384076886364528320556),(644,102768029778214399205220439),(648,262466865186185465618499887131),(672,99515802632276),(674,15436906723),(676,4612172462719125594149),(691,1612349146651181143),(696,563012082607071312),(700,1071984270166769830),(702,125906229469331),(715,1121517817881592012),(732,20771479616327491572077834781940203566),(736,13429788193594314358828),(737,5192923331761277002917761473871892),(738,13429788193594314162220),(739,13429788191944442740780),(747,5192923331761425220963724221186220),(748,1135039063399170220),(749,33551491928950896100589612),(758,13503521126143398363182),(763,131957436039342),(764,131407076245678),(768,37480722203630075017445425),(790,1139547611433148585),(807,51177427936563469212387987541813526534),(815,25502392379),(820,9076816018191838306482),(821,138555311210682),(826,14429905059),(827,68725986787359),(828,16710811732),(858,1751936540138848260),(859,229253879316500),(860,126033025614159698469126149),(861,1787965337157812228),(862,8389304373),(863,1823994134176776196),(864,3318039),(865,1842008532686258180),(866,7748447747163028619411),(867,124521868339641412000743429),(868,1751958533056086060),(869,21542969404),(870,47834460635156),(871,463918594066292758),(872,1391681010038964244),(873,307042983687519092713074475052),(874,3547445),(875,188571949088821),(877,3350799),(878,3514641),(879,3547409),(880,19949268407121976427069444),(881,1153060608666992819),(882,3416349),(883,3547421),(884,3514655),(885,3547423),(886,3456759802112509794809503356636015011421011972),(887,1744982),(888,508967237542461488),(890,3252519),(891,252559716987521837668862312452),(892,3350823),(895,594278926303732231058777817224),(896,62871669684270893737582734),(898,3547433),(899,14499618272979467206722),(900,14942340130748496445506),(901,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,307042983687456031321362907180),(905,1860053722420887578),(907,2941225),(908,11363464594523139940357),(911,886454532439467932373360123940),(912,47834460512287),(914,3137847),(917,3547447),(918,1878068120930369562),(919,846825343151766333608108015703),(925,3547457),(926,3219821),(931,4169428079251954999304),(932,3481929),(933,1481740908830965798),(935,1932111316458815514),(936,218259904036963),(937,14610298737421724516418),(938,1878068121400131634),(939,1896082519909613618),(940,2150190453584585897409895756611588),(941,80273342496875),(943,2941269),(944,671105069659865153),(946,4612140928724499865641),(948,188571949088836),(950,37782695435645196773670965),(952,255041945254946268964603609110),(954,756685010740740136),(955,1026900988382969956),(956,954843394345042004),(957,864771401797632064),(958,1134987379439861884),(963,1589806406750830624),(964,1080944183911415920),(966,963850593599782998),(967,819735405523927094),(969,15385147569556373020740),(970,3449189),(971,9076838520244908998831),(974,74357424264358147099336872),(976,3449191),(977,3481959),(981,1035908187637710950),(985,14610325770565971460142),(989,9445602264932722991264),(990,3481969),(991,633896029395852146353091379345),(994,1860053722890649650),(995,1008886589873487968),(996,810728206269186100),(997,8634116662475879710870),(998,29319661219447289413885974),(999,107605761626495690282967060),(1000,864791743903596608),(1001,15385039458423552778281),(1003,68727060865121),(1004,262468981064678267941168398340),(1009,1724938037689598020),(1010,8412530547011919970441),(1016,14648255073431129866244),(1017,1153027620231151775),(1018,136354073264332),(1023,1491011),(1024,8892371081156141301896),(1032,1134986279256858705),(1033,8523359645637123842215),(1034,711649014467035166),(1037,68725181423666),(1039,118207634505758),(1049,135802303979684),(1051,93089686470811945632407588),(1053,1153060607592603709),(1054,7121280982050014674960),(1055,1333140808999944228),(1057,887309742778802308),(1059,136351724003460),(1060,945892588104166460805685567520),(1062,56630687998005),(1064,8781695141208258961583),(1066,169880251416596),(1068,1153027620096835729),(1070,77380144848956866029813934),(1072,107605761626495690752827428),(1073,116561924366501),(1075,77380587593332632860598448),(1077,9445818464107210014769),(1083,4612194980714644938793),(1097,8560329705973257527462),(1109,1117020816129425449),(1110,8560329705973257527465),(1121,1441205211435089980),(1122,1544768760739938326),(1134,1724912745834758166),(1136,8855301951524280041616),(1138,1035926876180766772),(1140,7748142939086975578280643652861996),(1141,8560329674634894049415),(1142,1080990366486618164),(1143,968374537145360519),(1144,824258248953725061),(1146,262470492037476332793191841836),(1148,136349240836228),(1150,391859900986613782),(1195,188023401275474),(1196,1107989974220185750),(1197,25636610110),(1198,210015109963807),(1199,188022327517206),(1200,563012082606972964),(1201,25636266046),(1202,3416421),(1203,3383639),(1204,2810185),(1205,3383607),(1206,3416445),(1207,209463475306528),(1208,563017030879158352),(1209,563017030879158304),(1210,4612235513113774497824),(1211,1071984270166614182),(1212,1720442135448969278),(1213,194067963502614),(1214,188570405363734),(1215,188022327238678),(1216,11437373172956055117855),(1217,186922815889428),(1218,8855464092652247195732),(1219,3383679),(1220,3137917),(1221,8389115964),(1222,83021986971678),(1223,391859900986613791),(1224,3121521),(1225,119859049816219),(1226,14094924821460748386366),(1227,23690330174),(1228,8744567407048492089396),(1229,1157564209166024768),(1230,1157562001754161216),(1231,1139547611097506012),(1232,8633945526239057166495),(1233,1612349146651205702),(1234,3137905),(1235,34155954726159422702485535),(1236,2810197),(1237,563017030140698686),(1238,2271904730338006202848682145497134),(1239,106113677393950),(1240,194069641445446),(1241,3137889),(1242,14905446628855839596585),(1243,549474892828344352),(1244,68723033915428),(1245,228704928792608),(1246,187473242751008),(1247,226505905537056),(1248,463926292795146262),(1249,1603336998251692068),(1250,3416405),(1251,2892117),(1252,188572754378784),(1253,3514721),(1254,2892097),(1255,176478126473248),(1256,29319402897474615681351712),(1257,1391648023146627120),(1258,968378385771675798),(1259,25636610158),(1260,10957829906074121445417),(1261,3449173),(1262,25692699239112873404039188),(1263,1720563081526566934),(1264,9445872513898734166197),(1265,14094443002827449352254),(1266,1873533183140954144),(1267,3579028674007997480992),(1269,210014908719159),(1270,210015110045751),(1271,2810177),(1272,495431697299800096),(1273,68623687457151986946961698742191243308),(1274,2398346975799809458208),(1275,19647332235247982129479712),(1276,135802303979668),(1277,8633945523490613698722),(1278,9445818439364976648352),(1279,262470492037476332793527459884),(1280,1441256888481480736),(1281,136349441753140),(1282,9445872508951536042172),(1283,1080945831702069300),(1284,15089819494550180372486),(1285,9076622340864785694855),(1286,117110606307475),(1287,1153060609606778941),(1288,1720563079982923838),(1289,855784545856962695),(1290,19647258416744840498020384),(1291,188029843726418),(1292,633901773306272447823716139170),(1293,3579028674008131698720),(1294,4612122911575399202847),(1295,210014305050686),(1296,1053947328648847525),(1297,3416373),(1298,9445872508950931939516),(1299,2793781),(1300,25692699239113973116993556),(1301,1535786853340037188),(1302,30528992889958886600376340),(1303,8781695141206178586793),(1304,855784546259771542),(1305,3137857),(1306,9445602261084499468448),(1307,562997787881824287),(1308,3579051200253008281620),(1309,3514709),(1310,1391659019605147668),(1311,954851638131720256),(1312,963858837386477632),(1313,8892375584755768656008),(1314,127554691555464),(1315,1040432131183337631),(1316,3383655),(1317,2941285),(1318,25636331582),(1319,4169428079254438199318),(1320,25636094003),(1321,616566079210716153310258774220),(1322,508967236401610800),(1323,8560158544446727987336),(1324,77380587593332631719485609),(1325,1720563079982858262),(1326,227054990114838),(1327,968374537145335958),(1328,9076870067985174544455),(1329,1715930838434857028),(1330,1441205211435073591),(1331,2398346975800010735636),(1332,9482747967847440818229),(1333,186923755413524),(1334,25502392380),(1335,51180065060858213260039120084116324393),(1336,140754200363239),(1337,1396151622304153638),(1338,1855518784765788192),(1339,869298093920936096),(1340,16712032340),(1341,6973648475517619568776),(1342,1008928926440472731),(1343,554661822473859659052858130574),(1344,227054990278726),(1345,1387154318989631508),(1346,9224493560170953719986),(1347,3449175),(1348,3137879),(1349,210562315862086),(1350,1441205211434975263),(1351,3449161),(1352,53331683213320),(1353,194069171585032),(1354,436893149017931784),(1355,1121524411662123108),(1356,1031427681043259565),(1357,623994323983129723818510745796),(1358,76171182140357687318487176),(1359,11806208974137992675345),(1360,9335106447525834768546),(1361,3449129),(1362,3579060210201847570464),(1363,626468388717354948293882445958),(1364,210564866326588),(1365,194072191909948),(1366,4612235510913610252320),(1367,5111761502069798697521240633606277),(1368,1387141674270367780),(1369,100617461989524),(1370,5192920853161189796119410466226348),(1371,454911396825153606),(1372,1535784104560877606),(1373,9335097462319832735908),(1374,1396149973036736550),(1375,1441205211435089968),(1376,13134545706772720951337),(1377,23690428478),(1378,609137228241178122638452768916),(1379,9224412492627606724791),(1380,28790497360),(1381,25703489616),(1382,563003285104418847),(1383,9298023809293577765012),(1384,3514711),(1385,2810167),(1386,10920927384338698674214),(1387,616564868735153834017265303702),(1388,4612122915425703477313),(1389,208915598811237),(1390,1396151622304178214),(1391,186922681647157),(1392,109407246131253),(1393,13134568224770857803817),(1394,436884902144081952),(1395,436896998114246688),(1396,1139547611097202752),(1397,436895898602479647),(1398,1603336999258464292),(1399,188022327517254),(1400,23623114783),(1401,19647332235247982129446932),(1402,563017030140657696),(1403,26297162157928486757777430),(1404,881490688558545369538071666756),(1405,1396151622304178198),(1406,3514697),(1407,563017030140600351),(1408,34155733387751284634075144),(1409,4612194962023282827317),(1410,193521630584849),(1411,186923755413586),(1412,3121493),(1413,3800484172986658979881),(1414,574473397570256365456716374036),(1415,14021056788617746677780),(1416,1026919676791791668),(1417,138551351550127),(1418,1026920776303419446),(1419,990909030103941189),(1420,103366375415972),(1421,9076816013242425368754),(1422,1950092727203282982),(1423,8892267485169968095374),(1424,8634116660276118233255),(1425,1477242806694625288),(1426,436893148883714056),(1427,68725986730015),(1429,8633945525140149616802),(1430,1878069769795043388),(1431,4169459609949052469280),(1432,4169450602749797728288),(1433,4169419077552741859360),(1434,1477236208819634246),(1435,1711436586065731685),(1437,2924873),(1438,89464680070542517336350758),(1440,103366375415941),(1441,99517749108884),(1442,29319402897473515364286495),(1443,3136315826187538694152),(1444,229253879201812),(1445,9335097462319832473764),(1446,841869352861222924863956205588),(1447,186926976639058),(1448,27918082080),(1449,3481897),(1450,402911936794586905668454704529741002719236),(1451,562985691576197152),(1452,186930197864530),(1453,102767402575407293557022802),(1454,7121298999746992791697),(1455,9482747966750479745108),(1456,725132872159739974),(1457,27918082113),(1458,23019135056),(1459,27649646624),(1460,1927609368179515493),(1461,8560320698775009263749),(1462,68723503718431),(1463,136905304703060),(1464,10920927384338228887560),(1465,554661822473859659052858064919),(1466,208915598377011),(1467,75264303204612190386954406),(1468,3579060207452397240342),(1469,9224480046622218576019),(1470,436899197473046560),(1471,563012083076882480),(1472,1044961022799618212),(1473,436896998114246721),(1474,47834460635189),(1475,1657454962584436784),(1476,7674566190327676371077),(1477,3800484190580992409622),(1478,210014908719135),(1479,1121500773102272671),(1480,7047444454062500708488),(1481,103366241173637),(1482,4612235504316674703380),(1483,563017029469773877),(1484,26297162157928486757777439),(1485,633896029395861152452834492561),(1486,633901773896626827518304231602),(1487,1153060604975915181),(1488,562996688168910868),(1489,62870636662092569238446216),(1490,210014909112423),(1491,1139547611097129129),(1492,3137895),(1493,105565935476894),(1494,1121523316177813670),(1495,37783433323412096962371625),(1496,1135012672032972972),(1497,1477237308465479748),(1498,1878069771674361892),(1499,47834460241940),(1500,1540278906819895315),(1501,1026924081684324520),(1502,102767107247278954608328724),(1503,1612350795918393382),(1504,6494006103054195196039),(1505,102767107193236858792738836),(1506,1107994922022486151),(1507,9150431837907345137798),(1508,131957435981998),(1509,53330676514847),(1510,1612476689999912998),(1511,188570942341128),(1512,1085494515534733448),(1513,67103426665348848495616135),(1514,4612194981814827671593),(1515,1855545176266244144),(1516,307042076661112988414421516332),(1517,1612350795918647366),(1518,633898146528692006745246269599),(1519,4612194980716322717732),(1520,1107986125592780823),(1521,25636397118),(1522,3481957),(1523,262463237744553761983627837444),(1524,138001327235220),(1525,77379886400860856299806865),(1526,633898146528692006746655572128),(1527,103366240837765),(1528,9445872513900143747260),(1529,1080990368634101844),(1530,9187528005079620517959),(1531,9076843046387410083975),(1532,77380587377131808972079252),(1533,4612235519711582486576),(1534,5213094309532466471032427897823368),(1535,7261984150550986895125064903589929),(1536,124807187701924),(1537,1477242804748034056),(1538,124806717800596),(1539,8449626707038779580580),(1540,1477224662806372369),(1541,633898146528692003997742284960),(1542,77380329122715877623849120),(1543,9076838516396282527879),(1544,9445818439364506919072),(1545,31133049957874784706805782),(1546,8855256897381701705751),(1547,9150296698026378043447),(1548,616563055420211393316076634262),(1549,68723839303711),(1550,125906229543045),(1551,55531176370198),(1552,1108016912255041711),(1553,1107986125795221654),(1554,626473528607483721824894992534),(1555,1612349146651205670),(1556,1040435979809603759),(1557,1040435979809628310),(1558,963870386419851397),(1559,100615380787239),(1560,1080943079768596521),(1561,9076816013242291151026),(1562,8389140511),(1563,15975173135897138167840),(1564,8191178623676855869590),(1565,855784546394038422),(1566,1612345298226176038),(1567,1139540462862303355),(1568,210562315862038),(1569,4612077876679308206102),(1570,609137228573228533610041229460),(1571,1116971876787560489),(1572,9076667379610442653865),(1573,633896030576466281221019943071),(1574,1121500773102297223),(1575,24092983358),(1576,9335106449725394895010),(1577,138551150149807),(1578,9076870068535266418886),(1579,9445602261084432236694),(1580,115461492611737123309273150),(1581,136354877595719),(1582,869295344537821334),(1583,68725315903541),(1584,1080969466973855761),(1585,210015110045727),(1586,1950163646374346784),(1587,9297978755151536250903),(1588,1130533264211607716),(1589,77380587570812985120686244),(1590,8486322015906839584791),(1591,1135032458745126981),(1592,7896021713497137275014),(1593,125355601207437),(1594,1121500773102297238),(1595,140754200363191),(1596,5192923326925279062997258722361504),(1597,1477242806694608904),(1598,15385431333716292706372),(1599,1080994217999302821),(1600,633901773527669423647929819301),(1601,77380587620352029118341288),(1602,1612345298024448007),(1603,77380587534779238151790760),(1604,1333157302144147492),(1605,1157561459784024129),(1606,8633945523490613641361),(1607,3800484190580992671785),(1608,11806425149670160670752),(1609,202317723689008),(1610,495449289687171103),(1611,1116998822943662096),(1612,237501021814816),(1613,77379812613877415105822880),(1614,68725986803744),(1615,53332421361696),(1616,1396149973036482579),(1617,9076667379610442522774),(1618,968380035039142047),(1619,9150553440594841485342),(1620,436895897260130324),(1621,1153060607593251003),(1622,13208332681418425950249),(1623,210014103330847),(1624,1117015317564457119),(1625,11437229051169969717255),(1626,210014908669983),(1627,495452590436761638),(1628,13134644792563942072388),(1629,136902083264576),(1630,67),(1631,571993285661066193087746924678),(1632,103366375415956),(1633,195720251220004),(1634,11437229051170506792998),(1635,1153060606586691772),(1636,1612345298024325127),(1637,1860034478551121942),(1638,1139516820879220884),(1639,13134536697922051022853),(1640,1603340847884836932),(1641,1139516820879220900),(1642,3129451),(1643,25636094011),(1644,74357719601440899416244374),(1645,1612345298225651719),(1646,1153060609606778989),(1647,121510263562405),(1648,108312969494662),(1649,8412674664949647474820),(1650,10920657160112907026437),(1651,1026940575633997924),(1652,968378385771700374),(1653,25637150842),(1654,195720251220036),(1655,210014103388219),(1656,76473745654669071571763412),(1657,72845418376549429549342860),(1658,15053047628335000698926),(1659,9076870067985376010409),(1660,74357830281905344559374511),(1661,981902380337037398),(1662,19647332181198188725927944),(1663,25502916733),(1664,563017030140698656),(1665,1724914395572043808),(1666,1139540462862303419),(1667,31133566412661804285370376),(1668,4612235513113841639501),(1669,1153058409979240617),(1670,25637544058),(1671,1130528863346401448),(1672,9445872508951535780027),(1673,8412562074958963245224),(1674,68725986787360),(1675,2941239),(1676,186923084324932),(1677,21542740000),(1678,1107986125593690151),(1679,8892384591956164354210),(1680,436886549397905416),(1681,12617949347),(1682,15385399777732575535172),(1683,77379074744117759553290256),(1684,609136625549358428175966994566),(1685,194069507112980),(1686,495431696360144927),(1687,194069507227668),(1688,436895898602307604),(1689,20737433632),(1690,851249057237835808),(1691,68726859505696),(1692,8412679160296561352741),(1693,30528992813381748808515604),(1694,23690453054),(1695,131957436063918),(1696,1603350193599430733),(1697,196268530483268),(1698,11437445226701466550279),(1699,99517748903973),(1700,29318849481640505531318292),(1701,7674638256168252850309),(1702,9076653868811560542377),(1703,138555311210687),(1704,193520556310545),(1705,23623114817),(1706,557139212270719285252192338054),(1707,1724945734069534770),(1708,66800826099900788803485832),(1709,76472859994752709356159124),(1710,9335178533710866424028),(1711,9445872513900143747292),(1712,76473450475217251263070368),(1713,508963388580839486),(1714,1040432131183132807),(1715,3800466176182147350536),(1716,1860043277731553318),(1717,436896998113935382),(1718,463924093772251168),(1719,9150634525178538500177),(1720,1603411766250586180),(1721,8389115957),(1722,131404995559591),(1723,13577312604388260708369),(1724,4169450602748790964241),(1725,1612350795918622799),(1726,8412530547011919970436),(1727,9335178527112722612397),(1728,9335178522162772713645),(1729,626473528607483716876891340950),(1730,990912328840544404),(1731,7121298999746791473297),(1732,8892375604550803300525),(1733,391859900516655124),(1734,47834460495894),(1735,140754200436967),(1736,3579060210201847668789),(1737,1585320400517603359),(1738,463926292795531346),(1739,1062977070912282788),(1740,1153058410315260133),(1741,1121526065091354820),(1742,1121523316177797229),(1743,9187519006128649724039),(1744,1139547611433148645),(1745,188023401275414),(1746,74357424264358147099312296),(1747,104465886789671),(1748,67076719362080),(1749,137995219353632),(1750,77380587570790436876828704),(1751,1121527164602982497),(1752,140754200355045),(1753,508963389520199718),(1754,4058747620859629322262),(1755,1724940787072729168),(1756,3800484189481279455252),(1757,579414276066963901515499298961),(1758,549711270910478344306795102350),(1759,70729281750959153810415793),(1760,32644723813297375276466196),(1761,1603340847884836900),(1762,7084373982552213594176),(1763,562996686692442132),(1764,1387141674270367764),(1765,1657386792661819409),(1766,4612194980714980483113),(1767,1400676115538296870),(1768,229253879316548),(1769,66498779337639292866560134),(1770,188570606690326),(1771,1333157302144147464),(1772,1121523316177100897),(1773,25692699239116721896177684),(1774,1193490186344906756),(1775,1585329197751197713),(1776,436896998113927190),(1777,436896998114123807),(1778,1441205211435032629),(1779,76473450434700800018350225),(1780,1031427680908943508),(1781,112161931239556),(1782,1860055372158091314),(1783,1387155418836803634),(1784,180875501912134),(1785,4612194980717128024096),(1786,1107986124788383891),(1787,8449599694789078581381),(1788,9445872513899807908013),(1790,2924853),(1791,1855516035382657044),(1792,36875853429412795251048468),(1793,761195758267564177),(1794,193520556580895),(1795,11806208975237504303121),(1796,15385134050509878386741),(1797,18740379571072435893780502),(1798,9335137996365948010660),(1799,70126147164364328817426564),(1800,76473118411324070242320516),(1801,8560329682331811217544),(1802,196268664725574),(1803,1950094376470724646),(1804,3800421130839018364969),(1805,22951944259),(1806,1044931881915957383),(1807,1657386792662081584),(1809,11363757335096324431892),(1810,118209647952019),(1811,1612349146651205719),(1812,1044962122512498852),(1813,1135039063399170237),(1814,13577312605486631624745),(1815,1044935730206638215),(1816,495449290693918752),(1817,1139547611433148648),(1818,1040432131183288470),(1819,117110136520868),(1820,1139527816666603701),(1821,1139547611433148647),(1822,75564874335441879278280851),(1823,1031424932129874068),(1824,1540287703248683030),(1825,981901280825409620),(1826,1603343596529541197),(1827,131957436039345),(1828,1031427681311695017),(1829,31133566489222998084861974),(1830,1040435979809603750),(1831,1396163716931960851),(1832,1008926177124515936),(1833,68726725287968),(1834,887308094182588581),(1835,1040457421293019305),(1836,711647912471830561),(1837,563010433071112277),(1838,792726454291046533),(1839,25502392373),(1840,193520556302353),(1841,262470492037476332790507159556),(1842,99517749108869),(1843,100617462030469),(1844,3210116308882340356127),(1845,3210116305033713991702),(1846,1477234009930588228),(1847,1855518784765788208),(1848,34155733464312477695336470),(1849,27649646657),(1850,436896998315532310),(1851,77380587593332633129058480),(1852,77380587570810235804811452),(1853,11363649242107862130708),(1854,436895897260122132),(1855,1044931881915957381),(1856,118211661512887),(1857,9445800424966601416864),(1858,130306356584580),(1859,8707908163811694452869),(1860,247617931981227830882779701269),(1861,2150158272886700103058918511525892),(1862,9335097462319832539309),(1863,8117526774614708363397),(1864,4612194980716322660393),(1865,4990062091780815668180820811907206),(1866,16712032352),(1867,13134545706773861802025),(1868,129208187396308),(1869,1071983720276615337),(1871,117661570228361),(1872,118210252169382),(1873,104465886920863),(1874,1108003718115508390),(1876,68725315903543),(1877,11437445230550093045801),(1878,1121525512650236007),(1879,1657386792192319536),(1880,2150158273491163044391432973639684),(1881,1860157074567520294),(1882,1720443784716410942),(1883,210015110439015),(1884,16712032342),(1885,227056064061502),(1886,1612349146651090995),(1887,463926292795531305),(1888,1121517817881616588),(1889,1107989974220185766),(1890,968361891486400648),(1892,176478529183806),(1893,1058464121072656447),(1894,562985691240636464),(1895,76169411023214990914322596),(1896,463918594066292767),(1897,130881457447797740938911782),(1898,227056064061478),(1900,8707894634869595381927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de05b83ed1211 0x12941ff8b610785 0x249c48489191d5a 0x13cc27884eb127a) (w 0x10dc219842d14a6 0x2dc30b89470b56 0x24f20fdc5a70b52 0x246406084a51ac6)) (q (w 0x13c427589271212 0x185c4a385ab09e6 0xdc42d385a9016e 0x22ea0fdc1fb11a6) (w 0x2d6a0fdc1fb18ee 0x177c72d4201938a 0x16ac2d480c1127a 0x1aac49386a9128e))) (q (q (w 0x29e40fd869f129e 0x2cd210cc4eb1232 0xffc4ab893312d2 0x24242528e990916) (w 0x88e4e58d52843f 0xac634b82af8fda 0x16a4060821f1279 0x246434d89470b56)) (q (w 0x7ec34e892709d6 0x29242b341fb89e2 0x149c26b877f0c42 0x2b6210fc5df0916) (w 0x234c278890907fe 0x16ac060893d129e 0x24642d4821903f6 0x2d40cf41fb89d6)))) (q (q (q (w 0xae475582db05f6 0x2b741a38089038e 0x1b54395865b0686 0x3ad43f3896d0fde) (w 0x7ec74a421986e2 0x10b4278859683f7 0x16b42d38685086e 0x122c56442d78d3e)) (q (w 0x2c1c2a48a2a868f 0x2424252896107be 0x16c427584f11232 0xfb60fd8587128e) (w 0x253a219c34d10ed 0x2ada16bc2d707da 0x24241f6c3ff094a 0x24f427584f11232))) (q (q (w 0x7a42b442d785ae 0x7a64b287a11b86 0x2f7a263c65503f5 0xffc5ed44d78666) (w 0x55475683c289cf 0x160c49e80b7043e 0xb5c499858d128e 0xb5e74a8eb903f6)) (q (w 0x1e844ab86270acd 0x15264eb87e9150e 0xb5e0fd865505ad 0x249a2cbc48b0a3d) (w 0x27144e585970a12 0x177c713879f0f4a 0x142476089188a13 0x10dc21685ad0d0a))))) (q (q (q (q (w 0x24cc2c5893d0b4e 0x7ec2c989470b22 0x18141cb8978885b 0x25b43db87eb0112) (w 0x16c43cf8a490f46 0x1f8a044c65b0bbe 0x3b2c4848eb507be 0x309c48c81bb09c6)) (q (w 0x16c42ef80891c4e 0xb5c469842d129e 0x24cc29f8593128e 0x7ec2c5893d0b22) (w 0x152c59d841c885b 0x221432a842c886f 0x2bbc53c442d83f6 0x11f428f877f12ce))) (q (q (w 0x2dc2d385a90c36 0x161c49e891907fe 0x2282284c1fb128e 0x7dc74b81bb16ee) (w 0x1d343a2870512ca 0x13b448483df083a 0x19c1428d071176 0x1424493849d1016)) (q (w 0xb5c469891907fe 0x24cc2c3893d085a 0x186c23e81fb0b1a 0x2dc2d389470b52) (w 0xe9a05bc4c709d6 0xd0450a44c79a36 0x1c1464c4509832a 0x6ec59e88a08b4f)))) (q (q (q (w 0x20ac07f830918ea 0xd941b883751176 0x2dc21682d711a6 0x122c2d389331436) (w 0x234c05b842d050e 0x87c75c442d85ae 0x10b205bc0b7127a 0x2de0fd80b70b06)) (q (w 0x7ee2da85b311e9 0xb5c4698167016d 0xb5e4bf88dc816f 0x2c24583442d92fa) (w 0x2f522d5c66f0b53 0x2a2c5d245ad87fe 0x1f8e0448bda8f4b 0x159a05bc0b71d29))) (q (q (w 0x1e943f486270f42 0x1e961ff85df174a 0x1302405c19505b1 0x12ac267482b87be) (w 0x1d642b5487787fe 0x228635f89b4910b 0x22ee0c8827b03f1 0x234e0cb83e70a9d)) (q (w 0x70638581c10d75 0x1c2a46ec4ad0d75 0x115c47a49098bce 0x249e1ed841c9233) (w 0x724499c2110de5 0xdcc1b5870c927b 0x2de05b894a928f 0x252e170818f0c9d)))))) (q (q (q (q (q (w 0x15a24a7c7e50241 0x177c5d289e98c42 0x29e60e18ed494a7 0x14a255bc15b0a4d) (w 0x3cc35d4ac982ce 0x8ce11986089653 0x270a59cc3df18f9 0x5a470349c387be)) (q (w 0x37bc3158ade967b 0x2d6e0c8870c967f 0x4dc1cf4b618e12 0x2dde1a48672826f) (w 0x1f125eac3e50975 0x177c2504c998cc2 0x341e14381f68943 0x37ee45a8ccd1271))) (q (q (w 0x381e19f819905c1 0x774710c0d70f8d 0xf841fd8e629cb7 0xd6435283c49d2b) (w 0xc6618c87c49d33 0x1f165298c2f143d 0x15ea612c0b71849 0x33ac1864e9d83ba)) (q (w 0x892753c62f0cb2 0xc3c1c08385030e 0x3392756c0b7061a 0xf642124ce58036) (w 0x9d613a870a9d73 0xb82760c1771d31 0x32d2763c18f067e 0x19842124cb58cc6)))) (q (q (q (w 0x1a5c34a84631d97 0x3a547448c989daf 0x33425283df07b2 0x3a261c383be9933) (w 0x1bb266bc37719ad 0x3b6e0ca82b9031e 0x1a5276ec09100b9 0x1c2a76fc663062e)) (q (w 0x9d2770c27f04ee 0x1be40e5427584fa 0x9f61fd83ff084a 0x3a5237cceb90975) (w 0xc2a74ac3d90802 0xb8275cc189030e 0x107a771c18f0696 0x15b2772c40100c2))) (q (q (w 0x16042ac4ee78386 0x32860768ca09dd3 0x3ba2775c5d50369 0x2dc1124ee98a86) (w 0x268605b89a0844b 0x1f2a557c0b7155d 0x2dc56247cb816e 0x2ad605b8ab4958b)) (q (w 0x2caa54dc0b71535 0x2dc5534b2b816e 0x2f7605b8bdc954f 0x2882605c0b71815) (w 0x2dc5f64a21816e 0x2fae05b8bea97db 0x3142625c0b71895 0x2dc5504c51816e))))) (q (q (q (q (w 0x311605b8c449543 0x2a5cdc0b71735 0x2dc63c400b816e 0x1efe05b87be98f3) (w 0x323250cc0b71431 0x2dc0084c8d816e 0x5605b80148023 0x347a137c0b704dd)) (q (w 0x2dc6b04d1f816e 0x36ee05b8dba9ac3 0x36fa0bcc0b702f1 0x2dc4fd4dbf816e) (w 0x5ee05b817a93f7 0x2c8256bc0b715ad 0x2dc6c14b21816e 0xc6615f8318816f))) (q (q (w 0x360e65e80b50dc1 0x7d2776c6ad1815 0xa1c3044eef9b4e 0x3bce6918c789de3) (w 0x38b277ac0d70ef5 0x1afc5ad4ef78bbe 0x3be64e28b0696b7 0x156a4d4c9a91c81)) (q (w 0x3bee2c781a50b9a 0x1dd277ec06d03c9 0xf0a77fc00b002a 0x6941074f0193f6) (w 0x5f433385d69e07 0xa3c5cf89fb1432 0x175e1ac8e9913fa 0xf141df838113f5)))) (q (q (q (w 0x31444fd8a349d33 0x54251ace9906a6 0x26e07e809b0296 0xe7a0a5c5851c51) (w 0x67e16c819f0452 0x8a619a833f0e19 0xbaa714c40109a5 0x38a2782c189030a)) (q (w 0x1d7c7134e2981e6 0x52e0d4814a9e0f 0x3c261fc8e5711c9 0x892509c1031425) (w 0x2c62785c293053e 0xe2c1124f0d8352 0x3546c1438b871a 0x3c4624887fa9e1f))) (q (q (w 0x3c4e0e7809900b9 0x5a396c65d0e59 0x1d403988090afa 0x66416c401780da) (w 0xb3471a4f15867e 0x3bfe0088efe9e2f 0x314278cc3810449 0x38d278dce9918ae)) (q (w 0x18f44564f1d858a 0x147427a4f1f9c6a 0x3c8e26684b91e43 0x393c65082530391) (w 0x175e35285d684a7 0x27861ac8be913c1 0x48237cc6c30df1 0x1be25f4c06d01fa))))))) (q (q (q (q (q (q (w 0x7fa37cc0d10196 0xeec09081cd03aa 0x7fe1c380ff1d46 0x1fcc1e2829b1341) (w 0x3c964fd8c4a9c9f 0x1a94727835b06a6 0x3c661c28f189e4f 0x185a794cd230bad)) (q (w 0x9540e44f2b8b1e 0x3cbe3258c229e5b 0x3a8a745c3e11d15 0x18844bc4f318716) (w 0x97c1034f338ace 0x16141054f359542 0x198437c4f3783ae 0x3cee1e683989e73))) (q (q (w 0x33da79ec9c517a9 0x33de3258e571792 0x14ea784cf091621 0xefa79fc6a10926) (w 0x2f3c2674f4198a2 0x62471a885a979f 0x2f3e1ff8bce9e87 0x1d5278fc5891e3d)) (q (w 0x1b546f74f45879a 0x2af479686969e8f 0x3a2c3618f3a9e5b 0xf0279dc3e107be) (w 0x16a449b4f499a3e 0x22941a48e3f14da 0x2acc41c4f4b89e6 0x3fc5624f4d830a)))) (q (q (q (w 0x6060c0857a9e9f 0x2f242bb4f518b16 0x3d5627988a49ea7 0x2552733ce67108d) (w 0x14d42a58ea719ba 0x25943f68f4b0a72 0x17c3b58ad10242 0xffc1ef8bcf099e)) (q (w 0x3c744a0853f058a 0x38fc49b84a51cce 0x31c26684b909ea 0x3e46a987c68a6b) (w 0x259c3bf84f30206 0x31140d380e712be 0x3d3429a86471566 0x31ea29ac395018e))) (q (q (w 0x3c2425d4025804a 0x59c3c08ae7138a 0x14d47aa88991aa6 0x2c2459b4535894a) (w 0x2c264a88539960e 0x38fc49b81771dda 0x20ba5e7cccd12aa 0x2f3c27a4f0982b6)) (q (w 0x235c66689550cb6 0x31c25284cd0972 0x205433b877c979f 0x40c07c8ccd0f8e) (w 0x311233bc7d101fe 0x3d2e1628b431d5a 0x2acc0d384f30ced 0x3d2c16282e90666))))) (q (q (q (q (w 0x31c7a68bcf0c8e 0x2f3e27988988cef 0x3fc6b5815b1031 0xccc1f94f5781ce) (w 0x380c0b681ff0ff2 0x271439686f883ff 0x1e0409a804907f6 0x148c57a8ae71ad6)) (q (w 0x196c0ff881902b6 0x12947ab8891018e 0x162c10f889c826b 0x3c6c63b88a302aa) (w 0x4d4453869f174e 0x223c27988991eae 0x3d342528677114a 0x31245954135818e))) (q (q (w 0x4d629a813483ff 0x24dc1628d471b71 0x399c78e89411c7e 0x34bc6a94535894a) (w 0x20ca396c4a50cef 0x3cd2448c1a114f6 0x6346dc4a7b85ca 0x29ec7868b19126e)) (q (w 0xe2c4178c3512aa 0x284c0e9830f1122 0x3c7447c894100da 0x129473380dd01ae) (w 0x2e52448c869058a 0x14d25cac65b0692 0x39f229ac1351122 0x13cc40a87c706ea)))) (q (q (q (w 0x69c07f80f90206 0x224609a85351566 0x224261ac4a51729 0x13cc72848918226) (w 0x10d4214842f0e5a 0x342a697c0dd01ae 0x2ea42b64d478d4e 0x3d2a5d4c5df1d6a)) (q (w 0xc3c0c381d31a5e 0x191c16281351122 0x2a8456745358a6a 0x33fc660489185d2) (w 0x255425f8a3b0fbe 0x37447c4cff999a 0x235c67f80b90206 0x3c645184d2f894a))) (q (q (w 0x23e2728c3571656 0x8940e983310176 0x3c643178a310612 0x2e4c58c81a11d5a) (w 0x235c67f8d2f1ca2 0x33fe16284a510d2 0x257c3b589c51779 0x371407384a51c7e)) (q (w 0x2cac78c8d4c977b 0x191c16282e91686 0x7fe16281fe9a5f 0x33fc5de81131a5d) (w 0x2ef40898f04977b 0x2a845d088d8977b 0x8925d0c4a50666 0x6842a280bd1636)))))) (q (q (q (q (q (w 0x2d0458c8f0d0ef6 0x31d478e88911742 0xc3c0e981871846 0x15161628cff0c8e) (w 0x7fc75681a11631 0x2ef418781870a8a 0xb1429a8cff0c8e 0x5847384535826a)) (q (w 0x2c6e74f820c8a8b 0x2f242398225053e 0x162c4bb88ad04d6 0xc3c165863d0612) (w 0x2a2c6314ba18c8e 0x226c55c8bc29517 0x188429e8b0c977b 0x1d7c5ed4b0d8ad6))) (q (q (w 0x2274472889b1786 0x31dc451858b0b22 0x2264453869d1a8e 0x4d4252872d172a) (w 0x31da3afc535114a 0x2fd44768bc38d52 0x261c36689d71d6e 0x129426684bf0eba)) (q (w 0x3c1c2604cff913a 0x23b42c8889b1622 0x229c34f8ba718ee 0x2294252889d19fe) (w 0x2e840738bb691db 0x229426688ed03aa 0x14d43af888f1072 0x162c5384135826a)))) (q (q (q (w 0x1a446ec889c8a6b 0x6945a5475f974a 0xd242d48a6c91db 0x3dc07e88f899ff) (w 0x196c25285389a5f 0x351e2f885768a73 0x353609a8ea9117d 0x83a6e2c1691aa1)) (q (w 0x5846b54e3f8526 0x399e6f1882e9ca3 0x2543fa8aa11449 0x127458f85150a26) (w 0x28964348de70d42 0x29c01484990109 0x25414881d1015e 0x2c82014caa106ba))) (q (q (w 0x199c4f182e70342 0x259c4af49e38c76 0xf7c260875d163f 0x14543fa4e71894a) (w 0x3c1e28a8f3e9d6b 0xb941488595041d 0xe3a79acaa10052 0x3cfe1488a190a5e)) (q (w 0x14b424c8deb071d 0x3cd479f80af014e 0x35c06e88f90122 0x21a403a8a251c06) (w 0x44447c449982de 0x48406b80dd05ca 0x35560978d548223 0xbac3fa820510cd))))) (q (q (q (q (w 0x23e416480d71aaa 0xa4c088807300da 0x1a840b788691542 0x173c3fa411192aa) (w 0x444344868d0cca 0x5bc4aa86a11e0e 0x4460b78955144a 0x1a0c14985f30c35)) (q (w 0x26c47c48679542 0x2be4512c0d701ba 0x1fd428a849310ce 0x1a8408885050a16) (w 0x4464aa816f10d2 0xfe44a089e30d15 0x10742ef83330b5e 0x123c6e583a30c12))) (q (q (w 0x203c1b881630516 0x25441ca88bf0932 0x203c02f8c028933 0x14545128e030242) (w 0x1264282850b0fea 0x307c073811112a2 0x261c3a48be50f7a 0x1d9c3ae87630e76)) (q (w 0x12940b783df160e 0x44649589550a8e 0x1266583848b1379 0x3b5a433c06d11f1) (w 0x1e0436189c517aa 0x327c22f8ae701a2 0x12941b8872d1aa6 0x3b4079845f82ce)))) (q (q (q (w 0x37544af49e39cea 0x1ffc4f1811097ab 0xdbc4c74111917e 0x12944d48b06931f) (w 0x22fc4c7882e9353 0x5dc2eb41118222 0x175e46b88691256 0x263e26684b909e9)) (q (w 0x4444aa8f230bad 0x81a088c1351a9a 0x6a440780170522 0x57426f4017926e) (w 0xdbc18081bb002e 0x5763b9873b0e56 0x259c79b8c5b09a5 0xa4647c875d00da))) (q (q (w 0x2fa4090807311f1 0x137e3508d5e86df 0xa40dd8a4f1281 0x21a4550880f002e) (w 0x163c2ad401782de 0x2c7c39840298b92 0x5c0b1828b0746 0x5bc1b78d2f00e6)) (q (w 0xbbc19983710afa 0x6a4602802912a2 0x5744af4017926e 0xa44a88017105e) (w 0x30141998aa1056e 0x6a443482ef05d6 0xa4425f4017926e 0x129400b80c701ba)))))))) (q (q (q (q (q (q (q (w 0x24dc2be89550352 0x27ec7604017917e 0x21a400b88d702fa 0x5e4c78955126e) (w 0x29ec208847102a1 0x2a840e780991e26 0xa4612f815082bb 0x8940e78099040e)) (q (w 0x1a2c34485d50a5e 0x175e51287f48823 0x1044282850b0a56 0x57472482e70c76) (w 0x37447c806d1e6e 0x15f4434816f06de 0x27145ac415d8352 0x14a42d787810abe))) (q (q (w 0x203c4a884911af2 0x59c6028e030052 0x2d2c11244118352 0x10440638d30931f) (w 0x57449584a502ce 0xfd20aec4cd01ce 0x1a2c2af841188a2 0x5ec06e863b0baa)) (q (w 0x27ec1778c0105ce 0x57446b835902fa 0x255400b80f1105e 0x44449b81a91a9a) (w 0x4d443488bf0972 0x3924600898e802f 0x82c107825d1542 0x57607b878e8223)))) (q (q (q (w 0x2f6a2d4c5a90ce5 0x263e1ff85df189e 0x13cc00b4a2586e2 0x55415483ba949f) (w 0x22f4454833306ca 0x33fc2d4895b0a46 0x1f9c252865b0b2e 0x2c544598d250f02)) (q (w 0x293c2a381351182 0x2d662c98e3e94f7 0x1df253dcea914f5 0x29c2627c07300da) (w 0x254c46c89430d52 0x165c6a9895717ea 0x1e0425284cd099e 0x2c1c3ae89c512ce))) (q (q (w 0x12945278a7b125a 0x114c2ec4a4f802e 0x83a53dc55d0ab6 0x1aa42ec4bf58caa) (w 0x914229865706c2 0x15742ad8635058e 0x16446f48c0505d6 0xffc5864cff8352)) (q (w 0x3cdc10588b70376 0x1e3c3ae806d1492 0x33fc06380dd097e 0x22d42c881a90afa) (w 0x3a142ad4b0d894a 0x293c7548b0c9a9b 0x1b32586c135002e 0x1df479b894307fe))))) (q (q (q (q (w 0x313c67f80c701ba 0x2c3449c81a90afa 0x87a527c017149e 0x22a445e821f82ce) (w 0x24a2586c8b71166 0x289649188cb144a 0x233c24cc1670931 0x2f6c1184c4f927e)) (q (w 0x34642a7854b1cda 0x259479e87490f46 0x255c3b5876f138a 0xf7c627853f07fe) (w 0x1ffc5868a25094a 0x22a424c88bc8463 0x162c1184a259166 0xbbc1ac866d0b26))) (q (q (w 0x1b47a84b0d89e6 0x8c45edc1d10416 0x18d42798b0d1c66 0x30141758aa106b2) (w 0x19b42668f0505de 0xb1c4fd83c4961b 0x1a7c69182e70236 0x391c2ba4cff86b2)) (q (w 0x75c1e8842f07aa 0x474522820f0416 0x18b467f82310b16 0x355606e80d70cda) (w 0x4745228b591541 0x20cc1ac82310b26 0x8c63368d550c86 0x8c25accc4f1245)))) (q (q (q (w 0x255a118cb0d09e6 0x2f6c4974b0d894a 0x1dfc4b38b0d152e 0x24d40b3848b0a52) (w 0x2334279862d1242 0xbac1ac8aa10c6a 0x215c26682ef180a 0x313e39d87c297b7)) (q (w 0x23ae54b88eb125d 0x14a43bf89671619 0x24d4466848b02ce 0x13cc490862d19fe) (w 0x3743bb806d11d6 0x59c4664b0d81ae 0x2c34419835915ce 0x13cc49088eb07fe))) (q (q (w 0x35c06e877700da 0x8c6252823117b6 0xffc2a78b3b1669 0x98470e48338a7e) (w 0x195c34f8a2484c3 0x122c41988b70b16 0x129458a88b3117a 0x2be2419c62d09e6)) (q (w 0x12945ac48eb9a86 0xffc70a854e95f3 0x23aa586c3df0a7e 0x2c3457c83590d3e) (w 0x293c00b84a507be 0x350c2a74af9831a 0x18b42798af8962b 0x4d400b8a4f0462)))))) (q (q (q (q (q (w 0x1a4c2ee857695f3 0x188429e89871677 0x2c845838b150eba 0x6840c684a506aa) (w 0x1a7c465837107be 0x2c56279858b0cae 0x2c843e3826112ed 0xba416382c9044a)) (q (w 0x69c0d08185162a 0x2c1a130c58b09e6 0x2d666a98b15938e 0x165a5edc4a511aa) (w 0x350e5838cff938e 0x18b413084a517b6 0x2be42c586570d3e 0x293c118818d1066))) (q (q (w 0x248a130c135002e 0x2c3446784f316b2 0x5c321818d094a 0x98452789f906b2) (w 0x4d400b8a4f0462 0x248c2cb893e84c3 0xdc40eb8b3a95f3 0x302586c8cb0f8e)) (q (w 0x195c34f8b0d1a1a 0x261c3c08af90b16 0x188429e875d138a 0xf7c6dc8a2d0982) (w 0x13cc419862d094a 0x1a7c1b287f29067 0x378c46786951052 0x18843ae872d130e)))) (q (q (q (w 0x28b426088b71246 0x190c25283df1b72 0x35c17284f31066 0x69c0c68261018e) (w 0x4d400b8a4f0462 0xb964d8859684c3 0x1be426247f3926a 0x327c07689c51d16)) (q (w 0xdc40b38d6b0f02 0x195c34f88cd0b2e 0xfec1ff8401152e 0x18b449a84a50fe6) (w 0x248237cc4f31242 0x1a6c13747f39706 0x209c49a88cd1012 0x378c172816702ca))) (q (q (w 0xffc279892115ce 0x22d437c8643125e 0x1294118818504c2 0x293c00b81350ffe) (w 0x301433f855a8463 0x2914088426185de 0xf5470841118352 0x15f4088807300da)) (q (w 0x12e411885910352 0x3a1200bca4f002e 0x8c62ae855b0072 0x2026318863505d6) (w 0x20ce20381c70ee1 0x198c15f8d5719dd 0x117c0798d6a9363 0x117e25280cb02ce))))) (q (q (q (q (w 0x22322dbc5b70b71 0x229c00b81351d52 0x28ac25d45b9802e 0x28ec3108b689457) (w 0x293e2d884bb1456 0x3d5254bcc4f0749 0x18842204b0d802e 0x18b46a188a29677)) (q (w 0x12941f6889d0c86 0x2c3444c88a50b72 0x10425acc0171136 0x18c401485590356) (w 0x228c4cc899f1b42 0x10462c885470cda 0x259c5b4c77f0b2d 0x5ac14587f89707))) (q (q (w 0x11ec1b8838f0de2 0x1a7c2fb888f08ee 0x14d440c81d10bba 0x39c0788bad1b5e) (w 0x2bbc4af83f911ca 0x229420885fb111a 0x22942088b830972 0x16e409a8b590972)) (q (w 0x5e00b8b0d1132 0x2a6a09ac5791281 0x1fb44ca441187ea 0x133c3b78ad10f46) (w 0x24a2202c4050bd2 0x22ca2dccd0b09e6 0x202432b47f989e6 0x15da40cc5910352)))) (q (q (q (w 0x1b41ea48139026 0x163c088802900e6 0x28aa472c1a90afa 0x3af417d4b0d87be) (w 0x1dcc3b7872b0f46 0x17544d04b599c82 0x2c6a627c687077e 0xb2c4bb84731e16)) (q (w 0x2c6e0ea8e351e3e 0x2bba677c19d1451 0x35561fd89ed1512 0x25546abcc5f002d) (w 0x2e560698b949af3 0x15e26f4c0c71b81 0x7545d04deb8bba 0x38562798d789c23))) (q (q (w 0x2e562528b95002d 0x1cc1018df511f1 0x398a101c1210306 0x7547a84df58802) (w 0x38fe32385431c3b 0x37ba56bc38b15ad 0xbec3918e499446 0x57607e815c9cdb)) (q (w 0x6ec0ea8c3d1281 0x310e62188249d0b 0x1cb275ecbc507a1 0x3c2e00b8f0781a6) (w 0x3854789cf071259 0x37ba5cac017172a 0xae470acadf144e 0x3cd612e81e49e3f))))))) (q (q (q (q (q (q (w 0x1f9a79bc20f0416 0x3cfe1eb8f3d9ba2 0x25527aac5851c25 0x3d5e5ca8d57133a) (w 0x3d5a527c3df149d 0x355c46c4f599e46 0x2d944ab4b95972a 0x2c9c4164b658916)) (q (w 0x180c1eb8d9c9eb7 0x1b5e36b895e9b3b 0x3d7600b84a501ce 0xffc4ab862108d1) (w 0x250c234c5df0f4a 0x254c43684cd1c22 0x3cec25d4f5f8d52 0xfec28f8781138a))) (q (q (w 0x257c2678e2901da 0x129424584691706 0x3d7c46082b9197a 0x12946ab89531eba) (w 0x2e543548f57002e 0x1fb43e24b959eb2 0x1f163b78ad10f46 0x27b6536898913d9)) (q (w 0x22fa1c6c38d0625 0x12344de4c17982e 0x5540ba880f15be 0x3d5e593882e937b) (w 0x12fc4e3c9c70a3d 0x38763238e1c9eb3 0xc3a7aec59118ed 0xd046ed4f5f81f2)))) (q (q (q (w 0x22604484e69ec3 0x195a7b1c3ed119d 0x162c49f4f658b22 0x61c1044f678b26) (w 0x190c7a84f69830a 0x3dae27989209ea3 0x5c29a884d1285 0x2e566ab8d79172a)) (q (w 0x1a2a6abc0d3002d 0x3974299823b046e 0x80c31d82cd01ca 0x3fc0b78f311c6a) (w 0x80e0ea864b10d2 0x177471a863d0afd 0x133c34b80e707f2 0x80c417837512be))) (q (q (w 0x13043ae8967130e 0x165432581d51aae 0x5c16984a50972 0x1a9446b83df0a8e) (w 0x80e5ca892b0d42 0x18f44bb8bc91159 0x25047988e350426 0x1d7452484e71d0a)) (q (w 0x129407f80d30982 0x139e4a883df10d2 0x1fb42a786211719 0x1dac568818d12ca) (w 0x39c08c895f1c26 0xfe46f54d7987be 0x261c26786971bd7 0x34c260875d12ce))))) (q (q (q (q (w 0xdd44c7894103aa 0x254410184e7105e 0x24ac35286a111ae 0xf7c5ca8017094a) (w 0x2bac41742039e46 0xf7c2528f6089cf 0x1a9446b8d570572 0x3c845ca80171256)) (q (w 0x133425c8203117e 0x25e41b28ea28407 0x159c2b686210376 0x177c1ff8a49130e) (w 0x69414e8206931f 0x30fa709c0751e62 0xe2c34985d50486 0x39405d814d06ca))) (q (q (w 0x2e1c76c40318062 0x1fac01880b104e2 0x384c0dd856d0f46 0xf5c40780751c06) (w 0x1d743db84c11b96 0x25041ff85df131e 0x14cc2978c3919ee 0x21a425284b90a6e)) (q (w 0x1a844a886a511ae 0xb4c069816f01fe 0xffc3e284ce8063 0x33dc13583088177) (w 0x2ec4a081d51d36 0x287c4a040bb92a2 0x6ac5688f550fda 0x39c423895f00e6)))) (q (q (q (w 0xc441783750176 0x1a9435088d712a2 0x3c1c46b4031894a 0x129407f80bb0d46) (w 0x129427380311256 0x107a018c0311256 0x1d24376801d803a 0x1d8c19f83350e56)) (q (w 0x28a42608ddb0ece 0x19843d244e78572 0x3cc07684e71d16 0xffc2ef840516b2) (w 0x3cb2299c371094a 0xc4b589870de6 0x28a416e83e10e2a 0xdba2b6c3710572))) (q (q (w 0x2aec11883f5000e 0x3b42b6818d0aba 0x150c2c288fd01e6 0x12e406985331282) (w 0x24dc47b81e7094a 0x5bc1b886a112a2 0x1a9446b8721105e 0x39b21b7c017172a)) (q (w 0x235c1b8836f01ce 0x5c15c8b950d4a 0x14ce783892a86df 0x133425c836f09e9) (w 0x80c49b8031117e 0xe92018c017172a 0x3c7a101c1690516 0x1ef4126436f894a)))))) (q (q (q (q (q (w 0x2b7479686f70fd6 0x93600186f306e2 0x33ba1ccc3990fcd 0x23144af456d87ce) (w 0x5a44e782028de7 0x3a2c7b042038922 0x28b431482de8f8b 0x141428587f4918b)) (q (w 0x71c2038af69453 0x2aee209857e880f 0x31625accd571ce1 0xd943258e350c7a) (w 0xfe41ff83091282 0x29244c384cf1d0a 0xf7c260875d12ce 0x2bba5c3c0e7094a))) (q (q (w 0x259c4c386c31dae 0x376c38a83e507ce 0x3cc07683411bde 0x2e1c45f82b906e2) (w 0x2d6447b8017094a 0x3c445f43e59aae 0x5dc7938f1b105e 0x2d6407383e511ae)) (q (w 0xc44348b951256 0xf9e6c6801687cb 0x129445f89bd1e35 0x26847804b5990d2) (w 0x5b4727835b06a6 0x2d64078882f170f 0xf9c0738f0b11ae 0x21a45ca801707ca)))) (q (q (q (w 0x18dc01443e58062 0x69405b402989be 0xa62e48d5d0052 0x17bc4b389571281) (w 0x124c25f86150eba 0x141428587f501a6 0x2ec2c785c90052 0x36340738869094a)) (q (w 0x129478f892b117e 0xf9449b8031002e 0x3c41f34029972a 0x20bc0188a35117e) (w 0x235c43481771e4e 0xa65ca892b0052 0xaa473b40b79e16 0x11f46b7849112a2))) (q (q (w 0x203c4e287810a42 0x28d40aa817515be 0x20ba05dc869094a 0x34c5c383e79b16) (w 0x2dc46b80bb117e 0x5c1f289370052 0xa60188869172a 0xaa42e88f190779)) (q (w 0x83c0d289208063 0x34c260865507be 0x372c4038075053a 0x263c2ef875d0f6e) (w 0x3fc7088ad71246 0x2de42984a5099a 0x35e40818e3f1241 0x358c491858b1c22))))) (q (q (q (q (w 0x133405b882506ea 0x267400b8853094a 0x1a7434d89290cda 0x3a2a05bc029172a) (w 0x2bbc4f583fb0cc2 0x376c38a8967130e 0x3b46ab83411bde 0xae41b888fd01e6)) (q (w 0x267447180b71166 0x1a743368017094a 0x3c2c05bcb950052 0x3dc07e877a8177) (w 0x93435b872281ef 0x2f246d7424d87c2 0x129467f84be87cb 0x2ec46a8d570d6f))) (q (q (w 0x2e54014869b0d3e 0x1e0428f40b7816e 0x12944e384c08177 0x13cc491498f8916) (w 0x22da56bc535138f 0x1a25accf6718ee 0x109420f841d090e 0x1ad436187450db2)) (q (w 0x3a2c273856d1c92 0x2b72243c2b9197a 0x1fb43aa86990aca 0x1dac56886610e56) (w 0x101457784870ee6 0x2e9c479448787fe 0xae43e244e78ffe 0xf7c36183cc8acb)))) (q (q (q (w 0x15b66ed8e0107c2 0x1dca35ac6610682 0x15941fd8aef1e8e 0x3cc6ab84a50d6a) (w 0xdc415c86f301da 0x3cc0768487002e 0x1fe415c83710de6 0x5c0f384a50b72)) (q (w 0xa42738d57016e 0x121e00b8f07172a 0xa4252846915ad 0x1302273c487016e) (w 0x3d7449783df19fe 0x2dc0148535116e 0x121c27384691aae 0x3b41264565894a))) (q (q (w 0x11a45ea898f01e6 0x79c25284e70916 0x1ffc00b84871aae 0x1fe2126c56505e2) (w 0x17f44d144878b72 0x37443a2879f166a 0x139e1ef853f1b82 0x1fe22b2cf651ed5)) (q (w 0x34c27385650c8e 0x2b5c1ff8487094a 0x122c0aa8aa4890f 0x233c42d8b59146a) (w 0x121c29a884d116e 0x5a243c017016e 0x1b5a273c3ff170a 0x233c42d8b8718da))))))))) (q (q (q (q (q (q (q (q (w 0x14d400b84a509ce 0x2de24382f1016e 0x121e0788c41195d 0x2d32273c9a1077d) (w 0x292438f4565831a 0x17f60c98eda8b73 0x21f2203c0f3080d 0x13cc42946b589e6)) (q (w 0x6541ef89dc8daf 0x1f166d889208db3 0x1b6427988f39246 0x34c35a82b9094a) (w 0x21fc6a18886931f 0x220453885830b0e 0x3a5426749a3894a 0x15b438a866112ce))) (q (q (w 0x15b625282db1bb6 0x17f242ac4a510a9 0x1d9c3ae872b0632 0x64c36183cd15be) (w 0x3cc2b6885505ba 0x129415c86d901da 0x263c4d180d3176e 0xc664268cbd016e)) (q (w 0xb7438e8a3b15bd 0x15b602a8412879b 0x17d423b847b071d 0x9b453f8bac871f) (w 0x263e2fb826704d6 0x195c5388647116d 0x2a9658a851e9347 0xbca56bc4a51a85)))) (q (q (q (w 0x2cd62af8b1587ae 0x30225a6c0671805 0x20f442c4b59891a 0x199c5ac8ea70ff6) (w 0x16bc19986870c76 0x1b540ca8ae3118a 0x1d243ae89870ece 0xf7c260876317ca)) (q (w 0x165c44347fb81ce 0x13443fd88810b0e 0x1d744e289670f02 0x268c25283df0982) (w 0x20f62c1893e8ff7 0x23162c3858d125d 0x1adc462883d1269 0x1efa3fdc9a30ff6))) (q (q (w 0xccc5a6880702ea 0x18a436a874905be 0x130451687670ec6 0x214c45983df032a) (w 0x161c27989211252 0x1fec35a89c70b06 0xc6425289a301a6 0x23523fdc84d016e)) (q (w 0x160c2c388cd15ae 0x3be42c688cc907b 0x255c234876b11aa 0x20f4467484d894a) (w 0x191c4658657109a 0xc643fd88a909e6 0x1e4438285b88633 0x14fc0ca854d0f36))))) (q (q (q (q (w 0x226c56b88a28b73 0x320417447fb9132 0x1fee3fd89e105de 0x227441ec3df11d5) (w 0x2ffa426c587118a 0x1dbc4b287490f46 0x2c44267853f0ed6 0xffc252886f1136)) (q (w 0x2e640e1887e918b 0x5b441e8dfb104e 0x3c141748c79056e 0x1fec42683ff118a) (w 0x13cc32b866d094a 0xba42ab86e28ff7 0x11a4451455785de 0x155c475c89d109b))) (q (q (w 0x12943fd8da10b06 0x161c45145578cae 0x226c4628ad7113a 0x160c47547fb9132) (w 0x268e1ac87fb1b42 0x129432b84f30aae 0x226c5888c8e8aaf 0x151c234899895c7)) (q (w 0x1a1c437889d15c6 0x18bc33684a513f2 0xeda571c5570c86 0x26662a384691332) (w 0x23144cc858d1099 0x2b8c1ad8359113a 0x12942ab86310c86 0x3bcc3fd45578cda)))) (q (q (q (w 0x199c1638b9c8ff7 0x23ac6918b9f044a 0x97c3fd8da10b06 0x195c25283bf078a) (w 0x195c279811b1346 0x323c44e47fb894a 0x213644d8b1110de 0x2fc447548c59906)) (q (w 0x22dc6f188289347 0x70c3b84ae391e6 0x11a444388bd182a 0xefc1b28ae307fe) (w 0x348c279811b189e 0x23142a38bf11346 0x191c321862f094a 0x194c4cc47718ff6))) (q (q (w 0x227444681c3177a 0x1dc41ad835910de 0x1fec31886430c8e 0x19b42528557018e) (w 0x233218cc319016e 0x233c2c1855795ae 0x2ba446a84a508d2 0x194e27988cb0cae)) (q (w 0x190c3b8c469119d 0xc6457488d50ca6 0x34c1e64319894a 0x1fee1c7898e8ca7) (w 0x1ada0bfc17f1a51 0x1ef470f48c581a6 0x1ff63fe878518c2 0x1a6c46a88c5111d)))))) (q (q (q (q (q (w 0x263e18c899b0d3e 0x44c07b81b304c1 0x22a4243881d0ff6 0x1a7c34e869b099a) (w 0x266c6d785dd0b06 0x31146cf8ef481ef 0x307461087d11792 0x1ff24ccc841058a)) (q (w 0x55440e852702d6 0x266445480f7090e 0x122c2ab8daf0bba 0x21cc34d88d5094a) (w 0x263c3b8899b0d3e 0x1a7c34d88d5094a 0xc643288319016e 0x3de3148a2c816f))) (q (q (w 0x66449943198db2 0x6ec5d641c98392 0x2d4c26781f507f2 0x155e38a871b12ce) (w 0xc660ca83df0631 0x1efc1e183531919 0x3d0236cc38702e2 0xf1c74547719d72)) (q (w 0x1bce1be86f28f7f 0x1f3a3fec5dd0181 0x25123e7c2e11076 0x160c6d0893b08d2) (w 0x263e1ef8dc09077 0x34c41d89999262 0x168c2cf84a50cae 0x266e05b88d10d3e)))) (q (q (q (w 0x24c441e83df1bd1 0x168c2cf84a51076 0x266c44f83590cae 0x20ee05b88d10d3e) (w 0x13442b482f70d31 0x15a63b5879f0fce 0x271431a8b4f05d1 0x22e4704889f06b2)) (q (w 0x12942d285a30c8e 0x16842d284a50ad2 0x22e4321893b0b46 0x5cc27345698c8e) (w 0x23442b4883a89cf 0x25a457740b7816e 0x34c18c4569883e 0x1bce07886f29077))) (q (q (w 0x39541fa835b198d 0x16042ac855b0076 0x194a468c5430b92 0x194e25281950572) (w 0x23e24b4c16d1d11 0x35844a8499b83ba 0x21a425288c5137a 0xa44448653117e)) (q (w 0x203c3a48b588ca7 0x31e458381750ec6 0x12941ef8653114a 0x2dc014888910d2) (w 0xae437946538a8e 0x31e441d88a48de7 0x151c329892b02ee 0xa44448869094a))))) (q (q (q (q (w 0x26847334653816e 0x21a41df83c5173e 0x211c75649a386b2 0x2344462895095c7) (w 0x257a588c4b905a6 0x203c078848d1392 0x5540b68175105e 0x2b8a4d1c4a51346)) (q (w 0x334c3258c1d035e 0x22944d188bf058a 0x194c49b80291622 0x2c52571c0b71282) (w 0x203c2af8067091e 0x139c5f585d5046a 0xb6a588c869078a 0x2c4419980d310aa))) (q (q (w 0x129437982b9105e 0x21560148889126e 0x3c642ea82351669 0x1c52588c3bf078a) (w 0x39c15b82db163e 0x314462b8c0d01a6 0x19c2478b110666 0x22fc0bc864b101e)) (q (w 0xb4c468895110aa 0x150c43484a50972 0x5dc0148889126e 0x139c1f388be82f3) (w 0xefc5cf80c71b7e 0x22941ac8ec11ab6 0x2b8c495817702f2 0x2dc4a088690ca6)))) (q (q (q (w 0x179c2f28b3a82f3 0x293465a86970d2a 0x5e435284f487cf 0x5e605b84cd0972) (w 0x139e2ac8eeb0ab9 0x20ba329c0f1105d 0x15c2bd46f38de6 0x83408a8b1a80af)) (q (w 0x393208acf6903aa 0x27ec10648558596 0x2c8410448d1948a 0x5f40d488ed13f6) (w 0x25240bc48ed8a86 0x6ec0f94179816e 0x29161dd830904e2 0x294e524898714a5))) (q (q (w 0x2b8e0b680ff18ad 0x2fb45ee86f3117d 0x26f449546f390d2 0x22fa4dec4a502ee) (w 0x268478c882f1cd2 0x24da588c36510d2 0xbcc27c83d70ac2 0x8ec64b8067091e)) (q (w 0x166c5888217046a 0xefc1e286f312a2 0x79c2b184a5137a 0x2c5601488888de7) (w 0x2dc4a481790de6 0x268c78c88be8de7 0x3b04173892b035e 0x2fc468f863b077a))))))) (q (q (q (q (q (q (w 0x25424d1c8691a22 0x12944d18b1f88d2 0x22224d1cebf126e 0x1bcc45289a3002e) (w 0x1bce05b894902f2 0x19c2478df10841 0xf0c14b8c9712a2 0x26f41ff84a51622)) (q (w 0xd646288b15114a 0x5e4379835b06a6 0x1bce05b88691292 0x129437986a3163d) (w 0x3d220bcc179016e 0x17c462846f39342 0x344468f49a38c2e 0x2dc0bc88d6937b))) (q (q (w 0x5e62e88224816f 0x2a02588c2991745 0x192c66c4a8187f2 0x2cd678380b6963f) (w 0x48259dc5f30c29 0x28cc528483f907e 0xdc44fa83a11467 0xedc11e855a970b)) (q (w 0x1724317863117e2 0x37aa5ccc58d0d36 0x2cd44264b9d8376 0x213634d8c770b0e) (w 0x22325d1c3ff1c31 0x2cd444f889b13c6 0x213605b884d0ffe 0x3dac41dc4a51075)))) (q (q (q (w 0x21364268bcf109a 0x15642ad8cc710c5 0x172434d8bf10c6e 0x163463b48638b1a) (w 0x2e6471949e38d36 0x2202426c84d0b1a 0x129463b85871b2a 0xdbc05b4b998d36)) (q (w 0xdbe4378b9910e2 0x21fc4f18f1f10e1 0x1294426886f06de 0x14cc05b436f816e) (w 0x159a299c36f114a 0x3b944a0864f0bd6 0x157c2ad83d70b02 0x1d2477182e1031a))) (q (q (w 0x1d743b186d51492 0x34c1a084bf0ece 0x2fc431b8e150c52 0x2dc47b8949094a) (w 0x1a8441d89370b92 0x193e2c08d968acf 0x193c4a083ff1109 0x6340c781931492)) (q (w 0xaf415d85c30eba 0x385433e84bf0c52 0x2dc47b8949094a 0x1a8441d89370b92) (w 0x1943ac45c38ace 0xaf415d856b168e 0x376c1ff879f0c52 0x193c1eb89410986))))) (q (q (q (q (w 0xd7c113823d18d6 0x12942e18d5f0cce 0x2dc47b8949072a 0x1a8441d89370b92) (w 0x229406985670666 0xdbe1b788890a66 0x21f2299c38b0f95 0xd0405b45679e0e)) (q (w 0x19f63fd8dae8b87 0x38b4302843f17b1 0x177c6d788b68c0b 0x2b4c26847fb8bba) (w 0x21362528d309077 0x283a442c72d016d 0x3b1c30249e38cb2 0x1d9c3b186d50f7a))) (q (q (w 0x11a44914605850e 0x2cd449487c5141f 0xe323e2c4a50632 0xfd4273438d83b2) (w 0x1f1627987c495a7 0x3c3a5ccc23d0abd 0x12ec4af8c990572 0x1cec4e28967151a)) (q (w 0x1e2c3c0877f0802 0x32f4252859705ca 0x1f1606987c485cb 0x13cc44386b710f9) (w 0x24a23e2c0d30f8a 0x1f1434e80b71e0e 0x2f6627e88f4977b 0x261c2338ec707b2)))) (q (q (q (w 0xdac1b986d50986 0x29543e187b90f6e 0xb825f5c2870c0e 0x106c2ae818d0aae) (w 0x106e2a1858307ae 0x130c30287e709f9 0x2fac240841b0982 0x129418c80b70cda)) (q (w 0x248449288e30682 0x129405b83190d6e 0x27142b281f08837 0x133c3b9876b0e0a) (w 0x15d42bb83f90376 0x160c2a1841b0bba 0x1adc49082870c86 0x129405b83190d3a))) (q (q (w 0x8941658b8e8837 0x106c50744c38716 0x106e34e84a50d6e 0xb9605b828705c9) (w 0xb9466a89a51925 0x2f5a172c0b7050e 0x120624084670bca 0xfe420c8dd71759)) (q (w 0x2a1c3de84cf1c5a 0x1fbc3f487eb0e0a 0x106a20cc28709fa 0x159c3e28bbd01a6) (w 0x106e05b87c50d3a 0x88e70f82230f81 0x2b5c44d8daf0bba 0x228c47580b7050e)))))) (q (q (q (q (q (w 0x27346c94557894a 0x155c5e74565951a 0x106e1b7841b10de 0x155e20d85c31149) (w 0xe322b3ca3315e5 0x140c25b438d8c96 0x294416d40c38186 0x1cc439989871446)) (q (w 0x30c0a64503873e 0xadc3fa86410a2a 0x12e470a85050a16 0x170e05b84a5099a) (w 0xb2c56380c30661 0x133c20a8ef08663 0x1c5438d89670f7a 0xe3415b8def1bb6))) (q (q (w 0x16bc2ea8331044a 0x129426684b90d16 0x1a12198c543016e 0x144c3fa85d30a5e) (w 0x1904061814d0a2a 0x3fc32585430972 0x17545cc40c382de 0xb2c6ed835f07ae)) (q (w 0x170c19880c3056e 0x150c4348395099a 0x192c2528319126e 0x20bc0b780ff06ca) (w 0x2544143850306ea 0x2dc2ab8b351256 0x106c1b788a51112 0xcc603081f68187)))) (q (q (q (w 0x2edc3b380f50e0a 0x1d4470082bd1306 0x89c4a3870b0d82 0xe3418982250376) (w 0x30c31d86590cce 0xdd41b9882f01fe 0x2524281836506d6 0x158c252831910d2)) (q (w 0x155c143864b05e2 0x2294444836f12a2 0xb6a061c41b016e 0xc6615c837113a6) (w 0x30c1afc4691281 0x12942ab8319117e 0x222405b8287114a 0x30e1b7841b12a2))) (q (q (w 0x30a18cc06b11f1 0xe3620d88a501a6 0x27404c826d1575 0x140e1628c1c882b) (w 0x33e20aec0ff02b9 0xf2c3ec45158c96 0x8b611687108aaf 0x1b821d4c3a91b7d)) (q (w 0x3c1456245c3997a 0x1a760b087cc8c0b 0x393a04dc00d0135 0x167c2db46b782da) (w 0x7ee2cf81fa8b6f 0x20ca018c6a30061 0x163467846e181e6 0x1d462c288ec8e23))))) (q (q (q (q (w 0x311220ac2650829 0x18ec75347c19e0a 0x1f3678288908f8b 0x26c2000c00104a5) (w 0x162458d425386ee 0x1c7e0ca871e8fb3 0x3b5a13ec40104f9 0x335427f48338792)) (q (w 0x1106661844089ff 0x3ca21e3c3c71e75 0x10c404d489186b2 0x9f61e4827c8137) (w 0xfda1e4ccd51065 0x190c71d43f78b3e 0x1d740f58d689067 0x7ae4158db9168e))) (q (q (w 0x1c466d086310e21 0x23ae2528ab91055 0x2c72476c72d1245 0x251e65b87ef0c52) (w 0x21f24d2c5df143e 0x12943f949b18e5a 0x1fcc1ef81ea8fe7 0x12940f5c8ed07fe)) (q (w 0x20cc25c8711016e 0x28ce5ed8928941f 0x1f041878e651cb5 0x214c16280ff0a66) (w 0x2dc252849894a3 0x30640738c1e951b 0xe545198a8d14a2 0x2e3a546c0b70c8e)))) (q (q (q (w 0x1e2c413873b1402 0xa1c0b38d530aca 0x2a3449089350916 0x12940f582c5016e) (w 0x19dc49441eb816e 0x44c1864a01894a 0x367c2bd8365154e 0x17746108bc90de2)) (q (w 0x160c16286471b5e 0x285c2ba4a8d8a86 0x27c439885dd12ce 0x20940ac8375074a) (w 0x28041438a8d14a2 0xe5425285830a86 0x7ae0f58647016e 0x24fc50bc1671ad9))) (q (q (w 0x1e2a528c4a51252 0x2be45c7816718ca 0x122c23485651052 0x271a2b2ca51094a) (w 0x2944143856508d2 0x283c25282c503d6 0x19dc45941eb816e 0x13cc05b84a503d6)) (q (w 0xffc47587f283d7 0x1c4441988ed0386 0x24d22b2c0b70972 0x1e1c6a946779466) (w 0xa1c1b887f382ce 0x19840fd898e91db 0x1a5c34a85e70c42 0xcdc415875d130e)))))))) (q (q (q (q (q (q (w 0x20ac3b3873b073e 0xa1c24088ed1242 0x32f41ca84a50cee 0x2dc0f5856506e2) (w 0x271e6ec86f091db 0x1fbc2bb87051911 0x10640c689eb0bba 0xf5c3df855d0cc2)) (q (w 0x150c2c18643094a 0x3b407982870902 0x1f9a20cc37111fa 0x12f2507c6971692) (w 0x283c2ee857507f2 0x160c32183710832 0xa1c4e389250a86 0x15941b888ed1402))) (q (q (w 0x24fa20cc0b703d6 0x59c3c348ed9746 0xa1c1b88ba315f2 0x248a3c3c0b711da) (w 0x106447687871ac6 0x7ac1b884a50aca 0x6f45ad41eb816e 0x198c53988d3145a)) (q (w 0x23aa20cc6250c42 0x13cc0f545658386 0x13cc4d880b683d7 0x5e20f5c41b03d6) (w 0x5e6344868d0cce 0x5a475c8b90499 0x249400b48ed913e 0x167c2d18998927f)))) (q (q (q (w 0x33b41264999849a 0xf7c415876317ca 0x40c71f49b1894a 0x16444cc4a019c22) (w 0x3c5004999894a 0x11a449d4a019c7e 0x2e9c49889451402 0x167c2d188b9131e)) (q (w 0x2dc25284cd049a 0x38243f38cd49403 0x9342d285a3113e 0x7ac50080b7094a) (w 0x206408e82608b4b 0x2da500c1110352 0x190c37c49b19362 0x1be64738931125e))) (q (q (w 0x28044d889310499 0x169405b89990972 0x2d4c38f41eb83d6 0x292477345a59492) (w 0x144e2898eb491cf 0x7ac4a480290185 0x7ac442892a8187 0x2e4c06b899a910b)) (q (w 0x192c55087c1061e 0x255c07389411e5e 0x2666162886909a2 0x1294415875d12ce) (w 0x22fc06180b7072a 0x6bc612499b83d6 0x26c61628bf105ce 0x17cc30d8a211875))))) (q (q (q (q (w 0xfd43fa855f0926 0x18c46af850b0a0a 0xd541ae8c23184a 0x140c42389b11542) (w 0x1a844cd89370b92 0x22fc06188690972 0xf4a285c88503d6 0xc3c32080d703ba)) (q (w 0x150c42387c50f82 0x192c41589370a06 0x2b444a089c50fda 0x12944cc84690ed6) (w 0x2544162839510d2 0x30c45f80b70a16 0x17c4550450b83d6 0xfd424b8cc70c2a))) (q (q (w 0x150c32785590366 0x125e2e486a10b02 0x266e3b38ed30eb9 0x11f424e8c09101d) (w 0x141428985d6893b 0x2a8450c843b05da 0x186c3d6824b0b8a 0x16bc35f86bb0e16)) (q (w 0x263c469818d0322 0xadc31482bf0a9e 0x21a447b89490cda 0x1d2424e8be50d42) (w 0x25441ef882b0ec6 0x11142e242bf82de 0x65c01388bb0aa2 0x1c1439e800300ca)))) (q (q (q (w 0x95415f82f8804f 0xfec2ee85ed105e 0x1344577869901e2 0x10644c388850186) (w 0x38a401387b11292 0x1cac650875d12ce 0x1d8c5f2850b06e2 0xf7c252882b0ece)) (q (w 0x19b40f588f7016e 0x252458a850b0aca 0x266c25f402783d6 0x22244a083ff0386) (w 0x9c49b88e5092e 0x30c43484a50972 0x221405b850b06e2 0x7da013c1eb12a2))) (q (q (w 0x2a1c17a8aef082e 0x1f9c3f48705078e 0x1efc33089eb0fde 0x23f407980ed094a) (w 0x19417940c386e2 0x27cc38584850d76 0x3b7c33085e7068a 0x261c1cf89eb0d2e)) (q (w 0x13043b3875d0e76 0x23f407680f30186 0xdc447b8949094a 0x142c01382870902) (w 0x129423481eb016e 0x7ac4a48b15004e 0x30e2b383a0804f 0xe543e080e71ce9)))))) (q (q (q (q (q (w 0x7ae0638647016e 0x1f1c2818c1f1241 0x39c07c810303d6 0x2dc20d83950f82) (w 0x7ae3238027018e 0x7de45b8ebf1169 0x2e8c49d845f125d 0x20cc05b8cbd03ee)) (q (w 0x21fa0fbc4b90e22 0x20cc0fb888107da 0x22d20fbc4b90e22 0x2dc1ca84a5144a) (w 0x19dc14387f284ab 0x95405b8371072a 0x126443f425583ee 0x2dc2528255110e))) (q (q (w 0xa1c111425583ee 0x88e05b88bd0ff6 0xac215fc1c31349 0x1e1c158cdaf0bba) (w 0x88e05b822306e2 0x80c33e816b0fed 0xdc440b80e71102 0x21c43908bd508d2)) (q (w 0x7dc12a8223110e 0x2dc1ca84a5099a 0x248c75f892083ef 0x80e25c88330e22) (w 0x1cca09bc1370749 0x2484111c1371df2 0x134a12ac0b7094a 0x9b4135816b16e6)))) (q (q (q (w 0x15dc40383f91792 0x7e40dd8067175a 0x23cc130818d03e2 0x158c32185430b06) (w 0x2efa130c547099a 0x98449183ff0386 0x1cd44b38a491546 0x209412a81370e62)) (q (w 0x80c49482870e42 0x7dc43e88b306e2 0x129405b841b03d6 0x25420f5c027018e) (w 0x9c452836f05ca 0x26d41d141f79112 0x170c35f8375196a 0x35ac39d89870092))) (q (q (w 0xccc3c5877f15ce 0x3440658d5302ce 0x129417882c505d2 0x23dc4a48027018e) (w 0x25ac7594203816e 0xcdc4da813684ab 0x1afc3c58ae50e76 0x3cc0688d5302ce)) (q (w 0x22fc1b888fd016a 0x24ac05b81f70406 0x7ac4a488f71112 0x3be449740d1804e) (w 0x2b9c29183ff0f02 0xd545dd41eb894a 0x80e4f783a483ef 0x986078883b05fd))))) (q (q (q (w 0x342172c1c31825 0x2f8c2a742f389e6 0x1bf437d8965130e 0xb1407f894e85ff) (w 0x24dc252883c878f 0xbcc01380c7071a 0x186c07382908833 0x14c4341809d183e)) (q (w 0x5bc49b8a290a56 0x106455085f101a2 0x2761798869071a 0x203c3a68163186d) (w 0xa4629d8de7093a 0x203c1fc80670ad1 0x18dc14c825d0afe 0x173c342861b0c5e))) (q (q (w 0x222406885130a5a 0xa4220dc5f105e6 0x27420d8de7188e 0xdc449b83df1112) (w 0x3440b783c7117e 0xccc05b8027018e 0x21a41c684191542 0x3afc4a0409d85e6)) (q (w 0xbcc49b8889013a 0x22fc3b48998813b 0x2744178c1f01e2 0xe3449b84a507be) (w 0x27617980b7072a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(14,1477219165248200709),(18,12101573072439082024965),(19,139094060081172),(20,1116985623434682453),(21,8560104494653659848837),(24,626470506403660189539518193826),(30,1008923427472842921),(43,74357498236005667501695111),(65,1720563079982800927),(67,5801031609882269859949141360254980),(68,4612194981816908308545),(71,15089787958356128948230),(77,999912927468445831),(78,77380587593330430011170901),(80,28317776298909169624835092882556359134184931999748),(91,139094060081216),(93,27918082128),(96,9187550532977523703905),(97,2398355985748044546068),(104,1139533862302048341),(109,959366236768223379),(123,30528513261094473547677716),(136,9335097462316812542088),(138,596757225156450573984707453089),(152,869295345141883041),(154,9150657044827889516646),(155,1441187619047604245),(158,3579028655863773691916),(165,1040457421158785193),(174,87421308928054),(188,77380587593326033307549858),(189,7121289985950399873183),(190,1031430430090764457),(191,4990064567963310287404147288637574),(192,74357498236005668575559814),(193,824251651279978631),(207,3568538476257635046128936893837132156448686086),(218,810742502202318980),(219,1026915284316102788),(220,1026919682631049348),(224,17613609726801645310645872814238875652),(228,17614340000011127101951973209923690502),(229,10847144912193109417990),(239,819750800968704134),(240,1035927981531660455),(241,1035923583082487942),(242,1035927981531652230),(244,8539926918379562255679575762018345),(245,8486529147953587331104),(247,13023617511363596025864),(251,1139536062601142440),(253,279807395833728110513388732462),(255,74356059200793093166407842),(256,126039224602988905170116690),(257,1544770410477125664),(264,1769972931565568044),(268,37783101291024869933637685),(271,508963389251969089),(273,30528513261092825018531861),(274,102266259734690),(276,14905446628856040955950),(278,37480832969660160073408558),(280,8560320698774942154901),(281,13577312588992682000429),(291,15034130528),(294,761166616981053505),(296,13503521126143398363185),(297,495449840583925815),(298,227053312335910),(304,391858251249270815),(311,9445602259984048185489),(314,14610298719827592028177),(318,262470492369517728868474404903),(326,277330607695589446404865884176),(343,25703489601),(344,9187519006121870762046),(351,508963386902896681),(353,262462330902642123870004674578),(360,837769598330101906),(363,14131746239366994255894),(369,1008893737839919200),(370,31133049957874784706830358),(377,1139547606197395541),(383,1337624619230150692),(388,104465886920854),(392,1589797059492626440),(396,1116972981668618372),(397,108210298300744259745538086),(399,124826092160020613624643610),(403,23623114829),(404,76473745438468247414636692),(406,1108009767241474203),(408,1333091880732508167),(419,28790628449),(423,4612235513113841344553),(431,1117019159009091666),(435,1000352269719158943043713048608),(439,9335137967774550909013),(453,860288145685758111),(454,1139509673046237269),(455,591805161882311353947127013526),(460,1724932539460239410),(468,869299743725363377),(474,86871083065377),(475,71335183677961894102401192),(483,68915524041608742923657364),(484,1837678659788922942),(486,3136315816840482029588),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(498,75264487748623468070289505),(499,7748761916058974861460329187278879),(500,11953940565911115702276),(502,56631627538517),(505,563017030140657681),(506,116561924366468),(507,6896328784407565466380986795327494),(514,463918595878543422),(515,3800421137435417001991),(516,12027736550504854511622),(520,623994323909329235074583462020),(521,117661570228358),(522,74357461319992923332534415),(530,15053020595190753755202),(532,923326993851793540),(534,1724926490199908374),(535,932334193106534532),(537,563012082606710825),(538,986377388634980484),(539,3984951637365066612804),(540,119860593524899),(544,59152937974807478921969944492704645156),(547,15385070990219155111948),(555,210014304886863),(556,563003283426500625),(560,108211847827261846859669536),(563,227056735150159),(564,62129319895122),(576,62128246087728),(579,495443793269940255),(587,626470506182461410584500281506),(588,4169419077552741957697),(592,61147003104702565368812895754579968066),(603,981902380739747986),(606,391859901523591188),(609,9187302803108221173919),(611,436884902009765920),(619,6973432271944817483812),(623,9335178533710396661980),(627,626467786025566774630070681732),(636,454911396825137160),(638,25636487259),(639,115456917283210309908570156),(641,125906363785349),(644,30527775260717240165933088),(648,262466865186185465618499887131),(650,8892375605650314944687),(665,8523220015354494574742),(666,140754200354985),(668,563012082606989397),(672,99515802632276),(674,4169401057655331741718),(676,68726859554903),(683,32039670540121858879045636),(694,117661570228367),(696,563012082607071312),(700,1071984270166769830),(702,125906229469331),(715,23623245921),(722,128463605808585524549951529),(723,163283986939936),(724,4612235513112969232444),(725,4612235516962333696082),(726,4612194981815968522281),(731,309519165997544756919495245870),(732,3984960646211910934569),(736,13429788193594314358828),(737,1992383480595044417540),(739,13429788191944442740780),(748,1135039063399170220),(749,33551491928950896100589612),(758,13503521126143398363182),(763,131957436039342),(764,131407076245678),(766,51509734935509093791522631834990166022),(768,37480722203630075017445425),(770,9076622342513382047892),(790,1139547611433148585),(807,1085497268072390820),(809,1116979574845399063),(815,25502392379),(820,9076816018191838306482),(821,138555311210682),(826,14429905059),(827,72543961901087239202070613),(828,16710811732),(846,3579060207452061687830),(858,136900472733736),(859,9445602263832808669343),(860,126033025614159698469126149),(861,1787965337157812228),(862,8389304373),(863,1823994134176776196),(864,3318039),(865,1842008532686258180),(866,7748447747163028619411),(867,124521868339641412000743429),(868,1751958533056086060),(869,21542969404),(870,47834460635156),(871,463918594066292758),(872,1391681010038964244),(873,307042983687519092713074475052),(874,3547445),(875,16711442528),(876,77380587377132908483698833),(877,3350799),(878,3514641),(879,3547409),(880,3800421137435886804999),(881,1153060608666992819),(882,3416349),(883,3547421),(884,3514655),(885,3547423),(886,3456759802112509794809503356636015011421011972),(887,1744982),(888,508967237542461488),(889,5192893603971370791764669741924511),(890,3252519),(891,252559716987521837668862312452),(892,5132066192778443913588474538270775),(895,594278926303732231058777817224),(896,62871669684270893737582734),(898,3547433),(899,14499618272979467206722),(900,14942340130748496445506),(901,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,1139547611097506004),(905,1860053722420887578),(907,2941225),(908,11363464594523139940357),(911,108209781791927237838544937),(912,47834460512287),(914,3137847),(917,3547447),(918,436896998315532308),(919,846825343151766333608108015703),(925,3547457),(931,4169428079251954999304),(932,3481929),(933,1481740908830965798),(935,1932111316458815514),(936,76473081517817778801025186),(937,14610298737421724516418),(938,1878068121400131634),(939,1896082519909613618),(940,2150190453584585897409895756611588),(941,80273342496875),(943,945861454095721041458751086644),(944,671105069659865153),(946,4612140928724499865641),(950,37782695435645196773670965),(952,633901773748872709502720655520),(954,756685010740740136),(955,1026900988382969956),(956,954843394345042004),(957,864771401797632064),(958,1134987379439861884),(964,1080944183911415920),(966,963850593599782998),(967,819735405523927094),(969,15385147569556373020740),(970,3449189),(971,9076838520244908998831),(974,74357424264358147099336872),(976,3449191),(977,3481959),(978,67077793439831),(981,1035908187637710950),(985,14610325770565971460142),(989,9445602264932722991264),(990,3481969),(991,32039855016569794759639046),(992,9076662876011016405140),(994,210023566729366),(995,1008886589873487968),(996,810728206269186100),(997,1040435979809554582),(998,7084410011351044702356),(999,59156893428488453847937601113900220436),(1000,864791743903596608),(1001,15385039458423552778281),(1003,68727060865121),(1004,72846303991414398502846614),(1009,4612194981816908169281),(1010,8412530547011919970441),(1016,14648255073431129866244),(1018,136354073264332),(1020,136901412257846),(1022,9187523510829667180641),(1023,1491011),(1024,8892371081156141301896),(1028,9113736533434378395812),(1029,11363649245956354228265),(1032,1134986279256858705),(1033,4990062092083231716643599101255849),(1034,711649014467035166),(1036,9445854487954815623337),(1037,68725181423666),(1039,118207634505758),(1049,139104932995303),(1051,93089686470811945632407588),(1055,89466414285207456702578724),(1057,887309742778802308),(1059,136351724003460),(1060,945892588104166460805685567520),(1062,436896998315261972),(1064,8781695141208258961583),(1066,1040435980078080166),(1068,1153027620096835729),(1070,77380144848956866029813934),(1072,107605761626495690752827428),(1073,9335174030110769184956),(1075,1116985626119446660),(1077,9445818464107210014769),(1083,188023401308247),(1096,9335065917328211648672),(1097,8560329705973257527462),(1104,2150098845719447346883892655210500),(1109,1117020816129425449),(1110,8560329705973257527465),(1117,10920927390935567114248),(1121,1441205211435089980),(1122,508960090045980725),(1128,8560158547195238596744),(1134,14647106653327127003140),(1136,8855301951524280041616),(1139,15237506057472647290921),(1140,7748142939086975578280643652861996),(1141,6715375999001762996278),(1142,810740847498403892),(1143,968374537145360519),(1144,824258248953725061),(1146,262470492037476332793191841836),(1148,136349240836228),(1156,14610330274165867102252),(1164,63472928973485437791858466698069131308),(1171,1477236208484065350),(1177,1328620168083259436),(1182,262474118076930293647676858374),(1183,8264902506141302038580),(1187,14130701413049537323046),(1189,6247244621162532862840330308976646),(1195,188023401275474),(1196,1107989974220185750),(1197,25636610110),(1198,210015109963807),(1199,188022327517206),(1200,563012082606972964),(1201,25636266046),(1202,3416421),(1203,3383639),(1204,1153027620096893087),(1205,3383607),(1206,3416445),(1207,209463475306528),(1208,563017030879158352),(1209,563017030879158304),(1210,4612235513113774497824),(1211,1071984270166614182),(1212,1720442135448969278),(1213,194067963502614),(1214,188570405363734),(1215,188022327238678),(1216,11437373172956055117855),(1217,186922815889428),(1218,8855464092652247195732),(1219,3383679),(1220,3137917),(1221,8389115964),(1222,83021986971678),(1224,3121521),(1225,119859049816219),(1226,14094924821460748386366),(1227,23690330174),(1228,846827460579740585632155230290),(1229,12581143367518601535526),(1230,1157562001754161216),(1231,1139547611097506012),(1232,869299742987010207),(1233,42540427911505465924779328036943560866),(1235,34155954726159422702485535),(1236,463926292795531286),(1237,563017030140698686),(1238,2271904730338006202848682145497134),(1239,106113677393950),(1241,3137889),(1242,14905446628855839596585),(1243,549474892828344352),(1244,68723033915428),(1245,228704928792608),(1246,633901773564567400001813487778),(1247,226505905537056),(1248,463926292795146262),(1249,1603336998386032676),(1250,3416405),(1251,75264155698159163523186736),(1252,188572754378784),(1253,3514721),(1254,2892097),(1255,176478126473248),(1256,29319402897474615681351712),(1257,1391648023146627120),(1258,968378385771675798),(1259,25636610158),(1260,10957829906074121445417),(1261,3449173),(1262,25692699239112873404039188),(1263,1720563081526566934),(1264,9445872497404247711892),(1265,1153060607592718397),(1266,1873533183140954144),(1267,3579028674007997480992),(1268,1612356293946564646),(1269,210014908719159),(1270,68723839303735),(1272,495431697299800096),(1274,2398346975799809458208),(1275,19647332235247982129479712),(1276,135802303979668),(1277,869296994543542434),(1278,9445818439364976648352),(1279,262470492037476332793527459884),(1280,76473745614135024516767913),(1281,136349441753140),(1282,9445872508951536042172),(1283,1080945831702069300),(1284,15089819494550180372486),(1285,9076622340864785694855),(1286,117110606307475),(1288,1720563079982923838),(1289,104465886945415),(1290,19647258416744840498020384),(1291,463924093772251201),(1293,3579028674008131698720),(1294,4612122911575399202847),(1295,210014305050686),(1296,105015844151461),(1297,3416373),(1299,2793781),(1300,1139547060267884750),(1301,3984951637365402255428),(1302,30528992889958886600376340),(1303,8781695141206178586793),(1304,855784546259771542),(1306,77380587377132908953485472),(1307,562997787881824287),(1308,3579051200253008281620),(1309,3514709),(1310,1391659019605147668),(1311,954851638131720256),(1312,963858837386477632),(1313,8892375584755768656008),(1314,49185350819569433264028064466948358152),(1315,1040432131183337631),(1316,3383655),(1317,2941285),(1318,25636331582),(1319,563012082606973010),(1321,227056735281190),(1322,508967236401610800),(1323,8560158544446727987336),(1324,77380587593332631719485609),(1325,1720563079982858262),(1326,227054990114838),(1327,968374537145335958),(1328,9076870067985174544455),(1329,1715930838434857028),(1330,1441205211435073591),(1331,2398346975800010735636),(1332,9482747967847440818229),(1333,186923755413524),(1334,25502392380),(1335,51180065060858213260039120084116324393),(1336,140754200363239),(1337,1396151622304153638),(1338,1855518784765788192),(1339,869298093920936096),(1340,1860043276791767081),(1341,76171182117838041390612644),(1342,1008928926440472731),(1343,554661822473859659052858130574),(1344,227062506512466),(1345,1387154318989631508),(1346,9224493560170953719986),(1347,3449175),(1348,3137879),(1349,4612077876679644028959),(1351,3449161),(1352,53331683213320),(1353,194069171585032),(1354,436893149017931784),(1355,1661864000788758560),(1356,1031427681043259565),(1357,76171182117838041390874820),(1358,76171182140357687318487176),(1359,11806208974137992675345),(1360,1139514621721690274),(1361,3449129),(1362,454916894383292496),(1364,210564866326588),(1365,194072191909948),(1366,4612235510913610252320),(1367,623994323909329235074650570885),(1368,1387141674270367780),(1369,100617461989524),(1370,633901471333153050184327233708),(1371,193520556703775),(1374,1396149973036736550),(1375,1441205211435089968),(1376,13134545706772720951337),(1377,23690428478),(1380,193520556703809),(1381,25703489616),(1382,563003285104418847),(1383,9298023809293577765012),(1384,3514711),(1385,5132024103121443089840328007811204),(1386,10920927384338698674214),(1387,508962289740341333),(1388,4612122915425703477313),(1389,208915598811237),(1390,1396151622304178214),(1391,186922681647157),(1392,109407246131253),(1393,1153027619761283231),(1394,436884902144081952),(1395,436896998114246688),(1396,1139547611097202752),(1397,436895898602479647),(1398,1603336999258464292),(1399,188022327517254),(1400,23623114783),(1402,563017030140657696),(1403,26297162157928486757777430),(1405,1396151622304178198),(1406,3514697),(1407,563017030140600351),(1408,34155733387751284634075144),(1409,4612194962023282827317),(1410,193521630584849),(1411,186923755413586),(1412,74962255816279419825856594),(1413,3800484172986658979881),(1414,486444291670581330),(1415,14021056788617746677780),(1416,72845455265533977341075592),(1417,138551351550127),(1419,990909030103941189),(1420,103366375415972),(1423,8781695141205171814550),(1424,1040433780048076967),(1425,1477242806694625288),(1426,436893148883714056),(1427,68725986730015),(1428,119989097627488584571437060),(1429,869298644079460514),(1430,1878069769795043388),(1431,4169459609949052469280),(1432,4169450602749797728288),(1433,4169419077552741859360),(1435,1711436586065731685),(1436,1878104410854039637),(1437,77380144848956864553672879),(1438,11806353092076256960529),(1439,1531393203801432117),(1440,103366375415941),(1441,99517749108884),(1442,29319402897473515364286495),(1444,229253879201812),(1445,9335097462319832473764),(1446,1477242804748230673),(1447,186926976639058),(1448,27918082080),(1449,3481897),(1450,402911936794586905668454704529741002719236),(1451,562985691576197152),(1452,1477234008655208465),(1454,7121298999746992791697),(1455,9482747966750479745108),(1456,17614319690372888063741565640026431525),(1457,27918082113),(1458,508963389251969106),(1459,27649646624),(1460,27649777761),(1461,8560320698775009263749),(1462,68723503718431),(1463,136905304703060),(1464,10920927384338228887560),(1466,208915598377011),(1467,208915598884929),(1468,3579060207452397240342),(1469,9224480046622218576019),(1470,436899197473046560),(1471,563012083076882480),(1472,1044961022799618212),(1473,23019266145),(1474,292766964819214368),(1475,9445872482559229968543),(1476,7674566190327676371077),(1477,3800484190580992409622),(1478,210014908719135),(1479,1121500773102272671),(1480,7047444454062500708488),(1481,103366241173637),(1482,1135000021944164437),(1483,563017029469773877),(1485,77378373754332164943773841),(1486,1044962114592628775),(1487,1153060604975915181),(1488,616563962926232836933973983382),(1489,463918594737496105),(1490,210014909112423),(1491,1139547611097129129),(1492,4612194981814827728934),(1493,105565935476894),(1494,1121523316177813670),(1495,37783433323412096962371625),(1496,1135012672032972972),(1497,1477237308465479748),(1498,1878069771674361892),(1500,1540278906819895315),(1501,1026924081684324520),(1504,6494006103054195196039),(1505,1121528813937238199),(1506,1107994922022486151),(1507,9150431837907345137798),(1508,131957435981998),(1509,53330676514847),(1510,1612476689999912998),(1511,136901278040116),(1512,1085494515534733448),(1513,67103426665348848495616135),(1514,391859901187940374),(1516,7748152847442993139781359074918444),(1518,77380144655277888233537695),(1519,4612194980716322717732),(1520,1107986125592780823),(1522,3481957),(1523,262463237744553761983627837444),(1524,761196308627357831),(1527,103366240837765),(1528,9445872513900143747260),(1529,1080990368634101844),(1530,9482747946962290770056),(1531,9076843046387410083975),(1532,77380587377131808972079252),(1533,4612235519711582486576),(1534,5213094309532466471032427897823368),(1536,124807187701924),(1538,124806717800596),(1539,8449626707038779580580),(1540,1477224662806372369),(1541,77380144655275140729553056),(1543,9076838516396282527879),(1544,9445818439364506919072),(1547,9150404802561926946901),(1549,68723839303711),(1552,1108016912255041711),(1553,1107986125795221654),(1554,76473819180408546650243222),(1555,1612349146651205670),(1556,1040435979809603759),(1557,1040435979809628310),(1558,963870386419851397),(1559,100615380787239),(1560,1080943079768596521),(1561,9076816013242291151026),(1562,562997787881906196),(1563,15975173135897138167840),(1564,8191178623676855869590),(1566,1612345298226176038),(1569,554644894781843552833083285526),(1572,9076667379610442653865),(1573,77379554359460933129224351),(1574,1121500773102297223),(1576,1139516821281816738),(1577,138551150149807),(1578,9076870068535266418886),(1581,136354877595719),(1582,869295344537821334),(1583,68725315903541),(1585,210015110045727),(1587,9297978755151536250903),(1588,1130533264211607716),(1590,8486322015906839584791),(1591,1135032458745126981),(1592,7896021713497137275014),(1593,125355601207437),(1594,1121500773102297238),(1595,140754200363191),(1597,1477242806694608904),(1598,15385431333716292706372),(1599,1080994217999302821),(1602,1612345298024448007),(1603,77380587534779238151790760),(1605,1157561459784024129),(1606,869296994543485073),(1608,11806425149670160670752),(1610,495449289687171103),(1611,1116998822943662096),(1613,77379812613877415105822880),(1614,68725986803744),(1615,53332421361696),(1616,1396163717401862163),(1617,9076667379610442522774),(1618,968380035039142047),(1619,9150553440594841485342),(1620,436895897260130324),(1621,1153060607593251003),(1622,13208332681418425950249),(1623,210014103330847),(1624,1117015317564457119),(1625,11437229051169969717255),(1626,25636069407),(1627,495452590436761638),(1628,13134644792563942072388),(1629,136902083264576),(1630,67),(1631,571993285661066193087746924678),(1632,103366375415956),(1633,195720251220004),(1634,11437229051170506792998),(1636,1612345298024325127),(1637,1860034478551121942),(1638,1139516820879220884),(1639,13134536697922051022853),(1640,1603340847884836932),(1642,3129451),(1643,25636069431),(1645,1612345298225651719),(1646,1153060609606778989),(1647,121510263562405),(1648,108312969494662),(1649,8412674664949647474820),(1650,1333088032240345093),(1651,1026940575633997924),(1652,968378385771700374),(1653,25637150842),(1657,72845418376549429549342860),(1658,15053047628335000698926),(1659,8855477612800871088297),(1661,981902380337037398),(1662,19647332181198188725927944),(1663,22885048417),(1664,563017030140698656),(1665,1724914395572043808),(1666,1139540462862303419),(1667,10920981434130827100168),(1668,4612235513113841639501),(1669,1153058409979240617),(1670,25637544058),(1671,1130528863346401448),(1673,8412562074958963245224),(1674,68725986787360),(1675,2941239),(1676,186923084324932),(1677,21542740000),(1678,1107986125593690151),(1679,1085473625552068770),(1680,436886549397905416),(1681,12617949347),(1682,15385399777732575535172),(1683,77379074744117759553290256),(1684,609136625549358428175966994566),(1685,194069507112980),(1686,495431696360144927),(1687,136350113390724),(1688,436895898602307604),(1689,20737433632),(1690,851249057237835808),(1691,68726859505696),(1692,8412679160296561352741),(1693,30528992813381748808515604),(1694,23690453054),(1695,131957436063918),(1696,1603350193599430733),(1698,11437445226701466550279),(1699,74357830281905344559308966),(1700,29318849481640505531318292),(1701,7674638256168252850309),(1702,70126147164364328347664516),(1703,138555311210687),(1704,193520556310545),(1705,23623114817),(1706,4612077878329515450423),(1708,66800826099900788803485832),(1709,76472859994752709356159124),(1711,9445872513900143747292),(1712,9335137974922383736992),(1713,508963388580839486),(1714,1040432131183132807),(1715,3800466176182147350536),(1717,436896998113935382),(1720,1603411766250586180),(1721,8389115957),(1722,131404995559591),(1723,13577312604388260708369),(1725,1612350795918622799),(1726,8412530547011919970436),(1727,9335178527112722612397),(1728,9335178522162772713645),(1729,1992383480595245744132),(1730,990912328840544404),(1731,7121298999746791473297),(1732,8892375604550803300525),(1735,140754200436967),(1736,3579060210201847668789),(1740,1153058410315260133),(1741,1121526065091354820),(1742,911199133069738041490151178309),(1743,9187519006128649724039),(1744,1139547611433148645),(1745,188023401275414),(1746,74357424264358147099312296),(1747,104465886789671),(1748,67076719362080),(1749,137995219353632),(1750,77380587570790436876828704),(1751,1121527164602982497),(1752,140754200355045),(1753,508963389520199718),(1754,4058747620859629322262),(1755,1724940787072729168),(1756,3800484189481279455252),(1757,58337681405932862709162129),(1758,549711270910478344306795102350),(1761,1603340847884836900),(1762,193520556580881),(1763,562996686692442132),(1764,1387141674270367764),(1766,4612194980714980483113),(1767,1400676115538296870),(1769,66498779337639292866560134),(1770,188570606690326),(1774,1193490186344906756),(1775,1585329197751197713),(1776,436896998113927190),(1778,1441205211435032629),(1782,1860055372158091314),(1785,4612194980717128024096),(1786,2150158273491163044394182490865668),(1787,8449599694789078581381),(1788,9445872513899807908013),(1790,2924853),(1791,1855516035382657044),(1793,761195758267564177),(1794,193520556580895),(1795,11363649248705133256724),(1797,18740379571072435893780502),(1798,9335137996365948010660),(1799,70126147164364328817426564),(1800,75264155630643656852258966),(1803,1950094376470724646),(1804,3800421130839018364969),(1805,22951944259),(1806,75264155684703895750516870),(1807,1657386792662081584),(1808,8264956578477043122272),(1809,11363757335096324431892),(1810,118209647952019),(1811,1612349146651205719),(1812,1540278906819895303),(1813,1135039063399170237),(1814,13577312605486631624745),(1815,1044935730206638215),(1816,495449290693918752),(1818,1040432131183288470),(1819,117110136520868),(1820,1139527816666603701),(1822,75564874335441879278280851),(1824,1540287703248683030),(1825,981901280825409620),(1826,1603343596529541197),(1827,131957436039345),(1829,31133566489222998084861974),(1830,1040435979809603750),(1832,3579060208551573315606),(1833,68726725287968),(1835,1040457421293019305),(1836,711647912471830561),(1839,25502392373),(1840,193520556302353),(1841,262470492037476332790507159556),(1842,99517749108869),(1845,3210116305033713991702),(1847,1855518784765788208),(1849,27649646657),(1852,77380587570810235804811452),(1853,11363649242107862130708),(1854,436895897260122132),(1855,1044931881915957381),(1856,118211661512887),(1857,9445800424966601416864),(1859,8707908163811694452869),(1862,9335097462319832539309),(1863,8117526774614708363397),(1864,4612194980716322660393),(1865,4990062091780815668180820811907206),(1867,13134545706773861802025),(1868,77378373745326065670439072),(1869,1071983720276615337),(1870,74357498236005667501957255),(1871,117661570228361),(1872,118210252169382),(1874,1108003718115508390),(1876,68725315903543),(1877,11437445230550093045801),(1878,9076667379610442629270),(1879,1657386792192319536),(1880,2150158273491163044391432973639684),(1883,210015110439015),(1884,135252682399907),(1885,227056064061502),(1886,74356280534697629862477956),(1887,463926292795531305),(1888,1139534413736353968),(1889,1107989974220185766),(1890,968361891486400648),(1891,11363487112520941248532),(1892,176478529183806),(1893,15053097165180512075842),(1894,562985691240636464),(1895,76169411023214990914322596),(1896,463918594066292767),(1898,227056064061478),(1902,59847953106111429574983815),(1903,25636085819),(1904,14610330271413866733609),(1905,1387137825308483604),(1906,1477228511097069575),(1907,13208364209364596613161),(1908,1085497268072390852),(1910,72846082535909922618753184),(1911,89467521238471766490513416),(1912,13577312604387119996969),(1915,13577312601638340927529),(1916,229254953082962),(1917,1085493419445690537),(1918,8486322024707429556361),(1919,981897982156013608),(1921,8560320671284534255752),(1922,12148039828),(1924,136350045839393),(1926,1031427681043259561),(1927,25691666153878105062809606),(1928,6715263423305535332406),(1929,76170591335560848140148789),(1930,11363649248705133297709),(1931,1040432130579153043),(1932,869299743725289634),(1934,1040432131384615062),(1935,382851052665757749),(1938,633893309312749000191349375135),(1941,77380144857966264240701609),(1943,1040432131384664214),(1945,115465624150921100168716350),(1946,1035927981732978822),(1947,70126183859670450447646854),(1948,6896323830530902683307949202513926),(1950,210562181644356),(1951,210569697861714),(1953,824251651481321574),(1954,126045569787484474801012786),(1957,9076622342513583374484),(1958,100616253898804),(1959,9076622342513583448212),(1960,75264155684703894810968198),(1961,609139043437913678974176051366),(1963,1116979577395879989),(1964,436895898602700820),(1965,8855148792848703037493),(1966,1153058409173934249),(1967,1107986125593821331),(1969,8486367020566025248832),(1970,1153058410315161769),(1972,127555161366691),(1973,136904499298400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e25283710445 0x2662148c16f078d 0x20bc0ac83750406 0x129411188bf0522) (w 0xe3449b80d1018e 0x22241438395004e 0x80e4a880b705e6 0x80a04ec2f3013a)) (q (w 0xbcc068809d0d42 0x137c2958c38813b 0x2d0c1748c251542 0x21a41628503108e) (w 0x1e8c18d420382de 0x88e3b9876f0e56 0xdc40e1829192ae 0x25041ff8203117e))) (q (q (w 0x129425c836f092e 0x22244348027018e 0xbcc06880b7013a 0x2d0c299835e8407) (w 0xc6e43482c501fe 0x27147148f390d29 0x1cc43998967130e 0xc6c45f8371026e)) (q (w 0x2544143838d0902 0x31c25280b70406 0x222447b8949004e 0x124c30d420385e6) (w 0xe7426f82711452 0xba44238333184a 0x21a416285031686 0x70c130431b8b92)))) (q (q (q (w 0x26542ee831b117e 0x2b4439d87a30fda 0xffc4ab87730ede 0x5641ba84971282) (w 0x9c06384a50972 0x274444886901a2 0xe341798203105e 0x3cbc4a04261816e)) (q (w 0xccc5508159134e 0xb1428182e9108e 0x25441438721117e 0x9c06380b704c2) (w 0x20bc04e888910d2 0x9861c682f30406 0x25e218dc7bd0e4d 0x192c3e0435f93d2))) (q (q (w 0x177c28188471282 0x1c840ac89f1117e 0x31c101882f06ea 0x235c143809d004e) (w 0x1a844a888890d4a 0xe3417980d104c2 0x9e0698026813b 0x34605b8c7711d5)) (q (w 0x25142458db719a9 0x9342cf85a1124a 0x27401388ec8407 0x34434d8202804f) (w 0x7aa068c09d016e 0xb4c419893f02ce 0x19da0f5c4b91402 0x12e450081eb072a))))) (q (q (q (q (w 0x129437c8499016e 0x2dc25c8a0101a2 0x5a101c09d004e 0x12941018d63128a) (w 0x7ac068837105a6 0x24fc04e8027016e 0x9e04e802705a6 0x122c1ff83df086d)) (q (w 0x24944a2893b1262 0x164c126859f0b46 0x274013858b0b22 0x1c3a013c4f3016e) (w 0x27205bc28304f2 0x9e01389490052 0xc32014c44907e9 0xeda04ec6310c7a))) (q (q (w 0x3462a1864f047a 0x177418983650d2d 0x39c2bd85790c7a 0x261c26784d107f2) (w 0x33da0f5c64b12ce 0xaec116420384d6 0x288c4b287ce84c3 0x1040e54279832a)) (q (w 0x141c2868efe8397 0x231c34f8a708507 0xdbe3328b7a85e7 0xe360c48187061d) (w 0x8921cec8490a4d 0xe3429943c783b2 0x11b405744198c96 0x2e8204bc09702a2)))) (q (q (q (w 0x106e0ea85631e86 0x162c70e80591159 0x39fc12081b8886f 0x14343fa445f8412) (w 0x97c11244938a0e 0x12762428602892f 0x1cba260c69f0a69 0xd942ee857912ee)) (q (w 0x7ac31189630d22 0x7ae4c389670c96 0x134e1ea83d11159 0x1c32101c2031d35) (w 0x127226fc337068a 0x127627e84250b66 0x13f619c834b0e19 0x1fc42558e450ea5))) (q (q (w 0x259c233850589a2 0x15fc31e8e4c8a17 0x258c1fc85dd06ca 0x261c26884d513be) (w 0x133a289c64b12ce 0x1a5c4b185dd14c2 0x14b65ce89de8a57 0x2182298cf531759)) (q (w 0x541e7453b832a 0xfc41f584390022 0x10841ed8df48873 0x118c3d945658846) (w 0x159e26a89df0fe2 0x258a2b4c0590611 0x159c4ef84d104b2 0x6540c780a08acf)))))) (q (q (q (q (q (w 0x37543928a5a8143 0x159a2d1c37115f6 0x26d22b3c967130e 0x17161d383a106d6) (w 0xbc43ff82b90141 0x173e25584d08143 0x182430385bb1211 0x12163a98ee1090a)) (q (w 0x16ee35d80ef0fe1 0x1c2a2ebc4ad1771 0x11c58046778332 0x19f6200806109aa) (w 0x1a161bd81bd1579 0x1a86245828713cd 0x1fda352c4ef1255 0x3c5a37cc2870516))) (q (q (w 0x11ec02e46fd81f2 0x238202ec40d0afe 0x24405447219756 0x1cbe03988668e4b) (w 0x2c5a39ec0f31965 0x9e613c87d3018e 0x4523a6c70f19e9 0x1f2a08ac5890552)) (q (w 0x174437947699e32 0x1a26344868d0cce 0x32606480cf0d7d 0x542379c3d71699) (w 0x32427e47878a5e 0x13f6342873d0193 0x202a3d6c9d31015 0x98c62847b38572)))) (q (q (q (w 0x1c7a3e7c3c3078a 0x1fce3938b530f46 0x2b4431087ed0d31 0x17741ff84d51b6a) (w 0x20ae15483bc8ff7 0x9c44de8b0b126d 0x1e84713483b90d2 0x163c34c89370fd2)) (q (w 0x20f630d8a590bba 0x259c76a8be109a9 0x11f4290877f07fe 0x19641b28f19107a) (w 0x5541de862f0c76 0xaa40188a350d0e 0x5b46b0403190d2 0x17242c080d0907b))) (q (q (w 0xc040dd845e81a3 0x1e2c30b872b0b92 0x162424985210bde 0x8440678ee29093) (w 0x96c2f687b10006 0x119402286230d32 0x1fbc0a384d509a2 0x49c51186e915a2)) (q (w 0x1c8c394872b024a 0xdf407889811c16 0x3ac00140458572 0xf8c20087b1010e) (w 0x1a645ac842104a2 0x1bac4c38a8f03e6 0x1e0c0dd81950e0a 0x15fc49b878b0efe))))) (q (q (q (q (w 0x11ac2c080670a42 0x17bc30d861708fa 0x124c31b865908ba 0x89c2e8868d0d0e) (w 0x21a41de83651e32 0x56c02288bf0c96 0x17ec47b89490ac6 0x11ac04d8e928007)) (q (w 0x186c317863708da 0x26841c485d10d0e 0x17bc41e816d0782 0x7ce2d381f8810f) (w 0x2c8430b85c908bd 0x3b4445f42518b12 0x12340338a9484b7 0x5540ba880f08cb))) (q (q (w 0x21a41ff825b1ac2 0x4c451a425b9112 0xf8c03186c68263 0x1fc0cc808d019e) (w 0x109428886db0d86 0x249a03fc129024a 0x3caa03fc07f0906 0x17a403f89370b92)) (q (w 0x252447b87fb132a 0x1e8c3a489670496 0x51456887ed0ede 0x13543b986eb028e) (w 0x71c154815b07fe 0x13543b9872b0602 0x22fc15c837d01e2 0xffc4348c510262)))) (q (q (q (w 0x135424689c880ff 0x22fc0ba80f1101e 0x56c03f8031078a 0x20bc12d82a907fe) (w 0xe1408b87ca8063 0x222402288bf1ac2 0x347c2f8815b04a2 0xb4c1ad835318a2)) (q (w 0x21a44a488f70bf6 0x56c022407f9282 0x1164a488f70bf6 0xc15183af0f95) (w 0x35840ba8117101e 0x25044348045117e 0xe417803100fe 0xae407888491955))) (q (q (w 0x2f4445f848d0726 0x5d408f8115101e 0x20ac1e2836502aa 0x1fc00188890552) (w 0x250441782d3099a 0x29f40a840038062 0xc604a80970292 0xd4c4d08d1f0785)) (q (w 0x21a4001816d06b6 0x1c9c3d18bcc808b 0xf041b28eab0446 0x1fe1ff883b0386) (w 0x1234033819503e5 0x26f4407893702ca 0x25040438271055a 0x114344849300fe))))))) (q (q (q (q (q (q (w 0x2e1c41e8889117e 0xe001886902da 0x1592022c1a105cd 0x2a3c0a285d70252) (w 0x1e0c00c86eb12ce 0x14840db878b0efe 0x123403389370ba2 0x203c5f8868708ba)) (q (w 0x18ec249837d01e2 0x278417788bf02ea 0x38471c8bf905d2 0x56c434894911ee) (w 0x1fe417888906b2 0x21e10982170725 0x2360b680e117f1 0x259c405862b099d))) (q (q (w 0x4563cd87910daa 0xc340dd80e71381 0x1c5c5b841258616 0x13242ac4145987a) (w 0x10e43328d5e828f 0x36bc6cd85ef0992 0x189c6e741f38b92 0x1a1a128caf705fa)) (q (w 0x96e177863b18fe 0xba2180c1c31879 0xf8c2a743af81c2 0x31440bc43c1832e) (w 0x13545f08c3c82f3 0x169e1ff89671492 0xfd2317c2ab0419 0x542273c4e7084e)))) (q (q (q (w 0xa5c628466580aa 0x1a360ba8d608d13 0xe921b3c4df06cd 0xd9c1b686c784e6) (w 0x108c30081f886cf 0x1afc0cb80650aa2 0xdb638483db1dca 0x3c44be82d714b5)) (q (w 0xdcc36342d786fa 0x2b4121870086e7 0x148c1b28ac2815b 0xa641124423877a) (w 0x180607f8c5c8aa3 0x11a63d2862308d1 0x20e2363c1dd1c99 0x38426546db9a46))) (q (q (w 0x14ec31c8cdc8dd3 0x2f6213cc96504f2 0x202c2d985ff0576 0x9fe13f82770a76) (w 0x96e070825b075d 0x16ea29dc0e11e9d 0x36ea2ddc7f101d6 0x1ac09045ff842e)) (q (w 0x1941f18c7a8c73 0x261c4b3839c8dd7 0x1c06325853a873b 0x1c5e1a2827b074d) (w 0x1e9634882590bd9 0x17fe1c385ff0f95 0x157c2b085430b35 0xf5c2d7818d0b37))))) (q (q (q (q (w 0x19c604860903f2 0x16ec24247fb8512 0xd6c2ff483b996a 0x360a299c0ff0a66) (w 0x381c0cc8629199e 0x133c27f80491e2a 0x126255866109a2 0x2ca2282c3fb0a09)) (q (w 0x389c49d484981da 0x11242ac48618b42 0x2152226c49f089a 0x255a42ac8d10702) (w 0x261c4b38b8d0c46 0x221625685c290cf 0x334420e843f0da5 0x29244c38f32887f))) (q (q (w 0x11d40a746d38bbe 0x6b469489a108e2 0xa9c5ae414f800a 0x141628284d488e3) (w 0x234e0ea864b1d85 0x238634d86a311ad 0x2542472c46911a9 0x23b64a088eb88d2)) (q (w 0x239446748f391c2 0x23ce47088f30d3e 0x32673d80c91015 0x255c0e281bf0c56) (w 0x1e4436a89671daa 0xc47541bf8f36 0x24ac4a088a511ae 0x27da475c8f309e2)))) (q (q (q (w 0x221247ec34102ce 0x255c26a8cdb00ca 0x219c75d839703f2 0x45438289671492) (w 0xffc0ca879b0f22 0xe5e6d38ed4822b 0x285c3158d3305b1 0x22940ca834102ce)) (q (w 0x24ac49b88891282 0x2932442c8eb09e2 0x2b721ccc4ab0732 0x23ae0e183011a2e) (w 0x2222442c4ef1109 0x23403f492789e2 0xd9453a407f90d2 0x21aa046c1250b4e))) (q (q (w 0x124c34184c70be6 0x59c04686331d1e 0x8941628b930666 0x39940fb8e3719c2) (w 0x338c1628007000a 0x1fc46b8e19117e 0x24ac43489370b32 0x13c4442892707fe)) (q (w 0x96c2868c868b33 0x87c46b425b86b2 0x13c4495895104b6 0x23210fc8850b32) (w 0x1a040b384cb0c66 0x38dc174803b0666 0xb1449b80e119c6 0x24ac4448e19117e)))))) (q (q (q (q (q (w 0x23cc1ff88850d36 0x322c4794599843e 0x87e2788599043e 0x13bc10f84f11281) (w 0xe00188a4843f 0x166615c837111f9 0x1e2c3c086d504f1 0x23a213cc3410a46)) (q (w 0x259c4c383db0092 0x1dfc36a89650fa6 0x9cc13d878b0f02 0x124c263852308ba) (w 0x23dc1a08bcb04f2 0x16642fd85631292 0x59c49b88a5032a 0x222410f800311ae))) (q (q (w 0xe844f189ea8007 0x1e2c3bf873b130e 0x1260b38d5306e2 0x3b41b38a4d06d9) (w 0x1c144b28987151e 0x1dfc3c1897b0e76 0x148c22e878b0f02 0x19b41b880490926)) (q (w 0x1260b3894911ee 0x39c1ba856714e9 0xba47a5882f0666 0x384671853b0032) (w 0x192c162886911ee 0x59c02488bf04f3 0x24dc2b1807f11ae 0x87c00185fb1112)))) (q (q (q (w 0x12b409587128007 0x3bc435d868f03f6 0x1c2c1d2867d0dd6 0x1cec4b38a8f0f7a) (w 0x1e142f38345066e 0x1a843c5877f0f06 0x122c0b38527165e 0x23dc024c2870902)) (q (w 0x1fe4a889371292 0x1dfc4b389871421 0x6ec2bc83f90b2e 0x1bc42ee870515aa) (w 0x1884331844086db 0x1e6c3f78695149a 0x120437885e706da 0x1e2c2cb436d832a))) (q (q (w 0x22fc17b850a8903 0x1e043bf81eb12ca 0x7e42cb81bb00ca 0xdb4240870515aa) (w 0x252447b88a5032a 0x1fc12d88d686db 0xccc42c425b9112 0x25944c3846704fe)) (q (w 0x1e2c3c0877f0daa 0x203c138894911ee 0x22941b685970512 0x235c4a8893704b6) (w 0xc2ce888900fe 0x1272001c92b043e 0x17742eb86eb0d86 0x259c4c38a8f0f7a))))) (q (q (q (q (w 0x1dfc3c187850aea 0x124c2cb845d081a 0x6dc01f82410d16 0x24dc4a488f711f2) (w 0x5b40a7407f9112 0x141c249882f0266 0x1fc0028dd305ae 0x18ec31e863f0592)) (q (w 0x22fc0fb89f905de 0x9c71c8a03075e 0x1acc1ac82d310d2 0x170a03fc92b12a2) (w 0x2b9c094812b0802 0x4ae25586610e26 0x4ac0a7c83b105d 0x252447b815502da))) (q (q (w 0x4ae233898712ce 0xeec5228067192d 0xe1c526814e84b7 0x85c095825b06ca) (w 0x314428580e70ed2 0x2a3c3de81d90dd6 0x259c4c3846703d6 0x1e0c3c2870512ca)) (q (w 0x23dc3c587810efe 0x4ae17888691292 0x5944178533101d 0x21a4095852702b6) (w 0xd1c38e412b8916 0x1e2c39584fc829f 0x53c2cb880b1cf6 0x1acc09588bf0572)))) (q (q (q (w 0x25444a488f71256 0x1fc49b88a5032a 0xc444821f0b3a 0x72c19f893280ff) (w 0x7e456a83a706d6 0xdcc3828195074a 0x360c170412b8e76 0x1842b383411796)) (q (w 0x1b543bf819500ca 0x198427f41cb8f16 0x2dc41ed83fb04fa 0x9ec0e58b25152a) (w 0x1c1439d83730256 0x149c3bf89870f16 0x13fc33088e88397 0x261c1b9827b03d7))) (q (q (w 0x1e2c3bf873b0256 0x72c23f84830a46 0x23dc2b182f102ce 0x4ae49b85fb1292) (w 0x6540958599117d 0x4ae4448937043e 0x1cec4c3837303d5 0x1dfc1ed83fb0397)) (q (w 0x149c5928a950f16 0x1e2c0e5877e83d7 0xdcc26f83a08397 0x120c0e5852284b7) (w 0x346a0e5c1eb08fe 0x59c0e541eb82ce 0x252447b81eb0e2e 0x72e0b38889126e)))))))) (q (q (q (q (q (q (q (w 0xdd445f8701105d 0x9e20f5c86906e2 0x21246ea42798ac6 0x1afc19b870b0bae) (w 0xdcc38b825b0742 0x9e445f8d1b02ce 0x72c032806103d6 0x22244a488f70ac6)) (q (w 0x203a0e5c21f02ce 0x229210fc48d1722 0x17ec470812b0396 0x13c4495800300fe) (w 0x1fe0b385088007 0x2792095c0ff1049 0x13b400141cb8fa6 0xe277800284b7))) (q (q (w 0x33c03d80630d71 0x23d203dc19d07c6 0x11042a5819907b6 0x1a542f3862103f6) (w 0x10fa0ccc697149a 0x1a5c20285db07b6 0x11a41ff8cd712c6 0x9e675d87910e86)) (q (w 0x10fc1ed83e31d61 0x1fa43d08e270bd2 0x1d0c3c88f1504f2 0xe642348ebb0e2a) (w 0xffc15c83710b46 0xf7c3c942798a7e 0x34ec3158a2c84f7 0x315213ec19507be)))) (q (q (q (w 0x2a0c25f427f8bde 0x7ce34d81f286db 0x2bd21cccb271041 0xd045e543a1869a) (w 0xd240b38b56880b 0x7060de81c0881b 0x10fe49686a712a5 0x17bc26e8bc50825)) (q (w 0x12062bb857b061e 0x15dc2ba805b03bd 0x12761a88d1e83bf 0x131e6088bdd1896) (w 0x137e0138c1712a9 0x200a276c2630f75 0x9c44b44fd80ce 0x13bc4864509912a))) (q (q (w 0x14ce013884a8a17 0xf1a29dc3df19a1 0xf1e2a1857f030e 0x166667d80271c85) (w 0x24322d3c0271239 0x13a42d385f389e6 0x372233ec4ef09e6 0x66c2a6468f81a6)) (q (w 0xb2c4fd83908337 0x1ae6184830f04be 0x2dfc3f381e90fd1 0x16c429f8eb70bbe) (w 0x1bc61ad89a083d3 0x38f2380c38713a9 0xaca1a9c66706a6 0x22ba159c217043a))))) (q (q (q (q (w 0x1fea333c8b1004e 0x1ebc2e34713891e 0x3fc61545c78e1e 0x1b5441b8ad48f27) (w 0x30f40ca87a70e0a 0x256415b81bb112a 0x191c1b28b8f0612 0x3aec5b347af81fe)) (q (w 0x24023ddc9030f5e 0x36bc48147d389e6 0x45c08d8f4a906f 0x21663548c0a9077) (w 0x216446388671ce5 0x20ec33c84f31202 0x219e482884b0c8e 0xd94435cebb1ce5))) (q (q (w 0x219c4638821171e 0x2414234890b10b2 0x19e42798901058a 0x219e42586471076) (w 0xc3c30281dd0a81 0x318a442c2c501fe 0x231c48788e9855e 0x13cc48088591066)) (q (w 0x2214410884b1076 0x2caa41dc64710ce 0x1a744638f190f2e 0x2d0c1748f4b01ce) (w 0x208433c82c51096 0x122c3238867110a 0x13cc480883b1216 0x44c60785408f2f)))) (q (q (q (w 0x191c16288670f2e 0x17740cc88368f2f 0x261c2338697196a 0x149c3c0877f12ca) (w 0x243c419890b0916 0x56c48388db164e 0xd943cb88950333 0x19e4323830d106f)) (q (w 0x30a41dc4f31202 0x328c463834102ce 0x13cc480883b1042 0xc341b28797112a) (w 0x1b62061c0c70c8e 0x200c41088c70d3e 0x212c0b2815b02ce 0x1e5c73d88948db3))) (q (q (w 0x149c3c586d510f2 0x157241dc48b0db2 0x219e31e88598b06 0x2216487883b16bd) (w 0x221472f898913ad 0x191c32b80c10bba 0x18f415b8797112a 0x261441d890e910b)) (q (w 0x240c44285871216 0x13cc20d890110ce 0x39401c803709d6 0xb3415b80c70f2e) (w 0x200a061c1130186 0x5540af812100de 0xf9c1bf870a9077 0x259c4c385bb196a)))))) (q (q (q (q (q (w 0x149c3c0877f12ca 0x122c48388db1076 0x8dc1e1483b8032 0x20ec410816d12d2) (w 0x89c18481dd0ef2 0x208241dc84b0ed2 0xd941c381998332 0x65406182cd1076)) (q (w 0x1e5c44a85831206 0x240433c858b10f2 0x30e2c3890b09e6 0x66241dc0770241) (w 0x30c1868ca306ca 0x19e43cb88950c8e 0x200a061c4f31202 0x20dc48041999bbe))) (q (q (w 0x3fc410867909e6 0x32340cc48378186 0xc2c28982cb0efe 0x261448741999096) (w 0xf0c0cc81d90ee2 0x3fc08b8821106e 0x19e448080c301ce 0x161c485864709e6)) (q (w 0x30e32a88c70b06 0x241c46d80490cf1 0x240c06184f31202 0x242c2c588790b06) (w 0x39c2a240498b0e 0x3fc410810711fe 0x66607f83988187 0x12406182f3121e)))) (q (q (q (w 0x2c7a061c797112a 0x84c0ec87cb04d6 0x2743fe89d68733 0x35cc3ea8365130e) (w 0x1243cb88951cbe 0x1b6435045458186 0xbcc3cb88950682 0x384443c8545121e)) (q (w 0x124061884b099a 0x26aa061c7d30cf2 0x243c32d830d06ca 0x242c27989011066) (w 0x29ba179c6470186 0x182c4eb87ef0daa 0xadc31e80c10bba 0x191c1a1865705e6))) (q (q (w 0x2254419890f0092 0x21e427989010f2e 0x212c061890b0fb2 0x2f0c46342f389d6) (w 0x30c485804905e6 0x243c27989010332 0x2254061890b1066 0x2f2c3e940498f2e)) (q (w 0x20843cb88950682 0x2bfc48040c381fe 0x1e5c44a865b09e6 0x35820ccc0ff1042) (w 0x231c0cc890f022e 0x200a061c84b0186 0x3584346815508ca 0xda411641999096))))) (q (q (q (q (w 0xf6c03f89f7049e 0x2345608dc3056e 0x5840ca8341037e 0x3684481890711b6) (w 0x24141ff8199118e 0x21e432386790092 0x22542fd84f31202 0x1fe4878ba70f2e)) (q (w 0x1a1c0f8863b1a39 0x982046c3330736 0x2341cf880b04e6 0x1bec38a83db0b5e) (w 0x3aec5608dc30e62 0x20843d787bb022a 0x65406182f100fe 0x6644638da11206))) (q (q (w 0x19e4024890507fe 0x13cc48088790c8e 0x1e5c44a85fb16be 0x397a03fc90f174e) (w 0x30bc75d408d8faa 0x1e5c44a808d1daa 0x124482807f0186 0x19742db407f8cf2)) (q (w 0x34b2046c65f0ce6 0x11a433c40c3850e 0x242c0248905022b 0x68c103404980fe) (w 0x6660178a9c80ff 0x82c717807309a5 0x290a0dfc6fd03aa 0x11478c422d8b26)))) (q (q (q (w 0x93e67482c503fe 0xaa44fd817d0b29 0x15ea130c2070416 0x3da2139c1870316) (w 0x85476742f38b26 0xda611081850312 0x82479b80750569 0x61c0c2800f042a)) (q (w 0x160c53d42b58436 0x8543368dcd10ae 0xe6e432818b030a 0x3b32232c0230ded) (w 0xf945d6454584e2 0xc021f2c21b030e 0x39ba2dbceab1a2e 0x9c413c8ebb0686))) (q (q (w 0xdc42db883505e6 0xe42179c85f108a 0x191c75c838d02ba 0x3c00480130f1e) (w 0x15020aec2210436 0x6241758369004e 0x13ac4278185001e 0xda627887788443)) (q (w 0x213c3bd82f302b9 0x3c11087c909d6 0x104a179c0130012 0x15ec1c8c5770bde) (w 0xbcc42d86430b0e 0x21a4275818b030e 0xe445d642f3801e 0x16340c3800f0c86))))))) (q (q (q (q (q (q (w 0x71c0cf43918316 0x1b5456e8ca11d56 0x19c43f0873b0e56 0x5741b8865b0572) (w 0x21b41a183910f56 0x16342ad85af0b92 0x62c0c282f310ae 0x13ac427877b108a)) (q (w 0x3c43482210f92 0x1dda0cfc0130012 0x217c15a859104f2 0xbc4275884f0ac6) (w 0x21143bd815d0432 0x3c43482210f92 0x67c43280130012 0x1e8c3f7835e84f3))) (q (q (w 0x70c75587270e56 0x5741b882790eea 0x8843e4877b0bbe 0x21940098009001e) (w 0x3d420aec869033e 0x9e60c58187001e 0x1de412d85830a61 0x1dd41cd886d004e)) (q (w 0x57442d864304f2 0x213c11087c9033e 0x62c0c3886909d6 0x24009877b0436) (w 0x1724327415d801e 0x61c0078180833f 0x13ac43441818316 0x3c00982218f1a)))) (q (q (q (w 0x13ac47c42b58012 0xe460b28d5085e7 0x21b21cdc4f110d1 0xe6c42580271d52) (w 0x26a442542b5856a 0x1aa46cc84f10eee 0x2400984690f12 0x39c33a884f001e)) (q (w 0x62410a86471d5a 0x3c004878f02ba 0x4c15a88f90026 0x1b6a10ac00f0012) (w 0xf0a15ac83906b2 0x6145c0439b855a 0x2a5c70f418b8316 0x5761ca815c8a63))) (q (q (w 0x1eaa12dc25b0a65 0xf9412d4533842a 0x1f2212dc8690982 0x6140c48e370866) (w 0x4c00780090eea 0x9ee13d80ba8867 0x9e43bb84331096 0x3c004801307ca)) (q (w 0x96c43684cd0916 0x574420821510b6 0x2400988f90bf6 0x4c0048221001e) (w 0x122c13d415d801e 0x96e695851e8443 0x1c6a13cc2d30569 0x1b5a13dc7150b4a))))) (q (q (q (q (w 0x24299415d82ba 0x38da1f2c013001e 0x23e20c4c1850312 0x3c009800902ba) (w 0x15d413385f6801f 0x214055415d8af6 0xefc51083c48867 0x1d6c00b83688a67)) (q (w 0x10bc1798cfb05a6 0x169600784350852 0x353c335821d1b49 0xbcc27885990b4a) (w 0x19042178429086a 0x3c1e98647058a 0x366c67345b787aa 0x343a32ec5af0b62))) (q (q (w 0x16dc0ae866b0b06 0x17ec32382c50c82 0x16941e983d107aa 0x10d417984f10b32) (w 0xf4e007842f0852 0x160c3bb84a50b55 0xf441ea86431a52 0x1df432e85a507a6)) (q (w 0x13c43bc83cf0b32 0x10a421782f319f6 0x28aa2dbc00f086a 0x1ddc1ef85b70c42) (w 0x190c32e8d290b06 0x16941e883cf07aa 0x16643be8cfb094a 0x10bc214843505e6)))) (q (q (q (w 0xf4c2788779001e 0xf4c23487aa87a7 0x10a421782f319f6 0x1f221e9c00f086a) (w 0x9c3be83d318be 0x10a421782f319f6 0x301a1e9c00f086a 0xf4c1b44429846a)) (q (w 0x15d40ea859c86d3 0xda447c43d38afe 0x188c3108b0c86d3 0x3743c644358cde) (w 0x40c3c6459d81ae 0x1cc3c645a581f2 0x371c16f45b780da 0x2dd4405465d8da2))) (q (q (w 0x2a7a338ca2312da 0x270c25d467582d2 0x9fa368c9c512ca 0x90442e46d78816) (w 0x366211ac213046a 0x1b6e32386d98d52 0x14c23adc5cb0ab1 0xffc1284531850e)) (q (w 0xb2c11242518386 0x15c69447759d5a 0x93e326824e80af 0x21621f4c43d07d1) (w 0xaa4104443d8a86 0xae413d880a8eef 0xc412e8edc84f7 0x14ea3bec09114fe)))))) (q (q (q (q (q (w 0x2c923c7c7db0f2a 0x9ac112479780ce 0xafe1b882be8f5f 0x229c26684f10a11) (w 0x1eee27588968a13 0x177c71845098a12 0x2f2458f47c98916 0x1eba3e9c4dd0732)) (q (w 0xc8430f861d048a 0x157422981988c3b 0x226a0ccc1ab0ab6 0x25b44c38b370ebe) (w 0x196c2cb87810efe 0x2aac28f475f8a12 0x1f664a386928f5f 0x22923fec6a91b1d))) (q (q (w 0x1e3c21a483789e2 0x225400b87ba886b 0x1e3e452889f106e 0x256a41cc3331a29) (w 0x3aa43dd442d885a 0x20dc44a88a50a12 0x3afc3fe889c8f77 0x1b6444d84eb112e)) (q (w 0x22543dd888d0c8e 0x1e3c43788a5106e 0x1eee3138a628f1f 0x228a41bc42702b9) (w 0x2f3c452878f0ebe 0x31444de475f914a 0x192436b478f852e 0x43432684e08daf)))) (q (q (q (w 0x1a66ee80689083 0x1e3a422ccc91a89 0x254056478f8d46 0x1382056c29502e2) (w 0x1f2a0b8c63f060a 0x160436b44e19b0e 0x1e963d286948daf 0x11fc34884630839)) (q (w 0x1a460358724883b 0x1dfa392c47f0a3d 0xdf471847cb94a6 0x21663df84ba90af) (w 0x19341668109061d 0x255c46e875290bb 0xdc459e47538bd2 0xe8632d83a090bf))) (q (q (w 0x1e2c36a80d306d9 0x17da433c781138a 0x11541fa486f84d6 0x8dc24b4035806a) (w 0xac55944978642 0xae0d381d50b16 0x1d4a442c1671a01 0x13541f184ab19b6)) (q (w 0x1e846a0854f12ae 0x1f9c3f48965150e 0x22362a483ff0a7e 0x12ac3a983e30039) (w 0x389c26a8d41008e 0xffc4468c3d12ae 0x2a3c54387e712ca 0x7629f87e90f42))))) (q (q (q (q (w 0x1e8465e856310c2 0x1d431747538fd2 0x1b243d485c08c5f 0x214413583128b83) (w 0x3302364c64b03b2 0x2fc61543218642 0x30aa05ec0bd0642 0xc941958cc10172)) (q (w 0x150c32580bd0c82 0x35c17640bd858a 0x8940d7855b048a 0x4c162854303b2) (w 0x2e418740bf817a 0xc8632580bf058a 0x6bc2ad824505d9 0x1ea66318824864b))) (q (q (w 0x89436481090825 0x15dc2398321064a 0x4c05e80bf1126 0xb142a1864b001a) (w 0x89425b8c328027 0x8c42e6843105da 0x140d9855b0826 0x3c0cf8864817b)) (q (w 0xd5411240bf830a 0xfbc19282ed0bb2 0x2f42ae855b0462 0x61c0ee83d10366) (w 0x192c2bb857510a2 0x2f600982c50a86 0x150c0d782310649 0x2f144494109858a)))) (q (q (q (w 0xb142a1864b03ba 0x182c63b88f88643 0xf3c0ae8559064b 0x192c19083d1085e) (w 0x140c05e80130a86 0x182c63b88688643 0x61400788650ab6 0x2f62a180bd0642)) (q (w 0x12bc21c875b0021 0x164189832b0c82 0x89416285730826 0x6042a185151b12) (w 0xc862f7864b017a 0xcae2ae8b6b079d 0x77419581b30649 0x150c00983210af6))) (q (q (w 0x156432580bd0302 0x15ec0ee832b19c2 0x60400985430642 0xcaa190c64b017a) (w 0x15d40ee83d10366 0x60400985430aee 0x1e22192c64b017a 0xcac0d984af86d2)) (q (w 0x1643648bc88657 0x150c19581dd1126 0x2f40c08013058a 0xc9419083250c96) (w 0x3a720c0c4e5017b 0x1762190c64b081e 0x156c00583550bde 0xe467083ef05da))))))))) (q (q (q (q (q (q (q (q (w 0xbca192c543079e 0x19a4192855d0366 0x9cc0ec8109044a 0xb14325857b0aea) (w 0x2f419081810026 0x19ec2ec42738a86 0x89432081d91a8e 0xbb400586690966)) (q (w 0x15742ad823107de 0x192c08483d10366 0xc840c08013058a 0x2f4139840b0a86) (w 0x6140c58e0e8027 0x150c0c080130012 0x3e00788648013 0xb142818f5f1d79))) (q (q (w 0x242c0800f0ade 0x30841e340138c96 0x2d0c1a88b2b017b 0x3c162864b1982) (w 0x42600980090b02 0x60633584310bed 0x62e43d8d071235 0x9ce78c8b2b1531)) (q (w 0xb14179c1031ac9 0xc9428184ae864b 0x9ca192c0090b02 0x3c16286c71842) (w 0x7742bf80090b02 0xcae00985430c96 0x192c6158c2304e5 0xf1e0048581001e)))) (q (q (q (w 0xd4459583570179 0xf1c05c84af1726 0xb1432581090656 0x4c0048581001e) (w 0x192c07c87c08013 0xc92004c3250012 0x157a004c00901ae 0x9c43d4013806a)) (q (w 0x10e42ac40bd90f2 0x225c40d891e8213 0x169c486432591fe 0x116c22a8d9a8657) (w 0x2bbc54489ea878f 0xf461658a20879f 0x102e06c80df11f1 0x146a207c2d71041))) (q (q (w 0xeea22ac4270856 0x337c0cf445b82da 0x18e20cfc5c91dd2 0xb241b444b381fa) (w 0x15be17781b305d2 0x9664ad825913ad 0xdc41a486cb073d 0x15ce08385a4873f)) (q (w 0xca22d2c3851461 0x2fc3a8427984f2 0x1161ab8044817f 0x1c02194c16d17d1) (w 0xe0c1a9410d821a 0x9fe2c0827e86a7 0x9ca1c1c5930c5d 0x2c0c10c4273870a))))) (q (q (q (q (w 0x5e635181788433 0x171a0c3c1870f9d 0x125c30e45a78b3e 0x167e2cf85c08b8f) (w 0x3d2a2e0c5a10e99 0x86c098461d9e0a 0x86e07f85fe8263 0x1b42263c6ad098d)) (q (w 0x386c3f845ff87be 0x16ee70d85ba8c5f 0xf4a31cc38d0d71 0x192c24043d38c96) (w 0x141670d85048903 0x1c4a1f3ccc307cd 0x9740ef466983ce 0x35320efc6190aee))) (q (q (w 0x52e2a1814b0352 0x19ee76587b50f49 0x164c35cc6a90cad 0x244c01389028d8f) (w 0x1b4624185288d93 0x1ec43838d090a3d 0x196c3ef89cb0bda 0x1f544c3825913ae)) (q (w 0xc2a380c4ab0c4e 0x33140f847079e32 0x9c51b892c83e3 0xbba389c9af02ee) (w 0xa40ef474d81ba 0x150c32481b30352 0xa62c08ee90c9e 0x18f41658efb0449)))) (q (q (q (w 0x1d4618b85c083bf 0xfa621083e9083d 0x57220fc96515d9 0x3dc4ee475b8826) (w 0x5f44fd820881ef 0x1aa468547898352 0x1ed61668b8e8f4b 0x3a7a240c1d50901)) (q (w 0x22b446884730fa6 0x75431e82cb12ee 0x1fc627989548f9f 0xac240dc2a90785) (w 0x25543f8892d06e2 0x104c02c8a7e8563 0x2f24239841504d6 0x109c0028410882b))) (q (q (w 0x21462a1815d1a52 0xbc425c858315c2 0x24b2430c9550c86 0x218449c87f115ae) (w 0x218645389430bf6 0x14432c4131a51 0x11a4430488d87ea 0x224e0e18e6a90c3)) (q (w 0x253475583770dd9 0x64c0ca818f0572 0x2b444ab489591f6 0x224c07688950e52) (w 0x222c25282b9080e 0x1aa45ee4407914e 0xb7476a87148e53 0xae444581c301a6)))))) (q (q (q (q (q (w 0xf32203c407114e 0x229c06982b9094a 0x17bc229888c879b 0x36bc2a1864f087a) (w 0xf340c681951272 0x101c4a186430b0e 0x1334453886112a6 0x25543f8892d0972)) (q (w 0x29ca1e6c2f11116 0x1894331872b0382 0x3b457783cf0ee6 0x261c1e4440797aa) (w 0x2c1c552875d0906 0x65c0c886c3080e 0x3b40798371094a 0x120c33d419197aa))) (q (q (w 0x12942ff8aa50fce 0x14f42ee8252832f 0x6f42bd85790e1e 0x1940fa88bb0376) (w 0xfe41fd81970d86 0x2f5407680f3094a 0x188420f41978322 0x65c57783cf0ed6)) (q (w 0x24e4637819105fe 0x1aa446c82b106e2 0x24b447d894d1b1e 0x17ec321888b0fe2) (w 0x6464a189550b0e 0x122c4e38aa51271 0x24b4252828706e2 0x250c4aa888b0fe2)))) (q (q (q (w 0x254a0cbc19112a6 0x24b449c819115ae 0x5b420a42538fe2 0x121c42888310563) (w 0x12e4266819711b2 0x64432182f1094a 0x36bc2ee85430b06 0x24b44a1895504a6)) (q (w 0x31c39641918fe2 0x33f20cbc7f1125a 0x1aa41374253850a 0x2c8c21089531022) (w 0x23640b6812100be 0x1d0c3ae8b4f1746 0x39c63383ff1daa 0x1fc449684a510da))) (q (q (w 0x222c0c881c305e2 0x222a17fc3cd12aa 0x6460c882ff0d9e 0x254c3f888c51259) (w 0xf361c38b8e85ff 0x1e0430e89c5169d 0x56c6f0852301ce 0x142416283cd1062)) (q (w 0x24b44aa8647094a 0x64446082ff0fe2 0x363c4a142ff91b2 0x24e4354888b1d7e) (w 0x230432382ff0db2 0xbfe46c89550322 0x39c07f8e511061 0x191c25281970f82))))) (q (q (q (q (w 0x230428482ff072a 0x1fc449689550322 0x6443f88f128323 0x25345ca819185fe) (w 0xf3e22a8150832f 0x12ca203c4f112a9 0x17fc4dd441f82d6 0x198e2758954890f)) (q (w 0x243c0cb84eb123d 0x129c25487be8cf7 0x297a396c4c5097e 0x113c0424743858a) (w 0x65c331891e8fe3 0xd9a203c407121e 0x1e2c030873b0d7e 0x2152331c529164a))) (q (q (w 0x27ec03f481183aa 0xf9a03fc3811e32 0x1e5a1c0c965130e 0x5a4489848d07be) (w 0xf0631383c087cf 0x26aa152c2a50aa1 0x5846d445518cb6 0x16f42ed479786ea)) (q (w 0x1ce44e5839c8b7b 0xd246f9439d8e62 0x2fdc694483182ce 0x271442c48559d3e) (w 0x21b632d888490c3 0x2264284875f111e 0xefa284c8a509e6 0x2caa3afc35919d6)))) (q (q (q (w 0x11b404d488d97fa 0x2bc053844f093e 0xba204dc09100d6 0x1e32227c2c901ae) (w 0xec41d6844f0136 0x213c13786a902da 0x7844288bba88db 0x2cac76e8dbb08e2)) (q (w 0x1df432a865114fe 0x2b34411898d0122 0x246c245869f080e 0x5d44278b9b0d52) (w 0x22c403580051222 0x33020f0c4f1189a 0x2b343d788b10666 0xb1c17444718cb6))) (q (q (w 0xccc3d746519b76 0x196c23888230ca2 0x101c354891b0916 0x5d44278b9b0d3e) (w 0x7860f0859d1222 0xa545c887f1015d 0x31c65444718426 0x23fc3bec3650ca3)) (q (w 0x11b4411815b01c2 0x11b6279891101ba 0x11b45cd86ab03c1 0xefa0f0c84f02ea) (w 0xf0a236c3590d3e 0x127635483bf093a 0x1fc63c78bbb1a3d 0x5dc1ac8ec11122))))))) (q (q (q (q (q (q (w 0xaa41ac87f0911f 0x12ec1ef89128fe3 0x261c31d896317e2 0x1e043bf82e9138a) (w 0xd946548523018e 0x223c48883c502aa 0x1a8c1ac87f1077a 0x13c448e488f909e)) (q (w 0x223e447889191fe 0x554449c3651939 0x223c20383951482 0xf0a415c82b13fa) (w 0x99c13588d1023e 0x164c01e8819156a 0xd5c48e82a909e6 0x213c41583511656))) (q (q (w 0x1aa448e4267911e 0x15cc4ac426784ce 0x1c140f848198a06 0x2c1a0dec1bd0e56) (w 0x2cac28441f18aae 0x5f60be85089057 0xbba44ac3590a11 0xe244d08b2b035e)) (q (w 0x150c2c08d88912f 0x226e31987c09133 0x115e4b1845713fd 0x80e0ea82031c99) (w 0x2ab244ec2c51c6d 0x27141a68adf0c46 0x187244fc5290f02 0x1aa460581170236)))) (q (q (q (w 0x1d4c4ad48a38c8e 0x35c25748a586ca 0x65c48748a79afa 0x1fc41e248bb923e) (w 0x98c0f247f186b2 0x35ac3118da884c7 0xc3416684ae918b 0x53423c814891b7)) (q (w 0x11e607c84ae829b 0x2376027804d0611 0xf0c3bb823d1e31 0xaa42c48e9903aa) (w 0x106415183ba8eef 0x1d32151c38701fe 0x6544dc41ad835a 0x3d64252891291e7))) (q (q (w 0x17da47dc48b0442 0xfac2ec48fd8d52 0x160c2a1843d0ab6 0x304459492f836a) (w 0x160c2a186a70c16 0x24ce0cf899e9263 0x24fe27884eb0ccd 0xd0c59687e713ad)) (q (w 0x156c1eb81a90a12 0x1aa430588a90ab2 0x3042ee893f1182 0x36c42c185430ff2) (w 0x122c6c885089287 0x1fe427588b10296 0x160c2a1893f0332 0x22a44578943117a))))) (q (q (q (q (w 0x52e2c1814a928b 0x74446884eb1d3d 0x190c47e815d043a 0x1fe406083f5084e) (w 0x22bc4a18db10332 0x251e2c18543127e 0x366c32d85af12e1 0x22f42458945128e)) (q (w 0x24fc46088af1286 0x22c24a1c4f10ff2 0x3cfc2ac494589d6 0x3042ee893113ae) (w 0x23042c185430ff2 0x24c66d884a5127e 0x387c2d782010f71 0x22f4143848b17f6))) (q (q (w 0x1fe406085dd1262 0x250c43885830a86 0x22bc252893f1182 0x22a427884eb1162) (w 0x24c61a387ec8403 0x195c35488bd13ae 0x250c32d82009287 0x177449f88c10c86)) (q (w 0x160c2a187f90182 0x122c6ce8c7a8403 0x160c2a180c10bba 0x7ce0f989328ff3) (w 0x17161b982290b89 0x120233dc4f10cf5 0x3d743078f6903be 0x77e2a185830a2a)))) (q (q (q (w 0x14560ee85691b3d 0x36c22b4c86d0cf5 0x10dc20d49338d62 0x190c0c08b7a8837) (w 0x24bc10b82130a86 0x17641db44378012 0x127e237849e8bb3 0x75472b87d30835)) (q (w 0x1f4a497c5830a86 0x6c427347d39aea 0x10641cc8b4b0bee 0xa1c64a882301fe) (w 0x24bc05e80271236 0x177400484eb0092 0x15a42c185430182 0x15a40f984f10402))) (q (q (w 0x2e9c068886283e7 0x12d454240d18012 0x150c1908ce1059a 0x3cf44eb43218b06) (w 0x19ac19088c9094a 0xec1fa82170856 0x15642ad83b707ae 0x3042ee8db10c16)) (q (w 0x236400485430b06 0x13c436d88c701a2 0x160c2a180c103be 0x1fe2190c20103e6) (w 0x1fa43f58a8f0f7a 0x36c401386b08833 0x32ec28e84f10092 0x7ce19081f30402)))))) (q (q (q (q (q (w 0x367c5578437085d 0x150c47e8bc9084e 0x36c434f800f0b06 0x2eb428a8412885f) (w 0x10bc0ec85f504d6 0x1f3c101442f89c6 0x1c20842038b06 0x60432084eb096e)) (q (w 0x109c21885d9042e 0x243218c2111fa 0x150c0608203085e 0x1e2c18db10d3e) (w 0x6d421380050eb5 0x366c21e8a9b0482 0x6062c185430c86 0xc1409081551ca5))) (q (q (w 0x84c2d78bc90af6 0xe401785d90ab6 0x2432183ef0076 0x1a7c2c185430182) (w 0x17da017c2031b62 0x104442184270732 0x3c0048181005e 0x150c0608203085e)) (q (w 0x160c6d8869f0cf6 0x11dc0b8402f800e 0xbc3e9857b02ba 0xc840f98203000e) (w 0x160c2a186430182 0x1af448040078402 0x14241ca899d005f 0x5c66d886ab0012)))) (q (q (q (w 0x10c410b866b16f5 0x77420985d9095e 0x15dc2ba83eb07e2 0x190c0b8842f0302) (w 0x1b6c00485830a86 0xba0b8cdb10d3e 0xe544ce817109c6 0x36c435580090a12)) (q (w 0x606279892c82e3 0x1c0b884f31265 0x9c48841718402 0x13cc2788049036b) (w 0x80400384eb02e2 0x267c0a380d082e3 0x3462c185430b92 0x142427884f3005d))) (q (q (w 0x5c406881810012 0x24ba003c0070402 0x8040038e9b03be 0xbe4cb8522800f) (w 0x18f445684dd0835 0x754321830b0612 0xcc5c440d18b16 0x204410684d30e42)) (q (w 0x3fc08b81190206 0x18f471a81bf0dfa 0x2f2469f847b115a 0x754007826b10de) (w 0x1c820a3c0d10b16 0x204410680330152 0x3fc08b81191d7a 0x75400781bf0dfa))))) (q (q (q (q (w 0x209c5ef882082e3 0x190c0b841bf905a 0x104c23a846b01a2 0x25dc02c858b09ba) (w 0x7540a38a2f163e 0x88445740d18b16 0x22f400388b509e2 0x51e06888c11166)) (q (w 0x13ac457824d1161 0x22a40b8c8b909e2 0x13cc06881470982 0x9c29c819681a3) (w 0x251445e8007116a 0x51c27888ae828f 0x15cc6b28368828f 0x77e16280dd01ae))) (q (q (w 0x2acc174818d09ad 0x2f7c46341f3858a 0x2ec46894201919a 0x31346b2810b1756) (w 0x3454203410b858a 0x1daa101c33306b2 0x24d45b7895f0bfe 0x246c0738ab3031a)) (q (w 0x229c06e861d020e 0xc8632182c505e6 0x30a21b4c6231109 0xc4854399870a) (w 0xf347ad43eb804e 0x254c19085091252 0x19c43f343ef87d6 0xd0c5c7836512b6)))) (q (q (q (w 0x1e021f8c95311aa 0x20b41a18e050ce2 0x24d41f788d507e2 0xc8428488871252) (w 0xfac4a9814709e6 0x221a1f7c00701a2 0xfac4a9893511e6 0xc8428483ef056e)) (q (w 0xc8600380d1028e 0xc8619084eb1235 0xb145a083991655 0x9c001804887df) (w 0xcd41b587ac87e3 0x189c07b43358576 0xf7c06980f784fa 0x13c4024427d832a))) (q (q (w 0x10be0a3827d0837 0x1e0221bc1650741 0xb542cb8a091e8a 0x1db447d87af0802) (w 0x196c489848b094a 0x24e465e85630836 0x1c217891307e2 0x13ac190814701a2)) (q (w 0x21ec00180bc85ab 0x10bc3eb888a885f 0xb5443f832109d6 0x106a16ac0d1000e) (w 0x222c559818d12c2 0xbcc45383f101ba 0x106e43d887f058a 0xb141f781df1af9)))))))) (q (q (q (q (q (q (w 0x208c0b08b44885f 0x1f0419980ff0916 0x232414381df05d2 0x10be1628643085e) (w 0x3fc1008c1b037d 0xccc55987c1031a 0x229c0cb8b4101ba 0x190c179804907e2)) (q (w 0x106c278842f058a 0x23ec0cb41bf801e 0x35f40638049004e 0x13c421781bf07de) (w 0x142420d82c5001e 0x34400384eb05aa 0x7ca0dfc321028e 0x13c4453804901ba))) (q (q (w 0x7ce162892105e6 0x80616282f3114d 0x24b401380031201 0x1f020f9c91103e6) (w 0x8041f7810703be 0x3c32181f3099a 0x2484748887c83bf 0x24420efc1df0a12)) (q (w 0x24b401381f389d6 0x13c448041df83be 0x51c19081df0403 0x6fc279800701a2) (w 0x9c35e819081a3 0x13ac48881e71202 0x1294621414789e2 0x39c278804901fe)))) (q (q (q (w 0x214c2758e111222 0x51c43e8ba70302 0x232a0c8c0d11166 0x51c43e81910f4a) (w 0x3af20a3c8b301a2 0x125c5178cc10172 0x3c7446982c50c1e 0x1fa454384d48323)) (q (w 0xf5405c8ace837f 0x12040c8820d009a 0x754469802b1e3a 0x190c41982c510a6) (w 0xae2c38c770d52 0x35f405c810b0f8d 0x1aa441982c5000e 0x1424015858718ee))) (q (q (w 0xae06888b3028e 0x2b3c3c98c1b1049 0x31dc21f86a91196 0xccc41985fb0b0e) (w 0xac5a080dd058a 0x34445981470a12 0x359406e8e208057 0xac16286430f82)) (q (w 0x51c2848c770d52 0x13cc06885871166 0x261c68686148057 0x12ec2d5875d0b5e) (w 0x196c45783df094a 0x13423e8aa4809b 0x3442c38945094a 0xac4578007116a))))) (q (q (q (q (w 0x2e62528aa4809b 0x13fa085c4a51289 0x2a943ae847f130e 0x22a45d7810b0976) (w 0x158c32d804d0d52 0xf7c01580d10bf6 0x13c400388b5115e 0x5c435c88a8809b)) (q (w 0x21c406885870c86 0x13c4333404d809a 0x251402688c1099a 0xf7c0ca80f6809b) (w 0x42e6c780d081ef 0x275c12c87510ce5 0x28ec4c387df12b6 0x16ac58385bf0eba))) (q (q (w 0x196c05c84a508fe 0x13c40248cbb0173 0x1c2b188cd11b2 0x1a6c026802b0bf6) (w 0x1e068810b0d52 0x19ea015c8850055 0x136068810b0d36 0x1c026865b0055)) (q (w 0x12a40328662800f 0x1ffc0b38499164a 0x52a015c48b05e2 0x1362c585430332) (w 0x346079840109a9 0x13c4279886d1201 0x105c1f185648217 0x258c0fd84cf0a96)))) (q (q (q (w 0x14f42eb8a4d19ae 0x259c4c38a8f1206 0x1e0c6d780c112ca 0x179c2f287810efe) (w 0x1ffc71885270bba 0xdc4245890705e2 0x240433c8167000e 0x243c41984f316de)) (q (w 0x42e2c5810b09e2 0x66420a88370821 0x162c32185431b5e 0x13043eb890e828f) (w 0x52e46384f31202 0x190c363804d1309 0x13cc48084c1121e 0x1d5c392870082e3))) (q (q (w 0x304481853d0296 0x272c4eb85dd1b5e 0x1f543ed87df130e 0x5c428482b91cbe) (w 0x1ffc2b188ff0cb6 0x243c483800705e2 0x231c27989010982 0x13c4275858b0216)) (q (w 0x42e75480068183 0x1eec56d414b8182 0x5c652783df0b62 0x208c0b681471226) (w 0x1474003848b159a 0x17ec25c84c11176 0x12e426088bb0296 0x1ae448d41478182)))))) (q (q (q (q (q (w 0x1c32181471d52 0x30425c84c11176 0x13cc48841478b16 0x24a435485348323) (w 0x14e47b541df89e6 0x204a16ac1df0182 0x109c412815d082a 0x6642088a370e26)) (q (w 0x17ec27982d50a86 0x22ec003864303be 0x64406084b90982 0x3020a3c58b028e) (w 0x24444658925049a 0xc920c8c4f3028e 0x12e400385090572 0x20c448941998cda))) (q (q (w 0x19b425c891b009a 0x69c4c68e02809b 0xaac0eb820f0b3a 0x208c2c580750706) (w 0x20140b48da883bf 0x196c1b8879703be 0x52c4648199009a 0x6440a380c1000e)) (q (w 0x4442be85b6809b 0x10c4e281f08223 0x1e042d985e500c6 0x2ccc5988b2f164a) (w 0x5a41ef848b1b8a 0x44448989170516 0x10c0344063804e 0x2c9451c84a90036)))) (q (q (q (w 0x18c0b384991666 0x79c088891307be 0x6e013891b0916 0xae40698a691a91) (w 0x23241b8801b0a12 0x22ec01388330a6a 0x1c17887ff009a 0x51c06084b90b16)) (q (w 0xd244f6401b8322 0x6e275801a8087 0x2082026c1b51201 0x2442031c0270006) (w 0x13c448084eb0216 0x7cc013820080d3 0x446278804c8183 0x1a603480c10301))) (q (q (w 0x1a2060c287073d 0x1cf4064406989e6 0x1ffc39586d5037a 0x3260ca82b905e2) (w 0x231c0138ea905fd 0x1c27584f11192 0x17fc3a241478036 0x122c292414b96b2)) (q (w 0x56c6d4418182aa 0x19843af419186fa 0x18c35d816d090a 0x3442eb8cd70dd6) (w 0x119c54787bd0106 0x1e0c3c28967130e 0xbc43ff85970efe 0x36c4034801b000e))))) (w 0x1998d3e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1139536064345866327),(3,16711999542),(4,127008962437301),(5,119860593524869),(7,1966243),(8,119860593524871),(9,8707894651364618567821),(10,119860593524883),(11,761166616981053492),(13,16711999657),(14,115759259391557362994831426),(18,12101573072439082024965),(19,16979255381),(20,4888650045273899197649841059971253),(21,2292174759029923254987360408363049),(23,60479649595424),(24,37222724788103240020365959704943403144),(26,14228693133),(30,1008923427472842921),(33,8389140535),(34,869294245831614633),(36,136903426236500),(38,1139533865390080096),(43,609136625549358428175966994583),(46,609136323133350497794323972231),(49,9335079414381654237214),(52,16711999584),(61,1878056573507608581),(63,477902588124312915239213531269),(65,1720563079982800927),(67,105015575683230),(68,4612194981816908308545),(70,940872212958207061988169187374),(71,15089787958356128948230),(75,512564606734553706001419346056),(77,72543814110944278380421255),(78,124807321936022),(80,421967749017621098016838501415330152333316),(86,62871669760841434258464913),(91,15089945617330784911409),(92,37783064393052366488395861),(93,27918082128),(94,1139528367697362984),(95,9335092958717990576297),(96,563012080190808105),(97,4169459592354249048095),(100,130870131137938629398536233),(104,188022327271431),(109,959366236768223379),(123,454910295165706260),(132,71335183677961896652873934),(133,1121523309197582421),(134,968380035039117471),(136,1139547609956532320),(138,136896781803604),(146,74355948493304299130757207),(149,1008906931979157534),(152,9445872482560169599145),(154,9150657044827889516646),(155,1441187619047604245),(158,3579028655863773691916),(162,31133566489221897969254408),(163,136904701378624),(165,30528955996463040787939345),(166,7637807818416556556438),(167,20737564769),(174,74357793388417197140459718),(184,68727060865109),(188,9335137989766461898914),(189,7121289985950399873183),(190,1031430430090666036),(191,4990064567963310287404147288637574),(192,193524851941473),(193,824251651279978631),(195,9445872482559699771552),(196,14295670947),(197,732933046702085116059212627976),(200,67076719304735),(203,138546787311701),(204,42041886258675909245390873729656610857),(205,13134568224772871004165),(207,9335137995816192155860),(214,103366241132677),(219,1026915284316102788),(220,1026919682631049348),(222,15975128093302922223652),(223,210562315763734),(224,2150098843603716459575852614696964),(228,17614340000011127101951973209923690502),(229,250084442072927238925756735520),(240,75263528346768457698779222),(241,1035923583082487942),(242,1035927981531652230),(244,563012082741321769),(245,9150625509183995781183),(247,13023617511363596025864),(251,1139536062601142440),(253,279807395833728110513388732462),(255,74356059200793093166407842),(256,136904230830164),(257,869298644078829600),(264,1769972931565568044),(266,1335399),(268,4612194981814492127285),(269,69822587372734632858738833),(271,614075992150516293606721724497),(272,563012082607071317),(273,12654930343813439741990),(274,102266259734690),(276,14905446628856040955950),(278,9187564022331767816328),(280,8560320698774942154901),(281,13577312588992682000429),(282,9445818460808271995045),(291,15034130528),(295,64986884071757018981220502),(296,3800421122591674408982),(297,19647332149671341664116744),(298,227053312335910),(300,25636610095),(301,436895898468384788),(304,5030607092461034819025519951233160),(305,1035932929870848134),(307,8892294519963281334358),(311,9445602259984048185489),(313,8449478085502700003490),(314,14610298719827592028177),(316,9335174003719268466836),(317,3800484175735572308009),(318,55531041890345),(319,9076883578784258318534),(321,9335047913926496157736),(326,277330607695589446404865884176),(328,31133049957879183223218214),(337,72846303896841556046643359),(338,1085469776657268881),(343,25703489601),(344,40878629240496202076125575974898639007),(345,1080966726785761424),(346,139101174259764),(351,508963387104223273),(353,262462330902642123870004674578),(360,837769598330101906),(363,5838921759),(369,1008893737839919200),(370,31133049957874784706830358),(377,127005875388551),(384,13208332683068834242601),(388,104465886920854),(392,1589797059492626440),(396,1116972981668618372),(397,3023159),(399,124826092160020613624643610),(402,9298122900030184144946),(403,23623114829),(404,869287647486574727),(405,139104865665236),(406,1108009767241474203),(408,1333091880732508167),(410,3726535069304258691113),(419,28790628449),(423,4612235513113841344553),(425,9334921798841399500947),(431,115465624150921100168511526),(435,122113314174702019078856736),(436,68725986975809),(438,12545173125540996358164),(439,76473634906643487004221587),(441,1441187618040913952),(448,1032566818524301420236925861919),(453,860288145685758111),(454,135252212474006),(455,591805161882311353947127013526),(456,23623114769),(459,15237866389428671144023),(460,1040437629077045423),(461,9445818439365110792337),(462,1445708812538994720),(464,68725986730016),(468,869299743725363377),(471,117110606307506),(474,86871083065377),(475,71335183677961894102401192),(480,1603336998251470853),(483,1121523316177870989),(484,1837678659788922942),(486,1121502422369714335),(487,554661822695220587937372749966),(488,860288146155643045),(489,614090803816416130059610931383),(498,1884323),(499,564565339024538494616060895249),(500,99143871148965503038455812),(501,9335133490563202809943),(502,56631627538517),(505,563017030140657681),(506,116561924366468),(507,6896328784407565466380986795327494),(514,53330676457503),(515,2064508),(516,12027736550504854511622),(517,136353737252998),(518,68725986828343),(519,954849988260298807),(520,623994323909329235074583462020),(521,117661570228358),(522,40878629240496202076125575974898368671),(524,115763834747106866422882312),(526,14094789720068594458692),(527,87421107708039),(529,77378373745322214225092640),(530,15053020595190753755202),(532,1031448572636569773),(534,562997786338320406),(537,515044718053547153251739172996),(538,563009333962252373),(539,68725986730001),(540,1031444175731146949),(544,59152937974807478921969944492704645156),(547,15385070990219155111948),(550,72544109497576526230200526),(551,12617949331),(554,123160269340877),(555,7748160275083671605451472985579564),(556,563003283426500625),(557,869299194305052831),(559,71637415128336662732808358),(560,108211847827261846859669536),(562,2068969201561778894193766430818310),(563,227056735150159),(564,7584145495),(566,9335174003719872618656),(568,477902587829124466117000102020),(572,1080964526017396868),(578,8032745361071041046989189721571369),(579,3726679198787797549088),(585,1139547059999383758),(587,105016045478050),(590,75264524470953387964514464),(591,1080995317242536140),(592,61147003104702565368812895754579968066),(599,131951194325124),(601,720663361486987399),(606,391859901523591188),(609,9187302803108221173919),(611,72846082535908821832040607),(623,1116992773749923925),(624,571986635831251618216702820497),(630,1153027619224346784),(636,454911396825137160),(638,954842291477225481),(641,125906363785349),(642,881516675298209404272649617412),(644,1474612),(645,16644841556),(648,262466865186185465618499887131),(649,15238051037014466945046),(661,945889562248446120852344987710),(662,945889561731937210366043676694),(664,34156213124694392430731296),(665,9445602263833949544608),(668,563012082606989397),(669,1603340847884836949),(672,99515802632276),(674,797205857883840565),(676,68726859554903),(680,68725986828350),(683,32039670540121858879045636),(691,124825723405297968404938756),(694,117661570228367),(695,8449455562004655816817),(696,563012082607071312),(697,100615448461398),(700,1071984270166769830),(702,125906229469331),(715,23623245921),(716,9335034403677772824780),(717,74962256316237808712089764),(718,963869836059918422),(719,37480832969673354212917292),(721,391848905400557590),(722,869295345141883030),(723,37480722248663321169739820),(724,4612235513112969232444),(726,4612194981815968522281),(731,963863238788849750),(732,3984960646211910934569),(733,1788117074393161732),(734,2535576056092209226105308012036140),(736,33854018585804027250196524),(737,1992383480595044417540),(738,122113314174702018944639008),(739,77380144830929270763659426),(743,188022595969046),(747,188022327271443),(749,33551491928950896100589612),(758,13503521126143398363182),(761,15101231188),(763,131957436039342),(764,131407076245678),(766,51509734935509093791522631834990166022),(767,229254953082916),(768,106115154362527),(770,9076622342513382047892),(782,1107986125795016852),(790,1139547611433148585),(791,1788117074393088004),(796,74355690211860725858812054),(807,1085497268072390820),(808,671089676496912416),(809,1116979574845399063),(814,4612068857384620294164),(815,25502392379),(818,67102725648525156399890567),(819,1139528367697477686),(820,7464738912279247243005853398540305),(821,138555311210682),(826,11806353092076122742801),(827,119687567306487366479626277),(828,16710811732),(829,16913473660),(830,2072801),(834,1396146124611772457),(836,9335137974922786513058),(838,9335137974922383736977),(839,1387155418501275701),(840,7674566198024459092103),(846,3579060207452061687830),(848,4169401045560368373792),(850,16644743264),(858,136900472733736),(859,9445602263832808669343),(861,1787965337157812228),(862,8389304373),(863,1823994134176776196),(864,3318039),(865,1842008532686258180),(866,7748447747163028619411),(867,1121531563320287401),(868,1139536064413335652),(869,21542969404),(870,47834460635156),(871,463918594066292758),(872,193520556679200),(873,1860048775423909950),(874,3547445),(875,1085494519158989007),(876,1121531563320582337),(877,1121528813735911607),(878,3514641),(879,3547409),(880,3800421137435886804999),(881,1153060608666992819),(882,3416349),(883,3547421),(884,990909030104334517),(885,12101573074643205824517),(886,3456759802112509794809503356636015011421011972),(887,1744982),(888,9334921801041160978591),(889,1477288987256496145),(890,3252519),(891,252559716987521837668862312452),(892,756683909819277361),(895,594278926303732231058777817224),(898,3547433),(899,74356059173768746019111074),(900,14942340130748496445506),(901,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,1139547611097506004),(905,7121168344774290874423),(907,1441187617906696224),(908,11363464594523139940357),(911,108209781791927237838544937),(914,23623114831),(916,75264524470952287177801887),(917,3547447),(918,12544263398417475207174),(919,136350784438409),(925,3547457),(929,968374537346662550),(931,4169428079251954999304),(932,3481929),(933,1481740908830965798),(934,103366241058949),(935,1932111316458815514),(937,1724947383672676439),(938,1878068121400131634),(940,2150190453584585897409895756611588),(944,671105069659865153),(946,4612140928724499865641),(948,8523265057398753345686),(952,633901773748872709502720655520),(954,74356059173766546995822742),(955,633898146418011539554679668896),(956,954843394345042004),(957,864771401797632064),(958,860269448954290208),(963,77681785800844994575253646),(964,70126147015728496335175842),(966,963850593599782998),(967,9335137994714264248482),(970,3449189),(971,67076719386655),(974,74357424264358147099336872),(976,3449191),(977,3481959),(978,1121528811319910569),(980,14094321365500436414529),(981,1035908187637710950),(983,563017030140821564),(985,11363649245956488470569),(986,1121500773102117011),(990,3481969),(991,32039855016569794759639046),(992,9076662876011016405140),(994,210023566729366),(995,1008886589873487968),(996,508963389251764256),(997,194071386447910),(998,7084410011351044702356),(1000,864791743903596608),(1004,4501501006573151379494),(1009,4612194981816908169281),(1010,8412530547011919970441),(1016,77380587593311189430714528),(1017,11474338740137988890665),(1018,136354073264332),(1021,500950148459655933253255014664145278935057),(1022,136905372786881),(1023,1491011),(1024,8892371081156141301896),(1028,9113736533434378395812),(1029,11363649245956354228265),(1034,711649014467035166),(1036,9076829513045654282326),(1037,9445818439365110866080),(1039,118207634505758),(1045,869298643609600052),(1049,139104932995303),(1052,103912238227488),(1053,50780788057539330024980612),(1054,9335137974922383736991),(1055,89466414285207456702578724),(1056,8191322758108935544991),(1058,108210298300759652438523911),(1059,136351724003460),(1060,14647106643980540108804),(1062,436896998315261972),(1064,41875671934268693385341596796362080424),(1066,4990047236500344315688310736748681),(1067,4058720589364112654367),(1068,841831266569075158925791346694),(1070,118209782268051),(1071,11806353092075787198481),(1072,1032474032619023721260256477190),(1074,4990047236500344315688310736748678),(1075,194069507047477),(1077,463924093772111934),(1078,8389402689),(1079,131957436039359),(1083,188023401308247),(1094,42705668583689965552067585973433802888),(1095,9335137986467927072854),(1096,14362001492),(1097,105011749855264),(1098,139101174472756),(1099,69218124476437017641869460),(1100,1085494519158710445),(1101,7785390790851347792020),(1102,117110270763172),(1103,4612122914325856165920),(1104,2150098845719447346883892655210500),(1105,9187564022332707479714),(1106,860256255217541207),(1109,1117020816129425449),(1117,138552828133500),(1121,1441205211435089980),(1122,436896996771758102),(1128,8560158547195238596744),(1133,74357793199239619410968708),(1134,104465886683271),(1136,141304224686144),(1138,1080969470598111296),(1139,15237506057472647290921),(1140,68725986828319),(1141,31133566489228495978668073),(1142,136355549855831),(1143,968374537145360519),(1144,824258248953725061),(1146,262470492037476332793191841836),(1148,136349240836228),(1156,14610330274165867102252),(1164,63472928973485437791858466698069131308),(1171,14295564328),(1176,25703620705),(1182,262474118076930293647676858374),(1189,6247244621162532862840330308976646),(1195,188023401275474),(1196,1107989974220185750),(1197,25636610110),(1198,210015109963807),(1199,188022327517206),(1202,3416421),(1203,3383639),(1205,3383607),(1206,3416445),(1207,209463475306528),(1209,563017030879158304),(1210,4612235513113774497824),(1211,1071984270166614182),(1213,194067963502614),(1214,188570405363734),(1215,188022327238678),(1217,186922815889428),(1219,3383679),(1221,8389115964),(1222,83021986971678),(1224,3121521),(1225,119859049816219),(1229,12581143367518601535526),(1231,1139547611097506012),(1232,869299742987010207),(1233,42540427911505465924779328036943560866),(1236,463926292795531286),(1238,2271904730338006202848682145497134),(1239,106113677393950),(1241,3137889),(1242,14905446628855839596585),(1243,549474892828344352),(1247,226505905537056),(1248,463926292795146262),(1250,3416405),(1253,3514721),(1254,2892097),(1255,176478126473248),(1256,29319402897474615681351712),(1259,25636610158),(1260,10957829906074121445417),(1261,3449173),(1263,1720563081526566934),(1268,1612356293946564646),(1269,210014908719159),(1272,495431697299800096),(1274,2398346975799809458208),(1276,135802303979668),(1277,869296994543542434),(1281,136349441753140),(1282,9445872508951536042172),(1283,1080945831702069300),(1285,9076622340864785694855),(1286,117110606307475),(1289,104465886945415),(1290,19647258416744840498020384),(1293,3579028674008131698720),(1294,4612122911575399202847),(1295,210014305050686),(1296,105015844151461),(1297,3416373),(1299,2793781),(1306,77380587377132908953485472),(1308,3579051200253008281620),(1309,3514709),(1310,1391659019605147668),(1311,954851638131720256),(1315,1040432131183337631),(1316,3383655),(1317,2941285),(1318,25636331582),(1319,563012082606973010),(1321,227056735281190),(1322,508967236401610800),(1323,8560158544446727987336),(1325,1720563079982858262),(1326,227054990114838),(1330,1441205211435073591),(1331,2398346975800010735636),(1332,9482747967847440818229),(1333,186923755413524),(1334,25502392380),(1338,1855518784765788192),(1339,869298093920936096),(1340,1860043276791767081),(1343,554661822473859659052858130574),(1344,227062506512466),(1347,3449175),(1349,4612077876679644028959),(1351,3449161),(1352,53331683213320),(1353,194069171585032),(1354,436893149017931784),(1360,1139514621721690274),(1361,3449129),(1362,454916894383292496),(1364,210564866326588),(1365,194072191909948),(1368,1387141674270367780),(1369,100617461989524),(1370,633901471333153050184327233708),(1371,193520556703775),(1375,1441205211435089968),(1380,193520556703809),(1381,25703489616),(1382,563003285104418847),(1383,9298023809293577765012),(1384,3514711),(1385,5132024103121443089840328007811204),(1386,10920927384338698674214),(1388,4612122915425703477313),(1390,1396151622304178214),(1391,186922681647157),(1393,1153027619761283231),(1394,436884902144081952),(1395,436896998114246688),(1396,1139547611097202752),(1397,436895898602479647),(1398,1603336999258464292),(1400,23623114783),(1402,563017030140657696),(1406,3514697),(1410,193521630584849),(1412,74962255816279419825856594),(1415,14021056788617746677780),(1416,72845455265533977341075592),(1417,138551351550127),(1420,103366375415972),(1424,1040433780048076967),(1425,1477242806694625288),(1427,68725986730015),(1430,1878069769795043388),(1431,4169459609949052469280),(1432,4169450602749797728288),(1436,1878104410854039637),(1437,77380144848956864553672879),(1438,11806353092076256960529),(1439,1531393203801432117),(1441,99517749108884),(1444,229253879201812),(1445,9335097462319832473764),(1448,27918082080),(1449,3481897),(1450,402911936794586905668454704529741002719236),(1451,562985691576197152),(1452,1477234008655208465),(1456,17614319690372888063741565640026431525),(1457,27918082113),(1458,508963389251969106),(1460,27649777761),(1461,8560320698775009263749),(1462,68723503718431),(1463,136905304703060),(1464,10920927384338228887560),(1467,208915598884929),(1468,3579060207452397240342),(1470,436899197473046560),(1473,23019266145),(1474,292766964819214368),(1475,9445872482559229968543),(1477,3800484190580992409622),(1479,1121500773102272671),(1480,7047444454062500708488),(1481,103366241173637),(1483,563017029469773877),(1485,77378373754332164943773841),(1487,1153060604975915181),(1489,463918594737496105),(1490,210014909112423),(1492,4612194981814827728934),(1494,1121523316177813670),(1497,1477237308465479748),(1498,1878069771674361892),(1504,6494006103054195196039),(1507,9150431837907345137798),(1513,67103426665348848495616135),(1518,77380144655277888233537695),(1522,3481957),(1523,262463237744553761983627837444),(1527,103366240837765),(1528,9445872513900143747260),(1529,1080990368634101844),(1530,9482747946962290770056),(1531,9076843046387410083975),(1533,4612235519711582486576),(1536,124807187701924),(1538,124806717800596),(1553,1107986125795221654),(1555,1612349146651205670),(1556,1040435979809603759),(1558,963870386419851397),(1560,1080943079768596521),(1562,562997787881906196),(1563,15975173135897138167840),(1566,1612345298226176038),(1572,9076667379610442653865),(1573,77379554359460933129224351),(1574,1121500773102297223),(1576,1139516821281816738),(1577,138551150149807),(1581,136354877595719),(1583,68725315903541),(1585,210015110045727),(1588,1130533264211607716),(1590,8486322015906839584791),(1592,7896021713497137275014),(1593,125355601207437),(1594,1121500773102297238),(1598,15385431333716292706372),(1602,1612345298024448007),(1606,869296994543485073),(1608,11806425149670160670752),(1610,495449289687171103),(1611,1116998822943662096),(1613,77379812613877415105822880),(1614,68725986803744),(1615,53332421361696),(1618,968380035039142047),(1619,9150553440594841485342),(1620,436895897260130324),(1622,13208332681418425950249),(1623,210014103330847),(1624,1117015317564457119),(1626,25636069407),(1627,495452590436761638),(1628,13134644792563942072388),(1630,67),(1631,571993285661066193087746924678),(1632,103366375415956),(1637,1860034478551121942),(1638,1139516820879220884),(1643,25636069431),(1650,1333088032240345093),(1652,968378385771700374),(1657,72845418376549429549342860),(1663,22885048417),(1665,1724914395572043808),(1666,1139540462862303419),(1674,68725986787360),(1676,186923084324932),(1679,1085473625552068770),(1680,436886549397905416),(1682,15385399777732575535172),(1683,77379074744117759553290256),(1684,609136625549358428175966994566),(1687,136350113390724),(1688,436895898602307604),(1690,851249057237835808),(1691,68726859505696),(1692,8412679160296561352741),(1694,23690453054),(1696,1603350193599430733),(1699,74357830281905344559308966),(1701,7674638256168252850309),(1704,193520556310545),(1705,23623114817),(1706,4612077878329515450423),(1708,66800826099900788803485832),(1709,76472859994752709356159124),(1712,9335137974922383736992),(1715,3800466176182147350536),(1717,436896998113935382),(1720,1603411766250586180),(1721,8389115957),(1723,13577312604388260708369),(1725,1612350795918622799),(1727,9335178527112722612397),(1728,9335178522162772713645),(1729,1992383480595245744132),(1730,990912328840544404),(1740,1153058410315260133),(1741,1121526065091354820),(1744,1139547611433148645),(1745,188023401275414),(1748,67076719362080),(1749,137995219353632),(1750,77380587570790436876828704),(1751,1121527164602982497),(1752,140754200355045),(1753,508963389520199718),(1754,4058747620859629322262),(1756,3800484189481279455252),(1757,58337681405932862709162129),(1758,549711270910478344306795102350),(1762,193520556580881),(1763,562996686692442132),(1778,1441205211435032629),(1782,1860055372158091314),(1787,8449599694789078581381),(1788,9445872513899807908013),(1790,2924853),(1791,1855516035382657044),(1793,761195758267564177),(1798,9335137996365948010660),(1803,1950094376470724646),(1807,1657386792662081584),(1809,11363757335096324431892),(1810,118209647952019),(1813,1135039063399170237),(1814,13577312605486631624745),(1816,495449290693918752),(1822,75564874335441879278280851),(1824,1540287703248683030),(1827,131957436039345),(1829,31133566489222998084861974),(1833,68726725287968),(1836,711647912471830561),(1839,25502392373),(1840,193520556302353),(1841,262470492037476332790507159556),(1849,27649646657),(1852,77380587570810235804811452),(1854,436895897260122132),(1855,1044931881915957381),(1856,118211661512887),(1857,9445800424966601416864),(1859,8707908163811694452869),(1862,9335097462319832539309),(1867,13134545706773861802025),(1872,118210252169382),(1874,1108003718115508390),(1876,68725315903543),(1877,11437445230550093045801),(1879,1657386792192319536),(1883,210015110439015),(1885,227056064061502),(1887,463926292795531305),(1890,968361891486400648),(1891,11363487112520941248532),(1892,176478529183806),(1898,227056064061478),(1902,59847953106111429574983815),(1903,25636085819),(1907,13208364209364596613161),(1908,1085497268072390852),(1910,72846082535909922618753184),(1911,89467521238471766490513416),(1915,13577312601638340927529),(1916,229254953082962),(1917,1085493419445690537),(1918,8486322024707429556361),(1921,8560320671284534255752),(1924,136350045839393),(1926,1031427681043259561),(1927,25691666153878105062809606),(1928,6715263423305535332406),(1932,869299743725289634),(1935,382851052665757749),(1938,633893309312749000191349375135),(1943,1040432131384664214),(1946,1035927981732978822),(1958,100616253898804),(1963,1116979577395879989),(1964,436895898602700820),(1969,8486367020566025248832),(1970,1153058410315161769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1424064878b0a3d 0x2dbc481848b0332 0x21e434f88331b62 0x13c433c890f120e) (w 0x51c034801b000e 0x122c59c80ba8333 0x246c13e850906b2 0x20cc05e8db11226)) (q (w 0x12e445d869f004e 0x13ac034801b0332 0xac44114199828e 0x160c6d78851159a) (w 0x122c11089130a86 0xbc432187fd1236 0x6c336851d000e 0x1a427884eb11fe))) (q (q (w 0x1c7548b6e836b 0x240a0efc7fd036a 0x13c40da810b0ae2 0x51c0cc81df0916) (w 0x2ac27e410b80d2 0x2dbc20c8e47089a 0x11cc02a83c710f2 0x21442088ea913ae)) (q (w 0x17740bf800517ee 0x150c2c18daf0db2 0xbc432181b50216 0x1a428e801b000e) (w 0x664336814709d6 0x1034034410b89e2 0x1a420a3c0070216 0xba4284417f82d6)))) (q (q (q (w 0x2eb41c788268333 0xbe417d81bb01ce 0x1cac4c386930c4a 0x14c43e187b702aa) (w 0xdc41ca82f11c3e 0x1a41438c9508e6 0x6d62ee80070216 0x77e1c7815513e1)) (q (w 0x5540b586f913e1 0x42c1b88395071e 0xbc42a180570bba 0x160c2398643000e) (w 0x215a0f8c01b10fe 0x122c0f8881702c2 0x42c003801b036a 0x2d2a0b0c5dd00d2))) (q (q (w 0x30c40558433047e 0x77c41641b584e2 0x13c00281b5192a 0x160c5d680571a52) (w 0x254c44389350a86 0x11ec239846f02c2 0xbc432185dd0bde 0xdc40a3801b072a)) (q (w 0x109c034810b000e 0x13ac27886c882c3 0x36bc0f8c93903bf 0x586034814702c2) (w 0x200a0f8c14703e1 0x208439d817f10be 0x366c16b87ef0892 0x23fc05e85d30d2e))))) (q (q (q (q (w 0x42c1b881471176 0x21940348daf0bba 0x58400d85430b06 0xf1c321800705e2) (w 0x13ac432801109e2 0x6c00382f10c86 0x7c42c1854302c2 0x14c40558e5882ff)) (q (w 0x246c10e826d17a6 0x17dc4378e4702ba 0xf1c6cd84491066 0x166405e85d3004e) (w 0x146c43288551176 0x6c28e82f10c86 0x42c0038371028e 0x17742c1854302c2))) (q (q (w 0x12e403481f11b5e 0x39620b0c4eb02fe 0x6d44f88155082a 0x391c24f80550866) (w 0x366c74685c902ba 0x22ec05e83f515a6 0x219442a800509e2 0x6c28e82f10c86)) (q (w 0x42c0038371028e 0x150c0b0842b0862 0x7c46d785dd0b06 0x2d8202ac4eb00d2) (w 0x1884304854d0912 0x29344f58cd703f6 0x17944c389650f7a 0x1ccc39b85a10bce)))) (q (q (q (w 0x1ffc1d289f10e62 0x59c1b8828705e2 0x58607b88fe82bb 0xf7c05e89170055) (w 0xac419891a8057 0x13c445d80550cf2 0x1c00d814709d6 0xfaa015c0690216)) (q (w 0x1a4015883302ba 0x1542a380070216 0x13ac27888bb017a 0x222a003c01b028e) (w 0x232200dc8730692 0x8e4042402b8692 0x38c202ac0af0152 0x123440640698bca))) (q (q (w 0x247c20688c88153 0x51e4e2872c8217 0x3a1a0aec4911439 0xa946a5417f8476) (w 0xedc11a855a836b 0x1c6cc858d0c62 0x7ce275887a83e3 0x5540b2839b0fed)) (q (w 0x16fc19e85da843b 0x25cc57a897516fa 0x744ad8365043a 0x21d443d83ff0a92) (w 0x220432d86a91106 0x3aa443d401d800e 0x1b6c6cc88710c8a 0x13ac00e421d8d52)))))) (q (q (q (q (q (w 0x13c443c821d10fe 0xc0f9401d90fa 0x2f210ec5471116 0x876445821d09d6) (w 0x185c23782830e21 0x267c2e4878f0c3e 0x222c10e887f0b1a 0x7600e86a9106a)) (q (w 0x7210ec5db0d31 0x11a40f9401d89e6 0x8d65658eb683e7 0x221c00381f31101) (w 0x2e4c284401d803a 0xf0c34483be83e7 0x8fe093831e8473 0x93600e816710e5))) (q (q (w 0x222c00e801b1a29 0x31d4284401b849a 0x9361648508803b 0x2c3a13ecebb14e9) (w 0x502141c7670fc2 0x1422145c2830dce 0xb4c16841a18342 0xb2617385088563)) (q (w 0x1422168c2eb0a11 0xd4428442d592b2 0xba61ab850885cf 0x1422070c0e10a11) (w 0xbbc28442eb85da 0x39616980e485db 0x142206bc0d70a11 0x38c28440dd81ba)))) (q (q (q (w 0x69e0d3850881c7 0xd8a162c2c50a11 0xb1c28442ef85a6 0xbfe1aa8508858f) (w 0x14220d4c1a90a11 0x6cc28441af835e 0x6e616981b88367 0x142218fc35d0a11)) (q (w 0x2c64284432194ae 0xd463028508867b 0x14221aacab30a11 0x2e7c284435797de) (w 0xd765a1850886b3 0x14221b1cacf0a11 0x1f0428443839542 0xe6e5e38508871f))) (q (q (w 0x14221cfcb9b0a11 0x301428443b79802 0xf561698c52878f 0x14221f1cca70a11) (w 0x31c428443eb98fa 0xfc63f2850887df 0x14221facce90a11 0x33042844415999a)) (q (w 0x10666528508882f 0x142220dcd270a11 0x3134284426f84de 0xea61d48508885f) (w 0x1422219ce250a11 0x1504284427984f2 0x10fe3628508887b 0x142206dc0db0a11))))) (q (q (q (q (w 0x27e428444498afa 0xf601e8508889b 0x1422235cc230a11 0x1874284446f8a06) (w 0x7fe0ff850888e7 0x1422240cf2f0a11 0x3c3428444898f9a 0x127e6ad85088933)) (q (w 0x142225bceed0a11 0x2fc28444bb9012 0x7de0fb8508817f 0x14221d7c3af0a11) (w 0xb4c22f4045808a 0x7ae0f5850888bf 0x1422130c2610a11 0x131c284424f849e))) (q (q (w 0x6260c485088983 0x1422263c6e90a11 0x9cc28444d3941a 0xc96169832484e7) (w 0x142226bc56f0a11 0xa428440098012 0x13763a185088053 0x1422271c7890a11)) (q (w 0x23c428444e78e9a 0x13fe40c850889fb 0x1422281c89d0a11 0x127428445158fe2) (w 0x146e4478508893b 0x1422292c59d0a11 0x99c28441e183c2 0x14c6446850884cf)))) (q (q (q (w 0x142229ac89b0a11 0x11b42844541912e 0x6b60d6850888db 0x1422227c44f0a11) (w 0x80c28445599146 0x159644c85088407 0x14222b4cb390a11 0xb4c0f845099a4a)) (q (w 0x2434003890483e3 0x15be26f891c85a7 0x24722b8c3770bf9 0x9c48a457589e6) (w 0x2b4415457785a6 0x5b4679883a815b 0x2141b087f5052e 0x10fc191812f044a))) (q (q (w 0x21647c88691a5e 0xcc60e083310d7d 0x13ee27d844b0fe9 0xb522bec96f1cbd) (w 0x32441d2834106ca 0x14b426a43a5850e 0x14b64c389671996 0x292417c86291959)) (q (w 0x177422f86168b07 0x270222fcdb50376 0x9c0cb458781e2 0x162e31a82d0832f) (w 0x222ccc0c705a1 0x2d9449b894115d6 0x65c25289510442 0x65c59380088b3b))))))) (q (q (q (q (q (q (w 0x17ec05c45ab9282 0x16742d58937032e 0x105c0ad82028173 0x260c06380d30b3b) (w 0x2e44ab876b138a 0x317c0cb40b9894a 0x12dc00488ec8b57 0x24ac0bb88690b56)) (q (w 0x293c4a845b38172 0x21a40cb84a5096e 0x316a2e9c93702ee 0x34c44484bd0eee) (w 0x5dc43486ad0eca 0x2c24252819707be 0x16cc49b85d30cb6 0x2e44958197094a))) (q (q (w 0x9cc27f40b9917e 0x24743268869097b 0x93a2d9c8bf0172 0x7fc16288ef0736) (w 0x24aa127c64d10d2 0x1e04578839b89d2 0x16cc49b83df07d6 0x21a4326846b1056)) (q (w 0x22fc05c891d020e 0xd940698e7c8b67 0xb34274892b061a 0x174e083864d11f2) (w 0x9d41bc8339047d 0xf8404586bb0146 0x1cb431586230952 0x1b7c4e28adf098a)))) (q (q (q (w 0x14843c587810efe 0x22e03380d3091a 0x55401f88f71112 0x5dc4958175101e) (w 0x9043438954847f 0xecc1d58207164e 0x284c31d87750c72 0x23bc2d281d30e5e)) (q (w 0x21a40bb892b047e 0x3408381430c9a 0x1ac045880e847f 0x3940c181211112) (w 0x3447b84b902b6 0x8fc274892b007e 0x26fa072c1070ba6 0x35844a8848b14a6))) (q (q (w 0x250453b81bb07aa 0x3c643b487750612 0x25520c1c15b10d2 0x246211fc35b164e) (w 0xde41bf83d9130e 0x32a412d877f094e 0x254424585271a62 0x89c59389551ac2)) (q (w 0x24ac069815b0306 0x193443488f709d2 0xecc04e4183820e 0x175463486870abe) (w 0x29ac1eb89370362 0x25543c089c5098a 0x34c0aa8b270a42 0x24ac0ba880f091a))))) (q (q (q (q (w 0x5dc495823f02ee 0x14842018a928363 0x169444480670116 0x6c43b487751282) (w 0x5d4495880f091a 0x3940c1815502ee 0x193443488f7020e 0x288c4e2836c8117)) (q (w 0x22fc045891c81cb 0x822045c9490172 0x8e205cc20f1dfa 0x1af433c41838d46) (w 0x5d41dd41b1923a 0x13bc488423f852a 0x8e43788bdc8483 0x1e8c4f442758d46))) (q (q (w 0x2b742ef87270fb2 0x1b2c1d1436d86e2 0x15d4085891086f3 0x16c421a410b8cda) (w 0x3d94489867906ff 0x29aa1d5c007122a 0xae406982db144e 0x12e438889130682)) (q (w 0x31c2c543b3923a 0x27142ff84c5031a 0xecc0b385230f02 0x18b4388891307be) (w 0x12e448e85751222 0x10d61b887c88767 0x2474003891502ce 0x15d448883b31236)))) (q (q (q (w 0x19e4085891f1192 0x35ec250410b923a 0x4fc56f84f70c4e 0x1b9c4e28a490f7a) (w 0x1dfc3c283df07b2 0x227c51c878b0f02 0x245446f848b0a52 0x34c1a08167000e)) (q (w 0x83c0c6865c8767 0x18b42c982ab123e 0xd0406983b31236 0x23242ba891100ea) (w 0x19e408588b10c8e 0x227c48f44a1923a 0x12341d9891b0c5a 0x19e4250880502d2))) (q (q (w 0x191c46485751222 0xece48e810b1162 0x37429285731415 0x15cc1c744a1858a) (w 0x191c1d984a109fa 0x42e48e810b1162 0x213c0ff84a1082d 0x9c40c083ba83ff)) (q (w 0x294c3bf87b71c3e 0x24440dd83070bbe 0x42c3d2891b0aea 0x60648e8007122a) (w 0x27ec46886550779 0x60403f830b0596 0x2474427857300e6 0x554718407f8216)))))) (q (q (q (q (q (w 0xb341b285b70242 0x2fd20c0c30f0612 0x16dc3c683bd0346 0x74c14d82cd0606) (w 0x16440d2855a8607 0x36cc65b89130a7a 0x16bc181830d06ca 0x6ec52987b70c06)) (q (w 0x16943ba85df0302 0x2444245884f00fe 0x42c3d2891b0aea 0x1fe48e8007122a) (w 0x48418682cd0b6d 0x247c1d583b9075a 0x246c42785a518a2 0x1fc48e810b0f4a))) (q (q (w 0xf5434f81308303 0x27ec10381a3044a 0x4c603982cb060a 0x314448f815b0af9) (w 0x3fc41181311892 0x122c03f81810ae6 0x244442787a51236 0x247408581ff0aea)) (q (w 0x1a7c08d8a3480ff 0x244c14d8f028263 0x195411085a50eea 0xeac33c811d0226) (w 0x213c03f8131123e 0x15d448887a51236 0x8b203fc10b123a 0x32e42a7891b031a)))) (q (q (q (w 0xf7c535876317ca 0x4c600389150a7e 0x246c0c0c48b0469 0x42c2ba89110db2) (w 0x7fe48e8007122a 0x2bb205ccc9b0171 0x47c5f280b9031a 0x34c26281310ec6)) (q (w 0x99c15486a90b26 0x19e41ef837f1236 0x2454489853f0216 0x7fc098c91d000e) (w 0x26cc65741ff80fe 0x208c110c5df0a3e 0x18b45c3891b0916 0x22c40ff891f0d3e))) (q (q (w 0x1c48a884f00fe 0x42c48e85751222 0x1fb44e58ab680ff 0x24540ffc48b143e) (w 0xdf42ba8911000e 0x42c34f8b871046 0x1fc32388b1109e 0x39fc0dc422d923a)) (q (w 0x1c4404381870172 0x13c411c82a90b26 0x2e1c116891b04ce 0x42c003884f0d3e) (w 0x6e648e807f0c8e 0x11f44d08acd1045 0x2e409885c7034a 0x1aa42c9881b078a))))) (q (q (q (q (w 0x2444003884f0552 0x191c458810b0aea 0x6e448f891d00fe 0x6e40c0891e8173) (w 0x2e448d85751222 0x2e648e8007122a 0x287413384911235 0x121a098c37d1ae6)) (q (w 0x47c1078913031a 0x164c388848d0cf2 0x8b448d84f10552 0x20144118131123e) (w 0x2e40aa817502da 0x42c03f86471162 0x1fe2ba8911123a 0x1fcc48985c903e1))) (q (q (w 0x1c48a851b1d56 0x247434f807f10f6 0x12441448a548173 0x1bbc388410b8bbe) (w 0x217c12a8730823f 0x42c48d80b91192 0x21ec0e185751222 0x2474003891500fe)) (q (w 0x148c1f587808217 0x23fc48983df0263 0x2e1419984f1023e 0x232415f84051236) (w 0xdf4085880502ea 0x247400389150386 0x24440aa807f10f6 0x1014464410b8aea)))) (q (q (q (w 0x2bf45ac880502ea 0xf7c2398e970f32 0x19e408d81171226 0x244400389151b42) (w 0x191c03f887b0aea 0x42e48e810b1162 0x1fc43d80c31191 0x247400389150bbe)) (q (w 0x12341448b2e8187 0x30c0ba88050303 0x2454085891b0bbe 0x15d4488891d000e) (w 0x247c0aa807f10f6 0x29409c83f68217 0x27144b6808d0806 0x178c2f08a950dbe))) (q (q (w 0x2cc4033878b0f02 0xa242488529165e 0x6e60d8810a811b 0x213c2ac88e91191) (w 0x6e408585751222 0x12f4489422d923a 0x8b448d81e90186 0x1fc43d884f0c8e)) (q (w 0x1c48a810b02aa 0x20120dcc1b9123a 0x272c0aa81751aa2 0x6e4458895d0fda) (w 0x7a62ba89110216 0x7a4464802b1709 0x42c0dc88b10386 0x21ec48e8007122a)))))))) (q (q (q (q (q (q (q (w 0xde2085c15500fe 0x5540d882d506ca 0x21ec0b58805050a 0x5b4464802b00fe) (w 0x208c07f891d0c8e 0x5545ab41b98216 0x23240dc88b10056 0x6e6085882302da)) (q (w 0x244448e83e70cf1 0x20140b688c90aea 0x21ec085882302d6 0x1ef477b41e980fe) (w 0xd0433a822d8e6e 0x1c48a816d1192 0x2014246807f10f6 0x2444085882302d6))) (q (q (w 0x7a408f891b0aea 0x8d648e81b9123e 0x21ec003822d1229 0xcf4458422d9236) (w 0x7e40c5818d0386 0x95c2d3418b90f6 0x2940518609088a 0x1c0c38286dd0f86)) (q (w 0x1c5c18b83330316 0x24541168b3d074e 0x246c43d8285000e 0x7e61b287c88317) (w 0x151c08f82350315 0x2474033848d03d2 0x1fc43d85751222 0x20140b688c902aa)))) (q (q (q (w 0x247c085882302d6 0x1c145aa410b8372 0x3340e5879b067e 0xcd41ef8e9701aa) (w 0x244c69c867902c2 0x237c48b8da109e2 0x1fc43d8007122a 0xe92066c91d0c8e)) (q (w 0x38b407f87c30e76 0x30c24585df1046 0x1c48a80cd1236 0xe5443d85751222) (w 0x33648e864700fe 0x118468c86d10e11 0x292451d89cb0b8a 0x1e6c3c887990e76))) (q (q (w 0x19e429f83df1d2e 0xa1c48d8da11226 0x244446f8917019a 0x191c03f887b0aea) (w 0x59c48e8007122a 0x19e2066c5751222 0x1c8c51189c5167e 0x33445881c315ba)) (q (w 0x21ec48e8007122a 0x6c448f40cd80fe 0x271453540cd819a 0x1ccc3158ef881ab) (w 0xdc40b388c313ea 0x6342cc41618386 0x27142ff8a6b0317 0x58445882c516a2))))) (q (q (q (q (w 0x21ec27888ff02ce 0x1fc4898007122a 0x33408f85751222 0xccc0984161923a) (w 0x15d4488816702c2 0x23fc08f891307be 0x33448d891f09e2 0x70c4fa411f923a)) (q (w 0x33415b82c51162 0x1c48a807f10f6 0x47c1ca802b123a 0x4c62ba891102ce) (w 0x586535818b15d9 0x1f6c4ed87950cf2 0x334489853f14da 0x62e48e8007122a))) (q (q (w 0x9c414280a71009 0xa2c0298079186e 0x47429286790506 0xd941b1830f018e) (w 0x62c23784ff0ae6 0x42c03f887b0c8e 0xac066866d123a 0x24440b3811f072a)) (q (w 0x22c2029c1310aea 0xac0b3805316ae 0x47c1ca85751222 0x208c0fc8b8e8057) (w 0x245416281670186 0xe542ba8911000e 0x14e015891d019a 0x247400384351229)))) (q (q (q (w 0x244402988b10056 0x15d448881670aea 0x97c15982248057 0x22540f083c506b2) (w 0x9e434f846d0a36 0x2324085807f109e 0x246a029c91d0056 0x1c48a88df011a)) (q (w 0x14c48f807f10f6 0x20140b280e111fe 0x24742ba891103c2 0x208a03cc02b1192) (w 0x22c403c872908b2 0x213c1df83c50752 0x247c08585751222 0x24740f0880500a6))) (q (q (w 0x60203cc02b1192 0x1e4354891b0bbe 0x24540f0880502ca 0x21ec2ba8911000e) (w 0x247401588c900fe 0x150404c8dbc80f3 0x208c4c6842b08aa 0x89432a81910822)) (q (w 0x244c26b81b3035e 0x245442784b906fe 0x113c2ba8911000e 0x18f420b88b105da) (w 0x246c03c8199058e 0x232448e865b0d52 0x14cc029891f0056 0x66417682c71122)))))) (q (q (q (q (q (w 0xac464810b00f2 0x236554895c80f3 0xe144118b6d1161 0xccc48f884f1342) (w 0x19cc4c886068187 0x2014248865b0bbe 0xf0c1cf891b04e2 0x1c48a80c3093a)) (q (w 0x247408585751222 0x20ac1998053123e 0x232403c82e9109e 0x261c75b40c38056) (w 0x247c32d86730faa 0x2474003891500a6 0xccc06186a91236 0xac464891d00f2))) (q (q (w 0x387c07287b880a7 0xf0c1df82710666 0x177c25c83250d3e 0x23240858007122a) (w 0xae42ba89110056 0x2474448805301a6 0xf141388eae80f3 0x1ef416d833314d2)) (q (w 0x3aac39187271446 0x244415c807906ca 0xac464810b0aea 0x21ec029889101a6) (w 0x2474003891500fe 0xe1c0ff882280f3 0x1fe003891506ca 0xa5424583b5165d)))) (q (q (q (w 0xf0c3b88ae304e2 0xac464810b0d3e 0x177c2ba89110c8e 0x30e48e8007122a) (w 0x247c1a68dc70649 0x1fc06984b90186 0x14c44880791162 0x15d4488802b1192)) (q (w 0xd9405c4079923a 0x247c6b082391162 0x1e448d86a90d7a 0x42c42780531122) (w 0x14e48e802b1192 0x4d203cc1730981 0xe0a03fc1bb0386 0x277a05cc6811676))) (q (q (w 0xb82061c967130e 0x1b94511813b003e 0x1afc66b870c803f 0x42e2458e30819b) (w 0x47e63183751a05 0x1ad2098c4eb1111 0xd4058401b8036 0x1ac0828120806b)) (q (w 0x2f400d8888826b 0x299a00dc9270262 0x35c434540bd8682 0x2472098c6590c42) (w 0x13bc195413b9b46 0x6060d382ec82e7 0xbc43ff83310e19 0x6c60b5809a8317))))) (q (q (q (q (w 0x65a0dcc0750005 0x261c1af41cb9d52 0x6a0f0c5df1492 0x19c12941e98932) (w 0x5f459084e283f3 0x7fe2c283210b0a 0x1a6c2ad86370d0d 0x143a116c5c90b1a)) (q (w 0x6a11ac4270862 0x22540cc4239841e 0x956275892a84a7 0x391a12bc63d0331) (w 0xedc103857f00ba 0x6a02ec1d71002 0x954029425f8352 0xb42133c05309d2))) (q (q (w 0x6b213cc0d7049a 0xec40a841ad85d2 0x2a2141c0910136 0x5b476240a98916) (w 0xa5678c83f48517 0x20b2159c6a30a29 0xa0a15fc8bd0322 0x934129428382ea)) (q (w 0x6cc273430381ae 0xb242aa868a860b 0x136c163832f065a 0xec4646814909b2) (w 0x41404d80910506 0xc0c44a8305095e 0xad615a81750566 0x11c2139c27307e9)))) (q (q (q (w 0x1ac04d83930126 0x108a049c175000a 0x75c2ca409b8406 0x5ec0d08321040e) (w 0x922183c06d001e 0x1754009c3b70026 0x3c0bd83070342 0x5c449b4249912a)) (q (w 0x147401e84eb121a 0x25420b8c05304ce 0x5c6029817109d6 0x5b435b84ed1055) (w 0x7fc1308191105e 0x93c397865b117e 0x11240d484eb0d5e 0x3c28e866d02e2))) (q (q (w 0x20ba0b8c05304ce 0x27ec25782490442 0x2fc0be83051282 0xf41818895001e) (w 0x2fe4a8848b0a3a 0x2fc49b85690175 0x2544127848b117e 0x101c44a84eb121a)) (q (w 0x99c28e803d02e2 0x191436340bb80a6 0xf7c28487e6817f 0x16ca0b8c5b312ba) (w 0x197c2de417d8322 0x25046138a4d0a76 0x29244c38be50fbe 0x28ec02d805d0376))))))) (q (q (q (q (q (q (w 0x23e4103875d0ec6 0x31c06b811d14d6 0x89c0d081ad05da 0x32f41dd817b06ca) (w 0x196c0be882f10d2 0x16e28e803d121a 0x31c7018391101d 0x1e043ed89db14d6)) (q (w 0x16c1998b2d0ce6 0x196c0be882f07be 0x16e28e803d121a 0x6a42c7872f041d) (w 0x5b402d405d8892 0x196c0be882f0202 0x16e28e803d121a 0x203c311848d1549))) (q (q (w 0xacc0aa81750136 0x21a41ca840711c2 0x2434154805d126e 0x58204dc51d007a) (w 0x19cc3ed89db0f2a 0x25040bd853f0666 0x18d4324882f008a 0x26c32d805b02fa)) (q (w 0x2434434805d126e 0x14c05d82a9017e 0x116133851d007a 0x196402dc17d105d) (w 0x23841598bf102da 0x216202ec869072a 0x179465489c50196 0x215c64f86230f02)))) (q (q (q (w 0x25240ad817d15e2 0xfc2d9837d0916 0x2544182830311f2 0x20bc272890d00ba) (w 0x179c03e85a68137 0x19c6bb8b2f014a 0x296245828902ca 0xad404884fb1ab1)) (q (w 0x203c09a806b04de 0x261c3de8cd7014a 0x1e2c3bf87850dbe 0x1464658851f0876) (w 0x19b449b88690a3a 0x122c0a183e302da 0x2ee141826e814b 0x1024051808f0e81))) (q (q (w 0x17942ef85e70dbe 0x14a45978a950f16 0x203c144816500ce 0x21a428e80a50176) (w 0x122c0a18105007e 0x26c133805312a2 0x99c18188f900ba 0x24dc18280450036)) (q (w 0x17602984e5121a 0xf141df82c71441 0x28e41eb859a811f 0x203c06381af02ca) (w 0x16bc13785411342 0x122c0be8bfb105e 0x21a41e283bf04e2 0x254432d84e5121a))))) (q (q (q (q (w 0x28e08382728137 0x5d4417815d101d 0x1abc04d815502da 0x28c45f851d12a2) (w 0x16a04dc40710d2 0x16a052c65b02da 0x243443480a517ba 0x4a052c65b09ca)) (q (w 0x20bc4d081af0b9a 0x21a405283b102fa 0x4e32d84e5121a 0x14a40c681c303dd) (w 0x12340b282c91282 0x203c163802900ce 0xab468f860f0c22 0x28c45f83bb04e2))) (q (q (w 0x46c1df84e510d2 0x116c02d40a58026 0x2940cc82c71a3e 0x101c32d809b0026) (w 0x14c272890d00ba 0x21a4022801b04ce 0x2344174013926e 0x186202dc65b02da)) (q (w 0x275c32085dd0aa6 0x21426d849b0b96 0x25464686af02a2 0x484335807704de) (w 0x12d4219812f05a2 0xb9c47c80d7049a 0x268444a84071056 0x4ca02ec2e910d2)))) (q (q (q (w 0x2640a881490a2e 0x26844c3805d001a 0x19cc417881f0faa 0x1474272890d02fa) (w 0x196c41582e705d2 0xccc44a840700b6 0x16e43480a3117e 0xa2c03783f3101d)) (q (w 0x1de0c8882e80bb 0x16c06e865b00ba 0x4c1998895080e 0x14c49b80a3117e) (w 0x4e434804504ce 0x22fc326810708d5 0x261c02e882f12ba 0xccc41586730faa))) (q (q (w 0x16e32d80dd10d2 0x24341458171105d 0x14c02d84e506ae 0x8fa02dc0dd04ce) (w 0x348202ec1751722 0x174407815f00ce 0x31cc145882f07be 0x139c1ab8225121a)) (q (w 0x101c44a81f709ca 0x14c06e81ad00b6 0x151c434801b04ce 0xf7c2468a3880b7) (w 0x99c17680c702ca 0x17602984e5121a 0x21607d810511f1 0x1740c683df0295)))))) (q (q (q (q (q (w 0x14c272890d0036 0x203c13380450026 0x2a3c1ef8b5880bb 0x101c32d86730fb6) (w 0x203c02e8333112a 0x14c272890d0036 0x17613380450026 0xd3c6a08cd711e9)) (q (w 0x189c2538795083a 0x22fc3ed87450fce 0x196c3398b2d0b52 0x20ac20382950496) (w 0x32f4199889505d2 0x2361ef88691292 0x36ec15681f70d5d 0x26e13789a102f6))) (q (q (w 0x36ec1b2895b080d 0x21a428e809b042e 0x21404683eb0fce 0x1741ef85470036) (w 0x16c272890d04ce 0x28e02980450026 0xc0c159809311f1 0x85c1508dbb0146)) (q (w 0x21a428e84190136 0x151c02e8175011a 0x16c272890d010a 0x99c022801b0026) (w 0xacc4a8409380a6 0x5c428f84070916 0xfac3c08093105e 0x1740ba83df011a)))) (q (q (q (w 0x16c272890d010a 0x99c02988690026 0x14c27580450036 0x11624a87f48027) (w 0x54202dc1db0afd 0x2b40da84551a5e 0x2541738013099a 0x21a41cf86af1056)) (q (w 0x20e202ec89502da 0x23644a895502ca 0x203c02e847d0f5d 0x25544d0865b011a) (w 0x21a4199889505d2 0x134c47c405d8a3a 0x280a046c4b309ea 0x271404680c71306))) (q (q (w 0x6b41b286950fce 0x25540bd83bb0cb6 0x5b428e86a3055a 0x21a41378013099a) (w 0x12cc26b8002811b 0x9c1958a03007a 0x9bc04689510d5e 0x13340b6851d10d2)) (q (w 0x15fa046c05d0026 0xfe40bd822504ba 0x2a544a081af0bba 0x19c2348003165e) (w 0x124400d81650512 0x94c4a8803d058e 0x5b443482750656 0x95c22682ed099a))))) (q (q (q (q (w 0x23440780130a3a 0x15fc306857a811b 0x1d4c028804f1282 0x23e449b86950242) (w 0x6b40d783651a5e 0x1abc68f817b0776 0x134c1d782c70a66 0x1134176816d10d2)) (q (w 0x196c009851d04ae 0x24ac27a808d12aa 0x662028c013099a 0x11a4169408d8c76) (w 0x89204dc0130127 0x135c2ee83f900b6 0x250442b8b79035e 0x1134234848b0006))) (q (q (w 0x56c078818504ae 0x13c4495882f117e 0x94c163809b007a 0x4c0cb841505da) (w 0x2dbc4a84003880e 0xe00981970006 0x16e494865b057d 0x26e417895d117d)) (q (w 0x1c45b895d1051 0x4c23489310136 0x1c23489228137 0x16c009809b1256) (w 0x22ba001c4170006 0x15bc486409b881e 0x105c00980a3899a 0xe00184ef09e6)))) (q (q (q (w 0x12bc4fd824d1c79 0x60419489a102f6 0xbb40c2808d0342 0x14e449b408d8006) (w 0x2960098951121a 0x1aac0c2849f080e 0xbb40cc82c70a66 0x1e1a056c00302da)) (q (w 0x12bc11280fd0132 0x61418281af0a82 0x6641638533049a 0x2b4001816d05da) (w 0x72c45a409989de 0x2ee0e588bc815b 0x257c3b580ad176a 0x32e049890a817f))) (q (q (w 0xd5c09080e7017d 0x101c162818d060a 0x32c16385330d3e 0x1440b6819909e2) (w 0x4c17680990006 0x201c1448746817f 0x104207dc9291246 0x2b2082c541079e)) (q (w 0x3ec054810509f2 0x107c090805f0096 0x32c05f84af01fa 0x1c34f84f10caa) (w 0x934299809900a2 0x6c0cc82c7058a 0x1334001816d011a 0xbb40c282570026))))))))) (q (q (q (q (q (q (q (q (w 0x61439480508007 0x22da025c00305da 0x14626a83ff085a 0x255c3138cad117d) (w 0x1e840288c6d07fe 0x1464ad87e9150e 0x23641282d71165 0x29dc02885811a8d)) (q (w 0xd940438393036e 0x6c1638d1f0776 0x46401e83af08e6 0x95c22684cd09ea) (w 0xc0c282b3080e 0x4c176802d0096 0x664354808e8133 0x6dc2c08056811f))) (q (q (w 0xeec1b2808700a2 0xfbc6168d1f00b2 0xebc20b801b058e 0x26409084f5007a) (w 0xacc203804b011e 0x95c2268013099a 0xf600182ed030a 0x12e32d8077117d)) (q (w 0x4c01e816d011a 0x3c44624051858a 0x22fc4958057905e 0x101c35183bd06ca) (w 0xb1c1628d1f00a2 0x55400182ed030a 0x146009803d02da 0x133402883af09e9)))) (q (q (q (w 0x70c2c340518026 0x77c2bb80630cce 0x16600d8007099a 0x327451f87131165) (w 0xef41b28059080e 0x1aa427882c71a3e 0x66436386d90ab2 0xf40aa816d00a2)) (q (w 0x6142268013072a 0x4a01ec00305da 0xb1c0cc4051811a 0xf40bb86ad0a66) (w 0x4a001c2ed0006 0x9ba01ec56f0136 0x137c009405990d2 0x4c27780590136))) (q (q (w 0x13cc01e405989e6 0xf62778013099a 0x1c1454787bd0ff5 0x18e3f087db0fba) (w 0x13e449b865b0ce6 0x1e40338951091e 0x6c1998869101e 0x164277803d121a)) (q (w 0x13cc0018895080e 0x123c031403d8026 0x203c4a880a514da 0x2254203833309de) (w 0xf4356801b0006 0x464298405989e6 0x25429b852f02a2 0x3c41583ad02ee))))) (q (q (q (q (w 0x26a031c0030d5a 0x16403184df09de 0xf600984f3007a 0x13bc4868949002d) (w 0x16601e80130d56 0xba426f88691e49 0x28a031c01305ce 0x13bc42589fb1896)) (q (w 0xb9c174801300c6 0xf402c84f30006 0x1660c4884a807b 0xed44128157100d) (w 0x196c5558b0480c7 0x287441740779006 0x12440b288bf00ba 0x13c44078895080e))) (q (q (w 0x2254203833300ee 0x1dc123890080ef 0x1c2d6892280ef 0xf0c4fd801b1256) (w 0x2db441289af1342 0xba419980131166 0xf42fd800f05ce 0x21e0018895080e)) (q (w 0x196c3d78ea91e21 0xccc0098077010e 0xc01e8895080e 0x21e1b2898a80ef) (w 0x3c03b8175073e 0x225420383330bf6 0x21c1e1400f8006 0x101c199805b055a)))) (q (q (q (w 0x3c01e8003112a 0x1c434407782ea 0x9bc043c21510b6 0x174495407780ee) (w 0x268424e80ba80bb 0x174046c00707ca 0xf400182e90026 0x172047c16d001e)) (q (w 0xf0c14b890b09e2 0x23c02c882b1342 0xf400182e902da 0x80c028400f801e) (w 0xf403b800f00c6 0xf4028400f8006 0x17ec27886ae80a3 0xc44a800f007a))) (q (q (w 0x208432d819080b3 0x2e9445b4077915e 0x19cc3ea8ea9130e 0x1c02c80770cb6) (w 0x101c19985fb0d5e 0xc007803d112a 0x12a02cc01300a2 0x101c02c805b0d52)) (q (w 0x3c01e8003112a 0x1524169404b80a2 0x122c3d7405197e6 0xba41998051011a) (w 0x1c009865b0772 0x2254203800f0d52 0xf4025805d09e2 0x239c3ea404b8006)))))) (q (q (q (q (q (w 0x80400b86730036 0x24a42ef865b07fe 0x4c00386a91246 0x3c44a84070666) (w 0xc02588b3124a 0xf4025892b007a 0x11bc4d48920801f 0x10bc07380f90f8e)) (q (w 0xe64491892b003a 0x214c480882b1e32 0xb1400182e90026 0x18c68a4017801e) (w 0x31cc1328117014e 0x741f887070f3a 0xccc1e6864706aa 0x20ac1cc82e91e32))) (q (q (w 0x2254203800f058a 0x24da01ec0170006 0x4c01e89411d7e 0xc7a6882b0732) (w 0xf600d800f058a 0x3c2ce805d105d 0x5e00180170097 0x74217855908f1)) (q (w 0x3c6401e846f002e 0x3c00182e91e9a 0x76024890c802f 0x169432384fd108d) (w 0x20ac00e80171892 0x3c16280031e9a 0x760258002802f 0x7400bc4f1002d)))) (q (q (q (w 0x4a00bc0171256 0x25444a0801d88d2 0xc4158399096e 0x13cc0bb8f4d058a) (w 0x137a001c00f002e 0x280c4a88079096e 0x854001801309e6 0xa007c01d02ee)) (q (w 0x46c15940179406 0x127200ec003042a 0x106c0b681651126 0x101c32d81911042) (w 0x11a450386a9003a 0x4c0078901042a 0x38400b8049115e 0x259c4ab400f8006))) (q (q (w 0xc06389830eba 0x3e009800f094a 0xbca00bc06d0035 0x72c45f401d858a) (w 0x23e40078941003a 0x4c00180d701ba 0x3c00180e105a6 0xf3201ec4f3003b)) (q (w 0x2bc445b8829058a 0x260c4e287811d52 0x15dc2038905018e 0x4c00184cd01c2) (w 0x1c007803d1246 0x292438f4003803a 0x3e74b89d90f22 0x14a009c6bd0005))))) (q (q (q (q (w 0xf60cb801d89d6 0x3243d340138026 0x14608a82d28097 0xc0202cc01309e2) (w 0x161a025c01b0096 0xaa441080f108be 0x14fc0258b870b26 0x242c1ff87111206)) (q (w 0xb4c02488af00b2 0x19ec34f84f1120e 0xf9400184eb00a6 0x3a0a025c013000e) (w 0x185c55a836502aa 0x1d4c2ee895b0742 0xaa433c89010a92 0x19b4001859309e6))) (q (q (w 0x240c48586a90096 0x62a02cc01305a6 0xcec38281bd051a 0x1e9c076806500ce) (w 0xc04725814504f6 0x16fc0ca81c30572 0x4c33c405b8b72 0x16402d801a80bb)) (q (w 0x12c00183950a8e 0x12445782d3120e 0x19ba02cc01300ba 0x29e40f887d50b5e) (w 0xf0a02dc65b03ce 0x1c1f2816d1342 0x3c40df895c80db 0x3bec154806d1042)))) (q (q (q (w 0x1b64318805b0036 0x1741ff80591206 0x12c001890b0d52 0x4c02488af05a6) (w 0x12c00980508097 0x397c1a387de8027 0x4e27880128097 0x37e202cc20b0035)) (q (w 0x42c4a8405b8ba2 0x13cc0ac882e80bb 0x191c0b1880e80db 0xb14035804f061e) (w 0x255203bc06d01fe 0x280c195891d186a 0x48427980c701c2 0x3fc0aa84e900ee))) (q (q (w 0x35c47c407780da 0x3fc09084f301ba 0x113c1ae836080f3 0x23e4195843f025a) (w 0x13cc27484ef072a 0xe2c777408d80de 0xb141aa835d031a 0x58c046880e811f)) (q (w 0x1e408e853509e6 0xb1403680ff00ee 0x209a036c39502aa 0x20a4024818d1716) (w 0x1c278835508de 0x44c0ac882f102a 0x3e408180ff01ce 0x11ca015c1070056))))))) (q (q (q (q (q (q (w 0x1b4015892b0c8e 0x244461a84068057 0x95403bc901009a 0x1b401580c701c2) (w 0xb3c1a9402b82ce 0x1e656c819680db 0x1c1a046cb97032d 0x5b41514099858a)) (q (w 0x28e1c687748137 0xf4a052c00703d5 0x16844d640a7800e 0x2b613484708153) (w 0x7a05dcd55032d 0x1a0c05c401f819e 0x2860c980a08173 0x6a05fc3cb08ad))) (q (q (w 0xa6c00d40cb8b26 0x41614e801a81f7 0x6a085c29f0035 0x68400d41138346) (w 0x46e147801a822b 0x6a099c2a70035 0x164400d41358552 0x52e2c7801a828b)) (q (w 0x6a0abc5850035 0xaac00d41598b12 0x57e149801a82bb 0x6a03ac0750035) (w 0x1c400d407380e6 0x5860d3801a80e3 0x6a0b1c1cd0035 0x74400d4171839e)))) (q (q (q (w 0x5f60eb801a82ef 0x6a0c0c1d50035 0x6ac00d4185834a 0x62e102801a8313) (w 0x6a0c8c1fd0035 0x82400d41a183a6 0x696103801a8347 0x78a00dc20d0035)) (q (w 0x79c0db41a783ce 0x6ae2fd86688353 0x2bb20d6c25f0ab9 0x6be29f8c3d1496) (w 0x22820dac4f111f1 0xb141d741b780c2 0x1e61ff8078837b 0x13c43bc84eb0f1a))) (q (q (w 0x1dec3d584f30f8e 0x6fe47c80070026 0x3a920e6c1810611 0x1c405841cf8c9a) (w 0x6fa040c081020a 0x4c46740b18342 0x57c11241d1800e 0x6dc56a41d38216)) (q (w 0x238450241b796e2 0x4400581be83ab 0x18f4295400b802a 0x39c184830f06ca) (w 0x259c32581810a26 0x43c1844011930e 0x58428140158342 0x5760ae823883af))))) (q (q (q (q (w 0x55c2a1818916d5 0x77e010814083b7 0x73c00d82cb03a5 0x3740b082ec83c7) (w 0x1de063807683cf 0x7ae11c8f3500b1 0x3fc07e82e30312 0x2b440a287ed0f52)) (q (w 0x4644d48e411242 0x232c003892301ce 0x240425281970026 0xf4400d40fd89e2) (w 0x8e208cc309061e 0x7c606581ef8216 0x4c4658a8b1049 0x65c003892307fe))) (q (q (w 0x7de2788901094a 0x156c0d684530821 0xac41bf8921028a 0x240400389230c7a) (w 0x7c4494800d042e 0x28f4711400d802e 0xb242b080d307ae 0x51411c82370476)) (q (w 0x30f45258cb8835b 0x340d6892107be 0x79400b81f11252 0x232c00389230376) (w 0x65c266804d0026 0x84c2788901094a 0x42c0d1400d9166 0x1f545bb410b8196)))) (q (q (q (w 0x42c49481ad8da6 0x248c459800d06e2 0x196c00988cb000e 0x362788901032e) (w 0x195c3f181451241 0x248c08589290d62 0x42e32388cb000e 0x7c408e808d06a9)) (q (w 0x1ed41b28ba91252 0x42c0dd81a10f8e 0xffc009865b001a 0x133402680071246) (w 0x7dc2788901032e 0x8940b881be801b 0x1dc16882c7049a 0x13600988cb10a6))) (q (q (w 0x132046c1630985 0x13c448084cd0b56 0x1f8c490404d801a 0x16406581451252) (w 0x232c13c81bf002e 0x1c49183ff0026 0x1342788901032e 0x1c10c89228217)) (q (w 0x24040cb80131196 0x15140d1411d89e2 0x232c08e89290196 0x13c448081970026) (w 0xc22085c10b009a 0x13408588b30716 0x7dc07e8853001a 0x26a47878db8801b)))))) (q (q (q (q (q (w 0x6140df8921007e 0xc3c1c582c5059a 0x214c45986470612 0x50c25280071246) (w 0x3c7c465404d831a 0x37b2085c4a50026 0x2bb40d7879105ea 0x97c490853f1352)) (q (w 0x129400389230216 0x6342788901032e 0x36e4490410b801a 0x4540c2811d81a6) (w 0x42c459804d011a 0x214c0fb800d031a 0x240425280071246 0x472006c0fd09e2))) (q (q (w 0x248c0c681610312 0x13c448084a5000e 0x1d2c5d9404d801a 0x156c1eb848f0a7a) (w 0x41411d817f100e 0x51402c82390376 0x248c0f8892907fe 0xffc54540fd800e)) (q (w 0x12940cb80071246 0x2260448196820b 0x7c4046c08d00b1 0x3f4046410b8196) (w 0x24a40448921028a 0x214c08288250216 0x4c46580071246 0x3403984f11202)))) (q (q (q (w 0x224490408d809a 0x7ac06581451252 0x14039804d011a 0x248c2788901001a) (w 0x1600988cb000e 0x3608180f9037d 0x12941c78a8b0255 0x13c44808077032e)) (q (w 0x4c46584cd0c8e 0x136003892307fe 0xb9437080ed10b1 0x21dc4cd84a50176) (w 0x70c1ff83710446 0x249402688b30402 0x248c00280131196 0x634116404d800e))) (q (q (w 0xb6c16e892d0666 0xfa203bc2b91c46 0x1cfc09b8ab103da 0x339435f86c30452) (w 0x1cc477385eb00ee 0x288c5a987490f46 0x1c9c4b580f301da 0x16ac49482510e46)) (q (w 0xdb415c8add1242 0x238c0e188eb06e2 0x1c49183ff124a 0x226088892c80ef) (w 0x13427880d31201 0xd943f5895a811b 0x20942b58b8f0f46 0xaec0c98a8b0eb2))))) (q (q (q (q (w 0xadc314862b057a 0x238c76382db05c2 0x1c49183ff124a 0x23400280771166) (w 0x13400988cb0686 0x1b543f08a6c800b 0x232c0268343000a 0x1626680890026)) (q (w 0x24aa026c25f06a9 0x1d40904005800a 0x62c13c81be80ef 0x162044c01700e6) (w 0x1c40ae408d8232 0x20ac0b1809880e3 0x45411c409985d2 0x13e0b8804f044a))) (q (q (w 0x17244d1819f1409 0x351a05dc78f0b02 0xa2065c15902ee 0x1582014c5c90012) (w 0x68a07cc14b04be 0x6142ad404f809e 0x1cc0df40fd8baa 0x4161668103802e)) (q (w 0x1372085c1150679 0x42a087c1a1021e 0x31c03b410b863e 0x446002891080ef) (w 0x8ca05bc0b70849 0x4540f741198456 0x27144b68b0e822b 0x114c71582ec823b)))) (q (q (q (w 0x97c2ad855d0462 0xb42095c54302ae 0x32c1188225058e 0x21c2a1856504be) (w 0xb1c16440cb82b2 0x57c0bb801a826f 0x435d401b82b2 0xc45440018dea)) (q (w 0x57608382d48287 0x6fa0bfc5070015 0x56c40e418981be 0xe1c00a418b82ce) (w 0x78c42e8102802b 0x9d20d7c1590302 0x31420f1c08702da 0x3a841dd81e582c6))) (q (q (w 0x36020f6c087070e 0x387a0f7c3bb0c76 0x6ba0f8c5e704ee 0x17a471841af810e) (w 0x18ec34541f788fe 0x7fe26686ee83fb 0x1bbc4864201921a 0x816275839a8407)) (q (w 0xef2103c6651081 0x796043830903ca 0x81e0a88207197d 0x892104c6bd1219) (w 0x21c4d0420b810e 0x83e0438c50841b 0x347a109c0870705 0x21c6b04215810e)))))))) (q (q (q (q (q (w 0x5ee043817a8433 0xe2a110c0871e31 0x21c0bc4223810e 0x896043883c82f3) (w 0x1da2114c0870d19 0x21c10d422b810e 0x8b6043878e8437 0xa92118c087092d)) (q (w 0x21c0c14233810e 0x8de04382748307 0x23a05cc0870171 0x21c0e9408f810e) (w 0x13e043804e83a7 0x26205dc0870175 0x8bc05f4087810e 0x26615c82df0282))) (q (q (w 0x129c04c834b017d 0x1b9c4e28987097e 0x1e2c3c0877f0daa 0x122c51c852907b2) (w 0x55c131409981a6 0x5ec0c281a50472 0x25c37f417b8776 0x5ec1078389012a)) (q (w 0x1d409981010362 0x5940ad880f105e 0x252445f809902aa 0x28a04ac92b12a2) (w 0x5b40f680fb0236 0x1934083808b105e 0x80404a809985e2 0x33fc535409591ae)))) (q (q (q (w 0x2544a8893701a6 0x147a04ac92b0402 0x7c2051c48b10ce 0x2fa0bdc6850636) (w 0xf643bf84a7130e 0xd2c12d851f1eb2 0x2524069848b0146 0x10a42288cb08147)) (q (w 0x35fc27083bb040e 0x27411581d906b6 0x2fe086863b070e 0x2fc4a087cb0a3d) (w 0xe1c7408ea10376 0x22c083882f02da 0x28e24580a3117e 0x28c05fc0f7126d))) (q (q (w 0x2544495820101a6 0x82204ac8d7012a 0x254051c95503fe 0x14a4433890c812b) (w 0xd040b384cd0dde 0x24ac4a880950916 0x188c10e409589d2 0x4a4093844300fa)) (q (w 0x4fc0a084c515be 0x1dfc37389c5130e 0x1234290878b0f02 0x2b203ec15b01a6) (w 0x4840d2820f006e 0x1d40c38183078a 0x2e4201bc13502ea 0x2140d2820f0066))))) (q (q (q (q (w 0xdc0c38183078a 0x2b609a817500ea 0x71c07483e10dd9 0xbec16e84c514d6) (w 0x1cac36a89c505f2 0xd2c19c878b0f02 0x203c246807d0a42 0x20bc0ad837d015a)) (q (w 0x23dc4a488e103c6 0x34c15c88d7012a 0x71c642407d9256 0x1c9456f872d0c4e) (w 0x1f6c3c0879f13b6 0x25541a68e5f023a 0x24ac069894900fa 0x15ac1fe855680fb))) (q (q (w 0xf841ec8627108a 0x1c7451d84c515be 0x39434787230f3e 0xef2072c0d30572) (w 0x112c30d85f904d6 0x17240ea8e79046a 0x2552074c8e1045a 0xccc07480f7869a)) (q (w 0x3c0e1893701ca 0x252410084b900fa 0x250445f88d7012a 0x24dc06a8780801f) (w 0x12e406980bb0a42 0x203c031848d0402 0x24ac47081e3015a 0x54a031c8d7012a)))) (q (q (q (w 0x82c096820d1962 0x40c2e685cb013e 0x158401f817700ea 0x1efc0d182390dae) (w 0x12a4253893707ae 0x29ac2628725031a 0x2434069865d097e 0x2574417810103fe)) (q (w 0x1f7c4c389db1396 0xd3472f87d50fb6 0x4d40ac806312aa 0x24ac46b80951292) (w 0x34c05d80be80c7 0x25447082010972 0x3c03180a311ae 0x184c038400f917e))) (q (q (w 0xbbc40781130102 0xeec1e18165037e 0x2644aa80150742 0xe1c0b68095026a) (w 0x20bc08682cb059a 0x2f0200ac2f10116 0xbbc40781a70486 0x25541dd843707aa)) (w 0xb2c00a8225042a 0x5b41c3810d1d42 0x7fc486808b105e 0xac2f1012a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8052884166304888524987180295176196),(1,1581108),(2,15033172055),(3,2040039),(4,127008962437172),(5,14631420108),(6,12282159236),(7,9150593985086182916149),(8,1860113651978657832),(9,2040001),(10,74961887286760950263980085),(11,9195020328),(13,1085494515534463016),(14,2039894),(15,15384854802590614110213),(18,12101573072439082024965),(19,16979255381),(20,626470506440724837014913581108),(21,100609676443681),(23,60479649595424),(24,37222724788103240020365959704943403144),(26,64080743172415903786737800),(27,77380587593311187350200360),(30,16711123029),(33,8389140535),(34,9150670547930928742545),(36,136903426236500),(37,68727060832309),(38,1031424929914322984),(39,70124560519167615516966952),(40,136903425663060),(41,1753174),(42,62871669612198455084646532),(43,74959230424131297822040096),(44,1044926384022028328),(45,9445872513900143452333),(46,9150665984950156116000),(52,4169401053807980822560),(54,1139516821147476115),(57,9195003944),(58,9731907624),(59,720658413482475541),(60,463924093772275777),(61,1878056573507608581),(63,74962182511230063470780455),(65,1720563079982800927),(66,136353871487108),(67,9076667382909312073768),(68,128102298976296),(69,9150454302020888600607),(70,74357498019799896817729576),(71,732915817479932728776117788680),(73,116555816558676),(74,136355549732917),(75,512564606734553706001419346056),(77,8892371081157416509599),(78,124807321936022),(80,51509734987502575441508606129801043986),(82,1040448616273535028),(83,72544330867513709645316279),(84,277332120254960645426268094510),(88,824250550828695592),(91,2292174755704676234238833057022001),(92,626470506219318860588716105780),(94,292764215905878036),(96,563012080190808105),(97,227056533823510),(100,130870131137938629398536233),(101,74357830277400644479778856),(102,7748142931832571975245391361785860),(104,188022327271431),(107,10000425012),(109,959351393092788276),(110,10000310324),(112,14295408692),(113,117107988668468),(123,138555108597813),(124,8892393618947298459688),(125,106114751766568),(126,9335097462319832473640),(130,100617327550504),(132,71335183677961896652873934),(133,1139511322648936488),(135,968374534258720808),(136,15034138720),(138,8892375573758436868136),(140,1657386790648520749),(141,106114751782952),(143,562985691576008735),(146,74355948493304299130757207),(149,76171182113334440822734888),(152,107603732989098573951705156),(153,106114751537192),(154,132504104607784),(155,103366643712052),(157,1540367426364694550),(158,3579028655863773691916),(161,100059853537332),(162,136904835899432),(163,15385061985768746156038),(165,132506789388328),(166,7637807818416556556438),(167,20737564769),(171,128108608659496),(172,132506789404712),(174,1108003718585311284),(175,132503030849576),(176,90718635196456),(177,100617059360808),(184,96218475716648),(185,139104865755350),(187,127005338427432),(188,1139543211641413806),(189,4169401040062340522025),(190,127004801294376),(191,1139532216055480524),(192,127005875298344),(193,1139543209829449888),(196,117107988775046),(197,105563720261665),(200,91820295004200),(203,8322211925),(204,103366039601204),(205,13134568224772871004165),(207,9335137995816192155860),(208,100616522227752),(209,1044931881714614312),(210,792724804889280552),(211,1035923583015108649),(212,1026915284114505769),(213,911223011752837792163388792849),(214,37783433377474535420862526),(215,1085494518219202600),(216,8855446058464810508423),(217,125905155432500),(218,117107787350148),(219,402911936754022088577140523421318527467524),(220,9335079439119793856599),(222,117110606323764),(223,9798992004),(224,2150098843603716459575852614696964),(228,17614340000011127101951973209923690502),(229,5839167543),(230,1040435979809374248),(231,118209782366374),(232,16710942784),(233,132503634845736),(235,959367334869762088),(237,1040457422299242536),(239,10478061415228810362885),(240,1860048775423705126),(241,139104395731103),(242,633901771793504323041865416744),(243,103363018915880),(244,1031427681042202664),(245,70126183859667699789512744),(247,626464157919780223450759930016),(248,1657386791789256745),(249,103366039478324),(251,463924093235216416),(252,2398355975301677449233),(253,279807395833728110513388732462),(254,1139540462862303411),(255,1761493),(257,16643702868),(258,1761376),(261,12483674284),(262,106115691282591),(263,139101174472878),(264,1769972931565568044),(265,139100905914420),(268,1139543209829392544),(269,8523265060148270588049),(271,614075992150516293606721724497),(272,106115691372716),(273,105015642783903),(274,1139543209829392543),(276,1139543209829392529),(277,1040437629076996246),(278,1139543212245393585),(280,12819341489),(281,132503634845841),(283,1139543209829204127),(284,1044931881580167208),(288,117662039146582),(294,12013690932),(298,15034146912),(300,25636610095),(303,125905154768936),(316,11007057972),(318,3800421128090038009888),(319,9076883578784258318534),(328,31133049957879183223218214),(343,25703489601),(353,262462330902642123870004674578),(354,12282388532),(355,12550823988),(356,103366039732276),(360,97867541938228),(361,14227914836),(363,5838921759),(373,846774597487591476),(374,103365100077108),(383,139100906020916),(388,104465886920854),(392,1589797059492626440),(396,1116972981668618372),(403,23623114829),(405,139104865665236),(424,9076622330418150146100),(426,100616321007668),(428,1153060604707446836),(430,97868145918004),(435,122113314174702019078856736),(436,68725986975809),(439,76473634906643487004221587),(441,1441187618040913952),(448,1032566818524301420236925861919),(455,9076662876008936013876),(456,23623114769),(459,15237866389428671144023),(462,1445708812538994720),(464,68725986730016),(471,117110606282804),(475,124807187562548),(480,1603336998251470853),(483,124805576818740),(484,1837678659788922942),(502,56631627538517),(514,53330676457503),(515,2064508),(517,136353737252998),(518,68725986828343),(521,117661570228358),(527,87421107708039),(532,1031448572636569773),(539,68725986730001),(540,1031444175731146949),(542,81922609545268),(544,59152937974807478921969944492704645156),(547,15385070990219155111948),(554,123160269340877),(562,2068969201561778894193766430818310),(563,227056735150159),(564,7584145495),(567,125906363392052),(569,1107986123714625588),(576,1040432130981806132),(578,8032745361071041046989189721571369),(580,7084410009701508612148),(585,1139547059999383758),(599,131951194325124),(605,9113736533434378256436),(611,990909030104334388),(617,117110606028852),(641,117110270623796),(642,881516675298209404272649617412),(645,16644841556),(648,262466865186185465618499887131),(649,15238051037014466945046),(662,15238055566997071519766),(680,68725986828350),(690,1085494519158644788),(691,124825723405297968404938756),(694,117661570228367),(696,51509734935510604948797150121458548742),(700,1071984270166769830),(705,1022632168001088806074351689766),(715,23623245921),(719,37480832969673354212917292),(721,391848905400557590),(724,4612235513112969232444),(725,5839167541),(726,4612194981815968522281),(733,1788117074393161732),(736,33854018585804027250196524),(737,1992383480595044417540),(743,188022595969046),(747,188022327271443),(758,13503521126143398363182),(761,15101231188),(766,51509734935509093791522631834990166022),(768,106115154362527),(791,1788117074393088004),(807,1085497268072390820),(808,671089676496912416),(809,1116979574845399063),(814,4612068857384620294164),(826,11806353092076122742801),(827,119687567306487366479626277),(830,2072801),(846,3579060207452061687830),(848,4169401045560368373792),(850,16644743264),(861,1787965337157812228),(863,1823994134176776196),(864,3318039),(870,47834460635156),(871,463918594066292758),(874,3547445),(881,1153060608666992819),(883,3547421),(885,12101573074643205824517),(889,1477288987256496145),(891,252559716987521837668862312452),(898,3547433),(900,14942340130748496445506),(901,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(904,1139547611097506004),(907,1441187617906696224),(908,11363464594523139940357),(914,23623114831),(917,3547447),(918,12544263398417475207174),(925,3547457),(932,3481929),(935,1932111316458815514),(938,1878068121400131634),(944,671105069659865153),(958,860269448954290208),(971,67076719386655),(985,11363649245956488470569),(990,3481969),(994,210023566729366),(1000,864791743903596608),(1023,1491011),(1029,11363649245956354228265),(1055,89466414285207456702578724),(1059,136351724003460),(1060,14647106643980540108804),(1062,436896998315261972),(1072,1032474032619023721260256477190),(1075,194069507047477),(1077,463924093772111934),(1078,8389402689),(1106,860256255217541207),(1109,1117020816129425449),(1117,138552828133500),(1121,1441205211435089980),(1122,436896996771758102),(1133,74357793199239619410968708),(1134,104465886683271),(1136,141304224686144),(1138,1080969470598111296),(1148,136349240836228),(1156,14610330274165867102252),(1182,262474118076930293647676858374),(1189,6247244621162532862840330308976646),(1195,188023401275474),(1197,25636610110),(1202,3416421),(1203,3383639),(1205,3383607),(1211,1071984270166614182),(1213,194067963502614),(1214,188570405363734),(1215,188022327238678),(1219,3383679),(1225,119859049816219),(1241,3137889),(1242,14905446628855839596585),(1243,549474892828344352),(1250,3416405),(1253,3514721),(1254,2892097),(1255,176478126473248),(1256,29319402897474615681351712),(1259,25636610158),(1269,210014908719159),(1274,2398346975799809458208),(1281,136349441753140),(1290,19647258416744840498020384),(1293,3579028674008131698720),(1315,1040432131183337631),(1318,25636331582),(1325,1720563079982858262),(1326,227054990114838),(1330,1441205211435073591),(1343,554661822473859659052858130574),(1344,227062506512466),(1349,4612077876679644028959),(1351,3449161),(1352,53331683213320),(1361,3449129),(1368,1387141674270367780),(1371,193520556703775),(1375,1441205211435089968),(1380,193520556703809),(1394,436884902144081952),(1395,436896998114246688),(1396,1139547611097202752),(1400,23623114783),(1402,563017030140657696),(1410,193521630584849),(1416,72845455265533977341075592),(1417,138551351550127),(1425,1477242806694625288),(1431,4169459609949052469280),(1444,229253879201812),(1445,9335097462319832473764),(1457,27918082113),(1460,27649777761),(1464,10920927384338228887560),(1468,3579060207452397240342),(1473,23019266145),(1474,292766964819214368),(1489,463918594737496105),(1523,262463237744553761983627837444),(1556,1040435979809603759),(1562,562997787881906196),(1585,210015110045727),(1611,1116998822943662096),(1614,68725986803744),(1615,53332421361696),(1626,25636069407),(1630,67),(1637,1860034478551121942),(1643,25636069431),(1666,1139540462862303419),(1687,136350113390724),(1690,851249057237835808),(1691,68726859505696),(1694,23690453054),(1705,23623114817),(1715,3800466176182147350536),(1717,436896998113935382),(1727,9335178527112722612397),(1729,1992383480595245744132),(1730,990912328840544404),(1740,1153058410315260133),(1748,67076719362080),(1749,137995219353632),(1750,77380587570790436876828704),(1762,193520556580881),(1778,1441205211435032629),(1787,8449599694789078581381),(1790,2924853),(1791,1855516035382657044),(1798,9335137996365948010660),(1803,1950094376470724646),(1816,495449290693918752),(1827,131957436039345),(1833,68726725287968),(1839,25502392373),(1840,193520556302353),(1841,262470492037476332790507159556),(1849,27649646657),(1885,227056064061502),(1892,176478529183806),(1898,227056064061478),(1902,59847953106111429574983815),(1903,25636085819),(1908,1085497268072390852),(1916,229254953082962),(1924,136350045839393),(1963,1116979577395879989),(1969,8486367020566025248832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2675390 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x193c49b81950cb9 0x25541998245047a 0x22c41782250136 0x8ac0ff890d01a6) (w 0xbc40838015035e 0x235c04a892b001e 0x219c291400f89d2 0x139448681670682)) (q (w 0x3e274800f1256 0x22ba00acd3d0b2d 0x13ac00740638092 0x4d447081e4801f) (w 0x12b42328cca80e3 0x22fc2f382db05b2 0x44061897f09a2 0x1e2c3bf86d512ce))) (q (q (w 0x25045bc85270802 0x3c48e88f708d2 0x83c1dd407d8916 0xc540ec8175192e) (w 0x6ac3858513101e 0x8c0c786bb117e 0x12b41b28571126e 0x179c40582db05b2)) (q (w 0x1ef44bf84d114b6 0x259c4c380c3151e 0x1e1439587050daa 0x10043c5877f0f06) (w 0x11a44a08b790a4e 0x24744aa894911ee 0x235c03e848b001e 0x82c03684ae8047)))) (q (q (q (w 0x15e45a5817702fa 0x1b60ab81db0a86 0x1b449b819d0a09 0xcac48e8949031a) (w 0x48203ec951001e 0x1b42bc8d2f0322 0x1b60b6815703b6 0x10a2040c441126d)) (q (w 0xeec40780a70de6 0x5b410d822b013a 0x236a045c95101fe 0x12143178019108e) (w 0x83c045882f196a 0x17740ec81dd06ca 0x30c28985cf14b6 0x25444aa894911ee))) (q (q (w 0x22e4c389670c96 0x2da2011c02312a1 0x11a44a081570a5a 0x2ac204ac00f123a) (w 0x24f40ce819b1bfa 0x179c0fd86270dee 0x173c26885d719ae 0x259c4c380c31996)) (q (w 0x100404a893716d2 0x11a44a488f707f6 0x2664a8800f123a 0x108416c80410391) (w 0xddc17e8095126e 0x1cac36a874906f6 0x13543b9876f12fa 0x122c4a482b90132))))) (q (q (q (q (w 0x2544007891d08d2 0x22fc0c086008083 0x247423489410082 0x1067848951001e) (w 0x15e406c817d0369 0x1b60ed815700da 0x25653f84750ad9 0x10646b80410045)) (q (w 0x332c2eb8cd70381 0x64c6ff8967130e 0xb8204cc2b9031e 0x9204cc099029e) (w 0x1ef4242862f00ca 0x15c4558871b0e92 0xbec2e785d719ae 0x2da44b58967130e))) (q (q (w 0x26415c83fb0802 0x2665c184d4804b 0x252400780251239 0x3c48e809911ee) (w 0x325a012c04112a2 0x85c1ad83bb02ca 0xe1c23489410456 0x247401288bf01fe)) (q (w 0x2544007895511ae 0x8c784802302aa 0x20bc0ad88c48047 0x45c038402583c6) (w 0xd941be8183117e 0x235c0f1882f004a 0x5e2012c00f123a 0x160430b85f10992)))) (q (q (q (w 0x10611685c91dd2 0x1e6c2b383c109a1 0x1ecc06487150ee6 0x1b3c4a08041126e) (w 0x17ec195894911ee 0x1c62020c00f123a 0x1b544b3856712fe 0x2de43c5877f07fe)) (q (w 0x554407848d1cc2 0x89410c8229105e 0x17ec47b8041117e 0x2384012800f123a) (w 0x8e46b89550046 0x8c020c04b12a1 0x118c19380a88097 0x4ec26a85cf04b2))) (q (q (w 0x259c4c380c31396 0x23dc72f87d50fbe 0x12c2fd800f123a 0x46c10740238046) (w 0x422025c3bf0786 0x17d40a881490a02 0x150c107867f04da 0x11ec23b81508133)) (q (w 0x12c04c83bb1c8e 0x3f4106809500da 0x5b4195854302ae 0x466b86768097) (w 0x1b5403d89871562 0x1e2c3c0877f0e56 0xc2000c469160a 0x4407403180ea)))))) (q (q (q (q (q (w 0xeec107824b0062 0x1474073894911ee 0x20bc0b680f312aa 0x6007891d01e2) (w 0x1afc30485b50e19 0x2cbc03d87bd0bce 0x59418a87810f0a 0x3ec407820b160a)) (q (w 0x23dc13881330236 0x482018c48b1292 0x1d40d880998816 0x261c2f380cc8137) (w 0x1e043bf8e3100f6 0x26c4078b0502ca 0x41b2820d044e 0xcac4a488f70062))) (q (q (w 0x5b407980ed0916 0x3c4417804b126e 0x24744a884691282 0x3c28e80e712aa) (w 0x27678485268003 0x440e6877f070e 0x11a44a08001117e 0x247407389510916)) (q (w 0x3aec4a04001801e 0x1c43bf83650022 0x3c440788bf1cc2 0x23840f1882f006e) (w 0x39c46b89550002 0x6007891d0046 0x123416d8077101d 0x1f7c36a89cb0a3e)))) (q (q (q (w 0xae432d86730fc2 0x8c073800102da 0x1d404c403791ae 0x16ac21b890d101e) (w 0x22fc1c383090342 0x39c46b816d006e 0x4007891d0046 0x17f2000c0011eae)) (q (w 0x1b544c38ab119ae 0x19cc3f087d50e56 0x2ac466b80a0806f 0x1dfc39586d5130e) (w 0x25240bd85970f16 0x247401180ed0002 0x272038c951001e 0xc343f683871396))) (q (q (w 0x17546bf81fd0f8a 0x7bc186407786b6 0xd6c325816d070e 0x122c55b40998456) (w 0x2f9a04ec82f12a2 0x1ef465a86eb03e2 0x1e0c3c28987151e 0x3ac077809d0efe)) (q (w 0x1dc49b8099105e 0x192c245894911ee 0x11a44a0822b044e 0x39c4a8800f123a) (w 0xc344c9814c80ef 0x2a4204cc16d070e 0x1afc03280cf03be 0x3bc0ad8cb50e1a))))) (q (q (q (q (w 0x7c404c882f01d6 0x1e1437389870f7a 0x141c2cb878b0efe 0x8ac11380770926) (w 0x23dc23489410c96 0x122c48e80e71292 0x22fc007832b12a2 0x8c46b895500e2)) (q (w 0xda020c0410002 0x3b44a488f70cb6 0x5b411b895501e6 0x3c48e80f1105e) (w 0x250402d822a806f 0x1dfc4c387c51ace 0x203c033848d1cc2 0x8941148155105e))) (q (q (w 0x235c4aa88e10432 0x89c18e821080b7 0x8ac255874f0f62 0x3b544a080a90bda) (w 0xd9424183090376 0x275c12c851f0e4a 0x1f7c4c389cb12b6 0x16c32d86730faa)) (q (w 0x2474073894911ee 0xdc45f85fb001e 0x235c01180010082 0x28406782dc8003) (w 0xddc2eb81190382 0x1b544b38ccb0f7a 0x1dfc3c2897b0e56 0xf22011c2b90f16)))) (q (q (q (w 0x7d459183dd05ee 0x28435f80651522 0x335c08c870f0e1a 0x1c144c38a8f0f7a) (w 0x1dfc3c187850e56 0x5ec24585970f16 0x20201bc0f301da 0x189c1fc807d00da)) (q (w 0x134426a837b0bba 0x23dc52e80c30b9e 0x11a44a081cb121a 0x20bc66b895108ce) (w 0x3c48e89870106 0x2124484404192ce 0x203c1b2807b0d2e 0x23dc018809b0776))) (q (q (w 0x72c48683331292 0x5b466b80d10bae 0x39c0258119126e 0x20bc3c089650082) (w 0x1dfc4b389870106 0x147446b84691282 0x1e143de80010916 0x3c48e89510b2e)) (q (w 0x92018c00101ee 0x3c48e81e30ca6 0xd34000402591ae 0x96018802512aa) (w 0x11a44a0801116d1 0x36b2018c91d12a2 0x5541b282210ba2 0x25544708219077a))))))) (q (q (q (q (q (q (w 0xc41a688d7026a 0x41998025117e 0xdc0114025801e 0x44a488f70b2e) (w 0x5ec245800f123a 0x3da011c951004a 0x20bc0b68023046e 0x247400088d705ae)) (q (w 0xfe40454023801e 0x4f2018c96709aa 0x2a441ee80210a22 0x56c2dd8065019e) (w 0x124c2838099105e 0x1c2c01880e700ee 0x1ef476f81f10232 0x259c4c38467151e))) (q (q (w 0x165c3bf87830f0a 0x252447b89550656 0x94245800111ae 0x254423489410c96) (w 0x8c45f800f123a 0x1dfa010c001069a 0x12341c88d670ace 0x554407801900ce)) (q (w 0x86411480e7108e 0x235c47b895500b6 0x22fc010834d0bf6 0x247400080250046) (w 0x273c6f24001801e 0x1984731402182ce 0x26dc1ce8483019e 0xd046f28021017a)))) (q (q (q (w 0x3cc076837102ce 0x252447b80218b46 0x8e0078001123a 0x149c3bf86a10021) (w 0x250424581670682 0x22fc000895108d2 0x46007891d0046 0x232012cec91185)) (q (w 0x5640c0830f020a 0x3640c440318c96 0x2bc0908091006f 0x203c23e816b00ea) (w 0xe8c6e2852704e2 0x10675d87310efe 0x482025c0ff072d 0x203c0b58075006e))) (q (q (w 0x684025877f1b8a 0x250402083650612 0x20bc48680ff0062 0x59c1a084050b56) (w 0x44007891d0002 0x359a018c023117e 0x15201bc067091a 0x52422a8501008a)) (q (w 0x37c47c809102a2 0x2852020c16b01b2 0x170c3608193136a 0x71431584ad01ea) (w 0x259c76a813b12ae 0x10140b380231292 0xc41a0802506d6 0x116000800f123a))))) (q (q (q (q (w 0x12e6e289cd0ce9 0x24da02acd831295 0x133c5b884a31bee 0x1542008061008e) (w 0x1b5438280190ace 0x124c020896706e6 0x3fc4618365012e 0x1cec1d38271117e)) (q (w 0x39cc0228d530f16 0x252401180110bf6 0x12c407816b11ee 0x101441780310682) (w 0xe844aa85ab121a 0x247428e800102ce 0x77476e4019801e 0x10e40db8936808f))) (q (q (w 0x48c09781bb003e 0xb3406284cb0626 0x11c0df80b30962 0x10404b84930032) (w 0x16ac1d08955121a 0x1c143c089410c96 0x59c1d3827106d6 0x1cec4618365012a)) (q (w 0x39cc0228d530f16 0x3fc47b89490022 0x203c0b58023117e 0x247401883410096) (w 0x14740008405105e 0xdbc0df4019801e 0x3ba42a1827f0872 0x6e4037806b0b92)))) (q (q (q (w 0x230c1b280950032 0x5ac6a9878b0e76 0x2504325804b101e 0x255407f8e73008a) (w 0x16ac1d0882f121a 0x22fc0b38341080a 0x1474007891d0046 0x600080310022)) (q (w 0xda008c06f0631 0xda4573401982d2 0x16ac285401f82ce 0x4495800f123a) (w 0x8e00988c68003 0x6fa009c01311a9 0x126c0054031807e 0x10627880008017))) (q (q (w 0x11600084f10045 0x18a00fc3ff003d 0x11402089070042 0x40078053197a) (w 0x24145d180628043 0x13cc0884041800e 0x3c0008021008b 0x600780530b56)) (q (w 0x5fa007c67d123d 0x3c48840218a1a 0x162778004801f 0x442023c4e51191) (w 0xf1c706404b89de 0x156000825f0296 0x25da02dc10708e5 0x25042ee815702ee)))))) (q (q (q (q (q (w 0x122c23483711c62 0x1a94000821302ce 0xbb42788951117e 0x97c02a835505a2) (w 0xdca02ac00101c2 0xcdc3c585c10e76 0xbc291845d068a 0xbe0b3802115ca)) (q (w 0x1cc403f86231501 0x29945c289b70be2 0x59c1b883330426 0x36ac34540618002) (w 0x16040b3802f00c2 0xdc42e485fb1282 0x23a030c0551746 0x3b5409086fb00be))) (q (q (w 0xc2441781bb02d6 0x211c012836506ea 0x250400c880f08de 0xccc00cc0010012) (w 0x13c403088bf037a 0x96000805501c2 0x250405281671435 0x2544143848b08d2)) (q (w 0x13c4000802500aa 0x4a012c04b00a6 0x235c57481d108d2 0x101c2728053004a) (w 0xdc42a880010006 0x902012c0470027 0x235a012c02509ca 0xc01280050026)))) (q (q (q (w 0x25ac2c140058002 0x4e0e188c30e62 0x432680e100b5 0x16411888dc804b) (w 0x132023c1a10346 0x24740de83330032 0xc46b80e1004a 0x12c0008005117e)) (q (w 0x13c400288bf004a 0x13c06b81be800b 0x84c17f803902be 0x383407c83b7078e) (w 0x40a5825f0b92 0xb1c69a82c88033 0x5c11c81d302ce 0x432d814b04be))) (q (q (w 0x6fc03981ea804b 0x12ec06580250073 0x52c12f800504f2 0x6600c84070002) (w 0x5c410981370415 0x5c11c805906b2 0x5dc10940258002 0xe403981e700b2)) (q (w 0x413c8025037e 0x6940dd81e0804b 0x2cbc29482710efe 0x177c1b8848b02ce) (w 0x2244a088bf12a2 0x97c203802502ae 0x14741ca80190d66 0xdc400a40258002))))) (q (q (q (q (w 0x6401288bf12a2 0x101c20688be802b 0x96682820a8033 0x2bc43128e170f15) (w 0x184c01a404b8f2e 0x38342af80110466 0x18f412682c70dc6 0x4600085c9000a)) (q (w 0x1c243c083d91691 0x59c64f83671aa6 0x51c399403586e2 0x35c0df803f006a) (w 0xfe00080c701ba 0x46000801105d5 0x18ac160840310c1 0x29944fa80130e66))) (q (q (w 0x5ac01f80110666 0x12c41781f9101e 0x25240b38c9f03ee 0x70c002890d06e2) (w 0xf6424184468023 0x1c242cf87810272 0x354c1b98035066e 0x327c53283670e2e)) (q (w 0x3712009c37102ce 0xd603382850622 0x962f882130049 0x1cd40b58aa3107d) (w 0xfc417880f010a 0xd40c681b30026 0x70c00881f70096 0x19b44a485fb0a8e)))) (q (q (q (w 0x59c002890d06e2 0x159401240118002 0x444a0819f0052 0x1445f80190b92) (w 0x247400080150ffe 0x25441438abe8023 0x2b22009c8bf06e2 0x122c00987391396)) (q (w 0x4600a801112a2 0x37406b80310e59 0x235a009c001018e 0x400880158006) (w 0x22fc02181968023 0x540088005121a 0x1c4448540118002 0x4401e8407000a))) (q (q (w 0xb4c00f8022802b 0x662758053000a 0x13ac02980150396 0x1e445b401f8022) (w 0x14c00c801f0286 0x4400a800709d6 0x1402840158002 0x7200cc011002a)) (q (w 0x6600880190396 0x14a00ec4eb0021 0x6445b801d08d2 0x4600a8011000e) (w 0x240200ac19700a5 0x6600880050be6 0x66200ec00105a1 0x4176401f8002)))))))) (q (q (q (q (q (q (w 0x9600080e28047 0xb1a014c0010589 0x450140318002 0xf60008350806b) (w 0x84a01fc00106b9 0x4161404b8002 0x14600081f2809f 0x11ba02ac00101b5)) (q (w 0x4240405b8002 0x186000848880bf 0xeba032c0010149 0x426340678002) (w 0x1b600084d280d7 0x382037c001071d 0x400440718002 0x1d600085028013))) (q (q (w 0x2e203bc0010879 0x412f40798002 0xe000800280f7 0xaa03ec00102c1) (w 0x413c402b8002 0x20600081e880ff 0x6f2026c0010099 0x408540838002)) (q (w 0x2260008114810b 0x43a045c00105d5 0x4043408d8002 0x23e00081d6810f) (w 0x572048c0010255 0x81400740018002 0x3e0088019032e 0x235a04ac2550221)))) (q (q (q (w 0x13cc2748053186a 0xc400e80c7012a 0xe400b823903a6 0x158c008800300fe) (w 0x3c00c814b00f6 0x25600880948073 0x12940e183ff0521 0x254274805306e2)) (q (w 0x235a01cc0190072 0xc04a803909e6 0x24a427989508073 0x24aa01cc0390022) (w 0xe40088923000e 0x25e27480528073 0xe400c8043032e 0xe400184f311ae))) (q (q (w 0xe600280908033 0x10e45984f3117d 0x25200cc0110032 0xc46b409189d2) (w 0x25041b881ac8133 0xc01c865b11ae 0x14029832b1176 0x13cc04880190bf6)) (q (w 0x30446b4039812a 0x1419588bb0006 0x25600c80390122 0x3c00c80c10071) (w 0x26c2d681d08137 0x24401c809500a6 0x10a007c019001e 0x11a007c00f0022))))) (q (q (q (q (w 0x1448580770296 0x3c026808100f6 0x65c0e780528023 0x101c02581630022) (w 0x6600780810052 0x1ec02d807f037d 0x3c0468039801e 0x1de61a80528087)) (q (w 0x13406380110086 0xe2008c019001e 0x1ec0a58019808e 0x254201cc00f0102) (w 0xe446a80870c8e 0x4600780810022 0x23fa01cc0051219 0x24002890508d2))) (q (q (w 0x460218011001e 0x11e00880430029 0x10c02680c700ed 0x26400780470022) (w 0x440a280188023 0x46007807b0102 0x3c00280490071 0x43be806e8033)) (q (w 0x1934015805b108e 0xe54495800f0032 0x1254005401989d2 0x13ac00c400b8156) (w 0x1419588ba8033 0xd2408f40438032 0x10e021800f0056 0x271400f893b0025)))) (q (q (q (w 0x1f9c19983ff07f6 0xa4631811f1516 0x65c252802b0012 0x14024801900a6) (w 0x7a009c043001e 0x14a021c0c70666 0x10c57a40478032 0x196c0078029109a)) (q (w 0x2c4c0d34043832e 0x48411188dd0612 0x5bc3b0801f007e 0x10c088882f108e) (w 0xe5400880090052 0x65c00980190056 0x3c02d84a5004e 0x122008c0470072))) (q (q (w 0x4e0078011000a 0x4402180190089 0x3c01580470026 0x13ac009c0990023) (w 0x10a00cc0111192 0x366435388cb0316 0x6400780130c8e 0x23940088005118e)) (q (w 0x640078009119e 0x31c366401f8022 0x16c3e8803d07fe 0x2446780130c8e) (w 0x231c00c801f001e 0x160018011000a 0x6fa004c49500f1 0x72007c06d00a2)))))) (q (q (q (q (q (w 0x3a008c02500fa 0xc240b181a10096 0x3e01480850446 0x148c3c086231df1) (w 0x24dc45f83711b52 0x24ac1018167000a 0x149c4d98cd68027 0x4e00988d68033)) (q (w 0xd94083865100dd 0x235c015864d0002 0x247410180131256 0x6fc03e80228003) (w 0x2009c06d00e2 0x602984eb0006 0x15a00ec005126d 0x446b837102ce))) (q (q (w 0x2c440258012803f 0x203c0dc816b083e 0x1dfc2938dc508fa 0x59c1b8801f1d76) (w 0x14000807111ae 0x42038197121a 0x8e20688d6803f 0x19a00fc951003e)) (q (w 0x224025820b0062 0x104a00dc1590036 0xa042bc85c108ba 0x274412581770be2) (w 0xccc02580191c62 0x5c4078013091a 0xdc40ac801b0372 0x133446b894102ce)))) (q (q (q (w 0x24340028001003e 0x25440008197080e 0xdd413e40138046 0x3c02f882f1282) (w 0x20c00683330096 0x243445f802b011e 0x4203819711ae 0x2294184400f8026)) (q (w 0x154058401782c6 0x82c03083230612 0x20c01f800d002e 0x5e0148071011e) (w 0x17ac2df804f0ea9 0x32746b580b50f02 0x21342918d371ca6 0x14fc00b890d094a))) (q (q (w 0xac49b89490cb6 0x5e00288d7117e 0x211c03e807300b1 0x6043258159061e) (w 0x22fc01480171282 0x4c000800f12a2 0x21aa009c4f1001f 0x4c16988c706e2)) (q (w 0x5e00084cd002a 0x5400b84f100c5 0x5e000800f099a 0x443681cb118d) (w 0x74200dc0170026 0x18c43688cd07da 0x4c000801f800a 0x3e00780170036))))) (q (q (q (q (w 0x153431f818d0115 0x1a2c1eb85af00d6 0x4e32c86210262 0xdc4009833315c9) (w 0x4e5b1896502ce 0xbc00982af13d5 0xd449b83711746 0x4e0028001032e)) (q (w 0x18cc00582690249 0xa64014806b1b0a 0x2c00480208017 0x158c01b88ab101e) (w 0x14041804b126e 0x45c10f869c8013 0x17c614882f01ce 0xb40048941148e))) (q (q (w 0x12c0d4803b0066 0xac0418075007e 0xd400988bf0052 0x3c203895111ae) (w 0x24340028001032e 0x235a004c001032e 0x26004800b90da 0x54020401389e2)) (q (w 0x24009886d099a 0x231a007c001001e 0x4c00788cd1ec6 0x140008009000e) (w 0xf6c05b40078006 0x18840fd86090a96 0x261c3de89eb149a 0x1e043bf878512ca)))) (q (q (q (w 0x1a429380190bce 0x25240b3848b00ba 0x1ffc00385fb003a 0x2646b837105e2) (w 0x3402f84691281 0x1c20380830096 0x2445f80290022 0xe04399400d8002)) (q (w 0x291c1d1882f0e62 0x634234894100ca 0x20c03a83330096 0x740148cbd080e) (w 0x235c00682870056 0x400488bf000e 0x2c0008197121a 0x24a005c4f10013))) (q (q (w 0x42668007002a 0x72c049400d8016 0x7c003800b0002 0x3400580090002) (w 0x426681110006 0x2003c4ef0003 0x1449b800989e6 0x2e04b8000800b)) (q (w 0x626681730001 0x243425283490b51 0x101c002865b000e 0xc46b800b0002) (w 0x12 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h46 h47 h52 h58 h59 h63 h64 h76 h92 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u36 Z1774 36),Z2875⟩,⟨⟨Z285,Z4027,Z285,Z285⟩,Z1196,(R u36 Z2017 36),Z3200⟩,⟨⟨(R u76 Z545 76),Z4115,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1367 u59 59),(R u101 Z2317 101),Z3512⟩,⟨(R u21 (R u1 Z847 1) 21),Z1580,Z2674,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3970,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1069 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u57 Z2923 57)⟩,⟨⟨Z359,Z4045,Z359,Z359⟩,Z1222,(R Z2059 u100 100),Z3304⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4133,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u85 Z1475 85),(R (R (R Z2457 u44 44) u46 46) u47 47),Z3572⟩,⟨Z920,(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),(R (R Z2141 u44 44) u58 58),Z3326⟩,⟨⟨(R (R u14 Z697 14) u46 46),(R Z4151 u60 60),(R (R u14 Z697 14) u46 46),(R (R u14 Z697 14) u46 46)⟩,(R u14 Z1512 14),Z2511,Z3651⟩,⟨Z944,Z1656,Z2775,Z3831⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4008,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u76 Z501 76),Z4084,(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1314 u28 28) u58 58),Z2222,Z3424⟩,⟨Z787,(R Z1550 u78 78),(R Z2593 u122 122),Z3710⟩,⟨Z984,(R u36 Z1727 36),Z2812,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u92 92),Z1791,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z308,(R Z4031 u60 60),Z308,Z308⟩,Z1201,Z2025,(R Z3207 u122 122)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,(R Z1388 u92 92),Z2367,Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),Z1587,Z2680,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,Z1226,(R u57 Z2074 57),Z3308⟩,⟨⟨(R u14 Z622 14),Z4137,(R u14 Z622 14),(R u14 Z622 14)⟩,(R u85 Z1487 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3578⟩,⟨Z924,Z1634,(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨(R u14 Z465 14),Z4069,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u121 Z1271 121),(R u108 Z2154 108),Z3330⟩,⟨⟨Z771,(R Z4156 u60 60),Z771,Z771⟩,(R u14 Z1516 14),Z2551,Z3656⟩,⟨Z959,(R u37 (R u1 Z1672 1) 37),Z2790,Z3837⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4012 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1169 85),(R Z1983 u47 47),(R u121 Z3150 121)⟩,⟨⟨Z524,Z4088,Z524,Z524⟩,(R (R Z1337 u92 92) u122 122),(R u108 (R u76 Z2256 76) 108),Z3465⟩,⟨Z797,Z1556,(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z990,Z1737,(R u63 Z2823 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1812 u100 100),Z2900⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,Z1214,Z2031,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z564,Z4124,Z564,Z564⟩,(R Z1392 u92 92),(R Z2379 u78 78),Z3545⟩,⟨Z896,(R Z1603 u127 127),Z2688,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1230,(R u121 Z2100 121),(R Z3314 u127 127)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4142,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1496,(R u108 Z2472 108),Z3614⟩,⟨Z928,Z1641,Z2764,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1936 101),(R u108 Z3084 108)⟩,⟨⟨(R u14 Z477 14),Z4073,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1282,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3337⟩,⟨⟨Z775,(R Z4162 u60 60),Z775,Z775⟩,Z1527,(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨Z969,(R u101 (R u65 Z1698 65) 101),Z2794,Z3866⟩⟩,⟨⟨⟨Z179,Z4018,Z179,Z179⟩,Z1182,(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,Z1341,(R u108 (R u76 Z2265 76) 108),Z3495⟩,⟨Z811,(R u63 Z1560 63),Z2636,Z3722⟩,⟨(R (R Z1011 u28 28) u52 52),Z1758,Z2839,Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,(R u85 Z1064 85),(R u36 Z1825 36),Z2908⟩,⟨⟨Z343,Z4041,Z343,Z343⟩,Z1218,Z2052,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4128,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u21 Z1456 21),Z2426,Z3566⟩,⟨Z901,Z1609,(R Z2697 u100 100),Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z434 65),Z4059,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),Z2117,Z3319⟩,⟨⟨(R u14 Z688 14),Z4146,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u14 Z1506 14),(R u108 Z2480 108),Z3618⟩,⟨Z934,Z1648,Z2768,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z3105⟩,⟨⟨(R u76 Z489 76),Z4077,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2197 108),Z3351⟩,⟨(R u14 Z780 14),Z1539,(R Z2588 u122 122),Z3672⟩,⟨Z980,(R u36 Z1723 36),Z2803,Z3875⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,Z1191,(R u101 Z1999 101),Z3186⟩,⟨⟨(R u76 Z541 76),(R Z4098 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2299 u46 46) u47 47),Z3506⟩,⟨Z823,(R u63 Z1569 63),Z2643,Z3737⟩,⟨(R (R Z1015 u28 28) u52 52),Z1765,(R Z2858 u127 127),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1025,(R u36 Z1775 36),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4028,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1197,(R u36 Z2022 36),Z3204⟩,⟨⟨(R u76 Z546 76),Z4116,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1378,(R u101 Z2320 101),Z3514⟩,⟨(R u21 (R u1 Z849 1) 21),Z1582,Z2675,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u57 Z2924 57)⟩,⟨⟨Z378,Z4046,Z378,Z378⟩,Z1223,Z2064,Z3305⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R u85 Z1481 85),(R (R (R (R Z2458 u44 44) u46 46) u47 47) u64 64),Z3574⟩,⟨Z921,(R Z1630 u64 64),(R u37 (R u21 Z2719 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u37 Z1912 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1256,(R (R Z2142 u46 46) u58 58),Z3327⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,Z1513,(R u121 Z2516 121),Z3652⟩,⟨Z945,(R Z1657 u92 92),Z2776,Z3832⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4009,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,Z1319,(R u108 Z2252 108),Z3428⟩,⟨(R u14 Z791 14),(R Z1551 u78 78),Z2594,Z3712⟩,⟨Z985,(R u36 Z1728 36),Z2813,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u92 92),Z1808,Z2887⟩,⟨⟨Z309,Z4032,Z309,Z309⟩,Z1202,(R u36 Z2028 36),(R Z3209 u122 122)⟩,⟨⟨Z555,Z4120,Z555,Z555⟩,(R Z1389 u92 92),Z2369,Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1591,Z2682,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3976,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,Z1227,(R u57 Z2076 57),Z3309⟩,⟨⟨(R u14 Z625 14),(R Z4138 u60 60),(R u14 Z625 14),(R u14 Z625 14)⟩,(R u85 Z1488 85),(R u108 Z2462 108),Z3579⟩,⟨Z925,Z1635,(R u101 (R u85 Z2745 85) 101),Z3811⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u101 Z1933 101),(R u121 Z3040 121)⟩,⟨⟨(R u14 Z466 14),Z4070,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u121 Z1274 121),(R Z2168 u122 122),Z3331⟩,⟨⟨Z772,(R Z4157 u60 60),Z772,Z772⟩,(R u14 Z1517 14),(R (R Z2562 u52 52) u58 58),Z3658⟩,⟨Z962,(R u37 (R u1 Z1677 1) 37),Z2791,Z3840⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4013,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R Z3155 u127 127)⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R u76 Z2259 76) 108),Z3467⟩,⟨(R u76 Z808 76),(R u63 Z1557 63),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨Z992,Z1755,(R u63 Z2824 63),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R Z1813 u100 100),Z2902⟩,⟨⟨Z332,Z4037,Z332,Z332⟩,Z1215,Z2045,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4125,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1393,Z2412,Z3557⟩,⟨Z897,(R Z1605 u127 127),Z2691,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨Z406,Z4056,Z406,Z406⟩,Z1231,(R u121 Z2102 121),(R Z3315 u127 127)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4143,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1500,(R u108 Z2473 108),Z3615⟩,⟨Z929,Z1642,Z2765,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u108 Z3086 108)⟩,⟨⟨(R u14 Z478 14),Z4074,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1288,(R (R Z2194 u44 44) u59 59),Z3338⟩,⟨⟨Z776,Z4163,Z776,Z776⟩,Z1530,Z2571,Z3665⟩,⟨Z970,(R u101 (R u65 Z1703 65) 101),Z2796,Z3868⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4019,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1187,(R u101 Z1996 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z532,Z4095,Z532,Z532⟩,Z1353,(R u108 (R u76 Z2268 76) 108),Z3500⟩,⟨Z813,(R u63 Z1562 63),Z2639,Z3724⟩,⟨(R Z1012 u52 52),(R Z1759 u100 100),Z2842,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u36 Z1831 36),Z2909⟩,⟨⟨Z344,Z4042,Z344,Z344⟩,Z1219,Z2053,Z3301⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4129,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u21 Z1458 21),(R Z2429 u127 127),Z3568⟩,⟨Z902,Z1620,(R Z2698 u100 100),Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),Z1905,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4060,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3321⟩,⟨⟨(R u14 Z692 14),Z4148,(R u14 Z692 14),(R u14 Z692 14)⟩,Z1507,Z2485,Z3619⟩,⟨Z936,(R Z1653 u92 92),Z2769,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1145 21),(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2202 108),Z3390⟩,⟨(R u14 Z781 14),Z1541,(R Z2589 u122 122),Z3680⟩,⟨Z981,(R u36 Z1724 36),Z2804,Z3876⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4024,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1193,(R u101 Z2000 101),Z3193⟩,⟨⟨(R u76 Z542 76),Z4099,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),Z3508⟩,⟨Z830,(R u63 Z1571 63),Z2644,Z3739⟩,⟨Z1016,(R u36 Z1770 36),Z2859,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,Z1782,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4029,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1199,(R u36 Z2023 36),(R Z3205 u122 122)⟩,⟨⟨(R u76 Z547 76),Z4117,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1381,Z2358,Z3515⟩,⟨(R u85 (R u65 Z862 65) 85),Z1584,Z2677,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨⟨Z379,(R Z4047 u60 60),Z379,Z379⟩,Z1224,(R u57 Z2067 57),Z3306⟩,⟨⟨(R u14 Z619 14),Z4135,(R u14 Z619 14),(R u14 Z619 14)⟩,(R u85 Z1482 85),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3575⟩,⟨Z922,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3991,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R u121 Z3028 121)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R u121 Z1265 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3328⟩,⟨⟨(R Z747 u47 47),Z4154,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u14 Z1514 14),Z2537,Z3653⟩,⟨Z946,(R Z1658 u92 92),Z2777,Z3833⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4010,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨(R Z510 u78 78),Z4086,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1331,(R u108 (R u76 Z2253 76) 108),Z3452⟩,⟨(R u14 Z792 14),Z1553,Z2607,Z3713⟩,⟨Z988,Z1729,(R u63 Z2814 63),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),Z1810,Z2890⟩,⟨⟨(R Z323 u5 5),Z4034,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1206,(R u36 Z2029 36),(R Z3210 u122 122)⟩,⟨⟨Z557,(R Z4121 u60 60),Z557,Z557⟩,(R Z1390 u92 92),Z2372,Z3524⟩,⟨Z883,Z1596,Z2684,Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3977,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4052,Z403,Z403⟩,Z1228,(R u57 Z2080 57),Z3310⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,(R u85 Z1490 85),(R u108 Z2466 108),Z3589⟩,⟨Z926,Z1636,(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u121 Z3041 121)⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,(R u121 Z1277 121),Z2170,Z3333⟩,⟨⟨Z773,Z4158,Z773,Z773⟩,(R u14 Z1519 14),(R (R Z2563 u52 52) u58 58),Z3660⟩,⟨Z967,(R u37 (R u1 Z1678 1) 37),Z2792,Z3854⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4014,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z3158⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,(R Z1339 u122 122),(R u108 Z2261 108),Z3488⟩,⟨(R u76 Z809 76),Z1558,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨Z1001,Z1756,Z2829,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u36 Z1819 36),Z2906⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,Z1216,Z2047,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z596 76),Z4126,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1447,Z2417,Z3563⟩,⟨Z898,Z1606,(R Z2694 u100 100),Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z408 1),Z4057,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1232,(R u121 Z2106 121),Z3317⟩,⟨⟨(R u14 Z677 14),Z4144,(R u14 Z677 14),(R u14 Z677 14)⟩,Z1501,(R u108 Z2474 108),Z3616⟩,⟨Z930,Z1646,Z2766,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),(R u101 Z1938 101),(R u108 Z3095 108)⟩,⟨⟨Z479,Z4075,Z479,Z479⟩,Z1294,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3339⟩,⟨⟨Z777,(R Z4165 u60 60),Z777,Z777⟩,Z1533,Z2574,Z3668⟩,⟨Z971,(R u101 (R u65 Z1704 65) 101),Z2797,Z3873⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4020,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1188,(R u101 Z1997 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R Z533 u12 12),Z4096,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1355,(R u108 (R Z2270 u100 100) 108),Z3501⟩,⟨(R u76 Z820 76),(R u63 Z1563 63),Z2641,Z3733⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1760 u100 100),Z2851,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3966,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2910⟩,⟨⟨Z346,Z4043,Z346,Z346⟩,Z1220,Z2057,Z3302⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4130 u60 60),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u21 Z1461 21),Z2435,Z3569⟩,⟨Z903,(R Z1627 u28 28),(R Z2699 u100 100),Z3784⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R (R Z2139 u44 44) u46 46),Z3322⟩,⟨⟨(R (R u14 Z693 14) u46 46),Z4149,(R (R u14 Z693 14) u46 46),(R (R u14 Z693 14) u46 46)⟩,(R u14 Z1510 14),Z2488,Z3620⟩,⟨Z941,(R Z1654 u92 92),Z2770,Z3829⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R u85 Z1156 85),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z499 76),Z4082,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2205 108),Z3397⟩,⟨Z785,Z1544,(R Z2591 u122 122),Z3707⟩,⟨Z982,(R u36 Z1725 36),Z2806,Z3877⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4025,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1194,Z2011,Z3194⟩,⟨⟨(R u76 Z543 76),Z4100,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2310 101),Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1572 63),Z2645,Z3756⟩,⟨Z1018,(R u36 Z1771 36),Z2862,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),Z1785,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z305,Z4030,Z305,Z305⟩,Z1200,(R u36 Z2024 36),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z548 76),Z4118,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1384,Z2361,Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),Z1585,Z2678,Z3762⟩⟩,⟨⟨⟨Z61,Z3973,Z61,Z61⟩,Z1076,(R u101 Z1889 101),(R u57 Z2926 57)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1225,(R u57 Z2070 57),Z3307⟩,⟨⟨(R u14 Z621 14),Z4136,(R u14 Z621 14),(R u14 Z621 14)⟩,(R u85 Z1484 85),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3577⟩,⟨Z923,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R Z1931 u46 46),(R u121 Z3029 121)⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,(R u121 Z1268 121),(R u108 Z2147 108),Z3329⟩,⟨⟨(R Z749 u47 47),Z4155,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1515,Z2541,Z3654⟩,⟨Z956,(R u37 (R u1 Z1666 1) 37),Z2778,Z3835⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4011 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1168 85),(R u37 Z1974 37),(R u121 Z3138 121)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2255 108),Z3458⟩,⟨(R u14 Z793 14),Z1554,(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨Z989,Z1732,(R u63 Z2815 63),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3915 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u92 92),Z1811,Z2894⟩,⟨⟨(R Z326 u5 5),Z4035,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1213,(R u36 Z2030 36),(R u63 Z3226 63)⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,(R Z1391 u92 92),(R Z2377 u78 78),Z3525⟩,⟨Z894,(R Z1601 u127 127),Z2686,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1082 21),(R u101 Z1894 101),(R u121 Z2935 121)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,Z1229,(R u121 Z2096 121),(R Z3311 u127 127)⟩,⟨⟨Z657,Z4141,Z657,Z657⟩,(R u85 Z1493 85),(R u108 Z2467 108),Z3613⟩,⟨Z927,Z1640,Z2753,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1935 101),(R Z3050 u127 127)⟩,⟨⟨(R u14 Z476 14),Z4072,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3335⟩,⟨⟨Z774,Z4159,Z774,Z774⟩,(R u14 Z1520 14),(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨Z968,(R u101 (R u65 Z1692 65) 101),Z2793,Z3861⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4017,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1180,(R u101 Z1987 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z530,Z4093,Z530,Z530⟩,(R (R Z1340 u92 92) u122 122),(R u108 (R u76 Z2262 76) 108),Z3491⟩,⟨(R u76 Z810 76),Z1559,Z2630,Z3721⟩,⟨(R Z1010 u28 28),Z1757,Z2838,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u36 Z1822 36),Z2907⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,Z1217,Z2051,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4127,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,(R u21 Z1449 21),Z2421,Z3564⟩,⟨Z899,Z1608,(R Z2696 u100 100),Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1104 85),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,Z2112,Z3318⟩,⟨⟨(R u14 Z683 14),(R Z4145 u60 60),(R u14 Z683 14),(R u14 Z683 14)⟩,(R u14 Z1503 14),(R u108 Z2478 108),Z3617⟩,⟨Z932,Z1647,Z2767,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),(R u101 Z1939 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u76 Z488 76),(R Z4076 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1305,(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨(R u14 Z779 14),Z1537,Z2580,Z3670⟩,⟨Z972,Z1712,Z2802,Z3874⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4021,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1189,(R u101 Z1998 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u76 Z539 76),(R Z4097 u60 60),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1358,(R u37 Z2294 37),Z3505⟩,⟨(R u76 Z822 76),(R u63 Z1566 63),Z2642,Z3735⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z1761 u100 100),(R Z2856 u127 127),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3968,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1068 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2911⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,(R Z2058 u100 100),Z3303⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4131,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1470,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z3570⟩,⟨Z906,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3786⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z447 65),(R Z4062 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨(R (R u14 Z694 14) u46 46),Z4150,(R (R u14 Z694 14) u46 46),(R (R u14 Z694 14) u46 46)⟩,Z1511,(R u57 Z2490 57),Z3641⟩,⟨Z943,(R Z1655 u92 92),Z2771,Z3830⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z500 76),Z4083,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1313 u58 58),Z2214,Z3399⟩,⟨Z786,(R Z1547 u78 78),(R Z2592 u122 122),Z3708⟩,⟨Z983,(R u36 Z1726 36),(R u63 Z2811 63),Z3878⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4026,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1195,(R u36 Z2016 36),Z3199⟩,⟨⟨(R u76 Z544 76),Z4114,(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3510⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z1573 63),Z2646,Z3758⟩,⟨Z1021,(R u36 Z1773 36),Z2863,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
