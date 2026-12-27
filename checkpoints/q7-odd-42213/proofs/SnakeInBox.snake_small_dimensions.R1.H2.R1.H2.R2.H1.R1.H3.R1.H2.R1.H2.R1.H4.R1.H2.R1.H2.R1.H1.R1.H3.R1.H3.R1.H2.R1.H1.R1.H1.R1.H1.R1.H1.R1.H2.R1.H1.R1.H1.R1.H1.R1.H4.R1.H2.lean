import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (lf 3288703013) (lf 14832771277) (lf 13429788191944845393964)) (node (node (lf 110510650499205) (lf 13422362652) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 5704933395) (lf 679987)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 11658617006051033448476) (lf 6241869851) (lf 3482023)) (node (node (lf 29140078370853) (lf 15435915366) (lf 29140078370853) (lf 29140078370853)) (lf 56630687899719) (lf 17114587355) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 5302181903) (lf 69826572574799)) (node (node (lf 13892968591) (lf 1335363) (lf 13892968591) (lf 13892968591)) (lf 846776247694688404) (lf 1531270608053633044) (lf 114248139091603012690067514)) (node (node (lf 153933104447496) (lf 14362894422) (lf 153933104447496) (lf 153933104447496)) (lf 17114325179) (lf 53332555816989) (lf 3490073)) (node (node (lf 56628003282983) (lf 17047683198) (lf 56628003282983) (lf 56628003282983)) (lf 7896134315035445444742) (lf 123709890961617) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 53331750412361) (lf 140203773255855)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 1499305) (lf 1540282755446358038) (lf 139105067180253)) (node (node (lf 51129505521685) (lf 123158724870216) (lf 51129505521685) (lf 51129505521685)) (lf 1564833) (lf 139103322218715) (lf 3227941)) (node (lf 8486285992611741450374) (lf 119310502125705) (lf 15839297700) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686289) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 5704425477) (lf 139649252048936) (lf 5704425477) (lf 5704425477)) (lf 12819341499) (lf 136903762043093) (lf 140204511707358)) (node (node (lf 53328528777233) (lf 139652204838996) (lf 53328528777233) (lf 53328528777233)) (lf 46734143692805) (lf 69825364451415) (lf 3309867)) (node (lf 97318121808009) (lf 1695939) (lf 62129454243881) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 15906480325) (lf 139104396091597)) (node (node (lf 900812293645844612) (lf 15435874332) (lf 900812293645844612) (lf 900812293645844612)) (lf 33538661834789) (lf 14698586323) (lf 2056371)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 3178765)) (node (node (lf 10773096719422698307588) (lf 139653412798566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 56630687883271) (lf 17114587343) (lf 3309885))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 14027448519) (lf 69826438094895)) (node (node (lf 82209907429036952849055752) (lf 14227767331) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 34638307581975) (lf 121510599237829) (lf 17114816731)) (node (node (lf 1270046982634954770) (lf 15436636262) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1564847) (lf 53332555767885) (lf 3277083)) (node (lf 56628540203047) (lf 1646665) (lf 8302034753247350751392) (lf 3457353))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 53331750412305) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (lf 2039989) (lf 119311441748167) (lf 139105000063164)) (node (node (lf 85837127663781805736280084) (lf 131954818023496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222547104) (lf 139103322218701) (lf 3309863)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 13208364209916567371846) (lf 3473749))) (node (node (node (lf 40134925950983) (lf 117657408552976) (lf 40134925950983) (lf 40134925950983)) (lf 132503030800529) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 83418980840616371454885892) (lf 109963242962996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325083) (lf 123709622493385) (lf 1148555359906676926)) (node (node (lf 15100813457) (lf 15772336214) (lf 15100813457) (lf 15100813457)) (lf 13758963909) (lf 12913288357382577635406) (lf 3309873)) (node (lf 876589) (lf 1679437) (lf 909419) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 15906480269) (lf 16980484269)) (node (node (lf 94567664820356) (lf 16912449564) (lf 94567664820356) (lf 94567664820356)) (lf 1387141674136125460) (lf 8043744303020015894674) (lf 137454121795762)) (node (node (lf 118209782145159) (lf 16644489270) (lf 118209782145159) (lf 118209782145159)) (lf 139100905971885) (lf 14967070931) (lf 3358995)) (node (node (lf 11342749829) (lf 16912449643) (lf 11342749829) (lf 11342749829)) (lf 118211393167559) (lf 1585320401457348688) (lf 3309887))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 14966972615) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036613654) (lf 990910679573217428) (lf 2072701)) (node (node (lf 14698111123) (lf 2031683) (lf 14698111123) (lf 14698111123)) (lf 140200551866551) (lf 53332555702301) (lf 3440925)) (node (lf 88859811120685952352403462) (lf 44535120437257) (lf 1013430876934635680) (lf 3195211))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 11216124826914795126800) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 1946329107) (lf 116559507521576) (lf 1946329107) (lf 1946329107)) (lf 1531963) (lf 118211661586583) (lf 2089087)) (node (node (lf 999887088542466190) (lf 117661971955796) (lf 999887088542466190) (lf 999887088542466190)) (lf 811075) (lf 1135030266232520908) (lf 3424553)) (node (lf 10920688686960707141640) (lf 972891882211803272) (lf 127008828350631) (lf 3408215))) (node (node (node (lf 2751602697) (lf 139647641436176) (lf 2751602697) (lf 2751602697)) (lf 3691421747) (lf 132505178546321) (lf 1085498367919390896)) (node (node (lf 116558232961156) (lf 126455917625396) (lf 116558232961156) (lf 116558232961156)) (lf 1548349) (lf 1008925627905638600) (lf 3227907)) (node (node (lf 319523) (lf 139652339056726) (lf 319523) (lf 319523)) (lf 14295867589) (lf 123710025162959) (lf 3473717)) (node (lf 1417379) (lf 5436448781) (lf 1958123) (lf 3473761)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 6376005711) (lf 1957999)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (lf 12148170917) (lf 46734814781461) (lf 8389615707)) (node (node (lf 2214764553) (lf 13423370312) (lf 2214764553) (lf 2214764553)) (lf 69823216672815) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 16644964464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118210990497927) (lf 1585320401323032608) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14966972559) (lf 132507191861423)) (node (node (lf 1812111379) (lf 16107044899) (lf 1812111379) (lf 1812111379)) (lf 12282290327) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 33537319477275) (lf 17046683715) (lf 33537319477275) (lf 33537319477275)) (lf 17114325175) (lf 68725718491165) (lf 3244321)) (node (lf 127005875364007) (lf 12101532530700077023240) (lf 15839543492) (lf 3342667))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 16174686383) (lf 101553901283135817486237712) (lf 13577312605488510992464)) (node (node (lf 1946329093) (lf 11275165736) (lf 1946329093) (lf 1946329093)) (lf 4228341787) (lf 999917878962077846) (lf 1720444884832075838)) (node (node (lf 999903581216882830) (lf 15772319828) (lf 999903581216882830) (lf 999903581216882830)) (lf 1859779) (lf 69825498701915) (lf 3162411)) (node (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 127008761233574) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 12080021532) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 8855378520966094717072) (lf 1007699)) (node (node (lf 3691175943) (lf 16644472884) (lf 3691175943) (lf 3691175943)) (lf 33538661785629) (lf 1794139) (lf 3326211)) (node (node (lf 1368227) (lf 131956428636256) (lf 1368227) (lf 1368227)) (lf 7822338331541218279556) (lf 15101321423) (lf 3408183)) (node (lf 1532079) (lf 7315628109) (lf 68727060930637) (lf 3162467))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (lf 4094042157) (lf 15906513101) (lf 16980517101)) (node (node (lf 110512261111941) (lf 14227767324) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 6107619411) (lf 1666398938913718322)) (node (node (lf 10256777044238822162438) (lf 109963377180726) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 11658900734477227884572) (lf 6376087635) (lf 3514795)) (node (node (lf 24741763391493) (lf 131956831289446) (lf 24741763391493) (lf 24741763391493)) (lf 47833655336967) (lf 140202699579599) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 7449862223) (lf 69826572574767)) (node (node (lf 927837190414786694) (lf 1597603) (lf 927837190414786694) (lf 927837190414786694)) (lf 1499191) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 153933775552520) (lf 15033172035) (lf 153933775552520) (lf 153933775552520)) (lf 12819292335) (lf 68725718605909) (lf 3522841)) (node (node (lf 30239321546759) (lf 139654889193596) (lf 30239321546759) (lf 30239321546759)) (lf 8486430125394151096454) (lf 123709890961569) (lf 3375433))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 62127843434569) (lf 9372026984762366017742)) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (lf 2039991) (lf 1540278906820018198) (lf 139105067180221)) (node (node (lf 51131384602653) (lf 126457259802696) (lf 51131384602653) (lf 51131384602653)) (lf 1548465) (lf 139103053766869) (lf 3309861)) (node (lf 8486322024707295297670) (lf 119311039013061) (lf 1892455) (lf 3375445))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 16174686381) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 5704687637) (lf 100067638165556) (lf 5704687637) (lf 5704687637)) (lf 12685107379) (lf 123709622509769) (lf 140204511707326)) (node (node (lf 6509830161) (lf 123159664394326) (lf 6509830161) (lf 6509830161)) (lf 11953832472922519257092) (lf 69825364418639) (lf 3326251)) (node (lf 11342749833) (lf 1794255) (lf 57731273269289) (lf 3244381)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 13758931085) (lf 139104396091565)) (node (node (lf 9887797121270329483268) (lf 876572) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834773) (lf 14295916691) (lf 1859795)) (node (node (lf 12282159239) (lf 126456051843126) (lf 12282159239) (lf 12282159239)) (lf 12685058221) (lf 14967087323) (lf 3244301)) (node (node (lf 10773132750418740527108) (lf 16107044971) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98530627489893313900199942) (lf 9371954918371161194702) (lf 3211583))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 6493974569610265067656) (lf 14228414548) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396149973036711974) (lf 121510599237781) (lf 17114816699)) (node (node (lf 1270064576834273307) (lf 1925187) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 17114325167) (lf 68725987057749) (lf 3293467)) (node (lf 56628540137479) (lf 44535120453701) (lf 1013431976714764448) (lf 3490121))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 62125695672361) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 16711590057) (lf 119311441748119) (lf 139104999932092)) (node (node (lf 85837127663781805736230924) (lf 16644636744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 565315) (lf 139103053717709) (lf 3326247)) (node (lf 57727112241189) (lf 936859236700815496) (lf 13208364209916567371814) (lf 3490133))) (node (node (node (lf 1140924421) (lf 123154966773776) (lf 1140924421) (lf 1140924421)) (lf 16174686353) (lf 123709085556881) (lf 132507124990160)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 12550824091) (lf 136904298930389) (lf 3162371)) (node (node (lf 1843361) (lf 131955757547606) (lf 1843361) (lf 1843361)) (lf 14295834821) (lf 123710025195735) (lf 3375413)) (node (lf 483375) (lf 5436448837) (lf 876643) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 8707854109071898083468) (lf 15906480301)) (node (node (lf 112161729912964) (lf 17046683676) (lf 112161729912964) (lf 112161729912964)) (lf 1387137825643986964) (lf 1744981) (lf 2040024)) (node (node (lf 963870385950048390) (lf 138550679928886) (lf 963870385950048390) (lf 963870385950048390)) (lf 1135011022429913260) (lf 14967070875) (lf 3490067)) (node (node (lf 12148121765) (lf 16913358972) (lf 12148121765) (lf 12148121765)) (lf 127007486189767) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 16040714439) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388647) (lf 972894631594852500) (lf 68727731888189)) (node (node (lf 14698373275) (lf 2031811) (lf 14698373275) (lf 14698373275)) (lf 17114325179) (lf 68725987057693) (lf 3490077)) (node (lf 127005338443943) (lf 12101532530700077023300) (lf 1859683) (lf 3244363))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 53331750363153) (lf 62129856716849)) (node (node (lf 3556941843) (lf 117659019165736) (lf 3556941843) (lf 3556941843)) (lf 4228358203) (lf 999917878962176198) (lf 69827243532351)) (node (node (lf 999903581619568790) (lf 123159530176596) (lf 999903581619568790) (lf 999903581619568790)) (lf 1614019) (lf 1135030266232471756) (lf 3457321)) (node (lf 10920940892388331929636) (lf 745549) (lf 131407143297191) (lf 3424599))) (node (node (node (lf 4899086345) (lf 286748) (lf 4899086345) (lf 4899086345)) (lf 3959857203) (lf 132506252353681) (lf 132507124760752)) (node (node (lf 1237015) (lf 12080472116) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 1117012018962530504) (lf 3252619)) (node (node (lf 417827) (lf 126458870415456) (lf 417827) (lf 417827)) (lf 117111747289221) (lf 140202833862871) (lf 3506485)) (node (lf 1532077) (lf 6241755205) (lf 1925347) (lf 3490145)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 7449747535) (lf 69826572574823)) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (lf 12685058213) (lf 51132995510293) (lf 8389615675)) (node (node (lf 1261025489326342152) (lf 14227767363) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1432179320012849198) (lf 1810525) (lf 3408153)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 127007083520135) (lf 123710025212121) (lf 3342661))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 16040714383) (lf 140203773452495)) (node (node (lf 1812127763) (lf 16107462768) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 52232641470535) (lf 1711436586065559612)) (node (node (lf 33537051025429) (lf 17047249022) (lf 33537051025429) (lf 33537051025429)) (lf 17114325167) (lf 105180088500219139439820828) (lf 3277089)) (node (lf 127005338427527) (lf 12101532530700077006856) (lf 15839543460) (lf 3457357))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 123709085573321) (lf 13577312605488510992432)) (node (node (lf 3557007381) (lf 131952670539816) (lf 3557007381) (lf 3557007381)) (lf 8254906427) (lf 999917328870719638) (lf 1720444884831944766)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 53332690001999) (lf 3195179)) (node (lf 11342766245) (lf 1695949) (lf 130857387475110) (lf 3359067))) (node (node (node (lf 110510650499207) (lf 12214255644) (lf 110510650499207) (lf 110510650499207)) (lf 12550840499) (lf 1728595) (lf 1007667)) (node (node (lf 5838659591) (lf 138550545711156) (lf 5838659591) (lf 5838659591)) (lf 68723570810925) (lf 6376104027) (lf 3350935)) (node (node (lf 1466531) (lf 16644833376) (lf 1466531) (lf 1466531)) (lf 1630279) (lf 17114603743) (lf 3424567)) (node (lf 1925295) (lf 7315496973) (lf 68727060930605) (lf 3195235))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 14027432077) (lf 16175177933)) (node (node (lf 110512261177481) (lf 14362001436) (lf 110512261177481) (lf 110512261177481)) (lf 6863008549520194945170) (lf 5839151123) (lf 2056419)) (node (node (lf 12282159251) (lf 116560447045686) (lf 12282159251) (lf 12282159251)) (lf 12685107381) (lf 6376087579) (lf 3547567)) (node (node (lf 29139809902597) (lf 16644882534) (lf 29139809902597) (lf 29139809902597)) (lf 56629748359175) (lf 14967038159) (lf 3178813))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 7449731087) (lf 69826438291535)) (node (node (lf 44531361882121) (lf 13422362659) (lf 44531361882121) (lf 44531361882121)) (lf 34638307680295) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 153933775536136) (lf 15033983072) (lf 153933775536136) (lf 153933775536136)) (lf 1564855) (lf 51133398294557) (lf 3195163)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 123709622460577) (lf 3408201))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 44535523123217) (lf 9372026984762366017710)) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (lf 16711606441) (lf 1540282755446259734) (lf 139104127525053)) (node (node (lf 51129237020685) (lf 13422649416) (lf 51129237020685) (lf 51129237020685)) (lf 1548449) (lf 123709890928845) (lf 3211559)) (node (lf 1384489) (lf 119311039013001) (lf 57731273482279) (lf 3391829))) (node (node (node (lf 2751537159) (lf 109960827043856) (lf 2751537159) (lf 2751537159)) (lf 11879653521) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 16845873339) (lf 136904298930391) (lf 140204511576254)) (node (node (lf 1297089471455658000) (lf 126458199326806) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 11953868503918561476612) (lf 12913153249393756520526) (lf 3178801)) (node (lf 792726454291169416) (lf 1794243) (lf 62129453998121) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 15906611405) (lf 132507057627309)) (node (node (lf 112709673787525) (lf 16107044892) (lf 112709673787525) (lf 112709673787525)) (lf 11363464594523139899412) (lf 14698602707) (lf 1859763)) (node (node (lf 14429642887) (lf 12214689846) (lf 14429642887) (lf 14429642887)) (lf 16980091061) (lf 16846135515) (lf 3326221)) (node (node (lf 11611218085) (lf 2031723) (lf 11611218085) (lf 11611218085)) (lf 98531217785703672605851654) (lf 1843297) (lf 3244351))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 7674566190327676371080) (lf 14362001443) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036711958) (lf 121510330671253) (lf 16846119099)) (node (node (lf 1270064576834265106) (lf 16107044931) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 2089151) (lf 53332555767837) (lf 3375389)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 1013431976714698912) (lf 3539273))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 62127843418185) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2039977) (lf 122610110881991) (lf 1139548160517701820)) (node (node (lf 10805797015) (lf 138551887888456) (lf 10805797015) (lf 10805797015)) (lf 581699) (lf 1008927827197329612) (lf 3375401)) (node (lf 57727112241161) (lf 972888033719779464) (lf 13208337187768711561254) (lf 3539285))) (node (node (node (lf 2751537157) (lf 126453501706256) (lf 2751537157) (lf 2751537157)) (lf 8855234388183685070992) (lf 132506252353737) (lf 132507124990128)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 136903762026697) (lf 3187075)) (node (node (lf 15100813457) (lf 16644751446) (lf 15100813457) (lf 15100813457)) (lf 117111478853765) (lf 140202833862875) (lf 3391797)) (node (lf 10994736881380318609442) (lf 6241787981) (lf 1007723) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 1695823) (lf 139104127393965)) (node (node (lf 1171471) (lf 11274616867) (lf 1171471) (lf 1171471)) (lf 11363464594523139899412) (lf 51132995625029) (lf 2056315)) (node (node (lf 2214780949) (lf 139650191573046) (lf 2214780949) (lf 2214780949)) (lf 1564735) (lf 14698569883) (lf 3277077)) (node (node (lf 11611185285) (lf 17046683755) (lf 11611185285) (lf 11611185285)) (lf 113812943986823) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 13893165199) (lf 140203907735759)) (node (node (lf 7674638256168252833928) (lf 15436374118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388631) (lf 990909030104334484) (lf 68726792364093)) (node (node (lf 119859250946194) (lf 16912449603) (lf 119859250946194) (lf 119859250946194)) (lf 12819292335) (lf 68725718556749) (lf 3522845)) (node (lf 127005875314855) (lf 12101424440460528091144) (lf 13060772241828601151522) (lf 3260747))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 5704425491) (lf 123156577386536) (lf 5704425491) (lf 5704425491)) (lf 4094124083) (lf 999917878962176150) (lf 69826438225983)) (node (node (lf 999903581619568782) (lf 126458065109076) (lf 999903581619568782) (lf 999903581619568782)) (lf 1630403) (lf 1826911) (lf 3506473)) (node (lf 10920940888539839889416) (lf 745551) (lf 130857387704518) (lf 3473751))) (node (node (node (lf 40134926016521) (lf 1335324) (lf 40134926016521) (lf 40134926016521)) (lf 3557187603) (lf 8855446076609906966728) (lf 132506990543024)) (node (node (lf 3691175955) (lf 15772057652) (lf 3691175955) (lf 3691175955)) (lf 68723570860085) (lf 1117015867454570696) (lf 3260675)) (node (node (lf 811043) (lf 15033262176) (lf 811043) (lf 811043)) (lf 13758931077) (lf 15101321431) (lf 3522869)) (node (lf 1925293) (lf 7315497029) (lf 2056427) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (lf 12684992653) (lf 6375989319) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 12148056213) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 1261025489326342152) (lf 14228676692) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1432213954964701230) (lf 53332555817045) (lf 3424537)) (node (node (lf 30239724216359) (lf 139654083887216) (lf 30239724216359) (lf 30239724216359)) (lf 127008023109831) (lf 123710025179345) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3244411) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 5570224147) (lf 2031651) (lf 5570224147) (lf 5570224147)) (lf 1499317) (lf 52232641372183) (lf 14020088513050138345532)) (node (node (lf 18143888187405) (lf 116561655005256) (lf 18143888187405) (lf 18143888187405)) (lf 1564861) (lf 105181121517887267174711324) (lf 3293473)) (node (lf 127005875298439) (lf 119310502125765) (lf 15168209060) (lf 3490125))) (node (node (node (lf 13355901063) (lf 92368640737296) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 132505178595529) (lf 111225344864161882050265136)) (node (node (lf 5704491029) (lf 16644374568) (lf 5704491029) (lf 5704491029)) (lf 8254873627) (lf 123709622509781) (lf 1720444884026638398)) (node (node (lf 2214830097) (lf 16644735060) (lf 2214830097) (lf 2214830097)) (lf 46734412161093) (lf 69825498701911) (lf 3244331)) (node (lf 11879653543) (lf 1679555) (lf 1071983720075411622) (lf 3391835))) (node (node (node (lf 110512261111943) (lf 548892) (lf 110512261111943) (lf 110512261111943)) (lf 12148170899) (lf 5839167571) (lf 811091)) (node (node (lf 5838921751) (lf 139650057355316) (lf 5838921751) (lf 5838921751)) (lf 68723570810909) (lf 6241869907) (lf 3416479)) (node (node (lf 1859747) (lf 138553498501216) (lf 1859747) (lf 1859747)) (lf 47834058006599) (lf 140202699612375) (lf 3473719)) (node (lf 1053944579064430754) (lf 100344827939109294114897932) (lf 62129722466349) (lf 3228003))))) (node (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 14832738501) (lf 16175177901)) (node (node (lf 756683911430455428) (lf 15033171996) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482805) (lf 14430150867) (lf 2056403)) (node (node (lf 14429642899) (lf 117659958689846) (lf 14429642899) (lf 14429642899)) (lf 16980091067) (lf 8255135771) (lf 3383707)) (node (node (lf 29140078338053) (lf 138553901154406) (lf 29140078338053) (lf 29140078338053)) (lf 56630687948871) (lf 17114587351) (lf 3277117))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 100949364644900102929432590) (lf 69826438291503)) (node (node (lf 82209907429036952849072136) (lf 13423108168) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 34638307680279) (lf 119311307530437) (lf 16980598971)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 17114325175) (lf 68725718605853) (lf 3244315)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 1013431976714764496) (lf 3424585))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 1482921) (lf 12617996332616565440534) (lf 139105000063196)) (node (node (lf 85837127537679366701088780) (lf 15772221512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1450145) (lf 139103322218709) (lf 3227943)) (node (lf 26940786663461) (lf 972891882211819716) (lf 56631493189671) (lf 3424597))) (node (node (node (lf 4899020807) (lf 116557896908816) (lf 4899020807) (lf 4899020807)) (lf 16174686377) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 12819325107) (lf 136903762043081) (lf 140203706269886)) (node (node (lf 1319057) (lf 14362173526) (lf 1319057) (lf 1319057)) (lf 117111747322053) (lf 12913288357932669026382) (lf 3244337)) (node (lf 483373) (lf 1053962173398220994) (lf 893035) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 14832738445) (lf 16980484301)) (node (node (lf 112711552868493) (lf 2031644) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 14430134419) (lf 1728691)) (node (node (lf 14429905047) (lf 131953610063926) (lf 14429905047) (lf 14429905047)) (lf 16980091053) (lf 14832853147) (lf 3457297)) (node (node (lf 12148088997) (lf 2031851) (lf 12148088997) (lf 12148088997)) (lf 98531217821735768159698950) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 14027448463) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 14362632278) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146124410372118) (lf 990910679573217476) (lf 9372081034554964132026)) (node (node (lf 12550627475) (lf 16107724912) (lf 12550627475) (lf 12550627475)) (lf 12819325111) (lf 68725987057741) (lf 3391773)) (node (lf 88859811084653856798556166) (lf 57729796874309) (lf 1013431976446263456) (lf 3162443))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 136351657132200) (lf 119311441649815) (lf 139104060407996)) (node (node (lf 855771900466610318) (lf 139651399532616) (lf 855771900466610318) (lf 855771900466610318)) (lf 680003) (lf 1135030266232520916) (lf 3408169)) (node (lf 26940786647049) (lf 972891882211819656) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 4899020805) (lf 16644177936) (lf 4899020805) (lf 4899020805)) (lf 1466419) (lf 123709085524113) (lf 1085498367919390896)) (node (node (lf 98966046916740) (lf 123157382692916) (lf 98966046916740) (lf 98966046916740)) (lf 9224227824150620029082) (lf 136904298930377) (lf 3195139)) (node (node (lf 303139) (lf 138552827412566) (lf 303139) (lf 303139)) (lf 13490495621) (lf 15101321435) (lf 3424565)) (node (lf 1433773) (lf 7315529805) (lf 1941739) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 9731956871) (lf 11275624488) (lf 9731956871) (lf 9731956871)) (lf 1387141674136010772) (lf 51132995624981) (lf 8523849851)) (node (node (lf 1543675913) (lf 13422362691) (lf 1543675913) (lf 1543675913)) (lf 69823216705591) (lf 16846119067) (lf 3277079)) (node (node (lf 12148056197) (lf 17047576702) (lf 12148056197) (lf 12148056197)) (lf 127008023060679) (lf 1585320401457250336) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 16040845519) (lf 140203907735727)) (node (node (lf 1204243) (lf 1925283) (lf 1204243) (lf 1204243)) (lf 12819292327) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 18143888236565) (lf 16913031292) (lf 18143888236565) (lf 18143888236565)) (lf 140200551833775) (lf 68725718556701) (lf 3211553)) (node (lf 127004935774343) (lf 12101532526851584983048) (lf 1892579) (lf 3293515))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 62128917192721) (lf 62129454063665)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 8254890043) (lf 972895731106496662) (lf 1720444884832075870)) (node (node (lf 999903581619536014) (lf 14227955796) (lf 999903581619536014) (lf 999903581619536014)) (lf 1728707) (lf 53332690034775) (lf 3522857)) (node (lf 10920940892388331929608) (lf 876623) (lf 130857387704486) (lf 3490135))) (node (node (node (lf 4899282953) (lf 11274616860) (lf 4899282953) (lf 4899282953)) (lf 3959873587) (lf 8265082710607389065360) (lf 1007715)) (node (node (lf 5838659603) (lf 131953475846196) (lf 5838659603) (lf 5838659603)) (lf 68723570860061) (lf 1117015867454554312) (lf 3293443)) (node (node (lf 1351843) (lf 15772418144) (lf 1351843) (lf 1351843)) (lf 14295801989) (lf 140202833862863) (lf 3359031)) (node (lf 1433763) (lf 5167947789) (lf 1941613) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 7449731143) (lf 62129856897071)) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (lf 103915996881045) (lf 1531274456545771540) (lf 8523833403)) (node (node (lf 153933775552532) (lf 14362001475) (lf 153933775552532) (lf 153933775552532)) (lf 1564859) (lf 68725987057755) (lf 3473689)) (node (node (lf 25841275035655) (lf 16913465468) (lf 25841275035655) (lf 25841275035655)) (lf 127008023044231) (lf 123710025179297) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3342715) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 1712209) (lf 131407143362735)) (node (node (lf 82814444134824463330082835) (lf 2031779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711606453) (lf 1540282755446358086) (lf 1711436585126035516)) (node (node (lf 33537319477269) (lf 117661166649416) (lf 33537319477269) (lf 33537319477269)) (lf 1564849) (lf 123709890978005) (lf 3178789)) (node (lf 6715398561535624495238) (lf 119311039013063) (lf 129757540286628) (lf 3359055))) (node (node (node (lf 13356032135) (lf 98965710602256) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 114912858284177) (lf 13577312605488510795824)) (node (node (lf 3556941829) (lf 138549740404776) (lf 3556941829) (lf 3556941829)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 14093884496544365527102)) (node (node (lf 6509830173) (lf 138552693194836) (lf 6509830173) (lf 6509830173)) (lf 42336097181701) (lf 69825498701903) (lf 3260715)) (node (lf 11879653541) (lf 1794253) (lf 62129454243913) (lf 3440987))) (node (node (node (lf 92918464454789) (lf 1597468) (lf 92918464454789) (lf 92918464454789)) (lf 12550856883) (lf 6107603027) (lf 811059)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 68723570745373) (lf 8255152219) (lf 3449251)) (node (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (lf 56630151028807) (lf 14967070935) (lf 3506487)) (node (lf 1417261) (lf 14027432133) (lf 13429734148749316948012) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa350c5ed0d41 0x156c25f49a58702 0x20dc3f749a7870e 0x165438ec71d1353) (w 0x26b634b86da9357 0x12724d7c47d0981 0x7f24d8c6b70cf2 0x1b6a190c3210656)) (q (w 0x1f3c262432b8cf2 0x48c4d9c7190e0e 0x26de0718290936b 0x160c26949b984e2) (w 0x26f642887ce9377 0x270626289bf8f46 0x1dfc2e6867f055d 0x1f5c38087031012))) (q (q (w 0x178c0d284c50faa 0x21443bb49c38702 0xab44e3c719138b 0x38c4e4c271023e) (w 0x273642288429397 0x274635b89cf8fda 0x67415549d38b2a 0x1d740c481ed0632)) (q (w 0x1bc437686f30e7e 0x28a4eac0050dd6 0x1a342eb49d78482 0x276e07e811e93b3) (w 0x1b824eec61b0db1 0x180c36349df8d0e 0x1c624f1c6a513c3 0x19ec15649e5937a)))) (q (q (q (w 0x1c0c42a877f0db6 0x279e3e987d70dfe 0xab24f4c6810981 0x1a8c36349eb84e2) (w 0x27be23e849e93db 0x13624f8c851109d 0x12ca4f9c5710722 0x207a4fac0ed06da)) (q (w 0x196435b881f939a 0x27e606d829093ef 0x27ee140827f0269 0x27f647d89ed11f9) (w 0x27fe47b860311f5 0x28064ad860312bd 0x280e18f832903f9 0x23e447484ed11d5))) (q (q (w 0x1cbe422872e940b 0x1f0a503c6a30d95 0x25ea504c7cf10a2 0x20dc3984a0b82d6) (w 0xa340a58a0d8ede 0x283e41d87b0851b 0x1faa508c30d140d 0x28564278a1390a2)) (q (w 0x28242504a178b2e 0x1c1c41586829433 0x5ac2bd85aa9057 0x28762fb865c9437) (w 0x1dba50fc69312f5 0xcb43724a21906e 0x1f52512c5871447 0x1daa513c809104a))))) (q (q (q (q (w 0x21143e24a29938a 0xf32516c7ed1457 0x284c3e74a2f86d6 0x1762518c4bf1427) (w 0x1fd43f94a33872e 0x141c16e812c8fe7 0x1bf43b6829285bb 0x28d61cb84d68a0f)) (q (w 0x1cc451bc8370f8d 0x1b5a51cc14b0946 0x28f625f8a3b8cf2 0x12ba51fc84b0d75) (w 0x1a8c364436786ce 0x290e1cc84d89483 0x164a392c83b0e49 0x7f2280c5050a02))) (q (q (w 0x9c4149425d84ba 0x291e428881c948b 0x1b22524c6030d9d 0x1c0c3994a4b8d12) (w 0x29363f585968e67 0xf643b087e90f6d 0x18dc0fe4a4f83da 0x10842128a3c94a3)) (q (w 0x10961cc80188843 0x1b2a51ec30d0d95 0x1d8a529c51b05e2 0x55a3b1c1ed0df6) (w 0x1a9c0fe4a55865a 0x2966422876c94af 0x24ce45f89330031 0x1f2c52dc7f50ee5)))) (q (q (q (w 0x297e250829314bb 0x7f2530ca2d0b31 0x298425243318662 0x298e3fa87ca94c3) (w 0x1b3a212c3550849 0x21444014a658bee 0x29a634e86da94cf 0x19b2535c6a50a31)) (q (w 0x1a042504a6d8c06 0x1d863b081ec94df 0xf9a427ca47109d 0x16c4218850b080e) (w 0x15ec52a4a478b5e 0xcac2604a5582d6 0x29ce299814a94e3 0xb240df81f90509))) (q (q (w 0x211a53ac179059a 0x1aec1488a779442 0x29e606d853305fa 0x1aea53dca770d75) (w 0xdac2594a7d8a66 0xffc20185b894ff 0x1db4422874e9503 0x144e289858a9507)) (q (w 0x162e0ab814f0862 0x1a42542c36b0b79 0xc45424a878d5a 0x2a2e27686929513) (w 0x55a546c6810521 0x2a460798a8f82b6 0x1f4a549c17f0b75 0x12fc42a8a95906e)))))) (q (q (q (q (q (w 0x2a6641b87a6952f 0x2a761dc8a9b8fde 0x1a8c3704a9f8b2e 0x1dee41b877a9543) (w 0x2a961558aa390aa 0x1d74553c8350de1 0xd6c2dc4aa9800a 0x1e5c1b24aab8bee)) (q (w 0x2ab61ec87af0dda 0x16e42de821b0c2d 0x2ac618881fc955f 0x2ace41088370ea1) (w 0x1eca184c3091561 0x2a9e1ec8005154e 0x1aea4e8c9d10b21 0x2ad62cc8ab1939e))) (q (q (w 0x2ade3838777055d 0x12fa55cc271051d 0x17dc2dc4abb8aba 0x1f1442287a4957b) (w 0x2b0630785b8957f 0xaaa561c60f0b75 0x1bec37c4ac584e2 0x9fe13f86908df3)) (q (w 0x29d434885170d5d 0x5540ab80c709a2 0x1fcc2c844d180be 0x1fb42ca46fb90b2) (w 0x1fd43eb4ac78dfa 0xd8a565c77f1593 0x1ebc566c6ed0f2e 0x1a943484acf87b2)))) (q (q (q (w 0x14b4072849e95a3 0x2b561ad85bc95a7 0x16f256bc9cf0b31 0x28c42ca4ad9877a) (w 0x2b6e16681be9463 0x17c0bc8add8472 0x2b86516859495bf 0x2b1a571c4cd0d25)) (q (w 0xa4c434876d02c6 0x38c295868108fa 0x1bfc42386b6958f 0x2b1c572c49f0f8e) (w 0x6fc11d8233015e 0x5fc0ed85f70822 0x14ac0bc85bd0b72 0xbc41a44ac781c6))) (q (q (w 0x1aec574c15b15cf 0x1c1c3f588410b2a 0x23b423e84bf0f9e 0x12fa575c52b0592) (w 0x8cc5754aed88fa 0xefc56382cd037e 0x133427883c1077a 0x1a5435483e70d26)) (q (w 0x10c456f86e30bea 0x16341bd83550aaa 0x17442e9805f02f2 0x11442cc4ac78926) (w 0xf9a575c8e915bf 0x19cc33684290c1a 0x2b743734aef86aa 0x174c02f8179158e))))) (q (q (q (q (w 0x2b7607189ee958f 0x19aa578cab10b29 0x1652579c673042a 0xb0c5634af59426) (w 0x2bde26686e0958f 0x1a4a571cae30dcd 0xadc56d4af989c2 0x17c0bc8ae30472)) (q (w 0x2bf619686e695f7 0x13b457fc3a10862 0xd5457d89510d26 0xd5457f4afb80be) (w 0x2bfe57d84b900be 0x1f5c262855515f9 0x66c158877f0e06 0x14cc4414b0181fa))) (q (q (w 0x9c416488ea9607 0x1f5c381877f055e 0xc543738555098a 0x66c48280fd1602) (w 0x1a4c57f84ed0586 0x2bee2e98afb06f6 0x13b41df867312b5 0x8cc0ee81be95ff)) (q (w 0x2b1e5638afa9603 0x2b6a57dc6ab03f9 0x75256dc2c302f2 0x1eac38187551526) (w 0x1dc2f284510772 0x19cc469896b0c2e 0x2b6c0f782330366 0xe8449f83db0852)))) (q (q (q (w 0xd544a8896909da 0x174c02f819b06f6 0x2b6e34986b10ba2 0x165c079815b0b15) (w 0x1bfc3e787ef098a 0xee43d187a70e0e 0xdec22880770bca 0x2b2c157458b8b1a)) (q (w 0x3f413884c5160b 0x24142768902960f 0x157458388c90b16 0x1c143d64b0986f6) (w 0x1dc2f287810772 0x9c44a782af08a2 0x258448a84ed01fa 0x2c261bd8b0911c2))) (q (q (w 0x231c47e855d0b15 0x2c1a2c5cb09140a 0x243c47b8b098aba 0xe842148673133a) (w 0x8e4119858b15fe 0xb0c16481bf0476 0x66c0bc837b06aa 0x1fd43d54b0b80be)) (q (w 0x1a4c2e98b0a961b 0x220a56dc2cd15b6 0x1c143914b0b94f2 0x2134587c1250e47) (w 0x23ac1388b0a9623 0x1a5c16182c9120a 0x2b1c56d8af912c2 0x2c2e22b859695b7))))))) (q (q (q (q (q (q (w 0x1662589c0dd10f1 0x28dc4234b15887e 0xd6c35b84a5162f 0x2c662dd85bd0bee) (w 0x2c6e35d8679093d 0x1bfc38188470f96 0x1258ec76f0ee6 0x2c62378c6f30de2)) (q (w 0x1f1c24f46f382fe 0xa4442386810dfe 0x24523e3cb1d0d76 0x2c861388b1f8586) (w 0x1f2c35b8aab0949 0x1dcc37f8703108e 0x2c8437982930ede 0x29d43484b2181c6))) (q (q (w 0xb0c27880090992 0x1a4c1de840906f2 0xa4c0bf85bb0b7a 0x127c3e587030ee6) (w 0xd5433c867b0d2a 0x1634590849300be 0x38c563852b0ba2 0xb0c4834b2195b6)) (q (w 0x1c1c3e78abb1647 0x1a04138849f0f86 0x1702592c52b06f6 0xa4a593c5f702fe) (w 0x211c37f876f0de6 0x14ac55e86ff8d6e 0x282455d476f8d2e 0x1dba55ec47d093e)))) (q (q (q (w 0x1c0c3e584a506b6 0x2c9437982930ee6 0x14ac34b85d1072e 0x1f2e03b88808edf) (w 0xb0c592c239037d 0x1a0424f4b298692 0x2cae3b687c50526 0x7440ad82451651)) (q (w 0x2ca60cd8179024a 0x2cb611c82330691 0x1c6c3a787cb1651 0xbc402f8b2b0dfa) (w 0x14ac34b87c705fa 0xb340718b210ede 0x26ac092476f95b6 0x1744379876e8f97))) (q (q (w 0x1a5c56d80e30a56 0xbf443b46f39642 0x2c8434b86f30f8e 0x2b6c166852b01c6) (w 0x1abc28b80cc8de7 0xa740cb86910032 0x1dbe0fd81f90532 0x1a44357851702b1)) (q (w 0x1dbc0cc800914ea 0x7e40fd823b0472 0x1ac40bc81bf03de 0x133426782c31357) (w 0x2c6434984f10992 0x174402f858d06aa 0x2b6c166852b0926 0x2c8634b83a9158e))))) (q (q (q (q (w 0x2c84594c2c911f9 0x1aba590c6f3158e 0x23d40cc83df03e6 0xacc15f83790d22) (w 0x16ec2dc89ab007e 0x5e434b86b70bee 0xd6c4d848f58d62 0x1dbc2dd85bd0bee)) (q (w 0x23d447e82bf037e 0x1ac40bc87c51086 0x19ca3b7c52b0926 0x10241da8617087e) (w 0x8cc2dd85bd06b6 0x6fc4d581ef03f6 0x17c0bc837b06aa 0xafc43c41fb8d62))) (q (q (w 0x2c8406e807703f6 0x133c3b786fd0f4a 0x1a4c27884c9099a 0x1bcc1d4858d0926) (w 0x17445638adb059a 0x7ee1aa805f0ba6 0x7ec3b7c2c9118d 0x2af20fdc2cd0de6)) (q (w 0x23a41cb88ed1626 0x48a47ac52b06f6 0xb2447a49ab80e2 0x2b6c37981fb1652) (w 0x123454341fb958e 0x23d63b1881a8de7 0x17fa543c3f50d6d 0xf643d786ed101e)))) (q (q (q (w 0x1d464d48750958f 0x75c3abc7050ead 0x1e0638287809353 0xee256dc1b303f9) (w 0x1dc590c4510bca 0x2cc60af887a965f 0x21e2599c0e31489 0x1c143ba4b3582be)) (q (w 0x1dd655481ec8e0b 0x2caa54dca9b0b31 0x5fc56a4aa981c6 0x38c3e28aa9094a) (w 0x2cae58e82909553 0x1d740f64b378cf6 0x2ce633f82aa8ebb 0x210424f86790d6d))) (q (q (w 0x1a045724b3b8f86 0x1dc1db4b3d8cf6 0x1ece3d983d8967f 0x1aea182c30503f9) (w 0x20944114b418cf2 0x1a4a5a1c7f11047 0x253457bc6a315ee 0x1a9c13f4b45929e)) (q (w 0x8cc0ee81fd037e 0x7760bc867315e6 0x16ea5a3c15f1125 0x76c1f381fd0c26) (w 0x1b840df86a90d56 0x2b8c2668239056e 0x17c0bc83550d26 0x17442e989931346)))))) (q (q (q (q (q (w 0x11445304b49873a 0x180c1ad852d133a 0x16ec2de889301c6 0x2d1c16581db11fa) (w 0x1a441618a749697 0xf9c1bc86a50012 0xd542dd85bd0c1e 0x1c6a5a6c99700be)) (q (w 0x4945a7c76d108a 0x23f448a80e31666 0x2d340bf82c90586 0x2d1c5a588e100ee) (w 0x2d143498af70992 0x124c2e885d31692 0x66257bc39d072e 0x101c367829b042e))) (q (q (w 0x5e42dc803f06f2 0x29d25a2c1db0926 0xacc14c81990012 0x183c1f386a50d22) (w 0xd545a285ef0436 0x13240ed805f02f2 0xe741cb85d10d26 0x2d16537829294eb)) (q (w 0x2d2637e876d0f8a 0x1e925a5c52d10ed 0x38c1494b499692 0x114456a83b4969b) (w 0x2d4e41287a896a3 0x1ea45a84b558e3e 0x2c4a5a8c71f0e02 0x3241424b1381c6)))) (q (q (q (w 0x2d5e5aa81248193 0x12825accac307cd 0x2c4c0924b5b957e 0x1c0438f8b3516bb) (w 0x231c03b8b210f52 0x1ea65a881248e03 0x2d4603b807310b9 0x38c0ab81670f52)) (q (w 0x8ec11c8701151e 0x133c16482c3037e 0x5e41bd8693099a 0xb3453a85d100be) (w 0x49438e85988e03 0x1c422b852d0f53 0x55c0b388651102 0x38c11d8239151e))) (q (q (w 0xb2416188e9037e 0x5e434984cd099e 0x2d625afc8cf00be 0x18442dd4b598d4a) (w 0x2d8e4228aa896c3 0xb341cb870116bd 0xb2406481588e03 0x18241f386a50d22)) (q (w 0x8ec11c82330cda 0x251c0bc81bf03f2 0x2bbc10886ce96bf 0xf9c0fe86090802) (w 0xacc34886a50d4e 0x13240ee8b5f0372 0x252434984cd099e 0x17c0bc8355128e))))) (q (q (q (q (w 0xe741cb85d10ba6 0x1a442fa8b5883bb 0xe742e883550566 0x84426486928423) (w 0xace0c289d48423 0xbcc07a80f90302 0x22341578b4d0522 0x1c1c37e87770eda)) (q (w 0x24b409287190e36 0x9c407188b91316 0x1dc16488f7151e 0x133c536890f11b6) (w 0x8ec2e9819b099a 0x5e40df82330472 0x1c040ee821100be 0x7ec57b8a75059a))) (q (q (w 0xac44e3812283bb 0x7760ee86928423 0x1272264ca2b0e35 0x1bac00244cf8a52) (w 0x37444846ed8dda 0x22e629688908e03 0x181423b816709a1 0x8e4119866d0ce6)) (q (w 0xb340df81f90476 0x16341618693099a 0x17442e9805f02f2 0x2bdc368839d072e) (w 0xaca23bc99b1326 0xc5c07a80f9040e 0xaac15789b91666 0x1c1c37e87770eda)))) (q (q (q (w 0x2c8413887a30f4a 0xb2446f88fb00ee 0x25340cd837b059a 0x24d44608991072e) (w 0xb0c57b891308ee 0x127a0eec1fb03ba 0x127a23bc6fd0f8a 0x57c44844d18a5a)) (q (w 0x1f14380811e8f8b 0x130c3e787070e32 0x11f41bd891301fa 0xafe0ee896f057e) (w 0x1d4a380c9bd0ed5 0x1f1638f8753904a 0x1bae0028acd0dd5 0x276c460c9e50985))) (q (q (w 0x1f424a3c47d01fa 0x251c261858f16c6 0xb0c48980fd160e 0x11f42e8819b06f6) (w 0x23ec07181dd12de 0x57c2ca42bf857e 0x29b658284c29327 0x2d3253ac0fd04e2)) (q (w 0x1adc59e884d0e0a 0x2b362fa8afa951f 0x2bde24f84c9023d 0x1ba257dc4c9093d) (w 0xafa59ec6a90b02 0xd6c24e42bf83f6 0x2d7e07c812296b3 0x1b8a5b1c78b0635)))))))) (q (q (q (q (q (q (q (w 0x5e45804b658d46 0x2aee23e8aba9603 0x2ca25b3c67b0dad 0x1dfc158831516ca) (w 0x29d426187d70e06 0x2d925b4c47d01fa 0x2da44b882cd164a 0x2c960cd81790546)) (q (w 0x6fc48a823916c9 0x2c940bc82cd0586 0x238c569887a964b 0x1c1c3e182c90586) (w 0x2c8c23e8abb0f9e 0xdec02f85d3164a 0x2c4c268887896d3 0x2c1c3e787070f86))) (q (q (w 0x66c23e8abb0aba 0x2dae0b3886889a3 0x3cc038855502ae 0x1fb408f81250b2a) (w 0x57c55486fd0e36 0x23b444280e30a5a 0x8ec11c84d111a6 0x5e416682c9037e)) (q (w 0xafc5928b690546 0x174c02f837b03ba 0x13b41d041dd8ba2 0x13465a78292857f) (w 0x2d82554c06f0249 0x10a41d04b25841e 0xd54326867315fe 0x2a842ae899c96d3)))) (q (q (q (w 0x23dc1d08431160e 0xdec1aa8aff121e 0x2bfe34984b916d2 0x2db61cb84ed12a1) (w 0x1a4c57f8b6912d5 0xc5c12582b295ff 0x75c0ea80f501f2 0x1ddc3aa82af0556)) (q (w 0x1e8c3d587070e06 0x9c403b85e51642 0x23b449f89710567 0x22b44b388d3120e) (w 0x9c41574703923e 0x2bfc2c587028e0f 0x1a4c1bd84e109da 0x2804336458b96ca))) (q (q (w 0x2db449e82b312b6 0x241447589611612 0x22a448d895711a2 0x8ec11c8b650b16) (w 0xb241618b01037e 0x5e41bd8693059a 0x7742e9805f0336 0x121c26a42b38d62)) (q (w 0x1c0e3f585948b17 0x241257fc3770b79 0x7ec4af4b698586 0x23420eec1dd0566) (w 0x2c244894b6d859a 0x19ec35d4b0992de 0x1db44218b6f8522 0x296c14846fd8dfa))))) (q (q (q (q (w 0x284c2cb476d8e42 0x1cbc38d4843898a 0x2d540914a5b8292 0x2dce1b583d096e3) (w 0x55a5bac36b095d 0x15744704b7781e6 0xa043484b7991a6 0x2bf44d142818916)) (q (w 0x23ec161819b1612 0xdec218839d03f6 0x7ee16482b30ba6 0xd543498af9057d) (w 0xafe58787f68567 0x17c0ee81fb0565 0x212c3b98b6e83bb 0xace228884283f7))) (q (q (w 0x2cc055840508e9 0x11d6428874c8157 0x39459547778eee 0x30c0a84b0985fa) (w 0x18ac0ba88f49657 0xa2c20d82310d06 0x179c106864f05ea 0x1aec2c886d7135a)) (q (w 0x1fac42a88310d6e 0x214441b87f51082 0x2af43e787d30fae 0x14ac34b847d1576) (w 0xbb417586908517 0xa2e2ae828a85db 0x1f3e2fd82fb0d71 0x1f4e1ec8a0f0fcd)))) (q (q (q (w 0x8ec05145698ad2 0xc1618583048faf 0x92436b884f0cb5 0xb2447748f58c46) (w 0x24244b18b07141f 0x10c434983a109de 0x8e457186e70aaa 0xdec0bc819b037e)) (q (w 0x29d255dc05f06aa 0x28a41484a7588fa 0x2af627786929453 0x174c0ee82cd1575) (w 0x2dbe30985b89577 0x1a4c1f383a1077a 0x17d43548acd0862 0xadc57186e30dce))) (q (q (w 0xd540bc8abb0372 0x17462e985d100be 0x13ac4b88a7512c1 0x2ca41bd869309ca) (w 0x17440cd897f122a 0x16ea2e8c2c303ba 0x2aee2de8a758812 0x75a571c4290b51)) (q (w 0x36c4434ab39566 0x2df624384b296f7 0x1aea584c5371611 0x14dc4f78b7f962e) (w 0x19b25c0c2fd01ca 0x4925c1c6730806 0x17940eb8b858f8a 0xe4c2784b8780ee)))))) (q (q (q (q (q (w 0x1dc0eb4b89873a 0x19f42e44b8b8bca 0x27ba5c7c4c3171b 0xee25c8c0dd0a6e) (w 0x2dfc24f4b9388aa 0x2e5634b853716ff 0x1b5a5cbc0990165 0x14dc24f4b998c36)) (q (w 0x1b5c42786609737 0x2e7641b8854909f 0xeea5cfc5b70bb1 0x15c42694ba1957e) (w 0x12342b584d29747 0x2e9e0848932974b 0x2ea64d78a09093d 0x2eae03b807110c9))) (q (q (w 0x1b925d6c7f51015 0x289c2614baf8af6 0x2eb43d54bb18b9e 0x2e5606e8b94975b) (w 0x2ece1dc8b550239 0x293a5dac4330c91 0xeda5dbc6250c4e 0x16dc2eb4bb9937e)) (q (w 0x2ef641b88209777 0x293a5dfc8070cb6 0x17ec18b83190ac2 0x1b6436b841907de) (w 0x207442a86610cb6 0x200c4038851106e 0x186c34b81a50b9e 0x2efe5df85ca9783)))) (q (q (q (w 0xe044f78a090985 0x19dc2e44a0988fa 0x2f1629b86ba9787 0x15245e3c4650b61) (w 0x2f2e58b86bc9793 0x213a5cecb9d100d 0x2094404484f8d2e 0x2f3623085ae9013)) (q (w 0x16ba5e7c5750b5d 0x200a5e8c4610ae2 0xdec2ee447588ea 0x1e9e5de87a69007) (w 0x1d422a83bb0cc6 0x2f4e04c8242977b 0x2f560cd837b0bb1 0x162a5ebc46d0ce5))) (q (q (w 0x180c364458b89ba 0x256c30d895497b3 0x25ac1c0894897b7 0x2f7e02a85d897bb) (w 0x1eae3fa87ab0771 0xeea5f0c6850dc5 0x11541dd4be386b6 0x2f9e20185b097cb)) (q (w 0x125f4c4110125 0x6944c246f98df2 0x2fb603a83ba97d7 0x173a5f7c8050b95) (w 0x11b433a4bf18702 0xcc619b833097e7 0x198419bc7a70771 0xf3a5fac4550c36))))) (q (q (q (q (w 0x2d6c1db4bf78736 0x2fee30d865a97f3 0x1b8a5fec09b0879 0x1c0784bff959a) (w 0xeb42504c01801e 0x201e41b88069807 0x301630283690b71 0x301e187830703f9)) (q (w 0xc4a604c0e51735 0x1752189c1ef03f2 0x11f45d44c0b8b6e 0x303634b86d89753) (w 0x1b9c37286371599 0x304634285be981f 0xccc3724c138d8e 0x275a199cacd03fa))) (q (q (w 0x15c3eb49d78876 0xa160bd82848faf 0x192a2fac5f50d5d 0x17c4321464b8be2) (w 0xe9e1aa83a68c87 0x1912323c5f10c8d 0xd541d146458be2 0xe861aa83a08747)) (q (w 0xde2248c3570921 0x138c4f9437986a6 0x6fe0bc81be8d5f 0x7020e1c1790385) (w 0xd541d241c182f2 0x19262f88648874b 0x66230bc5ef0c2d 0xbac064419982ee)))) (q (q (q (w 0xbae2f88bb48193 0x17fa2f8c5e70c01 0x5c40d645ff8bce 0x6c60b881b0835b) (w 0xd920d7c171035d 0xd2c1b143658696 0xe2e1a6838a86c7 0xe321c7c34d071d)) (q (w 0x17a4316438d869a 0x18ae2f4862a8c03 0x6222dac5eb0b69 0x5bc0c5418982de) (w 0x18b61a98a468317 0x10824f9c1f515dd 0x9345de44218ac6 0x2bbe2f48bb6948f))) (q (q (w 0x2f025dac5df17e9 0x5bc4ea4bb78bc2 0x1bde37b800493ab 0x12377c6ef0009) (w 0x1c4405f40058dea 0x2fe38980be8deb 0x7b2388c75903d9 0x1d7c0f647138eb6)) (q (w 0xb7e3c182de83db 0xf623acc7af07b1 0x1ed41ec475b8f62 0x1e0e3db83d88ebf) (w 0xff21ecc7b907b1 0x1eec1fe47af8f7a 0x109e3df842687fb 0x14223d8c7db0a11))))))) (q (q (q (q (q (q (w 0x1f7c28447b58fba 0x1ede3fe85b48a13 0x16d23dcc8010b69 0x1ffc2da47bb8ff6) (w 0x16d63fc85b48f7b 0x1a0a3dfc82d0d05 0x20cc34147db905e 0x1a0e41886828fbb)) (q (w 0x1a823efc83f0d41 0x214437a46a1907a 0x109e42884268deb 0xb7a3d8c8510f61) (w 0x21143da42df908a 0x1efe42287be8f6b 0xff2387c8250e1d 0x20dc3ed43fd904a))) (q (q (w 0x1c863fa87208fb7 0x1eba05fc7f5017d 0x1e5439a47af8fea 0x1c4641c87108e6b) (w 0x16d23acc8390eb1 0x20ec37745b59072 0x1c4e41d87128ddf 0x1eea3adc83b0eb5)) (q (w 0x20d43a047959076 0x1d1e41a87468e83 0x1e7a3ccc8350f31 0x20d43db479f906a) (w 0x1640c80048f6f 0x1d7a0f6c81903d9 0x1fa4395475f9032 0x1cf63f4873c8e57)))) (q (q (q (w 0x1bda3ddc7e90f81 0x1fa43c146f78fd2 0x1d2e3c9874a8f07 0x62386c7930e19) (w 0xd5c00c43e187c2 0xd4e1a9801886af 0x621aac3550031 0xf7400c435986b2)) (q (w 0xf961f2801887bb 0x623c9c8cd0031 0x247400c47c19232 0x1fd649b80188fd3) (w 0x623fcc93b0031 0x248400c47fb925e 0x1ffe48080188ffb 0x62400c9290031))) (q (q (w 0x239c00c4819924a 0x6643f8018904b 0xf9a00bc01707cd 0x341f3482d9146) (w 0x4e00983e6801b 0x3221f3c8b71059 0x5f41ac40c982f6 0x1ee60ba87b886b3)) (q (w 0x16d23dec1750f79 0x5d43ca45b582ea 0x5d60ba87b68f2b 0x1f023c9c8970f25) (w 0x22ac3f447b7914e 0x1fa646187f48f83 0x1fea3fac8c50ff1 0x22bc3fe47f99176))))) (q (q (q (q (w 0x1ff644f87fe8ff7 0x20623ffc8b51001 0x226c41248019166 0x6643a80189033) (w 0x1dd2412c5e5148d 0x614416c27504e6 0x2dca417c2970522 0x5c499483188da)) (q (w 0x20ce4c7800d0026 0x216c41ac7810559 0x1814234866a906f 0x12141c186f09073) (w 0x23c241dc4c1098a 0x2a9a41ec8f70c36 0xeea41fc48108fe 0x374530484588a2))) (q (q (w 0x132425248518a5a 0x374451c12510ff 0x2a6c1dd48b78a5a 0x28ac5378290919b) (w 0x85452b48e794b2 0x1f1a480c6cf0d96 0x69c3ba47c7966e 0x1a8c37247758342)) (q (w 0x98412b81fc9233 0x248607a86f0923b 0xf62492c55914d1 0x492494c447089e) (w 0x41c066492f81b2 0x1ec49940cd891e 0x21ba49dc081126f 0x291e45f898f123a)))) (q (q (q (w 0x40e08180050e2d 0x1c5e3c188110be1 0x15644928a150b29 0x9e415649258a3a) (w 0x2442530c0f514af 0x147424e4a69857a 0x2a6e2ac859494df 0xcb448a4aa78a3a)) (q (w 0x15f44194b37864a 0x2ef634082ac96e7 0x24625e0c6a70d95 0x30562c38bf5865a) (w 0x2a6a38ac0050e29 0x6942e64a9b8a42 0x306620686ca982f 0x1b2c20685431065))) (q (q (w 0xd9a60dc6a31482 0x15fc41943678a96 0x34437b4c1d8b0a 0x30860d182ae983f) (w 0x265c00680130fe9 0x308e19683488feb 0x2482612c44f0b31 0x1dc091492181f2)) (q (w 0x290e0868a42984f 0xc02614c52b0b31 0x7b43c747858f0a 0xd22615c2d3063a) (w 0x17b435b4c2d862a 0x30c634d86ba985f 0x43449942f785ee 0x4445d34c33820e)))))) (q (q (q (q (q (w 0x8a411586d8974f 0xd3c1a5849c986b 0x8a411586dc986f 0x94438887649873) (w 0x121c26f84d49877 0x2f4e19a8bd2987b 0x30ba61fc3391231 0x1c540744c2f8bce)) (q (w 0x1c5602685cc81d3 0x310603680e10249 0x19ca38ac04b0e29 0x11043d94c438c5e) (w 0x354068853c988b 0x1ecc3af86f10fca 0x1f9634486ca8a7b 0x311e2f685e90dad))) (q (q (w 0x1752624c69f0db5 0x121c25a4c4b872e 0x313e03b83b8989b 0xd4a628c4410771) (w 0x1dc0924c53807e 0x315e22983ba98ab 0x7525afc06516bd 0x2f424f4027804e)) (q (w 0x72415740bd81aa 0x1c7c3a981d698b3 0x31763e281d898b7 0x5dc6294c5f824a) (w 0x243c135886098a7 0x205e40b862a98c3 0x2902631c69f0db1 0xd52188c3110c16)))) (q (q (q (w 0x17dc33a4c65802e 0x6e42eb4c678d6e 0x4c3fd4c698c66 0x25a64b48017001a) (w 0x1352635c6850dd1 0x44426b4ba7974e 0x121c26d4c6d8732 0x2a7654e859898df)) (q (w 0x1272638c1a70b99 0x27c436e4c7388fe 0x30cc60e84d898eb 0x2fae2ee8bea98ef) (w 0xeea63cc321181d 0x2ffa63dc71f16a6 0x2ffe13182590642 0xd2263ec1a503a9))) (q (q (w 0x1d8263fc26b02ce 0x186436b4c818632 0x3cc1bd84d89907 0x321e3188832990b) (w 0x20ca644c397079d 0x1542645c45d08ce 0x1a9c3644c8d87c6 0x2a8411f8332991f)) (q (w 0x75a188c3111232 0x1a5c5784c91833e 0x314e0098c529927 0x18bc37086850bad) (w 0x1b8434285d4992b 0x325664a862f03ba 0x1e0a64bc7811019 0x1eca64cc55f0ab2))))) (q (q (q (q (w 0x29ba64dc55f0ab2 0x5c3fa4a6f88fe 0x31d43f547f5932e 0x121c27084b0932f) (w 0x1f163e2812298eb 0x14ac2ca4c9d83ae 0x98c12c81fc993f 0x2c4658886ba9943)) (q (w 0x165a651c79d071d 0x329e0928ca58e3a 0x3192654c0ed0031 0xd52632c3910732) (w 0x121c4fa4cab81d6 0xe442c284d2995b 0x32a60758ca8995f 0x17642ea823d037d))) (q (q (w 0xf3c01983c69963 0xf3e07584b28067 0x32ce2ca8a2d093d 0x191a65ac9f10db1) (w 0x24645508cb7847e 0x306660c8a409973 0x32ee1cc811109b1 0x203265ec48f06ad)) (q (w 0x285436b4cbf8e46 0x1a5c36b4cc18b2a 0x18242a589ec9987 0x331e04c80b0998b) (w 0x1922664c4ad0541 0x1cc62b4ccb885a 0x333606e8b9a98af 0xaba667c09b1065)))) (q (q (q (w 0x1bdc4908cd18356 0x1722669c7610eba 0x245a66ac41b082e 0x335e1a6834b0766) (w 0x3366059802d0161 0x175a66dc57d09a5 0x1b442e8c5d50ba2 0x154c1ef854e99bb)) (q (w 0x58c22985968a9f 0x2cc01680928aa7 0x337e04c802d8162 0x15e4670c45b0b5d) (w 0x186c34b89f699c7 0xd4207809299cb 0x339e05680b30426 0x12da674c431074d))) (q (q (w 0x19e435e4ceb8a8e 0x2ffe3178bfe99db 0x2f7a5dac3811769 0x181433a4bdf80a6) (w 0x33c633c84c099df 0x284e2ca8a130981 0x302417e867915e1 0x14ac2ca87ed1456)) (q (w 0x8f42e981c099e7 0x1c3449445d380be 0x135421883a299eb 0x18741bf85c899ef) (w 0x33ee30d86dc99f3 0x33f63308b430b31 0x1afa67fc6791425 0x64c2dd4ad795ae))))))))) (q (q (q (q (q (q (q (q (w 0x7742eb4d018c0e 0x16dc2dd41dd8baa 0x34162db85b89a07 0x34261ad8d078bee) (w 0x135a685c37b173d 0xdac25b4d0d890e 0x34461c084c49a1f 0x1be2689c5b703b9)) (q (w 0xf6441d80f701f6 0x10842134d158f66 0x27c44de862106fa 0x109e51385c88843) (w 0x12ba513ca270b99 0x13a45ba4d17890e 0x2ed60398bb49a33 0x2f92687c4e91a1d))) (q (q (w 0x299c5c74d1b80e6 0x1e8c1dc4b8f937a 0x347e2a386ce9a3b 0x155c509c4831425) (w 0x273c35f4d218a3e 0x273e29785f915be 0x15c4691c45b0b4d 0x349e23685ae9a4b)) (q (w 0x140e27d8503093d 0x218a694c0fd0985 0x10fc23983b500e6 0x1a42431c34b069a) (w 0x9c41484d2b8b6e 0x12bc01e84b09a5b 0x34c61b785bc9a5f 0x22da699c2c911c9)))) (q (q (q (w 0x34d643e88b782be 0x57c296887f023d 0x57c2cc487f81ba 0x21fe43f887c9a6f) (w 0x129269cc0db023d 0x344a69dc0dd0a5a 0xd346944d3d8c32 0x3742504d3f869e)) (q (w 0x28ac43e834b069e 0x30da6a0cd3f0fa2 0x29741484c378a6e 0x351631b86e69a87) (w 0x351e373824102ad 0x30de49a8c3710f9 0x245a6a4c4730b59 0xe4c2ea4d4b88da))) (q (q (w 0x353e31786e09a9b 0x2782571c57115c5 0x15dc3734d518d46 0x55a6aac6351aa7) (w 0xa426abc5af085e 0x86c0cc4d5981ca 0xd441a68c169ab7 0x357e2bd86e69abb)) (q (w 0x358631a85890dcd 0x1844351830f0d91 0x35963a081889ac7 0x1f62431c8631a95) (w 0x118c2d74835906a 0x359e4f2811e9a97 0x135e26a843109ad 0xa426b4c4e109a9))))) (q (q (q (q (w 0x1b3a6b5c82b0ed6 0x359c2634d6d8c1e 0x239407e815f01b6 0x131e1a7834d0592) (w 0x17226aec5e31ab9 0x1efa5cecb99173a 0x2b243414d6784e2 0x35c62a284b69adf)) (q (w 0x16ba6b9c4e50d25 0x17426a4d7582d2 0x121c2708d7789a6 0x35ee27386929af3) (w 0x16ea6bec10d09b5 0x184c0cc4d7f8c06 0x360e30c85da9b03 0x26fe1db89bf1a51))) (q (q (w 0xb2c46585e500ee 0x36161a5834f069a 0x350648f8d411235 0x248c2ae84c710f9) (w 0x131e48f8d4109d6 0xd2c1a780e30941 0x34ce5158d331a83 0x16ea6c3c2cd1195)) (q (w 0x1cc091429b8536 0x1b8465b86e49b13 0x21fe43f891a996f 0xd9e24384df06cd) (w 0x4d26c5c1631615 0xd226c6c6a70a2e 0x1a1c6bb4d8f8cce 0x2f9e5f386ce9b23)))) (q (q (q (w 0x16b2521c5751485 0x180c6474d938af6 0x36561108616991f 0x16f26cbc48b14fd) (w 0x15ac5354d998b6e 0x36766a184a09b37 0x367e215842d0dcd 0x1b1a6d0c36b078d)) (q (w 0x100c2578da38d0e 0x1a4c4984da587fe 0x35d62bd8d749b4f 0x335a6d4c21f0c2d) (w 0x177c2e4880b161a 0x1f445158c369b57 0x247c1a6834f1a52 0x13ac48d88ff09ca))) (q (q (w 0x2c9261bc9311b4e 0x323c36481fd0d0a 0x19ac33a82370612 0x24ac45088630c06) (w 0x218c6c2892c90c7 0x2d4c6a088e5186e 0x34a43e887d51456 0x13bc48f891b122e)) (q (w 0x24c46d384e509d6 0x218e47f834f069a 0xd2c34984ed10fd 0x23fc07e88631246) (w 0x1e8c4de8d3e90ff 0x245c22885e519ae 0x23fc16688cb10fe 0x1e9243fc8631246)))))) (q (q (q (q (q (w 0x245c1a68b2f1a66 0x361c431892309ce 0x247c57c86931236 0x186c6d5487f90fe) (w 0x228648b8351069a 0x2392495ca170db9 0x13b4164891b1a82 0x34fc3e88a2b0d26)) (q (w 0x2c9647f8d7b123e 0x1a4c31784c71271 0x232c6ae89271a26 0x34fc3ea8809059a) (w 0x21fc49688ff0972 0x218c4918b25122e 0x2be469a891a898f 0x248c1a584c7123e))) (q (q (w 0x2c9448b807710c6 0x117433944c79b0e 0x19d4216866c90c7 0x23fe2aa859690ff) (w 0x24e61c8845d1b41 0xf22592c6390cd9 0x131c4984c378856 0x335e1b58d16898f)) (q (w 0x345e246857f09a9 0x16e2699c48d09a9 0x356c2dc4d358d16 0x12ba69fc68b0b7a) (w 0x151c4f64d418a8e 0x35763a381b09ab7 0xbba6c2c2190331 0x38c4ed4d87825e)))) (q (q (q (w 0x369e4f482ae9b43 0x4c00680170f81 0xe7c65e47c192b2 0x19224acc4d909aa) (w 0x94c12e4cbd846e 0x10cc02a83a684bb 0x293a6d5c3c707a2 0x1a4a6d6c3170632)) (q (w 0x1a5c4e94daf89d6 0xfc0cc49d38a56 0x36ce2dc82171b63 0x36d636386850b76) (w 0x6b26dbc6031492 0x6b62e485cd045e 0x33025fec45f17f9 0x36ee2958db98d2e))) (q (q (w 0x308a67cc5df19f1 0x39c37c4c2382d6 0x3045954dbd81ae 0x15042468d9a9657) (w 0xba617481349b37 0x36fe22d84650025 0xab26e0c33116c9 0x26f44e280fd13d2)) (q (w 0x87c17081fc9b87 0xa426e2c6cb0d8e 0x123466d482d905a 0x1a5c17e8a7c99b7) (w 0x371e17d86ba94fb 0x6226e4c6130b7d 0x1bdc3a081011842 0x191a6e5c7610eba))))) (q (q (q (q (w 0x2a726e6c2410876 0x1c840924dcf88a2 0x32b626f8cac9ba3 0x2eea6e9c5550981) (w 0x43c26d4bbb8372 0x13026ebc5551bab 0x1c40924a3b9476 0x376e3018d029bb3)) (q (w 0xaba6eec8090b95 0x2c142604ddf81fa 0x37860c98b60960b 0x378e24384df14fd) (w 0x22f26f2c62f16c9 0x16dc6254de78592 0x18642aa86e69897 0x37ae55186d89bd3))) (q (q (w 0x136a6f6c40906f1 0x37c63748def8d0e 0x2e626f9c15f10e5 0x377a6fac6970aba) (w 0x1b5a0b8c17302e2 0x16626efc6970aba 0x14ac4f74df78a66 0x37ee0ae81249bf3)) (q (w 0x175c6fec4330741 0xa4c06d88729bff 0x379c44c8a5902de 0xdac25a417382e6) (w 0x218e31a886290e7 0x2d62700c62f19b9 0x14a46124b598a36 0x5c40b98778984b)))) (q (q (q (w 0x34120b8c2c3113a 0x1a1c25a41738952 0x381628387789c07 0x301a283c5070e9d) (w 0x10ac2d84e078c6e 0x5c60b888bc9c13 0x382e23684e90b61 0x492706c32716c9)) (q (w 0x22c445280771be6 0x5c445684e509ce 0x1c8407182cd112a 0xb0c44e8b330ee6) (w 0x1a4c6f3889902de 0x5bc57c88a882df 0x1f1a0b7c171115a 0x10b432541718a56))) (q (q (w 0xde244ac66d0cea 0x11a433a4899807e 0x15245f3489d8c12 0x5be0b788bc914b) (w 0x5d23dec3510f79 0xd443dc417586a2 0x16d61a885b48f73 0x36521a8c3510f29)) (q (w 0x121c6b447958822 0x22b62718a429153 0x20c2458c4df19ad 0x10046d2483189d2) (w 0x24e626f8938917b 0x3062521c54313c5 0x138c6924be78d46 0x1c5e2f387169833))))))) (q (q (q (q (q (q (w 0x3232428c15f10a1 0x158c2104c8d87b6 0x21443744218886 0x1f44994cd791ba) (w 0x36460f4d6991ba 0x5c6294c1f82de 0x1d74577817498a7 0x1b5c106823105a6)) (q (w 0x216461786b7135a 0x2b244e687bf0f6a 0x3fc05c89af0fa2 0x11f415184c704f2) (w 0xb4c64040b982de 0x30bc35b89ad041a 0x1f4456489cd10b2 0x4ec09447b582de))) (q (q (w 0x17fc31087830a12 0xb4c18c8711101e 0x1adc4d686d7041a 0x273442c872b185e) (w 0x1f445648a950f6a 0x131c05c80fd135e 0x5bc1ae847d0546 0x4ee3dc882a8173)) (q (w 0xe0407f82a70df2 0x12fc26089ad0706 0xa8c26389bd13e2 0x2e424f47b582de) (w 0x1ed442087c30d76 0x1ee205cc47d06c2 0xc6410686830ec6 0x1aec1c082a705a6)))) (q (q (q (w 0x13044d68c470d6e 0x26f44f8884b097e 0x2e424e87c314c6 0x127205cc16f08fa) (w 0x5bc37547b59742 0x203e52e82968dd7 0x204252ec0fd1751 0x102436747bb8f76)) (q (w 0x27144de8da69023 0x4844f28d28985f 0x320607e80770702 0x22626cac46f0b61) (w 0x379e2dd8da5880e 0xe0424280f70985 0x16b423684f29be7 0x27944d74e0f8b56))) (q (q (w 0x3f45044e11823e 0x1aec58b8b9a9c27 0xaaa58bc67b0d02 0x172a16ac2d305aa) (w 0x8ac1148b399672 0x385e1c085c89c2b 0x130270cc0fd0241 0x1f9c2b34e1b81ee)) (q (w 0xe0426145678eb6 0x1f9e0768caa8eb7 0x32ae07f8279055d 0x16aa70ec2010315) (w 0x8bc3304e099c12 0xcb45d74e1f844e 0x19841028716975f 0x15426c4e218cb2))))) (q (q (q (q (w 0x41c4ac4e2380a2 0x389600a80090aea 0x389e34e85610dad 0xe32714c16902a1) (w 0x158c5274e2b8f42 0x26da716c16f0ac2 0x118c00649b784e6 0x18443634e2f88d6)) (q (w 0x38ce34584b49c63 0x38d62cb83ed0b29 0x2bba5dbc16f176d 0x5bc4174aef82de) (w 0x1dd60b78774905f 0x12376c16f0dd9 0x5bc377400582de 0x20fe0b7883e8ddf))) (q (q (w 0x1bc237cc16f0df1 0x5bc37b46f182de 0x1d860b787608def 0x1d723b1c16f0ec5) (w 0x5bc388475d82de 0x1c4e0b787128e23 0x20ea0f6c16f03d9 0x5bc081483b82de)) (q (w 0x293e0b78a4e8207 0x14f261dc16f1875 0x5bc074453d82de 0x30ae0b78c2a81d3) (w 0x334a490c16f1241 0x5bc68a4cd382de 0x36b60b78dac9a2b 0x36f2416c16f1059)))) (q (q (q (w 0x5bc6e54dbd82de 0x372e21f867482df 0x38de37b8749035d 0x19ba71cc3850b99) (w 0x1d0a71dc21b041e 0x11443304e3d8dee 0x1b762ae86dc9c7f 0x374708c0fd1c21)) (q (w 0x3400988009c83 0xf62400c977002e 0x19fc2e549778df2 0x1e04721ca67055e) (w 0xc646f58ac49c8b 0x1352313c1a90c4e 0x19d26f5c48f0212 0x101c4084e478c06))) (q (q (w 0x1b3c352854c9023 0x381c5b24e498d92 0x392e06d88829c0f 0x5e456d4e4d81c6) (w 0x32c28a813495b7 0x1d643f0853a9c9f 0x25641d184d88eb3 0x87c10a834892b3)) (q (w 0x6dc1cf85d8843f 0x156c2ab87b29ca3 0x103420185a89ca7 0x395e1ae89769cab) (w 0xdb425b802f0791 0x200e0cd880286db 0x396613880fd0559 0x293a72dc8990b75)))))) (q (q (q (q (q (w 0x66c2eb4e5d85ea 0x398602a83a09cbf 0x398e2eb805f0ba9 0xe363d9879f0719) (w 0x35f23cfc1750f65 0x157405c4e65873e 0x6945624e678d2e 0x277634b89dc9cd3)) (q (w 0x482735c0e30241 0x17ec5274e6d8e46 0x39c60b685b09cdf 0x1312739c0fd185d) (w 0x1dc5f14e7581fa 0x38ae37c8e2a97c7 0x34a273bc03d06f1 0x16e273cc2af0d02))) (q (q (w 0x7d473dc5bb1b62 0x1efa0fac5f30bde 0xdec59045ef890a 0x2c8607f84c08be7) (w 0x39f601e80c306a9 0xe825decbbd1a51 0x34ba73fc4e509de 0x1dd2740c547090e)) (q (w 0x326a741c27304ea 0x1d043ae4e858de2 0x1a6429186b69d0f 0x3a2e03b81d89d13) (w 0x293a746c7631035 0xb340fa4e8f8c3e 0x26f43ad41f58592 0x6b437b87489d23)))) (q (q (q (w 0x3a560bf82969d27 0x3a5e4d2867d1c2d 0x3a66228855d0b21 0x20da74dcb8f0e31) (w 0x2e6241bc9e713d2 0x201c70b4a97952e 0x2e6454b88550cfa 0x2b7a54bc3810c36)) (q (w 0x38c3e34e9d857e 0x3a8602c83a29d3f 0x662751c9210eb9 0xbc41484ea58076) (w 0x39d2754c3491d4f 0x43c61e4e758aba 0x3ab6139828e9d57 0x3abe2af86250dad))) (q (q (w 0x31ca758c37b189d 0x1dd42e64c738a46 0x3ad606a81209d67 0x293a75bc921023d) (w 0x1dc1dd4eb985fe 0x1d740d186f09d77 0x165c28f89289d7b 0x3ec37c4ebf8b2a)) (q (w 0xbd435c4ec181ee 0x3b165278ec38d36 0x2e62763c6230eb9 0x14cc4c94ec98d2e) (w 0x16ac23784f29327 0x1c4c3a24ecb8b5a 0x106420e83b29d9b 0x3b46087858a9d9f))))) (q (q (q (q (w 0x6ba766cecd035d 0x6044174ed38e8a 0x19dc2e54ed5852e 0x3b6630d8b991daf) (w 0x1d7276dc1010de1 0x8c42e54edd9aca 0x1a3c26d4edf845a 0x7d60fa898e9dc3)) (q (w 0x263e03280fb0241 0x3b8e21184190cc1 0x1be2772c57b187d 0x107c6614ee78202) (w 0x3522774c563097e 0x89c0d84d498af6 0x762775c1d503b2 0x1940904eed80e2))) (q (q (w 0x3bc602781d49ddf 0x262a779c6950dad 0x9141a44ef58cb2 0x75470e81d69def) (w 0x8c1d68ace9c3b 0xeb62618121083a 0x12841f989af0a06 0x1e1a77cc47d093e)) (q (w 0xaea0f6c30303da 0x7d41a48901165a 0x18f419d8b648f0f 0x3bf613b87609df7) (w 0x3bfe1b0837d12ed 0x9a6aecd5d0eb9 0x17ac415401f803e 0x1d0c70e40278bda)))) (q (q (q (w 0x3c0e34e83d89e03 0x1e1a782c20503b1 0xc5c62447878fca 0x9c40c089d48fcb) (w 0x3c1e30885be9893 0x182784c6f90f71 0xb4c36d4061812e 0x8bc32e4f0b8d3e)) (q (w 0x302a786c24903ae 0x9243ae4f0f8c5e 0x148c3d94f118496 0xc9c15d4f138a6a) (w 0x3c5e30185c09e2b 0x6c2756c2f51d59 0xdf41c083d90e96 0x12841f986ea8363))) (q (q (w 0xb5c3ef474b893e 0x3c440e947df89fe 0x29160c28a449e33 0x3c6e15582db1055) (w 0x29241788e951825 0xb845284e958c06 0x5dc10b8c0f1542 0x7d43518bd91e2e)) (q (w 0x2946072889085c3 0x752778c0491de1 0x3bc4261804b008a 0x361601b8d849de3) (w 0x3c760c082f9052d 0x4ea05fc0ff017d 0xabc15681a50da6 0x16dc31785d68277)))))))) (q (q (q (q (q (q (q (w 0x3c7e19386e48da7 0x1a61c18069076d 0x16e2790c1a50b9d 0x3fc52b4f238d0a) (w 0x3c96308819894af 0x3c9e47889ff1a09 0x7f2190c1f50641 0x7d431641fd83ea)) (q (w 0x280e0fa8a028c5b 0xc12557c1f5155d 0x7d4198430583ea 0x301e0fa8c068663) (w 0xcca184c1f50611 0x7d4006433383ea 0x24060fa8900801b 0x4a48ec1f51239))) (q (q (w 0x7d400b401383ea 0xc460fa8310802f 0x328263cc1f518f1 0x7d45ff4ca183ea) (w 0x31960fa8c6497ff 0x37026e2c1f51b89 0x7d412e4dc183ea 0x36fe0fa8dbe84bb)) (q (w 0x314a717c1f51c5d 0x7d456d4c5383ea 0x7d60fa8e0695b7 0x3c42703c2011875) (w 0x9dc4154f298e82 0x3c6e13b8f1a9e57 0x1662796cbf511f9 0x82c0c54f2f82c2)))) (q (q (q (w 0x3cae34d8f2a9e63 0x1e1240cc00d1031 0x36b42b347858e22 0x3400b87fc9e67) (w 0x3cde00b87e89e6b 0x3400b80130ffd 0x3cee30c86729e73 0xc8279ec16b110d)) (q (w 0x4c40c4f3f8c0e 0xc9c6074819802e 0x3400b87929e83 0x351619d8d448f27) (w 0x6b27a1c0e311c5 0x4c79b41ad8e2a 0x38c4774f37801a 0x3d1e1c184c29e8b))) (q (q (w 0x23da6a3c33b1a8d 0x351c1994f4981c6 0x3d1e0808f469e97 0x7f27a6c53710f1) (w 0x221a12ac25504be 0xcbc0fe425f8a6e 0x14b4449432f866a 0x10c421986e09e9f)) (q (w 0xac3a54f51874e 0x5c00980189ea7 0x85c3674019801a 0x3d5e20183ca9eab) (w 0x1e4a7a9cf53052d 0x4c79a47938026 0x3d6630f86609e6b 0x295c7adc22d035d))))) (q (q (q (q (w 0xd841db4a579956 0x3d7e0b589089ebb 0x2f5e1338dab17ad 0x395a6d5c31502ad) (w 0x38437c4e5786c2 0xd2c5674f6181aa 0x3d8e31186d8959f 0x16b2105c20b051d)) (q (w 0x188c32d4f6588c2 0xe045dc84be9ecf 0x27843018f229773 0x2d8e3898b629ed3) (w 0xeca0c4c2070311 0xbf45e54f6b87da 0x24ca5e5cc090a6e 0x17627b6c10b020a))) (q (q (w 0xbac2eb4dff9bfe 0x3dc606e888e9edf 0x2b2440488591db1 0x34f44784f738faa) (w 0x3dde5cc86d71eeb 0x175a7bcc18d16c1 0x11ac4194f7b8c66 0x2e3c40e4f7d88c6)) (q (w 0x128426489da9eff 0x289c6944f8188fa 0x3e0e2bc8832944f 0x19c27b2c5791ec9) (w 0x16044194f858c72 0x3e265648ef89f0f 0x1de43bf8a2b0e42 0x3e3629b888e9f17)))) (q (q (q (w 0x34721a8c3511da5 0x2f0a769c42106fa 0x14b44474bc38c36 0x3e465fa89a09f1f) (w 0x176a733c52b1ccd 0x30d47b34f93846e 0x3e5673687d89ecf 0x16f42dd803d1bd9)) (q (w 0x111c1c38842807b 0x14ac57b4ded8ab6 0x39be2fc8e6e9f2f 0x2ed27cccbdf1bfd) (w 0x15545114f9b848a 0x3e7e11786d89f3b 0x106e331841b0cb5 0x20ca7d0c5db1309))) (q (q (w 0x19043744fa38c6a 0x31ee63d81229f4b 0x23a27d3c379155d 0x2d4c1dc4fa9957a) (w 0x3eb616688f89f57 0xe245d84faf858e 0x18141b485c09763 0x15b42bb88329f63)) (q (w 0x3e1e2c48f869f67 0x2bda7dac50b0a99 0x2b6c7bd4fb782ba 0x3ee634286a703fa) (w 0x12fa7ddc0670241 0x10a41d34fbd86f6 0xf627dfc3cd07a2 0x3e2c72c4fc19d82)))))) (q (q (q (q (q (w 0x18ec1d04fc381fa 0x55c6e686e89f8b 0x3f264f482909f8f 0x3be2410ca211041) (w 0x1dcc4de872114c6 0x3f2e4dc8ef98ed6 0x3f361388b09111d 0x3f2a65ac3151969)) (q (w 0xaba7e5c0e301fa 0x36b436c4fcf8336 0xe045c78d1c9fa3 0x148c5274d1d8c36) (w 0xbf44474fd38a6a 0x3f5e1168c2a9fab 0x2b927ecce59055e 0x11f434b8ddf0c9e))) (q (q (w 0x27c43f685910a56 0x11f424f87c31456 0x342432c4fdb8a56 0x269433b84269fbb) (w 0x3f6a213ca970702 0x115c2cc4fdb8aba 0x57c5704fdf82c6 0x385a570cad30a5a)) (q (w 0x11a41bc4fe18c32 0xcd619a82ba9fc7 0x16427f2cfcb1221 0x16c2516c49f145a) (w 0xbf46a14fe788d2 0x2444138888f1812 0x3fa6071847d0582 0x3eba7f5c2f11371)))) (q (q (q (w 0x119c33a4fe99fd2 0x3fa67f4899e9fdb 0x367c41986a9175d 0x5ac2d585af0802) (w 0x349a7f7c32d0af6 0x2c3c3e64d2789de 0x3fc65a789b8961f 0x3f5a7f9c4f10d25)) (q (w 0xb347f44ff585f6 0x360e1bd8d829fd3 0x19627fbc09b0165 0x20d44d74ff98f4e) (w 0x11340378fc0906b 0x1f245a983b3076e 0x3dc23e8e570942 0x15042a488329f83))) (q (q (w 0x3ff621688329ff7 0x17727ffc5411065 0x18ec55050018742 0x401621d8156a007) (w 0x2402803c6a31c61 0x3d4c473500984a6 0x1b1a473ca591456 0x3c8e30783691e46)) (q (w 0x15542ae8c3f1341 0x36b417c89b89ea7 0xfcc20e8a590ace 0x251c4e58af70e36) (w 0x223c0ae8da11f02 0x119422d883309f2 0x3b2c2d684f310de 0x11f425c84930b56))))) (q (q (q (q (w 0x155407e80e31262 0x2b9a2b3c97b02d6 0x26e41328ae7862a 0x1e04382886f1cb2) (w 0x127c44787cd02ba 0x5ac2b3851b15ee 0x3f44bd80e308fa 0xb4c10381ec8acf)) (q (w 0x2ccc11681431f03 0x1e0438282af1372 0x26bc5d488350fb2 0x9c407e85671c22) (w 0x3fa435882c11222 0x2bda0a1cfaf01c6 0x223c7f4c52d02be 0x50c160891101fa))) (q (q (w 0x50e7d7847d01c6 0x344a23bc4770ef1 0x207432c500b85d6 0x109e30d8426a01b) (w 0x127c1ad851b1d29 0x403e52c8a2b0942 0x36746b583611e11 0x3c2638c811e9ad7)) (q (w 0xa42808cae110f5 0x2d0c2cb4a5394a6 0x35fc45d4b438cb2 0x11f4570501382ee) (w 0x2bbc77950158aba 0x2ccc17882070d96 0x2b2438288591372 0x146c28e85290fb2)))) (q (q (q (w 0x20d45d484c1062e 0x9c4071847d0aba 0x1b2c3828fea8a3b 0x2ea4260851b0fb2) (w 0x11da577c0e308fa 0xc544e58e590b1e 0x1a8c57785550dca 0x77223bc0e308fa)) (q (w 0x1a1434a88591906 0x61462449cb9592 0x294e5298a089893 0x17540cd837b14d9) (w 0x10a42d64c838bae 0x1d45f24ef38862 0x405e6b183209fd7 0x18f437150198dca))) (q (q (w 0x222443a8c070642 0x3c6a80dc6a3061e 0x10dc48c4f1b938a 0x32c280ec6a30dc6) (w 0x8f45cf4dfd9bfa 0x40864118e3ea03f 0x26ba4d5c1631355 0x157407e8aef1396)) (q (w 0x36c413186749397 0xf0e2dc85bb0786 0x409630190238b6e 0x409e46389cb1191) (w 0x243a814c2cd2049 0x40ae81488f71396 0x11f457089cb10f5 0x2e5a4e5c2c30aba))))))) (q (q (q (q (q (q (w 0xefc1e082eb197a 0x2c140cd8b9f1712 0x217c6898f770cf6 0x2b2439188591356) (w 0x238c07e89af0fb2 0x124c815864d1396 0x15742c686d108fa 0xb2416190270d26)) (q (w 0x390443c43bf859a 0x40424e5c15b11c6 0x56c4e580e31c22 0x11f416482c3077e) (w 0x12e42498ff30aba 0x24741a443bf8b1a 0x3fa428e88889397 0x11f415180fd098e))) (q (q (w 0x58c6ec451d81c6 0x13c4238867495c3 0x1c745704dd98d26 0x4042585c1631616) (w 0xefc28e855d08fa 0x11c479d4e418586 0x26ac42f85cb04d6 0x270c38c867f11d2)) (q (w 0x3f40d28c2f160a 0x26bc3ea8809118e 0xb2447888e301fa 0x37743ea49c388fa) (w 0x3f458289af0cfe 0x23c4471883d034a 0x15744e182c908fa 0xefc72082c30ede)))) (q (q (q (w 0xa1c81243bf859a 0x16ec2a48898907b 0x270e3018db71a0a 0x124c41e84f10b6e) (w 0x3f0a41ec2870972 0x20f43494ddd81c6 0xd2411b8900907b 0xc540ad82f10a36)) (q (w 0x38447e58ba91906 0x242407e82711bba 0x131c071847d1166 0x1c8c0e481209c83) (w 0x3be458287d91666 0x11f407e8271135e 0x3e544d74f3b81c6 0xdec0cd8b9e9f87))) (q (q (w 0x1d4c25f81d5204b 0x409e3b58771137a 0x3bac0ec87471e21 0x40b630c865ca057) (w 0x1bc42ea85f71e22 0xd841bd83ab0d9e 0x27bc25084bf0a36 0x1d5c51589bd1052)) (q (w 0xbc4815874f0e9a 0x409c5a6829704e6 0x3cec2db85c308fa 0x1dc7e180f701f6) (w 0x26f47de482981c6 0x128400387c31962 0x16f4561835b06f2 0x240c487882902fe))))) (q (q (q (q (w 0x16dc72084ef1e76 0x131c071847d0926 0x2e7a414c693107a 0x2ccc0cd817f15b2) (w 0x9c47c58ef9055e 0x38c277890901fa 0x1c62561c5b7098e 0x7243b181210276)) (q (w 0xc641578b330302 0x37747c58ef9062e 0x38c23e80fd04e2 0x175411e8cca8277) (w 0x146c1bd85ad173e 0x28ac4de89ef0986 0x11f4090871b0e32 0x2b662db80e30da2))) (q (q (w 0x2b6407d84bd1f81 0x240c4878f5f00ee 0x158456184f10276 0x1a4c41485550ac6) (w 0x131c07184b90926 0xd443414829907a 0x1a5456480470632 0x26bc7e18b05106a)) (q (w 0x3f4071847d15de 0x81c76e404784e2 0x2ccc03783170632 0x3e2c77c8ad91cb2) (w 0x5ac55e88cf1f96 0x232407e80470aaa 0x170c071882911aa 0xd46161883d098e)))) (q (q (q (w 0x242409dc13b1e75 0x9cc7884829898e 0x1d5c38281d9169a 0x20a655e8828907b) (w 0x385c561c5b30b79 0x243c41e861b02fe 0x3dc80788090de2 0x1f541ad836101f6)) (q (w 0x2ee47e187d90fa2 0x131c071847d097e 0x20f648180770702 0x20f256ccf950eb5) (w 0x395a41ec4c70276 0x20f4577c5630ac2 0x2b6407d80f717f2 0x242c481838100ee))) (q (q (w 0x38c23e88290276 0x272a414c4c706a2 0x396442e86a7062a 0x3e2c03986cb02b6) (w 0x2b6428d894705e2 0x233c70983811f96 0x235446480fd157a 0x131c41488d7112e)) (q (w 0xd461a880e308fa 0x482414c2f1052d 0xd2c72b483d98ba 0xd4616183509397) (w 0x2ee61a88abd141d 0xac262ec2c91625 0x66c02d80571b56 0x130c1bd8b9f1962)))))) (q (q (q (q (q (w 0x1c640b589c5137a 0x16dc7e181210aaa 0x238c47480fd00ee 0x332e62e82c908fa) (w 0x23c44718c8111d1 0x283c6658c5d0592 0x1dbc1a8847d1772 0xb341df82c306a2)) (q (w 0x6740c08c2a86a3 0xabc1568fcb1666 0x9c42638f8b1df2 0x38c1dfc2a301fa) (w 0x2f9c2858f348edf 0x20ba5dcc6a30d96 0x1f343828c819e3a 0x2b4c1128dab81f6))) (q (q (w 0xbc443d8c071fd2 0xc8448c901d1772 0x131c48a889f1ac6 0x1dbe3b780e308fa) (w 0x11da5dcc3510586 0xb0c464447781fa 0x2ee447084771bbb 0x2ca25dcc351059a)) (q (w 0x142c40c4e138d46 0x358c1908919203a 0x23f444d8be7140e 0x3e747084e418592) (w 0x21e447e8e1302be 0xd4462e8e41061a 0xb0c4714e139772 0x384c720830d1caf)))) (q (q (q (w 0x30aa5dccbb906a2 0xd441df4c2b833a 0x2ebc48443bf81c6 0x2c7c709c6a30586) (w 0xefe5dc8351077e 0x3b763518baf11dd 0x2ee41a88b290592 0xb2472b43bf877e)) (q (w 0x3e563518bae9e77 0x3ef61388f8b055d 0x3e5446a4fc181fa 0x2ee41df900f91c2) (w 0x3b521a8c2cd06a2 0x38c7e18ef900ca 0x2ee60718fc0877f 0x3f476ac2c31219))) (q (q (w 0x48462c8b329f83 0x1efc38c876b0ef2 0x23644868271004e 0x17ac2f682cd0586) (w 0xb24479847d01c6 0xd461a88c599f82 0xa4a7e0c16b0b55 0x4ec02350279892)) (q (w 0xb0c263847d2022 0x31846ec40478aba 0x1f343918ae110c2 0x180c6db851b093e) (w 0x147446485e1121e 0x124c07180470b86 0xb242c6847d0972 0x11e1a882c3059a))))) (q (q (q (q (w 0x7340368cab0e95 0x28ac62e8fc3131e 0x1f643e887810e46 0x231c79d80fd135e) (w 0xb2423e855d008e 0xea416184c7059a 0x12e4249869309e2 0xc82023c3510b1a)) (q (w 0x11dc470451d8c16 0x11c161876f1192 0x406c7204477859a 0x3cec62e8e1102be) (w 0xb2447e86a31f3a 0x27fc1358dd88edf 0x217c3b785e111ee 0x26bc3ec87231356))) (q (q (w 0x3cec35180fd1f3a 0x11c23b88c711fa 0x12e424982c9059a 0x11e2c683510d62) (w 0x11de48484ef1205 0x231c47884ef1995 0x270c487476f91de 0x13bc2db89030bca)) (q (w 0x124c09d89091216 0x180c17549c3898e 0xd245cf85bb046e 0xc540cd817f02d6) (w 0xbc472c82af1666 0x16dc7c58ef91906 0x232413880fd1f96 0x38c4e188d511ae)))) (q (q (q (w 0xb24349847d0ede 0x11c16184c7059a 0x23a23b7c6d106a2 0x11dc09d88ef09de) (w 0x359a4e1c4c70bc6 0xabc3e886950b8a 0x3e2c77c875b14a6 0x38c13880fd119e)) (q (w 0x235446388c909de 0x1a4c23e876f1386 0xb0c26382cd0592 0x4822e2c351008e) (w 0x72c599476f969e 0x38c07e8bb91df2 0x72c70989148397 0x171480782c3098e))) (q (q (w 0x72e1a88047059a 0xb240e58edd11f9 0x662023c5c5008e 0x316402341cb842e) (w 0xd4628e8a40808f 0x142c419451d9bca 0x301c5208a07081a 0x24645b2901d0c7a)) (q (w 0x171645f8d630642 0x36c41bc830f1021 0x180c2dc85bb007e 0x68c58249c38b6e) (w 0xda47244a538202 0x317645f8a0298b3 0x320e2dc8f250b79 0x16f2665c5c51341)))))))))) (q (q (q (q (q (q (w 0x17621b7c36f032e 0xb1c46e4db180b6 0x376630c866c858f 0x24026f2cc070691) (w 0x77c1298d9916b2 0x117433a41df8692 0x1a94650836918a6 0x32825acc5bb0b72)) (q (w 0x1a145ac4c53991e 0x2d663018bd9191e 0x405c603863d16c9 0x390645f8b589c27) (w 0x2662724c85b1db1 0x3b7645f85e116b2 0x3b6653389f11db1 0x2eea720c0471c81))) (q (q (w 0xae48024f25846e 0xe4c2bc85d90baa 0x25ec2a485411066 0x3c94480888f202a) (w 0xb3c45f833f068e 0xae62db81c5050e 0x3c9644790151415 0xadc7b7cf6f0bb1)) (q (w 0xae479283490646 0xb3c4a58e410b6e 0x11c4c281c5050e 0x1c8c57042b78da2) (w 0x59c569886f0f9a 0x38c23e888f1416 0x261415b8cca8573 0x15742b342b7808e)))) (q (q (q (w 0x28ac0ef4323931a 0x20d40ad87d1062a 0x9c41918e11135e 0x11f4160891101fa) (w 0x332c02380e3117e 0x11c4c282b711ba 0x155428d8e0e83bf 0x38442ae8a0a856f)) (q (w 0x333c059432382b6 0x3b2c23785410a92 0x159e031807110de 0x384441ac15f111d) (w 0x333e15e89110aba 0x20cc049809b0159 0x11bc48085410a92 0x574031886f04ae))) (q (q (w 0x3f445f8e111f86 0x2cb47c94e0f911e 0x2b406389369c83 0x9b404d815702aa) (w 0x24c1c9845b1c82 0xd242a085491066 0x1a9422d8832926f 0x28f479185ad1c83)) (q (w 0x25ec7078555126e 0x24440e28349199e 0x378445f8b59057a 0x280c2db836f1ee2) (w 0x16dc6f08f710646 0xaf4488894b117e 0x77c47c8985008e 0x11c4c28ccb008e))))) (q (q (q (q (w 0x11c0ef88f9058e 0x1f642b38e6c83bf 0x124c1df84c30aaa 0x24c44c6847d0972) (w 0x53c2b789fa926f 0x3cc15d89fb82ae 0xdec80a897b126e 0x16dc5dd85d90482)) (q (w 0x223c589822511f2 0x252c1a182cf0372 0x71460382f1130a 0x22fc187830d1406) (w 0x77c18688f90572 0xb047f24937808e 0x2374665c98d1262 0x23e470989a1126e))) (q (q (w 0x22fc0ef82f1061a 0x23e20efc047130a 0x314a49bc88f202a 0x291c1a44ccf917e) (w 0x1b2c30886a7065e 0x2ea4038851b0d9e 0x23e407188bf1f86 0x21bc0388dfa9bc3)) (q (w 0x1c8c0ab809b1c1f 0x20cc44787cd0af2 0x146c2a08549093e 0x378407983250f0e) (w 0x22fc23e893712f6 0x23e416782b901c6 0x2ff26f0c047038a 0x21bc1bd82570c8a)))) (q (q (q (w 0x20cc3e1815d171e 0x15042a4849f15ee 0x2ff62e1847d0a36 0x1b2c2d6860f1c81) (w 0x3b744478bfd0d9e 0x383a720c8f901c6 0x20cc3e6809b0e46 0x146c2a08549093e)) (q (w 0x3cc0ab8787111e 0x333c4cc861b1c82 0x3d4c4bd83250692 0xae41678de10aaa) (w 0x71445f847d0da2 0x333e02388f901c6 0x383e61f8be71f0d 0x24445dcc1a51771))) (q (q (w 0x23e466789a11c1e 0x333e0238931131a 0xd2428d82591201 0x26647b8832314ba) (w 0xac42e583150c36 0x1f5433f87811012 0x11f44d78b050fb2 0x69407e8047117e)) (q (w 0x2ff45328bbe8647 0xc5433f8349048a 0x186c7c582b1055e 0x3dc44478b591332) (w 0x15542ae897b1416 0x263407e81a50646 0x11c76e88bf1262 0x333c0238a690da2)))))) (w 0x146c7b88a5c8647 0x297615e89111422 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,119860593524764),(15,10920940888539839766533),(19,227056332455986),(22,62871669684270893737582734),(25,972891882211819653),(30,1017930077441392789),(35,139104931733589),(48,7305658333200229924999),(52,99135754523020228232028167),(85,4868332964281059952614886513688712),(92,2576175541549289389421073097367607),(94,1531274456545288211),(95,1062178850868946647605405974547),(100,100067639189659),(102,968371786755506323),(116,207993875794555023565875363844),(129,25994340335139282386731012),(157,314468809722822688578870878249),(161,1116985623434682453),(183,3456759799952514301659015063176339587286056964),(184,4612122914324513988628),(185,1062976520485282005),(186,26643054691),(196,1315084628981489668),(197,1315079681447600132),(204,810742502202318980),(214,7261830578286269596025549368918039),(215,10847144907794660253702),(216,144294679154188313281223648958407906746374),(223,819750800968704134),(224,1035923583082487942),(225,1035927981531652230),(229,851279296895164548),(238,1121527164602957921),(239,1139466786656919624),(246,37480611392548597035008028),(250,9408979020801499439266),(253,15790975927630359339028),(254,102266259734690),(261,11363685274753373192237),(264,2287643984012358369288),(271,130304879992992),(298,1085469776657326242),(302,102266461036706),(303,1008875042450939989),(319,1126024165750956215),(320,1126024165952250003),(322,837769598330101906),(325,314474552673922235021151223861),(326,1866130252360779871084523250941964),(333,129757540229301),(345,279803768798001336046537932822),(347,614091105568179117806267916381),(348,9150310187934404747305),(351,194065949949960),(355,16644481064),(362,1396149423549374502),(366,155039394127890),(367,126035017979635242799349786),(368,1148557009375445188),(372,119859586490514),(373,1144046262788087982),(374,124258908332187),(379,1711436584052023325),(386,103915996954786),(388,1139514621721690274),(392,9408979020803646857378),(393,138551150149807),(400,140200551743650),(401,626458415337385839713141301289),(405,1720444882952806462),(407,105015642783906),(408,1148522920622260386),(409,1148539962448511138),(410,824256600089084054),(411,13614165544744260255752),(424,9408979020801566539938),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1459208065542299652),(434,1459212463857246212),(435,1139528917520589001),(438,66498890031625530464845957),(439,124258304303237),(444,954875284611965060),(453,12027664488512367419398),(454,2150187984958800258232302042628102),(455,12027736550504854511622),(464,963883583378350214),(465,1035941177416278150),(466,1035945575462789254),(467,1035945575865442438),(470,3813808562813886004199673262402319199525584916),(479,17614177706080137517558736140194095126),(481,72846488512917024972112040),(487,7969952822025031950483),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,986377388634980484),(499,119860593524899),(510,128452353245149422426816524),(525,13577312604388730724400),(528,15237582624165011775561),(530,7933005284632488460420),(531,314470925970277392874654548041),(570,2941225),(571,9187455929888497270838),(584,981902380739747986),(611,1491011),(612,2793753),(615,12544222866021097775172),(616,1265540635704983572),(619,972895731106570390),(640,12986944727088527310875),(641,1531276106215890964),(643,1337598229742911508),(644,126941712488478997090025498),(649,9371954918370892693659),(654,9408979020804250894498),(670,20605184100368234123130393486312914948),(679,138553499295956),(681,1585320401457192977),(691,344406965955950928301417349160211430318089),(692,311992929939422362203222278210),(709,1013431976379195542),(730,26106183779),(738,140204713115879),(744,1121527164602957950),(745,131404995559591),(759,15385134050510213890067),(760,1639378441399271468),(761,99139259521501017833545736),(762,1144052860663316666),(767,1639371844329504812),(768,13503584176538181550126),(779,1135039063399170220),(787,4686022490505305563183),(789,13503521126143398363182),(790,8302007725051375820960),(801,1144046262788341966),(802,1144046262788341934),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(833,1927607717301207090),(848,14610388828108989612090),(855,1013428127551529110),(873,140203907670182),(878,14093884489946423287870),(885,22972247214609227875139588),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,1017933926738911410),(890,124824616366432827151122451),(891,1823994134176776196),(892,1842008532686258180),(893,1724931989905834064),(894,15385147558008749203476),(895,4584134092311321270224813182828564),(896,2810165),(897,1855536379099578400),(898,3547445),(899,1396146124611698710),(902,3350797),(903,3481873),(904,1751958533056086060),(905,1769972931565568044),(906,13208337187768711176199),(907,37480722203628425615786028),(910,2892057),(912,3514649),(913,3547417),(914,3219739),(917,3318043),(919,3416349),(921,3514653),(922,3547421),(926,3318049),(928,3252517),(931,3252519),(933,6896229739833882389283882276012036),(936,2892073),(937,3481897),(939,3547433),(940,2150173130585465956269840052797468),(941,12618036865013211799574),(942,1783483730447679532),(943,14794766178158820032578),(944,1819512527466643500),(945,1842030525603495980),(950,1265544484197122068),(951,169876023050248),(954,2150190453584585897409895756611588),(955,2548009),(957,3449143),(960,3547447),(961,14942340130748496445506),(962,32038784983802034472189980),(963,626464157809090749059327852694),(969,981897982156013608),(970,138554573168781),(972,3252549),(975,32040297801484556246286402),(979,3023177),(980,3579082725447983857672),(981,15827774833589406449672),(983,129661279064764051601522700),(984,124826092304153396034289690),(985,14610298737421724516418),(986,257519336601526065335468851208),(987,900800198816596040),(988,27381252195),(989,2990417),(990,27112816739),(991,1878068121400131634),(992,981901280825409620),(994,163279624388616),(995,4612100396326377136148),(997,3579091739244308365320),(999,14020088513050473570349),(1001,12950091770787864870978),(1003,113260906021007),(1005,1896082519909613618),(1006,1945622115810689074),(1007,15053110685878018875453),(1010,1720444882952609847),(1011,7859209291242790887558),(1012,1134987379439861884),(1017,3514721),(1018,1144034165945630846),(1020,1080944183911415920),(1021,963850593599782998),(1022,819735405523927094),(1023,1035908187637710950),(1024,1008926177124515936),(1025,1071983720074371111),(1027,3449191),(1028,3481959),(1031,1535760461839237140),(1032,139101979844796),(1035,14610325770565971460142),(1036,981897982156111924),(1039,3121521),(1040,3023157),(1041,3481969),(1042,4169450589554852831249),(1044,1387212592636002324),(1045,1860053722890649650),(1046,51177427936563469212387987540404125700),(1047,51177427936563469212387987541813526534),(1048,1085491219550249096),(1049,136354073264332),(1050,16643792929),(1051,115759333124481663594061846),(1052,132507124900045),(1053,983027757818548728225922727940),(1054,31433842382078812067364872),(1055,262468981064678267941168398340),(1057,29319919505397767626555414),(1058,99136086640987943144554504),(1063,314474553079809160784370073648),(1064,436895898468384797),(1073,1148550410023805104),(1081,990909030104375444),(1087,132506990534832),(1098,9372031486712457068718),(1100,954875284611965093),(1102,1139543211977056432),(1104,7379269648765816537155),(1105,3394583752916426981384),(1106,9335065929974206136480),(1108,1121518367436087446),(1110,123709488177287),(1112,120960709206217),(1115,436895897662758920),(1116,1134975282328608853),(1118,1139529467276435661),(1120,1265559329550417942),(1126,257520848017045989605989679112),(1139,69287733488148979809892869787776860166),(1146,314473646385435442613234032681),(1151,1585389670891126816),(1152,9335043396581027332258),(1164,140204712902846),(1166,102266460979345),(1168,1787965339640979460),(1170,4685909893919564873760),(1172,123314603042287727034376258),(1173,38387453493361538668937248),(1175,1261025489796005893),(1177,136349240836228),(1179,9150395778318362927189),(1180,1085485721992159433),(1181,1117003218305556617),(1187,3210116313280386695188),(1196,4503229787095005882048728666259588),(1204,981902380337037398),(1211,262470492037476332790507159556),(1223,1261055727171174407),(1225,1585335794821480477),(1227,1589840494832894014),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,15975348768584749072392),(1237,1261061224729329681),(1238,1720444885033271358),(1239,1540282755446382614),(1240,114860497212369227316109380),(1241,1265563178176659478),(1242,3468379737510031573000),(1243,1387155418501308469),(1244,1387155418501275701),(1245,9408812373322977894598),(1246,3383639),(1247,257517825333530544712203034632),(1248,1481735960290443286),(1249,76473450461716898882420904),(1250,3383607),(1251,2547993),(1252,2287643992258695577620),(1253,262470492295739760873408970758),(1254,3416445),(1255,37783101264009320020279328),(1256,37783433354953239219109968),(1257,38388006945224996063715360),(1258,3456788386828252150479121184780894575161032708),(1259,131401304367238),(1260,130857387319462),(1261,1261055728110796820),(1262,14093884498193834369086),(1263,140203706269907),(1264,139105000104156),(1265,139104395952347),(1266,2810137),(1267,12655038443398636167190),(1268,1540282755446104086),(1269,1396149973036736534),(1270,140204713017564),(1271,1531274456680013844),(1272,3383679),(1273,8892402620099441590445),(1274,7969952822025367494789),(1275,309521886228302930912586989648),(1276,1387141674136125469),(1277,68009087940328049544970382),(1278,8707854093673433104436),(1279,1067452076055724084),(1280,1067469668241768532),(1281,12819202210),(1282,977380080823631924),(1283,140204712886460),(1284,31133234447846165530722324),(1285,16644317280),(1286,2531613),(1287,136904230830132),(1288,140204712886453),(1289,29319919527921814218211350),(1290,3137889),(1291,1724931989905735712),(1292,1544781406935744532),(1293,140202833838296),(1294,111229919670204060412805168),(1295,15034155104),(1296,3449141),(1297,17114808542),(1298,17114808535),(1299,257522661627167870579594682406),(1300,1400652473018236948),(1301,3416405),(1302,29319919527918515348176916),(1303,972894630990889096),(1304,29319919527919614859722784),(1305,1040455773166575782),(1306,8523368657784919367830),(1307,3449173),(1308,1866192158128120523177374324523020),(1309,115465033918161135642271766),(1310,139104999932085),(1311,1927609368179343420),(1312,140204713017532),(1313,139104395944149),(1314,11363442076524398936069),(1315,136351925542928),(1316,139104395952316),(1317,139104060145843),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1320,1134975281522974741),(1321,28412966863738020437499911),(1322,140202833264782),(1323,767611684168205080125381959686),(1324,3416373),(1325,84930433299070833855250452),(1326,77078356169926126619779157),(1327,25692699239112873404039188),(1328,170428463505427),(1329,3514709),(1331,3383655),(1332,16644481078),(1333,9335052421375286984858),(1334,26297162157928486757777430),(1335,1531277205727518788),(1336,115465033918152339079282710),(1337,703187724824897537175839735820),(1338,124258572869796),(1339,3121461),(1340,4612235510911798231069),(1341,1391681012522254396),(1342,14020097521897922011165),(1343,972894631594893460),(1344,15168315597),(1345,2531625),(1346,124259109773476),(1347,14020088513049064480837),(1348,1017930627264094341),(1349,16711852233),(1350,1387154318989631508),(1351,309521886043754412734392074260),(1352,999903580410617879),(1353,15839543333),(1354,3449175),(1355,314473646385417427664969064521),(1356,3449161),(1357,12987079838376621506589),(1358,257520848017045989606123896840),(1359,257520848090832965900962103304),(1360,140204713033950),(1361,3137847),(1362,1724912745834758182),(1363,12987079838376621940768),(1364,1261048029985800197),(1365,15167496261),(1366,262470492258846274375257702404),(1367,1135039062660972740),(1368,1589839396126556220),(1369,13614165527149926465544),(1370,37783433305410893599178784),(1371,1860016886029533206),(1372,1387141674270367780),(1373,15168282788),(1374,16711950537),(1375,2793801),(1376,139103389196484),(1377,13154680931),(1378,1396149973036736550),(1379,277331515939624790701357154348),(1380,3514711),(1381,2810167),(1382,1148555905367113890),(1383,32039854985043498058162180),(1384,1139534965237235890),(1385,12544222866021097578525),(1386,15167946821),(1387,37782916796576829731733536),(1388,31133049957880829806018568),(1389,1040433780048076967),(1390,1531274456680013877),(1391,12987016787981905764384),(1392,1261061224729313297),(1393,68010194893611054185111712),(1394,37783433354950489835978772),(1395,96767761178685),(1396,104465416298529),(1397,871570240589225271613538598944),(1398,1540282755446382662),(1399,21103644603738431296487039146972561414),(1400,37783433305411993916112928),(1401,132507124760749),(1402,1544788004811014176),(1403,3394583760613008392212),(1404,16711868629),(1405,1265562078530912276),(1406,17114710238),(1407,124259109470341),(1408,100067437764742),(1409,954831846989602900),(1410,28412966863738020437475350),(1411,3468379737511575330854),(1412,562996686222671901),(1413,4169401061502011736081),(1414,3514697),(1415,187468880183304),(1416,37783433282875300054728712),(1417,12080291861),(1418,1585381974309830688),(1419,37782326446705681365180436),(1420,68310359903299754909147156),(1421,114860497212360430753120276),(1422,11400650838089163833364),(1423,139654687866934),(1424,12617996332616565317651),(1425,136903559659574),(1426,1085497266461343919),(1427,13154230309),(1428,139654687866932),(1429,999887088206897294),(1430,103365838430368),(1431,12101573072442572193833),(1432,100062068129825),(1433,1387155418165714980),(1434,98962556485665),(1435,12818825270),(1436,886458763938104537795170590758),(1437,15200680126069894455316),(1438,140203706245310),(1439,12101532526851584983081),(1440,1711436584052219964),(1441,279807698323500492044639010848),(1442,102770058244436240212721684),(1443,139646433239073),(1444,12138340443856163864596),(1445,756658069954011176),(1446,1387155418031472676),(1447,2531609),(1448,92368641007625),(1449,3481929),(1450,2695449),(1451,180871810416648),(1452,1139543210366304418),(1453,1481731012152557588),(1454,1261106857414754312),(1455,1261038134985228295),(1456,139103388934308),(1457,3910993502292410744876),(1458,140204713033918),(1459,1720444884026638387),(1460,136903425425462),(1461,117658549403664),(1462,136903425425448),(1463,124258572861613),(1464,180871810433032),(1465,9408956492909435797708),(1466,990910679573217481),(1467,999903581619470359),(1468,9371909852130196578344),(1469,123151745196053),(1470,972895731307806868),(1471,37783433282889047305846804),(1472,4612235505416387600413),(1473,132507124736176),(1474,163279624372232),(1475,34154847844943360432537620),(1476,8523404687681584226503),(1477,10920981438529343397926),(1478,13208364209916567248966),(1479,124825649627337670324174870),(1480,1531292598621872157),(1481,99136086640974748803276808),(1482,4686035991410395021341),(1483,7674638264415596716168),(1484,14093884496544566927454),(1485,12544348966810663755796),(1486,2576168111189560932868859259240518),(1487,15503769766),(1488,12581147876616525348872),(1489,8302007728900404797638),(1490,1013430327178879174),(1491,74961592143371466979074180),(1492,3468402264857574031380),(1493,109960826789897),(1494,2941257),(1495,17114808545),(1496,272378244514514778270625611783),(1497,257515709381291294091685036040),(1498,38387564200843729929895953),(1499,172884213875445638383925584918761343156265),(1500,262474421378472006061226631209),(1501,130857387352239),(1502,103374594950228149008785430),(1504,139102986404027),(1505,108203546882508916916019270),(1506,14020088513048594579485),(1507,8302025743848334500000),(1508,9335065929974206242976),(1509,37783433354946641343717405),(1510,8892344075504450134176),(1511,1013428677844271264),(1512,8892344072205848141984),(1513,8781474434586324025489),(1514,127008760193063),(1515,4888630234908171157745157717655721),(1516,139105000104124),(1517,8855473099851636269140),(1518,8855401035659521876039),(1519,127008760733831),(1520,140203706310846),(1521,12101951378660031799337),(1522,99136086640974748669059080),(1523,140204712763580),(1524,130303671771268),(1525,614090198910635812091953750055),(1526,99135754491495030840434705),(1527,15348186522466875359270),(1528,108202919607636519171989542),(1529,1085497267669508272),(1530,17114833118),(1531,8523368653936024158343),(1532,257517220870620737397615394824),(1533,111225861386506744800010288),(1535,1148550411634221218),(1536,14228299911),(1537,102761830983071316857487369),(1538,132506319429833),(1539,139100905914530),(1540,12544348966810663952413),(1541,15973802182),(1542,1720444885033402430),(1543,9408924967160610390178),(1544,138004548583588),(1545,1139540462862368932),(1546,17114833111),(1547,108202698242201285109932073),(1548,1013430876867518665),(1549,9408979024651333779644),(1550,136354408882380),(1551,1823994134915096582),(1552,11437229051169969717255),(1553,140202833576112),(1554,12987016787981436035104),(1555,1261048030589878294),(1556,12987070831176964505632),(1557,311992928758700120051905011751),(1558,103365905481791),(1559,15237433991081509568534),(1560,1711436584052031547),(1561,136353871487108),(1562,1720444884831576111),(1563,67405584369311056089612424),(1564,1720444882952527919),(1565,33853833920188962826453008),(1566,999917329072070806),(1567,140204712902839),(1568,1261054627659644933),(1569,1148550411634475184),(1570,980480551227314684194674253890),(1571,210015244607582),(1572,421971238626495623837783361260723659489286),(1573,130857387614409),(1574,990910129817288852),(1575,12101532530700077023273),(1576,99135754568059523376398344),(1577,1139543209493799074),(1578,1261048030589878292),(1579,12101532540045925842961),(1580,76473265962750964462559420),(1581,10367538570177045381128),(1582,16644563116),(1583,31433842382078812738453512),(1584,819752446477123600),(1585,1720444884026376251),(1586,65894390187793823386845316),(1587,114856845130878787506880604),(1588,1085494518957400239),(1589,1148548762098712766),(1590,7969961829224622252167),(1591,999917329072046230),(1592,108202698242201285109817351),(1593,1531292598890307652),(1594,1121517267924459668),(1595,9150557956290641444996),(1596,1148550411030200482),(1597,31435023117832310411673608),(1598,89464348038150891455676424),(1599,132503903371409),(1600,51177427936563469212387985891740778502),(1601,9335070422577039343748),(1602,999917878961037335),(1603,9150670559477277343948),(1604,8523368657784785150088),(1605,1117025213370474697),(1606,138553499295951),(1607,139104395690171),(1608,89464347790448513903558663),(1609,38388006895683750760775712),(1610,9408961006405741690977),(1611,2941239),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,31433842382079912250097672),(1615,12987070831177568526368),(1616,132503634845858),(1617,14462706768234515324934),(1618,1265564827913945120),(1619,3579091732647238598664),(1620,959366236432547868),(1621,1396163716931960851),(1622,968391031363379333),(1623,972895731106570441),(1624,8523413684433464918150),(1625,29319919527918515347783700),(1626,1860091657988292718),(1627,9408965509455546138830),(1628,9408979020254428250318),(1629,8191327264457543311495),(1630,1144046262788145329),(1631,2941209),(1632,38387896273767753061204000),(1633,1720444885033402462),(1634,1148557009375371469),(1635,7674638264415596716172),(1636,66801010733996155004666020),(1637,9150346216731423768629),(1638,1531292598487629853),(1639,626458415337624530493391937577),(1640,11437445226701466550279),(1641,421967749342159459622661963987299036446724),(1642,13208337187768711651407),(1643,1117003217700716560),(1644,7674638256168252850309),(1645,1148538315999994054),(1646,1148554810150936802),(1647,62871669684272543810453649),(1648,8302034751047723458720),(1649,1013428677307343008),(1650,314474553079800153585719410768),(1651,66800826099900788803485832),(1652,1035950524204638342),(1653,9335065929974743072916),(1654,14020088505352483135548),(1655,132505111470256),(1656,1540298698834763798),(1657,37782510954692559136620573),(1658,81304430810679363213336642),(1659,569517707998579934010404946054),(1660,13208377720165357969481),(1661,14093884491596093440062),(1662,279807698175895011507852148768),(1663,37178048044889095121666070),(1664,132506319233197),(1665,15839584420),(1666,15839584452),(1667,15503753325),(1668,15503040581),(1669,15503507527),(1670,972895731307823254),(1671,1013430876733251732),(1672,12618036868861838041110),(1673,136905171460193),(1674,56826646987983072070380302455825514500),(1675,120411020517526),(1676,1013430876733325513),(1677,12101573076290862874641),(1678,2576145825548512370900123770863624),(1679,1139540463198052540),(1680,4612122917624860639254),(1681,8302034753247350743241),(1682,8302025743849005637833),(1683,9187564039927510933664),(1684,1540278906820018231),(1685,137454457340082),(1686,1387141674270367764),(1687,990910679573217413),(1688,124258304163973),(1689,999919528296767638),(1690,15839420612),(1691,1585320401323032605),(1692,1261037034869596182),(1693,1531277205324726301),(1694,136904700715105),(1695,950367285595668612),(1696,9335065929974743187652),(1697,1535760461839351828),(1698,140203907596463),(1699,1148539962515521686),(1700,9408924968811890999441),(1701,8302034751047723122833),(1702,1071983720075485385),(1703,1148555360108077278),(1704,140204713058524),(1705,1148548761964372158),(1706,1148550411231813822),(1707,68010268680582949835636886),(1708,11363577188362316300317),(1709,1148557009039925461),(1710,262474118076966323544475885574),(1711,140203706294462),(1712,140203907473598),(1713,17114833069),(1714,1787953244006555652),(1715,15385134050509878386741),(1716,9150490364358582894632),(1717,1360484306440782548088197683586264534563831814),(1718,139102986543292),(1719,1544801748974714930),(1720,8302007727800557535380),(1721,16711950551),(1722,1148541614534819985),(1723,999917878962176135),(1724,1121518367436087431),(1725,16711868617),(1726,999917328870719623),(1727,139104396001444),(1728,8744680027829260558468),(1729,127004733988935),(1730,98967322140813),(1731,9224227824150620029075),(1732,1261048029985816593),(1733,1585329197751713809),(1734,139105066508434),(1735,8892407134143825543328),(1736,1130525566757953671),(1737,1148541614803255456),(1738,8302025743848065728657),(1739,972894630990479507),(1740,15503753380),(1741,1139534415481462938),(1742,25692699239116721896177684),(1743,140201759989950),(1744,10330568541177865740320),(1745,139104060408019),(1746,995412079304810661),(1747,103374594981762691779313686),(1748,1135039063399170237),(1749,464162762515837276038082793339553728094228),(1750,2576128490155799620174094440783916),(1751,16711950549),(1752,1040455772025315463),(1753,8707881120222623891621),(1754,9335115471768056660136),(1755,1139543211641307304),(1756,38388006954232195318513696),(1757,38388006954232195318456352),(1758,15089819494550180372486),(1759,1013429776953188487),(1760,9408979019151762096290),(1761,1860038328989499447),(1762,9335178522162974015650),(1763,14020088513049064284205),(1764,1017926228882333860),(1765,132506990280785),(1766,131957436235919),(1767,279805884528888644087987830792),(1768,235847391805448),(1769,1540353673946349590),(1770,999917328870719671),(1771,968389381894627423),(1772,132506990280815),(1773,139104396042404),(1774,136900472389672),(1775,14093884498193632993367),(1776,626454486033324182041168355369),(1777,118211795820692),(1778,9334908281994935025824),(1779,8707881137816957681861),(1780,140200484135007),(1781,999917878961954963),(1782,34155954870289456265691158),(1783,1130525566690705558),(1784,77077802650529023699435670),(1785,1540287703248609299),(1786,115457101809203891151839319),(1787,12987070831176628568093),(1788,12544348973408069525524),(1789,1261023839924658184),(1790,591805162583386717836973244550),(1791,8523413693230765883526),(1792,1148554810352263394),(1793,1130524467044843668),(1794,1400648624526098452),(1795,33853833920188962826395664),(1796,1013430876934627488),(1797,8892344074404737130656),(1798,140204713033911),(1799,1148557009844928695),(1800,3468379745757912367124),(1801,1148557008704086178),(1802,886458763716739078921877053478),(1803,108202919607636519910301769),(1804,1261055728110698504),(1805,1540282755446358035),(1806,732948758678933967724783665156),(1807,13577312602188096593959),(1808,61147003104704681136571173945312116802),(1809,999917878961578119),(1810,1040455223477985427),(1811,1720444884026613847),(1812,8302034716959037333646),(1813,252563344724350999821138575364),(1814,2576128491667288936085707345477676),(1815,1013429776952729733),(1816,139104999932077),(1817,1022438075987951764),(1818,1585320401457225760),(1819,252559716987521837668862312452),(1820,108202698242201285311119367),(1821,1085498366040055973),(1822,1319590975911280644),(1823,111225344864159682557190192),(1825,1022632168259496368033604354070),(1826,1072180899670766655730818007062),(1827,139104395854000),(1828,1069688397489406025485616136230),(1829,116553870123029),(1830,14227513365),(1831,14161494171),(1832,1040455773166313607),(1833,119687567288493311217205314),(1834,8744770122914773704864),(1835,136901277696052),(1836,1396163717401862197),(1837,8707881132868618485957),(1838,20771337592410081520240228794185924652),(1839,130857387704359),(1840,963883583378350217),(1841,130857387704455),(1842,1040453574143393927),(1843,38388006895679902000422967),(1844,11437445230550093045801),(1845,1261054628464869384),(1847,2535581007852476998544656895000622),(1848,1013430876934635665),(1849,1860038328989442086),(1850,12618144956902162350135),(1851,954875284611965077),(1852,103374594950228148538884118),(1853,1062973768954380456),(1854,7342691439533838475398),(1855,9187491977934352736390),(1856,9335065929974877429893),(1857,2150190453584401461496005454520324),(1858,2576128492272046993798198600974340),(1859,1319612968828518444),(1860,1711436585126027349),(1861,10920940906132697063460),(1862,1652879341253935148),(1863,18777597050402363529304283675741339692),(1864,15237474523479968129046),(1865,487301631484059930168359232224634370834436),(1866,93096623248316213114609684),(1867,886468435344661454830715985993),(1868,106390158108042179981795401),(1869,84931097580054907558871062),(1870,34155733486834873878609928),(1871,563000536660934709),(1872,1035941177416278159),(1873,262463237744594295481530769412),(1874,810742502202318997),(1875,1387212592636117012),(1876,93094298665795954986598420),(1877,999917329072070839),(1878,1387177408666705956),(1879,14093884496543895789647),(1880,12101960385859286540329),(1881,3991977687542609296293890848450006720660520964),(1882,1261054626384470024),(1883,119996218070701037062356996),(1884,20771337592410081520240228794521468957),(1885,12101532530700077006889),(1886,17613609726801645310645872814238875652),(1887,8276094665860639745236720700375072),(1888,1842020080779714564),(1889,1711436585125765173),(1890,517249969098023311461261407400700556984364),(1891,119688342123810798424244268),(1892,14093884498193834369118),(1894,262474118076930293647676858374),(1895,12101532538946816909380),(1896,1013431976379195575),(1897,314470925970205327583498280968),(1898,16710983734),(1899,13208422760010325221414),(1900,124826276857169123925016614),(1901,119989097627488584571437060),(1902,76473708581012741479522345),(1903,13208337187768711503919),(1904,999917328065257622),(1905,13577312602189103489072),(1906,140204712927415),(1907,123615875086332472095555588),(1908,115465033918169381509677135),(1909,6004321182859828938078344638955526),(1910,10920940892388331913233),(1911,1261030437128667143),(1912,846840451219166216171825692679),(1913,1013430876330582176),(1914,111230030337156604477898832),(1915,104466222415921),(1916,93393430666833631425773588),(1917,140204712976559),(1918,14905446623357811671084),(1919,144294679154210597108698960016868626284550),(1920,1000345016090395721732169203716),(1921,123315119627687931564097602),(1922,89464532510089730620424200),(1923,1139534963693428900),(1924,226501542985748),(1925,1720444882952626235),(1926,7464659628803211030386869069488136),(1927,140203907670214),(1928,14610330271413866733609),(1929,119688268305299409180672066),(1930,1148518522240155798),(1931,139104395755684),(1932,8032567097705384015269002236706852),(1933,15237452002731508555814),(1934,11363433064927097757716),(1935,140204511576247),(1936,108202919607636518030991401),(1937,139102986543305),(1939,7231934393004308873268),(1940,10810300992229699100713),(1941,15237573608719084118071),(1942,1139532763596046388),(1943,12986944727638283100177),(1944,1315111018065862660),(1945,17614218290707897049534109230584750124),(1946,981897982156128310),(1947,1135026966690889852),(1948,1035947774888738918),(1949,16710549556),(1950,10805313564),(1951,1148550412036989090),(1952,9408924967160140628130),(1953,819754093932625941),(1954,1008905279020638229),(1955,12617964804669790674951),(1956,1080962874132307989),(1957,9408839371278020509846),(1958,810716658645246004),(1959,1143983581094977621),(1960,9408965503956914069638),(1961,9335169494616445280343),(1962,1139540462862180517),(1963,8744680039376146169992),(1964,111225344837137533896097839),(1965,10847144917140509089798),(1966,99135754514013029111234565),(1967,100066363441206),(1968,1842018981268070406),(1969,14093884496544566591535),(1970,1085491220020060320),(1971,945897415875457571913424764975),(1972,139104395952324),(1973,99135754550044025355288644),(1974,136351724003460),(1975,9372026980363782176934),(1976,16643694613),(1977,103670075013913113367658534),(1978,9187289257670024634420),(1979,7748497017140850126479068299509812),(1980,139103388934313),(1981,1085494518957334694),(1982,1117016417277452433),(1983,111527465611576749402406934),(1984,37480611401557445557133340),(1985,1117016417613070540),(1986,8892393607403165581487),(1987,140204377366732),(1988,8701995603821999145087872115326996),(1989,93997893576640946013126676),(1990,136347831214165),(1991,136345952165973),(1992,139104865730686),(1994,17114833121),(1995,37782510914158511813476372),(1996,8523413693230765883529),(1997,53499653499905451787624465),(1999,14093884496541143916583),(2000,1117023562760503398),(2001,9408956502806651158732),(2002,9408965499558397722799),(2003,76171182090807096301387908),(2004,1121520014353563700),(2005,15680200880999730036744),(2006,12080980020),(2007,1384500),(2008,132504910110884),(2009,1148554259522642124),(2010,1008928926910283980),(2011,27808430166940115481559057),(2012,76473819441644812828483746),(2013,1261048029314711559),(2014,2150150845246021605861959821082644),(2015,69521204585161854402232454),(2016,123709958095064),(2017,3468379745755697676296),(2018,77077839584549018143350918),(2019,631424986754742959875395158166),(2020,846844077627690166491336065044),(2022,1116961432769323061),(2023,1396207697397170198),(2024,519972560624353408205520308518363897192492),(2025,2535563671855448907461402672087084),(2026,136347830951989),(2027,4649056922774018555943),(2028,51510140682745134901323681515174199318),(2029,38388006967742993730805780),(2030,111229698309275175898185797),(2031,1585329197751697425),(2032,108207678867607536974618697),(2033,72846082621492610465308804),(2035,8892344074404938490016),(2036,3579051201349902581780),(2037,99136086640974748669255697),(2038,1085497266327330992),(2039,140204377383128),(2040,1265558228562272309),(2041,1121519466880598216),(2042,38085775481295445602770983),(2043,7674777876553801015432),(2044,12138466567739165966416),(2045,1139547060267884750),(2046,1117024113858846924),(2047,9335169517714511872204),(2048,589329282504815960586917822598),(2049,1148557008704356559),(2051,140204712886445),(2052,9335043396581027291298),(2053,76775977105068577468563553),(2054,15200626083974951534672),(2057,139103388852336),(2058,4685909891720541544477),(2059,140204712648866),(2060,1148557009979424930),(2062,140204712779966),(2063,131407143289007),(2064,128452537793668148296753200),(2065,72846488535435023108964520),(2066,15502729255),(2067,28320028710927873761723731219455199240286527176710),(2068,76473745654668521010438324),(2069,402913099930024543022337191212044221743110),(2070,111229993457179255739383856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c3e68e450f85 0x299430c8afc94cb 0x11f452e85551ee2 0x3f4508851b1dba) (w 0x268415e8911034a 0xc8e0238ccf0646 0x2374023898d0285 0x77c02383231423)) (q (w 0x2b4a191c0471296 0x297623e8fe91b56 0x337a532c46d1c8d 0x304c437860f08de) (w 0x146c1ad819902ba 0x127c250801b1882 0x32043b98a630e96 0x3dc1a188e70e36))) (q (q (w 0x252c23e83bf01f6 0x29744bd81c5061e 0x23e445f8c07044a 0x2c4c4c6893105e2) (w 0x29921dfc30d111e 0x17844cc874b9942 0x22fc3a548e7917e 0x69c5d8474b860e)) (q (w 0x186c23e8ef91902 0x21bc3908dfa94cb 0xd0c04c87730ace 0x3cc07d81571902) (w 0x15543a5899914ca 0x124c15c8a03077e 0x25ec473830f0972 0x22fc603822514ba)))) (q (q (q (w 0xc34589888f11f2 0xc1c4c6893105e2 0x11c4a581df0646 0xefc77289a0877f) (w 0x2ee44888a5d12f6 0xbc40ef8931131a 0xc3447c888f1626 0x22fc1918c07044a)) (q (w 0xbc466541df808e 0x2374023830d11f2 0x77e023832303be 0x5c00680130f6d) (w 0xefe80483488647 0x30b22b3c0fd1ebd 0x6244dc474b82b6 0x239e39f81899666))) (q (q (w 0x3202532cb4f052d 0x301c5d8c705044a 0x12fc6f087d905e2 0x2b6444780fb117e) (w 0x7144e189850702 0x1dc4c6893108fa 0x77c1d488f901c6 0x3dc57780470926)) (q (w 0x2b642f18bf901f6 0x124c4e189850702 0x714498898d0752 0x77c47c80e300ee) (w 0x355a577c04708fa 0x3ffc3c34bbf8af2 0x3bfa3c3c8bf114a 0x12fc4f7835d09fe))))) (q (q (q (q (w 0x26f45318d9d1ad6 0xaec3b5877304de 0x223c11281b91902 0x263423e82f1180e) (w 0x13fe4c288bf1262 0x24dc4bd8bbf0f0d 0x3cc07d80f709fe 0x124c1d484f31f86)) (q (w 0x244419282b90972 0x1dc498898d0276 0x77c02388f901c6 0x26f407983ac89ff) (w 0x1f0c5df835d0e46 0x27bc41987b50f9a 0x146c2a08549087e 0x15844bd85ab0b5e))) (q (q (w 0x13cc23e85550aba 0x263425c84930752 0x2ec444743ad9262 0x12fc1788c070fb2) (w 0x13fc07d83811bc2 0x26642f283ad1f86 0x4ec488832515de 0x77c23e80770572)) (q (w 0x38c45f8931131a 0x11c508804711f2 0x19b43198c068277 0x1dc7b88fc28573) (w 0x146c57d43ad81fa 0x282c7b885ab0242 0xeb42aa855d12f6 0x124c1d484f308fa)))) (q (q (q (w 0x77c03b80470972 0x11c09d8a6901fa 0x4ee023813b058e 0x2372163c5df1309) (w 0x29744bd41438286 0x301c772888f044a 0x2ee44888e0f05e2 0x24c44c685c5130a)) (q (w 0x50c47c80e3117e 0x3dc456c43ad931a 0x11f407e85c5130a 0xaf4488814300ee) (w 0x11c4c689a1075a 0x562023c13b03be 0xda4560413b81e6 0x18bc31887f48287))) (q (q (w 0xeb630581fc83bf 0x353212dc25b172d 0x18e433544ff8c62 0x1ed610786748f0f) (w 0x341434990231bcd 0x1c0cc48a58b6e 0x39ec3da85ba926f 0x39ec10785ba8f6b)) (q (w 0x29760cd8d829423 0x2b0613a82731d65 0x16e42dd88111131 0x22663018bd90d0a) (w 0x3bc256cc64716c9 0x2202577c74f0fa2 0x3b0408f4b978a5a 0x1b1c3428e7a9763)))))) (q (q (q (q (q (w 0x2efe03281229773 0x3ce25fcc0071bf9 0x407456c4bfd8b02 0xcd60dc833495b3) (w 0x1c616c3791905 0x18447aa8b609997 0x85e10b85be999f 0x320a095c5050255)) (q (w 0x299c7904cdf86b6 0x355e30e8e8e9a9b 0x12426b5c181051d 0x4002065c0cb0a2a) (w 0x27e050809f0482 0x1f7a28ac4dd1d01 0x5a46a446b38d66 0x35260be90128fbf))) (q (q (w 0xc4241fc34f107d 0xd2c37543118b0e 0x1bae3588f268697 0x2fa6c1c34d1c55) (w 0x17947f540bf84f2 0x2c5e29b8b169b3b 0x39ba1c6c34d0719 0x17a46ab4dab8bce)) (q (w 0x27e11d809e9aaf 0x385205cc6970171 0x177c54b4de18352 0xe0018a56952f) (w 0x3b4a213c5df084d 0xe0c0d84a578886 0x2fe24280be8363 0x38620d8c34d0361)))) (q (q (q (w 0x11f46594de780ee 0x385621485d49c1f 0x38662f285e31305 0x1b2c36786a70759) (w 0x38ae34482ba875b 0x2372720c56f1f05 0x325c2e64e6d98aa 0x2ade55b8718992f)) (q (w 0xa4a737ce8d0c01 0x14c1e54e81830a 0x289c33f8a6c9d1f 0x18c1e54a2781fa) (w 0xcec7d24ecb8246 0x18ec66e433b8b12 0x118c2d64cdd8b6e 0x3b7623188329da7))) (q (q (w 0x3b962a0856f0b55 0x36ce2db8db31a05 0x7f277cc1330a31 0xd625e0c3091782) (w 0x3bfe0098017001a 0x21ba790c6850d95 0x36bc4a04f2580e2 0x47a793c94b127a)) (q (w 0x17dc4f649b39366 0x257455e89529eab 0x256c6d789789f07 0x36bc46a4f939332) (w 0x13c27cec8dd11a2 0x1a4c3018db702e6 0x5cc6d788a482e7 0x20ca0b9c6031b6e))))) (q (q (q (q (w 0xe4c353827f0912 0x22fc5dd85d503fa 0x16e4542821b0286 0x33aa13fc5b706d6) (w 0x2a142748c830076 0x2922452c5b706d6 0x1e4a5ddc6031b66 0xa4a6d9c5430a96)) (q (w 0x1fac38289f116ce 0xc9c80e4b678fee 0x15542ae8f2c9f4b 0x3e0e5458f829e5b) (w 0x36bc7e1c2c31211 0x1c7408f4fcb96d2 0x3fa659b89189fcb 0x329c2aa855d122a))) (q (q (w 0x240c03b84511662 0x2a2c0b982c3121e 0x12e46ee8b691f96 0x384c5034b69808e) (w 0x290c1b88c869f97 0x180c2dc8a110cda 0x11c4ae89990b6e 0x2b412082ea990f)) (q (w 0x2d9c2cb843f0796 0x18640bf8031006e 0xdac13f8a851906 0x9fe4d085b711f2) (w 0x2d9e03b8451194d 0x2d9c4a5816704fd 0x25742e28b0b10de 0x19347a988dd008e)))) (q (q (q (w 0x2da44888835190e 0x2bfc01d84b684ff 0x151c5dd45c586ee 0x3652585c04712ba) (w 0x1c4274886f1416 0x237473681251296 0x39042d54bbb92f6 0x321e4bd8a0b1792)) (q (w 0x11c4ae85471775 0x95c4804bbb92f6 0x3ec41749018692 0x2f4c0c086191476) (w 0xd0c14b82250372 0x296448082f1180e 0x1c644f889bd0e36 0x17dc6094bd3864a))) (q (q (w 0x317c331835b02fe 0x1dc12684551b3a 0x393c3484d958bca 0x55408282b51b1a) (w 0x301c2aa809902ae 0xc944808bd3060e 0x2684498898d1416 0x11c4ae85471f96)) (q (w 0x21bc15ac8bf12f6 0x1c7c4118b531b2a 0x25744bd85470b6e 0x2eec452894b008e) (w 0x237447c8b0b1332 0x22964bd804712ba 0x151c585c4e9190d 0x27ec19a4bbb92f6))))))) (q (q (q (q (q (q (w 0x48460380f3013e 0x22fc25c82b51202 0x25ec023895d0a8e 0xad6192894b00ee) (w 0x21bc4fdc15d111d 0x2eec0ad82b517a7 0x24442db804712ba 0x244446e827f114a)) (q (w 0xafa13fcb6911f2 0x26460342b580ee 0x40ac1398292914b 0x321e0af887696d3) (w 0x2da26c6c6111a3d 0x55a5b4c7050eae 0x393e2bc8d958136 0x39b62a085490f81))) (q (q (w 0x2ca7a9c5b71509 0x3fae04d81570856 0x3ffe30783710b7d 0x40062a1854b1065) (w 0x176a410c8210cb1 0x3eac38f50058742 0x402616689109f57 0x6213fc27f0582)) (q (w 0x206200cc5430a96 0x64457f500f8b02 0x9d414850118b6e 0x120c34e8508a027) (w 0xbe43b045098ac2 0x9cc148501b85e6 0x40ae2428e36a047 0x30bc52eca5d1475)))) (q (q (q (w 0xcb480e4e759cea 0x130418c902aa05f 0x131c4de8dc3185e 0x39d2815c0fd0546) (w 0x157407e89bd13e2 0x185476e80b49ceb 0x1b2c50186a50442 0x151c45f89011a3e)) (q (w 0x2b6c0bf81e48c2b 0xbc41878307052e 0x11c30a895c9dbb 0x55409380be8c2b) (w 0x155450180991c6e 0x1dcc4e2902b055e 0x301c76e82250ed6 0x21bc1328615061e))) (q (q (w 0xa8c26385c3117e 0x4840318271038a 0x1cc07e811f02b6 0x3f4090806700de) (w 0x3a9c1df40bf859a 0x271472c83151416 0x2fc38d871914b2 0x151c45f858d04e2)) (q (w 0x2fe02382cd12ba 0x151c05f8b0b1295 0x11c2c682cd12ba 0x3f441a811e817f) (w 0x185605f897b077f 0x1854585ce750e31 0x396205fc0bf12f6 0x57c18a811f138e))))) (q (q (q (q (w 0x151c800897b203a 0x2fc4d08fcb111e 0x3f416688bf12ba 0x2fe7d6827f008e) (w 0xc5c2608485204d 0x68c15184c70aba 0xb3a30ac271055e 0x3b7613f80bf0546)) (q (w 0x16340238de71f39 0x10cc65e8ea89f3b 0x16dc0b98b9f0bae 0x2af425c86d102d6) (w 0xc5438d8a591dba 0x2714157819b1cb2 0x9c407e80bf0e32 0x40747364ea984fe))) (q (q (w 0x36bc45589611f96 0x271472c83151d52 0x3b7413f80470e32 0x3aa47ce8f269d53) (w 0x163405f804704fe 0x47a754cedd157a 0x2c2e58580fd190e 0x47c793c71d15bd)) (q (w 0x146c28e815f11b6 0x23847e58e1310ee 0x3f444b88d51616 0xedc0038cde8a3b) (w 0xdec21983a10bca 0x5cc5cf8f930bae 0x1852585c3a90b6e 0x267266fc55d188e)))) (q (q (q (w 0xea40b98b9f0be6 0x155468584c48be7 0x2c2c66f85f31232 0x396415783150336) (w 0x27144de89f116a6 0x1c6c38c871f14b2 0x12e428e8de700ee 0x9c405f804701fa)) (q (w 0x14767548edd04fe 0x17ce4688a8b119d 0x2202585cf831281 0x57c4418d0b9516) (w 0x3f40238f83823e 0x27c466f8dc29f27 0x1c6452c89c5137a 0x3f42ae8f930e36))) (q (q (w 0x150c2a5832299bf 0x229c4a78fcb203a 0x142c3e04f939516 0x407448c85b70286) (w 0x22ac49e89611f96 0x271472c83151f26 0x2c2c66f8f830e32 0x11c07e851d0be6)) (q (w 0x3aa476e827f017e 0x17ce6d788ea8a3b 0x40942624b0b808e 0x2c2c4778f2d185e) (w 0x23a46f38719137a 0x23e447588c71516 0x11c07e80bf0a3a 0x9ac33940bf84fe)))))) (q (q (q (q (q (w 0x14766678bb884ff 0xf9c009801706a5 0x12fa585c37706e2 0x205a1a6c34d069e) (w 0x131451d883b083e 0x107e06d888e869f 0x205e03383831369 0x1ecc25a844d17c5)) (q (w 0x130441d847b0906 0x2f8e20f80be9773 0xcaa5dfc0fb177d 0xd3c51d84c10462) (w 0xd3e5f188f88657 0x1c0a5f1c18102dd 0x36bc5bd47038aba 0x28ea5bdc34f017e))) (q (q (w 0x27c44de855d1a7a 0x34f6161887a99bf 0x3aa605f834f01b6 0xc5c6248f1103b1) (w 0x1bc43ec89e70f02 0x1e8c59783831772 0xa8c26380fd0e9a 0x1dc2f28a570aba)) (q (w 0x279e43b888b1cea 0x146c74c8e750fd5 0x37c06d80cf13ce 0xcaa4f3c2cd01a6) (w 0x2232195c9bd13e2 0x2dec68580db13ce 0x3aa405f80db069e 0x13b4166817293cf)))) (q (q (q (w 0xd3c25c89e70d26 0x2fc06d80471106 0x2dee2f28eba93cf 0x1faa5dcca8b11d1) (w 0x1574228859719be 0x3f443c815f1772 0x36bc47782c311c6 0x5ca5dcc04711d6)) (q (w 0x13b425c88e3058a 0x23ac5dc88f70d26 0x5ce4f3834f008e 0x38d454d84410a79) (w 0x205c3f585970b2a 0x57c0b980fd1cea 0x1a4c502887901b2 0x157447288f30d62))) (q (q (w 0x11c4758daf11de 0x5ce4f380bf069e 0xa8c263827117c5 0x36c0b98892858b) (w 0x3294091434f817e 0x18ec2c48aa08a7b 0x21d400c8fca902f 0x2fc1a7881701b6)) (q (w 0x2fc06d80471106 0x2fe2a588188033 0xccc2c0860f1031 0x226c35889fd200e) (w 0x150c05f433391fa 0x205c77d8333017f 0x5cc00c88eb11fa 0x120c2604173808e))))) (q (q (q (q (w 0x17f476343338ac2 0x3c4422686630cc2 0x1214590434f8f66 0x165c54d8c448bfb) (w 0x67456248179c6a 0x14c452748758632 0x2c8604b80ac93cf 0xa5a080c1011841)) (q (w 0x29fa5dcc1d91506 0x2f8e301836b1a6a 0x30862a18489095d 0x34b2622d0172039) (w 0x21ea652c11f169e 0x1db408f4cdf81b6 0x3f40af80db0edb 0x26f47e44d0b84e2))) (q (q (w 0x47c38d871914b2 0x38d633e84be9a6b 0x3aa659b8c7f10e1 0x3fac0a7851302ad) (w 0x3f44d545138132 0x332666485be9d8f 0x3b7643780731295 0x7d6187832103e9)) (q (w 0xd4277dc4890d21 0x3bc25a435183ea 0x5c006801306ae 0x3cb63078b0b07ce) (w 0x27144de86151b85 0x185638d871914b2 0x4926e1cfab0249 0x30bc7844a6594ca)))) (q (q (q (w 0x2dc65b883b89e13 0x27847b486a51615 0x12a44f18b0a9f07 0x180c6898d050c62) (w 0x19f464b49e38d26 0x176264bca6d055e 0x18546f34f939f9e 0x22d230ac0fd0aba)) (q (w 0x325a45ac17d1c02 0x3202513ca270d02 0x12ba64bc0db131e 0x3a9425a4f9d8d0e) (w 0x32847c24ea58b7e 0x353a7c2c307180e 0x301c1d64fab8ada 0x3f261968d60875b))) (q (q (w 0x3de412a8b2503f9 0x95630186850d4e 0x16b2592c15d1b11 0x186474b4d898cca) (w 0x289e07e8a269d2f 0xe045134fcf834a 0x31c09a5025834a 0x348a063c15702aa)) (q (w 0x3040774d2389d2 0x28a65148e58a04f 0xa6a268c4d11bcd 0x27845248db70d0a) (w 0x368c6a0429b8c06 0x368e2a38b0b1e5a 0x250a815c3e706ad 0x386670c89490bc2)))))))) (q (q (q (q (q (q (q (w 0x236c46785df11ad 0x15e42d750319c32 0x1a043ad503388c2 0x26f41bd8bbca06b) (w 0x66c38c85db138a 0x176e07e82110246 0x2e7a812c5e32049 0xc546f4503783b6)) (q (w 0x2ff62c48bfc9bd3 0x166281cc15f1111 0x40f6225903b8a62 0x876058821d0059) (w 0x240a4edc15f13b5 0xb6c18d503f81fa 0x109a820ccfb1732 0x1b2a213ca970cf2))) (q (q (w 0x3b6254bc36b1f3a 0xe541e64f9d834a 0x40ee227903aa087 0x3b9a822c06d1d81) (w 0x24ba2fec34d0bfa 0x311c4ca492f80da 0x1b5c118862a9dcf 0x7641ad8b268c57)) (q (w 0x93403a8bed0cc6 0x2fb63788738964f 0x16fa823c68b0b7d 0x14844945049832a) (w 0xf62825c5970b2a 0x3fc76d504d8896 0x179c2f48ef481ff 0xecc01183649db7)))) (q (q (q (w 0x12f47c943b38772 0x3f469c4ef586f6 0x37c06986f89a73 0x3fde22f8ff69f27) (w 0xd5a827c36b0795 0x5f45425051801a 0xe0459f505382ee 0x85e10b8ea4967f)) (q (w 0x16b2752c555084d 0x1541e3505582d2 0x42c15d505787a2 0x1174233800c8217) (w 0x3ec1c484c4a0b3 0x386e2428e1aa0b7 0x3a4e1c08df31d25 0x417607d8389171d))) (q (q (w 0x1d243778c1f1551 0x9347764aa98e8a 0x175c02f83a09ddb 0x6f4085505f8baa) (w 0x65c1bb85be8217 0x418e11b81e4a0c3 0x3a4e4de8a671d25 0x28c23b2c7110ec9)) (q (w 0x3b041ec84830a42 0x27cc0fe506581b2 0x1aa43558c690baa 0x18bc5ff86e30d0a) (w 0x114476d49f3864e 0x3b544c64c699316 0x3b6e0fa8bd89dab 0x419e24384dd09a5))))) (q (q (q (q (w 0xc940ab88a518fd 0x41a60878e4e914b 0x12ba835c6311815 0x11ec26d506d9616) (w 0x41c6546849ea0df 0x2bc2839c0e3023d 0x57c578c53305fa 0x3af60ce8ebca0eb)) (q (w 0x17fa83bc5e51c7d 0x106471a507987ea 0x24841574cd599aa 0x9c406980df1d7a) (w 0x175402f81be9c6b 0x29dc35e507b8bae 0xbf407285370522 0x1c845318f888d7b))) (q (q (w 0x3946a18c089f13 0x6141b08a5e9813 0xf8c52184789a87 0x41f62a08d1907be) (w 0x16ac6cd814d1a65 0x122483e414d8a82 0x278423c507d92ba 0x11c0a6896ca0ff)) (q (w 0x16ac0b485a720fa 0xf8c83f414d8a82 0x2af4352854107be 0x16ac0b485a7029a) (w 0x5f4348414d8a82 0x17c15d417b82f6 0x182c18786cea0fb 0x26448e8de48c17)))) (q (q (q (w 0x275c4ec82baa0ff 0x1641d1907f0fae 0xc94087815709b6 0x366c24683e30266) (w 0x5ec2b5814d09c6 0x5ee0b5848d0d4a 0x2766475804711d9 0x24f2840c56d1e3d)) (q (w 0x25b2841c86700e6 0x5ee0bd90858586 0x41fc5bbcb771a39 0x15542d6843f08f2) (w 0x1dc2f18999084e 0x2684274894b13c2 0xcf445f895d130a 0x42041ef83e30586))) (q (q (w 0x11c365830702d6 0x1a942a08a3d02e6 0x5ee0b58ee502f6 0xb0c772c2c111b9) (w 0x25720bdc17b20ff 0x10bc5bb50878586 0x1dc2aa85ad087e 0x26144cc89a1084e)) (q (w 0x13a4275894b2062 0x3cb41978fa51c12 0x278436586c7061e 0x5cc843854720fe) (w 0x10be160817b057a 0x1a1416086c30a39 0x21ba28ec547057a 0xcbc48083491f36)))))) (q (q (q (q (q (w 0x26144d0894b1332 0x1b3c6d78a490c22 0x1a1c2a38d190a3a 0x421c15e81730d46) (w 0xb0c45f442f885e 0xdb6218836c8a3b 0x10be28e816b085d 0x2212218c39109a5)) (q (w 0xd1436746c381b6 0x15c46d14b778c1e 0x121c26e8515174e 0x421c0bd82c312da) (w 0x19c2217c42f057a 0x11c84245158866 0x183c4b44f9b885e 0x15c42718430a10b))) (q (q (w 0x293c1238c908863 0xbcc4a5835d1396 0x120423f82910862 0x3c7424f868108f6) (w 0x1c7c52c8a2b0ea6 0x57409288a30e36 0x146c7fd888f082a 0x91e07180711262)) (q (w 0x30644a58ad517c9 0x292430789991066 0xbc40bf86cf1e42 0x29640388291169a) (w 0x40b256acb5301c6 0xe744a585dd08aa 0x183c2db88331832 0x3a0c60989850bee)))) (q (q (q (w 0x5fc0c081850336 0x26641268eed03ae 0x1a04250835b1d2a 0x24c43a9882315aa) (w 0x38c5158a5900e2 0x27ec0924247848e 0x5ec123871f13f7 0xaf447c80e300e2)) (q (w 0xa8c76a8f9b0586 0x1f5c7154247885e 0x91c38d89fa95ab 0x10bc15e88f901c6) (w 0x91e161886f00e2 0x20cc3078db50d9d 0x5b416085ad0ae2 0x91c15e817b1efa))) (q (q (w 0x41a24fdcf9b0586 0x5b44fd8ffb064a 0x23747cd82c3048e 0x20ca123c2c30582) (w 0x252c2718f231a4a 0x237414d89990bca 0x37ac019835693f7 0x116c1c884311976)) (q (w 0x270a218c57109c6 0x26142f28999057a 0x3fec218894b0bc6 0x5ec217849313f6) (w 0xb0446e8247117e 0x233a0bdcf9b0586 0x3382123cb511756 0x134a217c4e30ae2))))) (q (q (q (q (w 0x11c3e044318aea 0x11c4b649fb92d2 0x134c34585dc97cb 0x10a400983a29833) (w 0x32ee2b88d4a9923 0x10c20a6c56b0299 0x10c6271814d18ca 0xf9c217c16b085d)) (q (w 0x10c4456835699c3 0x10c6271814d19c2 0x138c218816b1791 0x2f2680488c88863) (w 0x10c600b800d0861 0x38409280230949 0x1fb451587f70e46 0x34961b585c099c3))) (q (q (w 0xd4a6a5c2fd1a15 0x289a084c1110212 0x2ca088c1ab0712 0xc1c6c34db582da) (w 0x7e41364d878d4e 0x17c3694deb83e6 0x15142574e839e1e 0xbec6b54f239616)) (q (w 0x114011883e9ad7 0x47c09284a5093e 0xd541ab84d29f37 0x241c0238904a013) (w 0x2c9e22a8b26a05b 0x17c63b188130be1 0xaca834c55d084d 0xbec72e42b38702)))) (q (q (q (w 0x120c2b089a49cbb 0x28a61388a28a10f 0x422629b847d15ed 0x2062845cc951345) (w 0x2e7a846c5830afa 0x7de0fb81792016 0x15927b5c3f31ed5 0x180c2df45658fa6)) (q (w 0x37c23e9c17d02ee 0x37c60ab84350876 0x29f2805c481093d 0x11446fb508f94ee) (w 0x424621483a29bef 0x2fd25e3c545178d 0x5dc55d4bf58aaa 0x16ec30b8abb82fa))) (q (q (w 0x540058932a127 0x14743fe50958022 0x1476008800b002a 0x7dc5cf8cdd0741) (w 0x225a0bcc1790022 0x177c1c08fcf059a 0x5432681790ffe 0x14741d480110016)) (q (w 0x7c484941798972 0x24ca0f8c17d02ee 0x44005801502f2 0x7de3b2824e82f3) (w 0xde228ec64d03e1 0x2c55d85bd15f2 0x22fc1d4817d02ee 0x5400581790ff6))))))) (q (q (q (q (q (q (w 0xc5c63141798022 0x424e4118e208ecb 0x26c61ae85f91361 0x22ac0238d7b0ff5) (w 0x440058015150a 0x42540f8817d02ee 0x5e63268179114e 0x162a0bec7011a51)) (q (w 0x5ac5e741f18ae6 0x1c0626990910b17 0x32da84ac4010b55 0x36bc45950978d52) (w 0x35cc3fd509982f2 0x147484c88ab008e 0x22cc008800b002a 0x14fc2d5417982f2))) (q (q (w 0x2c0bc89328a3b 0xe820bcc011002a 0x5ac6c948b39de6 0x1c062b987009b27) (w 0x1aea779c4e509a5 0x14d44d850998a46 0x35407086f69363 0x42760d18e1ca137)) (q (w 0x17642ea823d0c91 0x3e762f08f9c847b 0x1df43c088091c91 0x39ae03b8e6a9c93) (w 0x164284fc4dd095d 0x1ac455750a18a56 0xd4c1ee83590c9a 0x320c3f450a382f2)))) (q (q (q (w 0x32a425a47e9a146 0x1fa2654c51b0a66 0xd4c1ac82c9059a 0x186c70b47e982f2) (w 0x1fa63f48932a147 0x35da852c5711aed 0x19e426150a78ad6 0x42ae3548efaa153)) (q (w 0x330a856c5e51331 0x11cc73850af8c42 0x42c62418f2a9ce3 0x26e2859c0d30ddd) (w 0x1afa0bec47d02fa 0x1a045bf50b5939a 0xa5658e82950cf6 0x268c58ec2fd1811))) (q (q (w 0x3a4a5bfc04708fa 0x762604c06f00ce 0x14bc2cc47c58f8a 0x14f285bc44b1d27) (w 0xe74835453d80ee 0x42ee59489a0a173 0x1c1a283c50703a9 0x1a4c4d04707834a)) (q (w 0x134613884d0a17b 0x3aa285fc36b1a7d 0x2624229899d204a 0x268c0b9859915be) (w 0x1fdc14b82f105fa 0x49438d872314b2 0x1dc14380db02be 0x430630285b89d53))))) (q (q (q (q (w 0x268c44985331d51 0x36bc4bf88e102fe 0x13844b884ed129e 0x26248128b1e9d53) (w 0x253c4b88ea902e6 0x268485e84ed09c2 0x29fa58fc8e1050e 0x42a435b4ea9a17e)) (q (w 0x156c2208842a17b 0x6ac55b81229087 0xb3458f50bf80ce 0x2c7e4b090bb1342) (w 0x324261bcc3709b1 0x16ac2d7853f0a8a 0x31f603b8c7ca177 0x12e033804b0245))) (q (q (w 0x2e8a6d8cdb11961 0x15147f34ba3873a 0x36c17e82969fcf 0xf3e24583cea187) (w 0xe32862c2f51d79 0x17ec35f50c7883a 0xfac1b250c985fe 0x34ce2b58d32a197)) (q (w 0x2a7a866c57f1615 0x2f2a867c15f00ee 0x36a2868c67b0d02 0xfdc1a550d3861a) (w 0x129405e806500ee 0x47c49781250296 0x374390873314c6 0x17462db85d0817b)))) (q (q (q (w 0x435601d80c506a9 0x324a86bc60d1fd9 0x33fc6604c938aba 0x31941c8800c99ff) (w 0x43660608de298cb 0x26f47398bd50989 0xdc46b84bd581fa 0x425e1f190969ae3)) (q (w 0x2dd286dc6211fa5 0x409428888e9140a 0x246480e88c71032 0x27f43079017059a) (w 0x23c424986d11136 0x23ec57c88ed02e6 0x206462280be9033 0x2fa40cc8fb1136))) (q (q (w 0x40748074b759f4a 0x401c30783311232 0x20644718b7513fa 0x206647d86d11136) (w 0x2762471c077116d 0x206647d8819182a 0x23ec2498d7b13b1 0x39246d349fd91d2)) (q (w 0x2dd60d285e11ee6 0x23a44fe8a8b11d5 0x112c83282be93fb 0x57c86789b50b2a) (w 0x2fc43c841500ee 0xe0447b829b0a36 0x23cc47285e320d2 0x231c40c88fd0aba)))))) (q (q (q (q (q (w 0x27f447d84b913b2 0x2fc0b988f0817f 0x1baa05fc2cd11f6 0x23ec5878d3b06b6) (w 0xb3446389fd00ee 0x1dc58742bf82be 0x1bae4fe82cd118e 0x1c7c3a98c7d1e75)) (q (w 0xd6c2e0812502fe 0x178c4ff86eb1a76 0x27f403b864d057e 0x2c4c0af82cd118e) (w 0x3a7447b42bf90f2 0x1dc589852d057e 0x57c16688c713fa 0x1c07742bf90f2))) (q (q (w 0x206657c88ea8dd7 0x2fe05f88ed057e 0xafe3c088071671 0x276213fc27f10bd) (w 0x2fc47788fb1b5e 0x2fe05f88ef1ae6 0x231c79d90251f51 0xb346b988ed11e2)) (q (w 0x19ac12c864a93b3 0x1fac4f88f7693fb 0x1a5c295859113ff 0x3a62587c451017e) (w 0x27fe05f869713fe 0x173a59cc0ff1ca5 0x2eb62f18b2f175a 0x383a6d3c55d1751)))) (q (q (q (w 0x2c4c0af8e0f8a56 0x2ac42c84e4990f2 0x7727b9c52b1563 0x39144204be197c2) (w 0x32c1764e45909a 0x403e13b8ebca00f 0x32545ff8b832119 0x35cc477889b0c5e)) (q (w 0x2ffe15a8ade9137 0x34ec56f8c250695 0x28dc3f9892f16be 0x211c42584810e46) (w 0x14cc35b8ae5109a 0xad41b14c9582be 0x111c3cd88511852 0x12040af883f0df2))) (q (q (w 0x3e40d18ab6856b 0x15a2832c68116be 0x30a464f8569888e 0x11fc83282b519c2) (w 0x2baa15ac15f0a66 0x28ac26a87ed09ce 0xad47cb849f01e6 0x1a1c34a8c950bf2)) (q (w 0x239419685870dca 0x14cc25c86d111e6 0x57c16688c71e76 0x23bc58980bf10f2) (w 0x23e440c88f91ae6 0x206634988f8856b 0x387424090651c79 0x1c7c51587531736))))) (q (q (q (q (w 0x2c4c09283610e36 0x23ac03b88e30bc6 0x206427384e111d2 0x23dc44d88f1034a) (w 0x3cec463815f056a 0x23946b988ef059a 0xad643c88f9017e 0x23b447c8de71cad)) (q (w 0xb34463489b856a 0x2e443e687231136 0x21e447c80bf1626 0x23a447582b511da) (w 0x422407e8f3a9137 0x13bc4778b1302be 0x23e405f88eb1136 0x226e15a88ed10f2))) (q (q (w 0x3cec46380fd184d 0x2b7c3fb8723059a 0x124c50282b511da 0x23bc0af80bf0a66) (w 0x23e444d887909d6 0x176c18a8be095d7 0x1dc81288f10c5e 0x23b41668f3b118e)) (q (w 0x57c2498a05056a 0x226c43c84eb11de 0x1a4c57588f711f2 0x21647bb42b591f2) (w 0x157405f86971592 0xc5c18c87848bb7 0x226e4fe86748f0b 0x21524fec5852199)))) (q (q (q (w 0xafe36c885b057e 0x139c476855d1c91 0x26b2575c8e9140a 0x18cc6894837906e) (w 0x1c6459a8c26992b 0x3f481288f11cea 0x23f427088ed1e76 0x231c47c8819056a)) (q (w 0x31fc42f4e3d9f5a 0x1fcc35d855305e2 0x1a5c4298859139a 0x23ac29582b511fa) (w 0x154e47c80bf1c7a 0x329c10680dd0f09 0x217c0b1845313a6 0x23ac47982f118fe))) (q (q (w 0x3eb446380771c7a 0x3cec34b85530db6 0xad447e88f9017e 0x10fc229827e8f0b) (w 0x330c30c87851ee6 0x23ac05f86970aa6 0xad447e88f91c7a 0xed42f1838e84ff)) (q (w 0x3d844e587a118ae 0x309c0928b5f01ea 0x1fdc3f787231532 0x154e03b84530b32) (w 0x31fc1788b131621 0x157c59a855310be 0x23cc472827f0ab2 0x3cec733852b0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x38f447582b511fa 0x231c47c8077017e 0x17dc6ec427f9f5a 0x27344f886b70db2) (w 0x154e34b871b0e32 0x154c59a807716b9 0x14ac13f8315067e 0x38f447588f9017e)) (q (w 0xad447e8fad118e 0xad447e881915d6 0x26ba13fc8f9017e 0x23b42ae80fd0bb6) (w 0x23e44748a0509ce 0x27747ba86d88aa7 0x272a2edc0bf0d2e 0x298475d8361213a))) (q (q (w 0x21543c087571532 0x36b43a085db10b6 0x1adc2fc85fb1936 0x114434b88f311ca) (w 0x2fc29580770bca 0x1e16587855f0ab2 0xc6436a8dab13ed 0x21044f885db062e)) (q (w 0x2c3c2ac855f0f0a 0x2fc34b88e50a56 0x176e46385e508a2 0x36ac3c2c24b0cc5) (w 0xc5c18c8dad103a 0x147c47888371cea 0x41a407e8a570a5e 0x1384476855d13fe)))) (q (q (q (w 0x179403b85db11d6 0x3cec463855308a2 0x23f447988e5059a 0x206447c80bf056a) (w 0x1e1213fc27f11ee 0x3f441b45538bca 0x2af447745db8aba 0x3cea3c2c8f904fe)) (q (w 0x2fc3c288e90172 0x2e647c82b511fa 0x302c2eb805f1165 0x2c023c2cabd0b6e) (w 0x20662ea85d700be 0x23e405f8f4d0171 0x23e413f88ef0be6 0x9fc6b988ee8173))) (q (q (w 0xbac83d485f91f2 0x54c0aa8db1013e 0x10ec6d88150813f 0xca483d864905d6) (w 0x145c2fa409f813e 0x32428bc2ed0d22 0x124c2db809f0196 0x2e40b585550d62)) (q (w 0xb0c05f885f11da 0x9fc47789d9059a 0x17cc1d488f9056a 0x3ea447c827f11de) (w 0x27e13f88ef11f2 0xad65c884c91bcd 0x27ba2f9c8791626 0x231a43ccde70992))))) (q (q (q (q (w 0x23ac1668f3b0be6 0x27c6938daf11d2 0x23b405c855502d6 0x2fc13f88ef10be) (w 0x119c677409f91f2 0x9646038c528173 0x17ce3028d0484ff 0x3f942cc485f9616)) (q (w 0x1bc03386f09167 0x3c3c74183a0918f 0x23ae200855091cb 0x23b61c2837f1395) (w 0x134a477c9df1375 0x3412478c4e1090e 0x1a2c55748f38c0e 0x1c5638a8cd091ef))) (q (q (w 0x95c0b380990439 0x19241cb901e843b 0x11bc6ba48f98c86 0x133e1ae84ce88df) (w 0x1642315c62b0db5 0x394247ec55f0882 0xe5482749bb8b6e 0x3041aa49d380fa)) (q (w 0x22a64788d791152 0xc6a097c12f0199 0x1b6c66182311e16 0x1b6e3c187910d2e) (w 0x1462375c00f0dd5 0x205a4ecc4af1cfa 0x4c406648179936 0xee486583b6819b)))) (q (q (q (w 0x27fe04b80b093bf 0x1b946e2823f1541 0x22a463a4a058d46 0x22a624384e11a5e) (w 0x2bae202840f0b51 0x2b4a578c69715e1 0x1c140728a8d951a 0x2c3e3f68a2b0fee)) (q (w 0x3de2588c23f0c91 0x102c1bc4b358b6e 0x37c85940398072 0x2d7620b8cd48817) (w 0x3a32123c2470241 0x26b43158f0b0462 0x302e34b85611c4e 0x131425f867d0359))) (q (q (w 0x104a0d6ca67137a 0xd2a046c373011a 0xdce250849f07e6 0x5dc0bc8ddb1175) (w 0x16f457f835298a7 0x1fe63f487f899a3 0x22ea668ccd1032e 0x123456848bb82f2)) (q (w 0x65c1ba85be95a3 0x33be0c98dc899ab 0x349e31d90ab0025 0x35d6468804711a5) (w 0x2c5a6bcc1931e0d 0x16e258bcb0901ca 0x37163098db19616 0x234446f8b0910ed)))))) (q (q (q (q (q (w 0x25ac23e8b1c9613 0x37264ad899b111a 0x376646e90ad1295 0x12ca5f2cbe512b9) (w 0x366271ec4890dd6 0x16dc5858db11b02 0x14fc2a287929b03 0x23ce1b588f29c93)) (q (w 0x31a65dc16d1975 0x31e6f5826d046a 0x376a11ac0db1bf5 0x9b63018d051b4a) (w 0x35226d2c6811e8d 0x3d6c157417982f2 0x8c46614d49855a 0x203c2504cc3935a))) (q (q (w 0x14fc2a28832901f 0x22d645a88ba9bb7 0x39b23e9c7d31175 0x15d47684deb8a8e) (w 0x5de0bb90d49bf7 0x393a097c283025d 0x1aa48404e4f82d2 0xc7e18f8d869ca3)) (q (w 0x9526c3c48d214d 0x16246f8425582f2 0x17c62f385f09be3 0x428a59fc5e3167d) (w 0x160c4774e578bbe 0x2c5e17e8b1691df 0x210a733c8bb1e95 0x178c63e484386fa)))) (q (q (q (w 0xd361a6883a98fb 0x3c2241dc5df1a39 0x39c6a14d1d81fa 0x39b606e90889a87) (w 0x302273ec0f9217d 0x1c041d24c0980ee 0xd3e2f2834e8e03 0x23ea36dcc470db5)) (q (w 0x87c2dc4e8d81c6 0x3b4658b887a843f 0x3eaa2f9c3690be5 0x434458e4f078d52) (w 0x2b3411985d69e13 0x343fc42338d0a 0x9c3cf87be9e17 0x2dfe5bf88928f3f))) (q (q (w 0x206c1ec85610c55 0x13ec35d462b9e06 0x2a54260481b8d32 0x2e646608855022a) (w 0x27e208ac55d0c36 0x16dc51949f985fa 0x180c6088bd89467 0x3c3e2b98d769e07)) (q (w 0x3964260841d1e65 0x3f44e289bd1a52 0x148c0d290c69e97 0xabc69484c10a6a) (w 0x27144de849f0202 0x11f438d87191456 0x3d36071827101fa 0x6941bd8b9f1285))))) (q (q (q (q (w 0x26f41578d290336 0x3f4138847d138a 0x7247c58caa9eb7 0x1dac3e18b3306e6) (w 0x263c090806d1eb6 0x245c4a280e31e9a 0x11c4a680fd08fa 0x34a486384c086e7)) (q (w 0xb244744f5b81fa 0x1b4070812091d3 0x3dd60af88809ee7 0x2f3e2ba9095179d) (w 0x15922f8c5f10cb1 0x11941d14f778a06 0xf6c2d38d9109a6 0x38cc2de4d918d0e))) (q (q (w 0x47c57489b89ef3 0x2ba607187190ed6 0x8c611682310b9d 0x39aa28ec56f0a39) (w 0x28643ad44c98992 0x3bd46944a1988fa 0x237a7cbc9bd17aa 0x18f45664fa9859a)) (q (w 0x3eb630d82be9f57 0x1ddc158501f834a 0x35cc4b750819716 0x2532844cfa9204a) (w 0x3e5a844d089157a 0x39ac7c587190b6e 0x24d44c8827101c6 0x2fa7cbc47d01fa)))) (q (q (q (w 0x25bc4af8f970592 0x253434984e509d6 0x3ea48448987157a 0x1d6c4f28e6a817f) (w 0x2d6c59f475b88fa 0x158c4e549e588fa 0xb0c4894b5b8ac2 0x11ba05fc0bf1f2f)) (q (w 0x17845fd446f89de 0x422606d889097f7 0x4236244853f1a31 0x341284ac0bf133d) (w 0x1aa479b861306d2 0x427666e88c3159a 0x23ec5ea876b1665 0x5fc16182c91226))) (q (q (w 0x160479b83691b32 0x16dc66e8a230aaa 0x344c31e894d213a 0x42764cf909512fa) (w 0x344c317899b0bca 0x267c46f909512fa 0x429e164899ea147 0x3ef607e81a51f79)) (q (w 0x429c47d8e8d1f2e 0x24d44c890a3130e 0x267a851c8df133e 0x280c57450ab9f2e) (w 0x3f45ea86070cce 0x16dc34984f10786 0x124c25c88c31a26 0x25f485189a30aba))))))) (q (q (q (q (q (q (w 0x267c85588fb212a 0xf0c7de89868787 0x23ec46f89351322 0xb244cd8e8d2156) (w 0x73409043c3933e 0x3f45ea8b050e32 0x23ec138847d1d1a 0x17844c385b7214e)) (q (w 0x268c2ae90ab0786 0x237c84a897d2146 0x4840e48b32839b 0x2c143ec87230e0a) (w 0x3a3407e83c3935e 0x42544be847d0aba 0x230e47d827111be 0x11f407e80e30785))) (q (q (w 0xea41bc43c384e2 0xdec658909d000e 0x16dc151849315da 0x36f4494865895d3) (w 0x1f5451588230942 0x3cdc27c8ae90fa2 0x18641ad85f70812 0x344c2db8d990b76)) (q (w 0x24d44c8817f19ba 0x11f452981cd133e 0x42544be88df04e2 0x1144106865c95d3) (w 0xf4c0e983631d7a 0x1acc3508f11093a 0x344c6b3861905ae 0x261c49a89910f72)))) (q (q (q (w 0x35c378879b1456 0xa3c1498dbd01ce 0x1f543ab87051046 0x267c49a87d90fa2) (w 0x9c423e8a53039a 0x2ba484a897d11be 0x3c6206bc9871346 0x1dac3b88f1b0ea6)) (q (w 0x836528829281cf 0x17f407f87b901ce 0x2e7c84e819b1a86 0x35c57689af06f6) (w 0x11f449a899115d2 0x261c13881cd11be 0x2ce426140d79346 0x26f45318ef5099e))) (q (q (w 0x11f43b58773138a 0x3fe1d08cb081cf 0x16ec2048379000e 0x39c106817f1b32) (w 0x16dc84e83a91a86 0x12e449a899119ba 0xa8c46f847d0926 0x42544be899f04e2)) (q (w 0x261c46189a301ae 0x3a347de40d791f6 0x237c49a899101ae 0x24d47de40d791f6) (w 0x23ec46f8e8d1322 0x15542ae908a81cf 0xf0c4cf909512fa 0x35c4cd80e7130e))))) (q (q (q (q (w 0x267c16488df11f6 0x3f42ae8b7481af 0x267c06b8f9681cf 0x7363178be081af) (w 0x83635485810dc9 0xb5e2e98e8f0381 0x384224ec1850df1 0x133e7c589471dea)) (q (w 0x35e06b82cd133d 0x16e2207c40f0161 0x412a2e9c3691eae 0x3a437886f91ca6) (w 0x17f684a897c81d3 0x127c23f84811395 0x22e44af46a1894a 0x22e65f38fb48d67))) (q (q (w 0x4923e5c0770f95 0x3a4a461c11f208a 0x156c2ab83d91252 0x6842e548fb9d7e) (w 0xdf462849358c3e 0x17840d282be928f 0x27144de8bbc94a3 0x1d463a88eec94a7)) (q (w 0x2a263458a891a7d 0x1a42574ccdd11c9 0x1ada065c0cb0192 0x120c5184aed9a12) (w 0x30243f54a318aae 0x2ce60b58e0a960b 0x2aba5bac5331a6d 0x88a5dec5b9081a)))) (q (q (q (w 0x11042cb42238072 0x89c11585ce97c3 0x16441f786b69813 0x122c4394c518a5e) (w 0x154e2fd85529a13 0x41ba69bcfc911c9 0x8845f44d4386f6 0x2fa603783ba8443)) (q (w 0x3eea705c4e30b15 0x80c32d4e1181f2 0x8140fb42038d72 0x3a820fbc6590cc2) (w 0x3e143644205886a 0x3a3680b89188cc3 0x2f5a182c305013d 0x15244b44bd788da))) (q (q (w 0xc3404f4e8f8a82 0x2a1e1f98a86861b 0x3a4e2b6857712d1 0x4a02fc05f0799) (w 0x3402750cd87214a 0x9841a44d018b6e 0x1aa43724ebf8616 0x9dc18b82de9e33)) (q (w 0x369408042df8d3e 0x293c7b18ac69b4b 0x108e4d686d90846 0x27a5b9c58316e5) (w 0x2f0c5cc42bd857a 0x3c6e13c900e9787 0xbf456986791569 0x14ac2cc87ed1456)))))) (q (q (q (q (q (w 0x25bc06b895e9e6f 0x3eee164809e9eaf 0xaba7decabd1291 0x26e46b58da71856) (w 0x243c13880fd1cb2 0x1c1416688db0586 0x14ac24f87cd0f02 0x38c02380d708fa)) (q (w 0x139c276896b12b6 0x30ae4bc898b0d26 0x30aa807c52b093d 0x30ae7dd89491f7a) (w 0x3f5a0b8c0e302e1 0xbec6d382af004e 0x9c469680fd1cb2 0x1c143c0847d0a56))) (q (q (w 0x38c6fc87c30f9a 0x17dc784887a9f7b 0x318423886751faf 0x3ef44648ae110c2) (w 0x11f46fc87cd0e46 0x3cfc33a4c6181c6 0x3cfe13584710692 0x1a141908d8f0dc5)) (q (w 0xd6c2e085bd0c0e 0x21a40b180711146 0xb3446988af1e7e 0x2cec83c84a49e7f) (w 0xabc3bc89c51456 0x1d743b189211026 0x16dc4b281a50c4e 0x3cfc4b886971632)))) (q (q (q (w 0xbc417a817f030a 0x38c6968b331ad6 0xb3446989670a56 0x11c4633481384e2) (w 0x127c434867904d6 0x1c84531884d15c2 0x2c8c40987730e0a 0xb342958c6111a6)) (q (w 0x204e07182c3098e 0x7d45b28d8f1481 0x22bc4b881f586a2 0x11c4578b5886a3) (w 0x18c28988689483 0x41cc0928ae101e6 0x22143b9815f0e42 0xd0c19e8c070522))) (q (q (w 0xd443688a4105e2 0x11c6ba8271115e 0x38c4098f57205a 0xd4616182cd0b1a) (w 0x30bc73a81a512a9 0x220a289c55d01fa 0x204e4a882f11a16 0x1c6463f89ab10cd)) (q (w 0x3f441b8513062a 0x2d647ab45138aba 0x254445588130a26 0xabc4e38ec69027) (w 0x255413581a510ce 0xcb407e81cd0692 0x290613882cd11a2 0x1de452c89f91105))))) (q (q (q (q (w 0x7344aa81a5055e 0x7d47ab8a41067a 0x9c407e881312c2 0x22ac4a888d1120a) (w 0x2a2c16182cd06a2 0x7d66bd8fbb1856 0x280c19486071129 0x1c647634329867e)) (q (w 0xd462ae80fd185e 0x204e49e8af9127d 0x220244ac6671421 0x240c138869714f2) (w 0x22ae0fa8fbb0586 0x204a520c62f0ba1 0x1dcc39080bd13b6 0x36c0af853313f2))) (q (q (w 0x204e13882f11102 0x2cee4fc8b4f0469 0x21964328bab1102 0x233c138834904d6) (w 0xb0c4818813065a 0x30ac455894f119e 0x204e1668fbb03ea 0x19b433a842d0645)) (q (w 0x9fc30185430a96 0x229c1b9893d0536 0x57c05e48a7919e 0xbc44dc88810ee6) (w 0x233c14d88990a36 0x229c49f8af9127a 0x204c4a682cd1157 0x3eec0fa82c31206)))) (q (q (q (w 0x2be446941f59856 0x29dc6e3481391a2 0x2c744434b4f9ad6 0x2422630c47d12fa) (w 0x319e0fa82c3157a 0x31826c7c0e31751 0x13b44b18953008e 0x9c455e869309ce)) (q (w 0x31867dd81f518ce 0x11f44a68b1d1101 0x139449e893f008e 0x2504349827109d6) (w 0x7d67dd81f518c2 0x7d4633c2c31205 0x59c43241f598c2 0x233c161890304e2))) (q (q (w 0x2502432c1f5059a 0x229c49f8d731156 0x319c432894d059a 0x5e41a28b5890cb) (w 0x23247de88d0914f 0x2182455c8d511a6 0x1f343918ae102ce 0x31860718fbd1bf2)) (q (w 0x2584431820d0f81 0xb0c63089050a26 0xd1c05c8341068a 0x3d346d043419516) (w 0xd044a989751212 0x2af454582c302b6 0xd1e4fc88848683 0x144e138871b14b2)))))))) (q (q (q (q (q (q (q (w 0x38c2898ae116d5 0xd04483895112c6 0x1a4c2738f571156 0x229c1618a8b157a) (w 0x383a0fac1f510ca 0xb340fa43418aba 0x423c86141f59f76 0x21960fa8c2a8a27)) (q (w 0xe541e348a79332 0x54c21c814e9157 0x17be13a85ee8873 0x382a5b5c0710469) (w 0x2c4c7254c2b88da 0x1eec2ff4b13813e 0x2c0a22cc3ef08b2 0x319426d45ff8a56))) (q (q (w 0x2c0e01783e08f77 0x185a630c00f1cfd 0x16dc6cc85bb06e2 0x3b444824da18332) (w 0x37166e28f349b8f 0x138448382c902e5 0xa145684e0b8d26 0xbac79a81f91c1f)) (q (w 0x240038cb11712 0x392e81685b7185a 0x183c32481ef1cf5 0x392e2db8e4b07b6) (w 0x3f2c70988b91231 0x392a45cc89f202e 0xb3416488b91386 0x382c2db81dd0b1a)))) (q (q (q (w 0x9b44f048b98d26 0xa6a4e1cb351f72 0x139c8164e0b84da 0x13948164e4b89da) (w 0x392c45c890909d6 0x206433948b98d26 0x17dc5e5887a9033 0x16dc2d087b51797)) (q (w 0x19d401f8fe28f6b 0x22545e585b90b76 0x1a5c1648f3b09de 0x11f42db8e01122a) (w 0x13ac48284e5120e 0x2f2e34988b91226 0x2f2c3c285a51031 0x1a5c1648f3b0f6a))) (q (q (w 0x244c2db8e01122a 0x1394483847d1172 0x1a4c48484eb120a 0x16ec0cb8e7a8b4b) (w 0xf6c557861706f2 0x17540f781bb0742 0x6ee2db907b0bae 0x1f345158aef16d1)) (q (w 0x16ec1ad817f0942 0x3d0c7eb847d0b72 0x16dc2e182c9013e 0x2414483847d121a) (w 0x232448785e500ee 0x13ac27285a508ee 0x22e448986931212 0x169602e815688ef))))) (q (q (q (q (w 0x244c1658ed1013d 0x242427589051172 0x3712165c4770d26 0x11de44f8acd0d52) (w 0x7cc6e282851df5 0x3fc00780071b42 0x22e434984ed08ee 0x33743688a41059a)) (q (w 0x16dc16581dd0c7a 0x22e4489809f1b8e 0x18f655f84a488ef 0x1a4c23b84e11b8d) (w 0x11de45c8913013e 0x214c4e68a7d10f5 0x16dc0ee86191bbe 0x244c23b8915013e))) (q (q (w 0x19223dac2cb1172 0xde41ed83ff0cea 0x284473d803f03de 0x17dc54748198b72) (w 0x3d0c58c817f1032 0x139c27089050a56 0x245434b87b5120e 0x244c349809f08ee)) (q (w 0x16dc16581dd1172 0x2112165c2c9059a 0x186422885e51fba 0x37e223bc5b703ba) (w 0x208c23b47b581c6 0xb0c165447796a6 0x227e272814c8597 0x25f245cc3750019)))) (q (q (q (w 0x15b478c40bf817e 0x241e0ae8bb28adb 0x23ba508caf50989 0x2452477c63b073a) (w 0x288e2aa855d1446 0x45c46388430f65 0x161426d4a4181a6 0x2bc255fc39d151f)) (q (w 0x56c8394aef82c2 0x139c50f4af181e6 0x5cc49f4a1f9282 0x3ef406b4173929a) (w 0x9e46c14af5808e 0x3dcc694841d1dea 0x1c8c4de8bd5131e 0x3e2c25087cd0f86))) (q (q (w 0x11f415184c70b86 0xd6c6cc427981fa 0x14d42918f4a96d3 0x134443c87190302) (w 0x11f415184c71cd6 0x38c07e804701ae 0x9c45bf897090f3 0x2dfe16582c9013e)) (q (w 0xb2c13889f91125 0x2d1e5a381249797 0x35cc4bf80e300ee 0x1dcc390894f16fe) (w 0x247074bcb9796 0x183c61687f51b07 0x7bc0fc863f1cf6 0xf6c66547f58b6e)))))) (q (q (q (q (q (w 0x16dc17586491962 0x17443fa8e0b05d7 0x2dfc24982cb0546 0xa1c0e28bcb1346) (w 0x2f2e16688e08feb 0x2dfc6bd8b290fea 0x9f407582a08feb 0x258458f8f529653)) (q (w 0x36bc4b04b7f8fea 0x1e9c5bd4ccb8fea 0x16ec30c85f70cb2 0x1fd458f85b70ba2) (w 0x2dfc4a784510bca 0xd6c4ce8ccb12fe 0x1c6461347a79796 0x15541a48bd502b6))) (q (q (w 0x1a4428c82e705c6 0x32540fe86ad05da 0x77c44a82cb01fa 0x17442dd83710c0e) (w 0x25fc25388e10b6e 0xb246d78693059a 0x258458f88c50f4e 0x77e5bf894f0fea)) (q (w 0x25c43fa8af912c1 0x12a434941df83be 0x1fd44b081df0ba3 0x121c27084ae83bf) (w 0x2c7c0ef8d988d23 0x186480641df8fea 0x77616581dd17aa 0x39641578ff50521)))) (q (q (q (w 0x9c407e877f0ee6 0x147c34c8ab08f4f 0x22563e78ec48feb 0x2462462c6ef1945) (w 0x2ac62be8ad105ce 0x2dfe35382831a55 0x2b6c0fe90630bad 0x36f478986a0992b)) (q (w 0x28ac6b387b902ea 0xac23dcc2a3098e 0xa8c26382ad1e36 0x332e324907a9947) (w 0x20926a9c63b1aa5 0xbec86248258d6a 0x36026b3c2a3098e 0xbaa6c0cd2707be))) (q (q (w 0xb2c1518cdd0c7e 0x73c50e85ba99bb 0x208c149884502fe 0x1f343e4870516a6) (w 0x73e2f28451094a 0x2fda50eca751b31 0x3745724a7597be 0x36fc8284bf78a6e)) (q (w 0x40aa6dec46508b6 0x39d43814dbf801a 0x2b410980928e07 0x4c78540938166) (w 0x2fe47d34213802e 0x24aa0ddc5b70376 0x24ae64d87b30c42 0x287215ac0dd0569))))) (q (q (q (q (w 0x27044a34a1d8b6e 0x6ba4e0c55b06fa 0x4c6df41af81f2 0x155c2908a1297f3) (w 0x2524273896a9427 0x3d5c273894c9b7f 0x13b4270893e9b8b 0x2f605e8a3e9b8f)) (q (w 0x28fe4b384e71289 0x2d7c6208f611d6d 0x234a6fcc2a3098e 0x2542707c8cf09ce) (w 0x392e6e3893d09ce 0x25324cbc9970b29 0x84a6e2cdc509da 0x384c80c850b17ce))) (q (q (w 0x22d4689863b1f96 0x19340ef86a30b86 0x384e2858212916b 0x3ade3518be70d96) (w 0x258a45ac8b510c9 0x64358817309de 0x287a762cfbb050e 0x22d645a8ec509ca)) (q (w 0x30b250fc64d03e9 0x183c1918c2d9b06 0x33740f781f91cf6 0xa8c2db8d1305d6) (w 0xb347dd82870596 0x3eec14380191b8e 0x250445a8a1f0da2 0x320a175c4e509ce)))) (q (q (q (w 0x7e41428009059a 0xa8c11e8649077a 0x34ac45a86d10596 0x10dc4b485110d4a) (w 0x50c00c8ec51a26 0x1ac417581730b6e 0x142c4f08fbb050e 0x6421b89690d4a)) (q (w 0x16dc0a18ec51a26 0xa1c35882eb02e6 0xa1c81443239f76 0x2bc40aa4a1f9f76) (w 0x2ccc3b9872102b2 0xef41208d9902fe 0x32c11e86491622 0xb2c15189690d4a))) (q (q (w 0x1b4400c8e4b1b8e 0x50c7628d13116a 0x5cc50f83230b6e 0x3eec14386b105d6) (w 0x30942968f9a95e3 0x3cc0ab815b110a 0x1fcc56282af062a 0x1dcc4e2872114c6)) (q (w 0x320e07182710ed6 0x2b1415783150275 0x19e47e8413b84e2 0x29bc25284a10a52) (w 0x1de43c08a2b10b6 0xd6c0fe90070276 0x81c0bf8d9916c2 0x66c64189b9169a))))))) (q (q (q (q (w 0xe4c21d863f173e 0x287c6df8af1082a 0x16dc68986190646 0x371c13882a3098e) (w 0x22d472580e3147e 0x3b1400c88af0596 0xa1c35882eb02e6 0x183c74941739f76)) (q (w 0xbae45789ed140a 0x8f41718c610509 0x14444f086cb1a56 0x1e1421b89fb0d4a) (w 0x16dc16582a30b3e 0x5cc1d484f105d6 0xc8e7dd82870032 0x398c02c8b1102b1))) (q (q (w 0x32c11e8e7f00ba 0xa8c4fd86a513c2 0x13c417585b70596 0xa1c00c81730752) (w 0x4ea175c3231f76 0x10d621a84331cbe 0x17540cd843b0275 0x1dac4e28435173e)) (q (w 0x32c36582f11372 0x25442db82cb0546 0x14467dd82870032 0x7f431f816b0f09) (w 0xc8c17585110d4e 0x13c42db8ccf115e 0xa1c00c81730752 0xb3473d42eb9f76)))) (q (q (q (w 0x16dc66782eb0c1e 0x3412175cfbb050e 0x3372191c5b71cb6 0x10d45cf85d503b6) (w 0x5fc599876b138a 0x644a885b70596 0x10e221acfbb050e 0x44c695828505ce)) (q (w 0xde400480070922 0x1b0406584351b32 0x9b4747859b0646 0xbac2a085490b46) (w 0x6416582a309e2 0x5cc1d48fbb050e 0x24dc0df40cb8b6e 0x10cc31f8b9f03b6))) (q (q (w 0x36644b4861105cf 0x12a42a1854b1a0a 0x258c68982cb0546 0xa1c00c80cb09d6) (w 0xa8c17342eb9f76 0xb9e7dd82870596 0x16dc003901101fd 0x183c1718d268647)) (w 0x19244f68a051d6e 0x10d62db8ccf03fa 0x124624486a51a55 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1139537711398051893),(15,10920940888539839766533),(19,227056332455986),(22,62871669684270893737582734),(25,972891882211819653),(28,116561655931021),(30,1017930077441392789),(35,16979255381),(37,1261048030455660551),(47,7969898771130975584391),(48,7305658333200229924999),(52,99135754523020228232028167),(70,71334740884036637108084869),(73,62871669612198455084646532),(79,1474612),(85,4868332964281059952614886513688712),(92,132504910110896),(94,309521885453427063433594142749),(95,138555176222816),(99,4868328016147311339566398491066512),(100,100067639189659),(101,9335174024612405756116),(102,986406527840714899),(107,138546787311701),(115,38387564200849228427616297),(116,263407994123709836569747424195309331632810708187529220),(127,571996610354788228586070671494),(128,11437373169107428777991),(129,25994340335139282386731012),(132,7932987261437885997188),(133,1040435979809603719),(136,468430991934283783),(138,2576168111189302646920581881675797),(149,1270067325613342747),(151,118210050556051),(157,93699942068134899712696358),(161,139103389196489),(166,1139534415481471191),(183,3456759799952514301659015063176339587286056964),(184,563003285440004149),(185,1139547610426318920),(186,26643054691),(187,896314743211597958),(188,2072739),(189,16980385975),(190,3210116313280722427957),(196,93098061391701701283872772),(197,1315079681447600132),(204,810742502202318980),(214,8377363106487111451337596602859560),(215,88859811125189552046923799),(216,2150158273491089243907087965470759),(221,5111761501162440173450326042919080),(223,819750800968704134),(224,1035923583082487942),(225,1035927981531652230),(229,851279296895164548),(230,9408961006405741428833),(231,2520138033342661242759828670297984099707854868),(238,41376907165007003976360071709994967120),(239,139654688727166),(246,37480611392548597035008028),(248,1148541614467752086),(250,136905371811912),(251,61146779990770191806619566153929130000),(253,15790975927630359339028),(254,102266259734690),(257,7708226811039982178460666365280301),(258,126457260597391),(261,11363685274753373192237),(262,17114554558),(264,2287643984012358369288),(265,131956026753228),(267,4787208281858330549579497157853352),(270,936860885364105361),(271,1017921280677355680),(272,15905955972),(273,584371778990724007074964283556),(280,13208337187766832455727),(281,77078282337941328869294242),(282,1261037034668171272),(286,9372026980363782439110),(291,10331077493571463594004),(298,1139548710608953513),(301,8892267488468502978696),(302,102266461036706),(303,1008875042450939989),(310,9335137995815655211208),(316,38386042465329456708961266498430902292),(319,139104395600034),(320,1126024165952250003),(322,837769598330101906),(325,314474552673922235021151223861),(326,1866130252360779871084523250941964),(330,37782326446705681499455508),(333,139104395952296),(345,279805582297442755326731616278),(346,37782141979272091363778589),(347,614091105568179117806267916381),(348,76473450484245341641506978),(350,1499188),(351,314473646274736963220564008998),(354,421967749017621098016838501415330152333316),(355,1117019159009239113),(357,16711999542),(362,1396149423549374502),(363,591804859687790478531419766951),(366,155039394127890),(367,15385156547615750807578),(368,1148557009375445188),(371,9187555036025784205477),(372,119859586490514),(373,9335174024612674216150),(374,124258908332187),(379,1711436584052023325),(386,103915527094324),(388,1139514621721690274),(390,16980090932),(392,9408979020803177095330),(393,138551150149807),(399,139100771729555),(400,140200551743650),(401,69823362248588366278213765),(404,1144046811939856546),(405,68623971425745345577507974570825662468),(407,105015642783906),(408,1148522920622260386),(409,1540300897656692758),(410,1040432131183337622),(411,13614165544744260255752),(413,140204511453359),(416,38388006895679902000087060),(419,11364158188450589614130),(421,2804229396311381688324),(422,119998505593084561550655492),(423,539068416266718458408634578121970246172713),(424,38386973832958182852706321),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(433,1459208065542299652),(434,1459212463857246212),(435,1139528917520589001),(438,552187756411311228135876927621),(439,124258304303237),(441,60449501097045838633803817),(444,954875284611965060),(453,12027664488512367419398),(454,262474119257666047147497807878),(455,12027736550504854511622),(464,963883583378350214),(465,1035941177416278150),(466,1035945575462789254),(467,1035945575865442438),(470,1139543211641258146),(473,812186592599899358982828531782),(479,10331293627317089656852),(481,3468379745757912539177),(487,972894630655205523),(492,15053020595190753755202),(494,923326993851793540),(496,932334193106534532),(498,986377388634980484),(499,119860593524899),(510,128452353245149422426816524),(517,1769950940997263366),(519,66800826302577616448790670),(525,13577312604388730724400),(527,16643432469),(528,15237582624165011775561),(529,4259615217133407014786686021479049996014141484),(530,7933005284632488460420),(531,4685981958111276752969),(535,123709488226505),(536,76472860107361394691244233),(538,42041703736808003243505934272503758983),(540,932349587209011350),(556,33853944704252141176717328),(567,1148554809278275729),(570,2941225),(571,1052324297547748966473299992584),(584,1139537714016329906),(590,123615100264526885496700934),(611,1491011),(612,12581062304373972213782),(615,314458459875978909359589275676716898107412),(616,26296830048980065459666964),(619,972895731106570390),(639,1085494518957596873),(640,12986944727088527310875),(641,1531276106215890964),(643,257507548283328066864397058056),(644,15495837029652341907482),(649,4686035998005518434333),(650,8892393607403165769904),(651,9372081020809457844379),(654,1013430327178862752),(670,29319919473868719998107670),(679,138553499295956),(681,111225787599515054718165033),(690,262472306053458114634320543810),(691,819743649310629911),(692,20937633108370245921905885530626293826),(694,140202833830078),(709,123709555400912),(722,8191250689517230866567),(730,26106183779),(738,1017934476562047109),(744,136904030462149),(745,1017926229218082952),(749,4686035998007800348727),(759,15385134050510213914643),(760,61147003104704681136526135748672733228),(761,132506654974153),(762,1144052860663316666),(766,16912449632),(767,116556621946973),(768,13503584176538181550126),(773,139104395952301),(778,2576128492271751832376175401181204),(779,1135039063399170220),(787,4686022490505305563183),(789,67798375979969928268801065987965812802),(790,8302007725051375820960),(798,1481734860644581396),(801,1144046262788341966),(802,1144046262788341934),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(816,76473782548159416604680354),(833,1927607717301207090),(840,1121517267924459716),(848,841831266642862133021270769670),(855,1013428127551529110),(857,1135023662652203101),(862,37783433354946639397535773),(865,117653515968533),(873,140203907670182),(877,63473212974262819592171896764212158518),(878,14093884489946423287870),(885,12080816263),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,1017933926738911410),(890,124824616366432827151122451),(891,1823994134176776196),(892,1842008532686258180),(893,1724931989905834064),(894,15385147558008749203476),(895,4584134092311321270224813182828564),(896,631418941572179507527053533318),(897,69820151992639304294129696),(898,3547445),(899,11437445226701668032534),(902,3350797),(903,3481873),(904,1751958533056086060),(905,1769972931565568044),(906,886458763716739102561779728391),(907,37480722203628425615786028),(910,2892057),(912,3514649),(913,3547417),(914,3219739),(917,3318043),(919,3416349),(921,3514653),(922,3547421),(926,3318049),(928,3252517),(931,3252519),(933,103365904687137),(936,13023910279974192709649),(937,3481897),(939,3547433),(940,2150173130585465956269840052797468),(941,31133049971391630768676886),(942,1783483730447679532),(943,14794766178158820032578),(944,1819512527466643500),(945,1842030525603495980),(946,1720444884026351671),(950,2213848007115335188500),(951,169876023050248),(954,2150190453584585897409895756611588),(955,2548009),(957,3449143),(960,3547447),(961,14942340130748496445506),(963,1085497266528706735),(969,981897982156013608),(970,138554573168781),(972,3252549),(975,69294386217543248529812264674453372978),(979,1059714759403766823952989986836),(980,3579082725447983857672),(981,15827774833589406449672),(983,129661279064764051601522700),(984,124826092304153396034289690),(985,14610298737421724516418),(986,12544348973408069525557),(987,900800198816596040),(988,4649875535349972517945343799500631280565264390),(989,549711271832923659125763883158),(990,27112816739),(991,1878068121400131634),(992,981901280825409620),(994,31433842382078812738469896),(995,4612100396326377136148),(997,29319919527911915526553620),(999,14020088513050473570349),(1001,16980148387),(1003,113260906021007),(1005,1896082519909613618),(1006,1945622115810689074),(1007,1148550411231920273),(1010,1720444882952609847),(1011,7859209291242790887558),(1012,80273342496881),(1017,3514721),(1018,4612122919274396909628),(1020,131951194325124),(1021,963850593599782998),(1022,819735405523927094),(1023,1035908187637710950),(1024,1008926177124515936),(1025,1071983720074371111),(1027,3449191),(1028,3481959),(1031,25692699239116721896062996),(1032,139101979844796),(1033,1121488671964037160),(1035,65803925514002631188444720421774032925),(1036,5152323846001264939911525879316645),(1037,1711436584253612092),(1039,3121521),(1040,11400596804790783901776),(1041,3481969),(1042,309519165407172379869230473233),(1044,1387212592636002324),(1045,1860053722890649650),(1046,51177427936563469212387987540404125700),(1047,51177427936563469212387987541813526534),(1048,1085491219550249096),(1049,136354073264332),(1050,16643792929),(1051,38388006882169101574660118),(1052,132507124900045),(1053,314470925933311839435676106760),(1054,31433842382078812067364872),(1055,32039670540121858879045636),(1057,3579060206902842753046),(1058,99136086640987943144554504),(1063,314474553079809160784370073648),(1064,436895898468384797),(1071,8892371094902989766861),(1073,1148550410023805104),(1074,16711024712),(1081,990909030104375444),(1082,11437553313092724973609),(1084,262472305758287684308461592617),(1087,132506990534832),(1098,4237311749177297981555786200275051154778791982),(1100,1139543211104600252),(1101,9372031486712457330894),(1102,1139543211977056432),(1103,1139547610023682263),(1104,7379269648765816537155),(1105,3394583752916426981384),(1106,626470505850212817036763119761),(1107,16107044936),(1108,9187478468785342161058),(1109,7969930302377963323527),(1110,123709488177287),(1112,120960709206217),(1113,3579082725447983874068),(1115,436895897662758920),(1116,119860593467525),(1117,1966243),(1118,1139529467276435661),(1120,1265559329550417942),(1121,123622995624126564679286804),(1122,252565762797351157964002607108),(1123,1787969188669833225),(1126,257520848017045989605989679112),(1137,3579051196404717658141),(1138,9408924972110023606472),(1139,117277168079804643483648004),(1140,136902620020788),(1141,1135030266232520913),(1142,262474421489152474352848510994),(1143,1148544913069760719),(1144,1121518367436087494),(1145,1085494518085132461),(1146,314473646385435442613234032681),(1147,1135039061654339780),(1148,9372026984761090752713),(1149,8276094665860639745236720230613024),(1150,12987079838376689000521),(1151,1585389670891126816),(1152,76472675513805021669228689),(1155,2109568691251538267688284933201928),(1164,140204712902846),(1166,102266460979345),(1168,1787965339640979460),(1170,4685909893919564873760),(1172,123314603042287727034376258),(1173,539028372989374369486206884551102074175520),(1175,1261030437799829509),(1177,136349240836228),(1178,108203030288100962167283753),(1180,1085485721992159433),(1181,1117003218305556617),(1187,99135754568063921825587208),(1196,4503229787095005882048728666259588),(1204,981902380337037398),(1211,262470492037476332790507159556),(1223,1261055727171174407),(1225,1585335794821480477),(1227,38387453493361539474243616),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,15975348768584749072392),(1237,1261061224729329681),(1238,1720444885033271358),(1239,1540282755446382614),(1240,114860497212371975625351241),(1241,3468379737510031573012),(1242,3468379737510031573000),(1243,1387155418501308469),(1244,1387155418501275701),(1245,127008022798471),(1246,3383639),(1247,257517825333530544712203034632),(1248,31435650370187261385031688),(1249,76473450461716898882330786),(1250,3383607),(1251,2547993),(1252,2287643992258695577620),(1253,262470492295739760873408970758),(1254,3416445),(1255,37783101264009320020279328),(1256,37783433354953239219109968),(1257,7859249837935705792647),(1258,3456788386828252150479121184780894575161032708),(1259,131401304367238),(1260,340319257460493890709275695937201821098118),(1261,10330613578273650876436),(1262,14093884498193834369086),(1263,812186592599899355134134648836),(1264,139105000104156),(1265,9335174030110903410785),(1266,31133049971391631775309844),(1267,17614238568165740544017971682778382365),(1268,1540282755446104086),(1269,1396149973036736534),(1270,140204713017564),(1271,1531274456680013844),(1272,3383679),(1273,1148550411634270370),(1274,7969952822025367494789),(1275,309521886228302930912586989648),(1276,1387177408264028189),(1278,122609976647877),(1279,7674638256168252833927),(1280,1067469668241768532),(1281,12819202210),(1282,1148557008100360354),(1283,140204712886460),(1284,31133234447846165530722324),(1285,16644317280),(1286,2531613),(1287,136904230830132),(1288,29319919527919614054105110),(1289,3579078225696647258134),(1290,3137889),(1291,1724931989905735712),(1292,31133049971391631775154196),(1293,140202833838296),(1294,15503827108),(1296,3449141),(1297,9224191745319647240246),(1298,17114808535),(1299,3837386685926659776550),(1300,3210012724991399206932),(1301,3416405),(1302,29319919527918515348176916),(1303,972894630990889096),(1304,3579082731498989207584),(1305,127008023060646),(1306,8523368657784919367830),(1307,3449173),(1308,1866192158128120523177374324523020),(1309,115465033918161135642271766),(1310,139104999932085),(1312,144295842289559089481199881114191210389513),(1313,139104395944149),(1314,11363442076524398936069),(1315,136351925542928),(1316,139104395952316),(1317,139104060145843),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1320,314473646385444449260585541673),(1321,15237402456538739040278),(1322,140202833264782),(1323,38387564205347329960124424),(1324,3416373),(1325,84930433299070833855250452),(1326,7748727289401961281181636551303190),(1327,25692699239112873404039188),(1328,170428463505427),(1329,3514709),(1330,2213847999418753777672),(1331,3383655),(1332,16644481078),(1333,9335052421375286984858),(1334,26297162157928486757777430),(1336,115465033918152339079282710),(1337,703187724824897537175839735820),(1338,8523413694330814668935),(1339,3121461),(1340,4612235510911798231069),(1341,1391681012522254396),(1342,14020097521897922011165),(1343,972894631594893460),(1344,15168315597),(1345,2531625),(1346,124259109773476),(1347,1711436586065436741),(1348,64383085325809398305849481),(1349,16711852233),(1350,841892317581220102634742194196),(1351,968389382498730134),(1352,999903580410617879),(1353,15839543333),(1354,3449175),(1355,9335043411976606261436),(1356,3449161),(1357,12987079838376621506589),(1358,257520848017045989606123896840),(1359,257520848090832965900962103304),(1360,140204713033950),(1361,3137847),(1362,1724912745834758182),(1363,12987079838376621940768),(1364,730469250679269276163846062086),(1365,15167496261),(1366,262470492258846274375257702404),(1367,1135039062660972740),(1368,9408979012557108601019),(1369,13614165527149926465544),(1370,37783433305410893599178784),(1371,1265541735216627734),(1372,1387141674270367780),(1373,1679523),(1374,16711950537),(1375,1040449725517127830),(1376,3991977687542609296293890848427492571015880708),(1377,13154680931),(1378,1396149973036736550),(1379,277331515939624790701357154348),(1380,3514711),(1381,2810167),(1382,1148555905367113890),(1383,32039854985043498058162180),(1384,1139534965237276850),(1385,12544222866021097578525),(1386,75867696095160893629923471),(1387,37782916796576829731733536),(1388,9408979020254427988142),(1389,1040433780048076967),(1390,1531274456680013877),(1391,12987016787981905764384),(1392,1261061224729313297),(1393,68010194893611054185111712),(1394,37783433354950489835978772),(1395,96767761178685),(1396,9408961006405741625544),(1397,8302034751047588905101),(1398,14020565896260846583877),(1399,38388006895683748143276049),(1401,132507124760749),(1402,436896998315450421),(1403,3394583760613008392212),(1404,16711868629),(1405,1265562078530912276),(1406,17114710238),(1407,124259109470341),(1408,100067437764742),(1409,7637681711578803675270),(1410,7159948112750666827519011227877385),(1411,3468379737511575330854),(1412,9298113868633150472232),(1413,119861063303365),(1414,3514697),(1415,13023838211936069525533),(1416,1144046262788145343),(1417,14228553749),(1418,1585381974309830688),(1419,68725181423645),(1420,68310359903299754909147156),(1421,114860497212360430753120276),(1422,4612068869479248314397),(1423,139649050722388),(1424,7674566190327542120583),(1425,136903559659574),(1426,1261048029784490001),(1427,911223011752229737491532685329),(1428,959370086870974611),(1429,999887088206897294),(1430,103365838430368),(1431,12101573072442572193833),(1432,100062068129825),(1433,1387155418165714980),(1434,139103724478633),(1435,12818825270),(1436,1085491220020109513),(1437,4611924736697375531016),(1438,140203706245310),(1439,12101528030948740333609),(1440,1711436584052219964),(1441,279807698323500492044639010848),(1442,102770058244436240212721684),(1443,10331320664858443284488),(1444,12138340443856163864596),(1445,756658069954011176),(1446,1387155418031472676),(1447,37783433282871452972195881),(1448,92368641007625),(1449,3481929),(1450,2695449),(1451,180871810416648),(1452,1139543210366304418),(1453,2576128491667288976621953020477446),(1454,108211478896886720404004943),(1455,1261038134985228295),(1456,139103388934308),(1457,3910993502292410744876),(1458,140204713033918),(1459,34155733495842073737429012),(1460,15503491141),(1461,1261037035473575953),(1462,136903425425448),(1463,124258572861613),(1464,31435023117833409923301384),(1465,1148554259388358860),(1466,1585335794821365789),(1467,139102986543265),(1468,9371909852130196578344),(1469,12101573063096723341353),(1470,972895731307806868),(1471,1139537713412137107),(1472,4612235505416387600413),(1473,132507124736176),(1474,163279624372232),(1475,34154847844943360432537620),(1476,8523404687681584226503),(1477,10920981438529343397926),(1478,13208364209916567248966),(1479,124825649627337670324174870),(1480,1531292598621872157),(1481,99136086640974748803276808),(1482,4686035991410395021341),(1483,900773258029867080),(1484,14093884496544566927454),(1485,12544348966810663755796),(1486,2576168111189560932868859259240518),(1487,15503769766),(1488,12581147876616525348872),(1489,8523409190731657134287),(1490,1013430327178879174),(1491,74961592143371466979074180),(1492,3468402264857574031380),(1493,109960826789897),(1494,279807698139001512914401435686),(1495,17114808545),(1496,123622995624126564075208708),(1497,257515709381291294091685036040),(1498,38387564200843729929895953),(1499,172884213875445638383925584918761343156265),(1500,257509664014224383754369138696),(1501,1139547059462414432),(1502,1135039062661112004),(1503,1261055727171272711),(1504,9335043392732535292066),(1505,945894393560867997995703713862),(1506,14020088513048594579485),(1507,8302007727800557576352),(1508,12214255656),(1509,139654687866920),(1510,8892344075504450134176),(1511,1013428677844246688),(1512,8892344072205848141984),(1513,16644177953),(1514,15238051060649135104055),(1515,596756620472188862028968394921),(1516,139105000104124),(1517,8855473099851636269140),(1518,8855401035659521876039),(1519,127008760733831),(1520,12986944728737727979552),(1521,9335137987568781041812),(1522,139104865665236),(1523,140204712763580),(1524,12101532530700077006853),(1525,614090198910635812091953750055),(1526,1301576577401798660),(1527,15348186522466875359270),(1528,108202919607636519171989542),(1529,1085497267669508272),(1530,17114832991),(1531,4612235516961259929629),(1532,981900731069595794),(1533,111225861386506744732450857),(1534,1148544363783618662),(1535,34155733486834874482688020),(1536,14228299911),(1537,102761830983071316857487369),(1538,132506319429833),(1539,139100905914530),(1540,13208337187766832341039),(1541,519972560685205588777075241721917551910956),(1542,1720444885033402430),(1543,9408924967160610390178),(1544,138004548583588),(1545,1139540462862368932),(1546,17114833111),(1547,108202698242201285109932073),(1548,71939609662750368669941926),(1549,9408979024651333779644),(1550,136354408882380),(1551,1823994134915096582),(1552,1139531116745236676),(1553,140202833576112),(1554,12987016787981436035104),(1555,1261048030589878294),(1556,12987070831176964505632),(1557,132506252402889),(1558,344403310457250730395548783612669032038568),(1559,15237433991081509568534),(1560,1711436584052031547),(1561,136353871487108),(1562,1720444884831576111),(1563,534855084371945943980223676552),(1564,1720444882952527919),(1565,33853833920188962826453008),(1566,999917329072070806),(1567,140204712902839),(1568,1261054627659644933),(1569,1148550411634475184),(1570,140204712779938),(1571,210015244607582),(1572,421971238626495623837783361260723659489286),(1573,130857387614409),(1574,990910129817288852),(1575,12101532530700077023273),(1576,114860939934234693262360653),(1577,16980435107),(1578,1261048030589878292),(1579,12101532540045925842961),(1580,76473265962750964462559420),(1581,10367538570177045381128),(1582,16644563116),(1583,31433842382078812738453512),(1585,1720444884026376251),(1586,8043748802220925706402),(1587,136902620020790),(1588,13577884560991651110985),(1589,1148548762098712766),(1590,7969961829224622252167),(1591,999917329072046230),(1592,108202698242201285109817351),(1593,1531292598890307652),(1594,1121517267924459668),(1595,9150557956290641444996),(1596,1148550411030200482),(1597,31435023117832310411673608),(1598,10920936402533539455012),(1599,132503903371409),(1600,51177427936563469212387985891740778502),(1602,999917878961037335),(1603,92365486620705),(1604,8523368657784785150088),(1605,1117025213370474697),(1606,138553499295951),(1607,139104395690171),(1608,8486484173537817460935),(1609,38388006895682650913603616),(1610,571996609321617421027366944904),(1611,51180957174877868474832976361766068253),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,31433842382079912250097672),(1615,12987070831177568526368),(1616,132503634845858),(1617,767554863178799545422083964932),(1618,2213857015963857371156),(1619,3579091732647238598664),(1620,527425932573040667241065750621),(1621,1396163716931960851),(1622,968391031363379333),(1623,972895731106570441),(1624,8523413684433464918150),(1625,29319919527918515347783700),(1626,1860091657988292718),(1627,9408965509455546138830),(1628,9408979020254428250318),(1629,1013428677844263057),(1630,1144046262788145329),(1631,2941209),(1632,38387896273767753061204000),(1633,1720444885033271343),(1634,1148557009375371469),(1635,7674638264415596716172),(1636,584376011005927966967250436260),(1637,628946084029563746230748954792),(1638,1531292598487629853),(1639,139103389319341),(1640,72543888064565304504762502),(1641,421967749342159459622661963987299036446724),(1642,1062973770632175749),(1643,1117003217700716560),(1644,7674638256168252850309),(1645,1148538315999994054),(1646,42041886280972734444573606179396550824),(1647,100059182440469),(1648,1589821251701178373),(1649,1013428677307343008),(1650,314474553079800153585719410768),(1651,66800826099900788803485832),(1652,1035950524204638342),(1653,9335065929974743072916),(1654,14020088505352483135548),(1655,1017926228882399405),(1656,1540298698834763798),(1657,37782510954692559136620573),(1658,81304430810679363213336642),(1659,569517707998579934010404946054),(1660,13208377720165357969481),(1661,14093884491596093440062),(1662,279807698175895011507852148768),(1663,314470019017617731374681423894),(1664,132506654777517),(1665,15839584420),(1666,15839584452),(1667,15503753325),(1668,990909029499961491),(1669,3579060196456274501661),(1670,972895731307823254),(1671,1013430876733251732),(1672,12618036868861838041110),(1673,136905171460193),(1674,56826646987983072070380302455825514500),(1675,120411020517526),(1676,1013430876733325513),(1677,12101573076290862874641),(1678,3468379729264097099796),(1679,1139540463198052540),(1680,4612122917624860639254),(1681,8302034753247149416649),(1682,129756667912356),(1684,1540278906820018231),(1685,137454457340082),(1686,1387141674270367764),(1687,990910679573217413),(1688,124258304163973),(1689,1013430327178879126),(1690,28412966764657727915606036),(1691,1148550411634524360),(1692,10330568524685056933917),(1693,1531277205324726301),(1694,16710549532),(1695,950367285595668612),(1696,9335065929974743187652),(1697,999917324843245639),(1698,140203907596463),(1699,1148539962515521686),(1700,767611684168060962188527058950),(1701,4612122915423690072093),(1702,124825649627337669183201321),(1703,1148555360108077278),(1704,140204713058524),(1705,1148544913673674942),(1706,1148550411231813822),(1707,279808000370424893023302664236),(1708,11363577188362316300317),(1709,1148557009039925461),(1710,262474118076966323544475885574),(1711,140203706294462),(1712,140203907473598),(1713,17114833069),(1714,1787953244006555652),(1715,2535563662182935433296210846433284),(1716,9150490364358582894632),(1717,11363757328498919055401),(1718,139102986543292),(1719,1544801748974714930),(1720,1013428677710028948),(1721,16711950551),(1722,1139528367697362984),(1723,999917878962176135),(1724,1139534963693494445),(1725,16711868617),(1726,999917328870719623),(1727,139104396001444),(1728,347127729631527538818538724415571527524484),(1730,98967322140813),(1731,1013430327178879111),(1732,72846599242925462586622112),(1733,1585329197751713809),(1734,1139534415078588589),(1735,3468402264857574285334),(1736,621515421257923492424256774349),(1737,140202833838288),(1738,8191286718314249896081),(1739,972894630990479507),(1740,15503753380),(1741,1139534415481462938),(1742,12101573059248096878609),(1743,140201759989950),(1744,623994323872363664041674342532),(1745,76472860107361944916836532),(1746,103374594950229797806350343),(1747,38386973855493776128262164),(1748,1135039063399170237),(1749,309519165997544756919495245870),(1750,2576128490155799620174094440783916),(1751,16711950549),(1752,1062973771504853198),(1753,9335047913926496157736),(1754,8301971678658546483336),(1755,1139543211641307304),(1756,38388006954232195318513696),(1757,38388006954232195318456352),(1758,68010121084113462272213138),(1760,9408979019151762096290),(1761,31435023117833409923285000),(1762,1135044009858662472),(1764,76171182036763894597722162),(1765,132506990280785),(1766,131957436235919),(1767,279805884528888644087987830792),(1768,235847391805448),(1769,1540353673946349590),(1770,999917328870719671),(1771,968389381894627423),(1772,1117024662406365289),(1773,1117016417478811854),(1774,136900472389672),(1775,14093884498193632993367),(1776,108210298305266000844955695),(1777,118211795820692),(1778,9334908281994935025824),(1779,10330568534580795875348),(1780,140195182403647),(1781,1139534415615606868),(1782,34155954870289456265691158),(1783,1130525566690705558),(1784,9408807865323961450646),(1785,1540287703248609299),(1786,115457101809203891151839319),(1787,106390084321065883868069917),(1788,123627313031444987096932384),(1789,123709488275639),(1790,591805162583386717836973244550),(1791,8523413693230765883526),(1792,1148554810352263394),(1793,1130524467044843668),(1794,1400648624526098452),(1795,33853833920188962826395664),(1796,1013430876934627488),(1797,9335137995815051133096),(1798,140204713033911),(1799,9187455922191244787752),(1800,1261048031529304071),(1801,1080986520948162764),(1802,1071983720075501775),(1803,108202919607636519910301769),(1804,1080990367828746281),(1805,188022797295635),(1806,732948758678933967724783665156),(1807,13577312602188096593959),(1808,61147003104704681136571173945312116802),(1809,999917878961578119),(1810,1040455223477985427),(1811,1720444884026613847),(1812,8302034716959037333646),(1813,1130507972356915350),(1814,2576128491667288936085707345477676),(1815,1013429776952729733),(1816,139104999932077),(1817,1022438075987951764),(1818,65969227100266819955277148344132378645),(1819,252559716987521837668862312452),(1820,108202698242201285311119367),(1821,1085498366040055973),(1822,8080646798915438805127),(1823,111225344864159682557190192),(1824,136354543165644),(1825,1022632168259496368033604354070),(1826,115154243070420634778779670),(1827,139104395854000),(1828,8302030245798761267240),(1829,1121515609998917704),(1830,14227513365),(1831,1013423728363749521),(1832,140202833830071),(1833,119687567288493311217205314),(1834,8744770122914773704864),(1835,108203546837467422681391177),(1836,1396163717401862197),(1838,2535563670948496279326199803977774),(1840,963883583378350217),(1841,130857387704455),(1842,1040453574143393927),(1843,9408920463559774961814),(1844,11437445230550093045801),(1845,10330559527381406916630),(1846,4612077878326361038870),(1847,311994441502579288907440308268),(1848,1085491220020134033),(1849,1860038328989442086),(1850,15238051006223510855735),(1851,954875284611965077),(1852,103374594950228148538884118),(1853,1062973768954380456),(1854,3800358072196891148295),(1856,11363433067675876753413),(1857,140203907670151),(1858,2576128492272046993798198600974340),(1859,1319612968828518444),(1860,1711436585126027349),(1861,10920940906132697063460),(1862,140204712902818),(1863,9335065932723589333078),(1864,15237474523479968129046),(1866,93096623248316213114609684),(1867,886468440103921425847780302921),(1868,106390158108042179981795401),(1869,84931097580054907558871062),(1870,34155733486834873878609928),(1871,563000536660934709),(1872,8302007728900404772999),(1873,262463237744594295481530769412),(1874,8227819876156455968841),(1875,1387212592636117012),(1876,65289853477487868126593156),(1877,999917329072070839),(1878,1387177408666705956),(1879,14093884496543895789647),(1880,12101960385859286540329),(1881,3991977687542609296293890848450006720660520964),(1882,1261054626384470024),(1883,9408979020253958357180),(1884,20771337592410081520240228794521468957),(1885,12101532530700077006889),(1886,2150098843603716459575852614696964),(1887,855783446613852305),(1888,1842020080779714564),(1889,1711436585125765173),(1891,10330613578273650974737),(1892,14093884498193834369118),(1893,84632482123891095309123606),(1894,262474118076930293647676858374),(1895,12101532538946816909380),(1897,8302034753246746378385),(1898,876598),(1899,13208422760010325221414),(1900,124826276857169123925016614),(1901,1148557009979580578),(1902,136352864796681),(1903,13208337187768711503919),(1904,999917328065257622),(1905,13577312602189103489072),(1906,16644497448),(1907,210023767433310),(1908,115465033918169381509677135),(1909,6004321182859828938078344638955526),(1910,10920981455571303825425),(1911,1261030437128667143),(1912,846840451219166216171825692679),(1913,9187491980683735875782),(1915,104466222415921),(1916,9224371956933029675195),(1918,14905446623357811671084),(1919,124809201172684),(1920,1000345016090395721732169203716),(1921,1139543210030760100),(1922,89464532510089730620424200),(1923,1148550411634614491),(1924,4612172453921891459101),(1926,7464659628803211030386869069488136),(1927,9408852906269715611783),(1928,14610330271413866733609),(1929,119688268305299409180672066),(1930,1148518522240155798),(1931,139104395755684),(1934,11363433064927097757716),(1935,140204511576247),(1936,139103456428220),(1937,68010121106633660036661453),(1938,136349105856521),(1939,10367579129515149434912),(1940,10810300992229699100713),(1941,15237573608719084118071),(1942,76473302838228012712444084),(1943,12986944727638283100177),(1944,1315111018065862660),(1945,17614218290707897049534109230584750124),(1947,37782510914157413711216669),(1948,1035947774888738918),(1950,10805313564),(1952,9408924967160140628130),(1954,1008905279020638229),(1955,12617964804669790674951),(1956,1080962874132307989),(1959,1143983581094977621),(1960,9408965503956914069638),(1961,127007888842916),(1962,140204712886381),(1963,138552828133500),(1964,111225344837137533896097839),(1965,56826647007790112698964401252653785094),(1966,99135754514013029111234565),(1967,100066363441206),(1969,14093884496544566591535),(1970,1085491220020060320),(1971,945897415875457571913424764975),(1972,139104395952324),(1973,12101532537847171063878),(1974,136351724003460),(1975,9372026980363782176934),(1976,16643694613),(1977,1261054627659563013),(1978,109957672927265),(1979,56494339993990114379708428226505752596),(1980,990909029164548244),(1981,1085494518957334694),(1982,1117016417277452433),(1983,111527465611576749402406934),(1984,37480611401557445557133340),(1985,1139543211641577678),(1986,76473450484232698465853602),(1987,140204377366732),(1988,129661205255272506666958868),(1990,136347831214165),(1991,136345952165973),(1992,139104865730686),(1993,1842008535035191302),(1994,17114833121),(1995,138555176222774),(1996,8523413693230765883529),(1997,6896712543703496560642099014533140),(1998,124826276857168573564903465),(1999,14093884496541143916583),(2000,1117023562760503398),(2001,9408956502806651158732),(2002,140204712779959),(2004,138555176222760),(2005,9408970012505484394658),(2006,314473646385417427662821318694),(2007,1384500),(2008,132504910110884),(2009,1148554259522642124),(2010,1008928926910283980),(2011,27808430166940115481559057),(2013,2039860),(2014,4612122915425703354421),(2015,69521204585161854402232454),(2016,123709958095064),(2017,136904230830134),(2018,77077839584549018143350918),(2019,631424986754742959875395158166),(2020,17114734799),(2021,1148557008704340130),(2022,1116961432769323061),(2023,3837386685926659776553),(2025,2535563671855448907461402672087084),(2026,136347830951989),(2028,51510140682745134901323681515174199318),(2029,38388006967742993730805780),(2031,1585329197751697425),(2032,108207678867607536974618697),(2034,194065949966356),(2035,8892344072205713907872),(2036,1148557008099590198),(2037,62568921720526574835605640),(2038,1085497266327330992),(2039,140204377383128),(2040,1265558228562272309),(2041,1121519466880598216),(2043,7637857366808617689224),(2044,12138466567739165966416),(2045,1139547060267884750),(2046,1117024113858846924),(2047,1139534964834541732),(2048,1139547059999383758),(2049,1148557008704356559),(2050,71939609626716073085943942),(2052,67103352950414751847989380),(2053,1531274456545263635),(2055,12544348973407935283220),(2057,1387141674135879699),(2058,4685909891720541544477),(2059,140204712648866),(2061,14905446626656480772125),(2062,140204712779966),(2063,314473646385417427662821318697),(2064,128452537793668148296753200),(2065,1387141674538803220),(2066,463918595274367017),(2067,98966181159044),(2070,1139528367697477686),(2071,17114833103),(2072,1080990367829262441),(2073,1085491219751624864),(2074,12618036865012607639574),(2075,127006881947813),(2076,126450683093025),(2077,12987016787980898795549),(2078,12986944719391476154397),(2079,900819986871287831),(2080,945882304302671851153596530734),(2081,7969925795479465033863),(2083,129756533653668),(2084,1062973770028130437),(2085,8276094662233603991441753449431069),(2086,1010191112170163810792387452994),(2087,959381083329708168),(2089,14295834787),(2090,1013431976714698897),(2091,972891882211803271),(2092,1085487370991116421),(2093,1540287703718486023),(2094,15237506058024617959431),(2095,8781690634858846077128),(2096,1062973771169046661),(2098,373829008393240583),(2099,1013431976379195590),(2100,4685981958111478079561),(2101,132506654990534),(2102,8117549295912521187534),(2104,102770058275970783923052564),(2105,1261054628464951318),(2106,4612235510914549719069),(2107,111225344864155832655675433),(2109,8781690634856698331304),(2110,7342659925882862485639),(2111,1499176),(2112,279796514062347898620161081366),(2113,954873081829687305),(2114,9335119974269850337366),(2115,12618144960200965808201),(2116,138546787033109),(2118,123709756711113),(2120,1035942826683719814),(2121,70617752574672206731010799249809571906),(2123,1148549861811667163),(2124,14020088513048997437500),(2125,1824004582758588422),(2127,8302025743299115630788),(2128,12987070831177568526416),(2132,1540298698364862486),(2135,14093884498193834295375),(2136,124826203002631686776643639),(2138,1878069771338743868),(2139,12987070831176427577376),(2140,132506655056079),(2141,569520428339955512702639071392),(2142,940937797626638517488289628182),(2144,132506319429828),(2145,1387177408263913501),(2148,14020088508101261893661),(2151,257520848090832965900962177053),(2153,1080994216388567221),(2155,1085480223628460205),(2156,968391031363133587),(2157,172884213875458018691234231915361341915180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1424890851b61 0x37fc007843503f2 0xb9c191819903b6 0x22bc16582a3199e) (w 0x16dc7dd82870032 0x278c68981730752 0x6406584eb12c6 0x76e1758fbb050e)) (q (w 0x6dc5a98b7b11a5 0x2dfc09d83530efa 0x2e7c0fe819b05da 0x10dc219843b0c7e) (w 0x114468988af0596 0x258c0b989e312d6 0x3eec143801909d6 0xd6c2db8b6115fe))) (q (q (w 0x32c0ed8d99094e 0xa1418386ca8277 0xb2c15180ff001e 0x16dc1d48fbb050e) (w 0xb8c75b864881ff 0x3e6464a42e383f2 0x29ac07f82e315b6 0x25a435284910192)) (q (w 0x36645b084a70276 0x278c17581db143a 0x32c27589631a26 0xb2c15188af0b6e) (w 0xea47dd82870032 0x270c70540cb82e6 0x32c27081730752 0x30b410940ff98a6)))) (q (q (q (w 0x7bc4f68cca8277 0x183c6828e7b080e 0xb2c15182cd0276 0x5cc1d48fbb050e) (w 0x3fc2db80cb09c2 0x192455882128277 0xa8c73d907b0c1e 0x16dc7dd82870596)) (q (w 0x4ec16681f903e6 0x337209dc0cb01fe 0x13945c485d5059a 0x13840b983a90b6e) (w 0x4ec7dd82870196 0x1c8409040cb81fe 0x152c10940ff8efe 0x32c349413b8a86))) (q (q (w 0xabc4e38e6a8197 0x131c3ae8ebd1242 0x91a0b9c2710546 0x5ac5e741db95f6) (w 0x91e232821283f3 0x5f6468817d11a5 0x297c24f83f31eb5 0x11f4080850312ea)) (q (w 0x38c13883c31f7a 0x298c3b589bd138a 0x2db2171cb330ee6 0x2352173c69309da) (w 0xb9c7de82eb859a 0x1a4c6e284ef0596 0xb9e7dd83a90196 0xc8e34984e7110a))))) (q (q (q (q (w 0x298c4268aed0949 0x5fc14987730e0a 0x14ac16582711632 0x13b44a885b701c6) (w 0x139c27789631f76 0xea406586931b8a 0x1a4c27388848787 0x16dc1ad8278886b)) (q (w 0x3ef40bf89751b32 0x3eec2e180e305c6 0x1a4c6e284ef0596 0x10d419183a90196) (w 0x9e634984ed1106 0x4844a981c905c5 0x3f417389db055e 0x36c27684ef0b86))) (q (q (w 0x1dcc390876b138a 0x3714138827913f2 0x3eec1d480cb0d26 0x19e480742e38596) (w 0xb8c4b189510786 0x36c4fc877314c6 0x13b42738dc504f2 0x9c41d4869309de)) (q (w 0x9e606582cb1f76 0x1439482dd14f1 0x52407a80f9003a 0x1ccc092811f14e6) (w 0xbf429987730e42 0x9c415184c713f2 0x57c7dd80db0596 0x12941d8859885c7)))) (q (q (q (w 0x1c8453187f3024a 0xb9e0658279129a 0x9e44a680771f51 0x2da445b43238196) (w 0x1dcc599817f0646 0xb8c4af852d05ce 0x36c06582cb02be 0x32ec3e042e79f76)) (q (w 0x219c2728d33179e 0x1af2191c95312a2 0x129433c835b1a0e 0xc8c1e1c537163a) (w 0x48409280f302b6 0x298c39080db1676 0xb9c05f89f90ee6 0xb2c7dd82710196))) (q (q (w 0x298c06d83c28647 0x3eec13889f90ee6 0x1dc5b643c38596 0x9e419183c3127a) (w 0xb9e06582e7017e 0x1a4c27584e112c5 0xb8c4b7432385ce 0xb9c57c83230196)) (q (w 0xc8e065889085cf 0x3f7a1e1cfe51851 0x16ea21acae10e3a 0x9e47dd82871032) (w 0x2be444144658b6e 0x17dc41082928923 0xd6c6cc8d0502fe 0x9c422885e5039e)))))) (q (q (q (q (q (w 0x344c30c85b70596 0x73e2958fbb01c6 0x119434b85f70dfd 0x16dc165827103be) (w 0x14ac7dd80e31a26 0x1194700888c88cb 0xc8c0e28491039e 0x21da0e7c5b715f2)) (q (w 0x22040e78323859a 0x221a0e7c2e704f2 0x73e17381cf1ae6 0x73e0e782e71109) (w 0xb9e35c8a771a59 0x2e7c7b784331b01 0x36840f9828503de 0x3eec14380cb000e))) (q (q (w 0x12e413c8dfd001e 0xb2c15185b7039e 0x25041718880801f 0x3eec1b9893d1b5e) (w 0x7ce13c82cb039e 0x7cc142c2cd119d 0x14bc52041f384f2 0x1fcc091811f15be)) (q (w 0x66c157877f0e42 0x23644688d13001e 0x131c6908fbd059a 0x3f47dd82710546) (w 0x73c0f9864d0596 0x234407184ce88cb 0x236446a85b71b5e 0x3eec13882a3098e)))) (q (q (q (w 0xb3416581cf01fa 0x4ac37a446588ca 0x614162834d090a 0x1d8471a872b09a2) (w 0x26f415184c70eba 0x3f44e282af033a 0x36bc4ab412b84e2 0x31a4013897508fa)) (q (w 0xb2c0e78fbb04e2 0x23ec858853a804f 0x1bdc37c87e30f7a 0x1aec2fc80d30de2) (w 0x26dc7618ca5030a 0x4ac17a8ead0d36 0x27e46b58101004e 0x27344e288230fee))) (q (q (w 0x1c6438f872314b2 0x1dc2f281230e36 0x131c2e181f308ca 0x73c07e82710546) (w 0x9e7dd864d0596 0x120c422837d0eb1 0x1e5c795836513be 0x34c37b86ed0f7a)) (q (w 0x34b40c286bb0bf2 0x3ab434d89b71d86 0x35ac080812b05ea 0x29644e689c516a6) (w 0x131c38d87190e3e 0x179403b82710546 0x198c1fa836483e7 0x17945a988231b3a))))) (q (q (q (q (w 0x14ea162c24d08aa 0x212476186bb0bf2 0x1a6c17a8165058a 0x14bc2fc89f6858b) (w 0x11444e086010f66 0x1e5c7958483058a 0x1cdc40a87e30f7a 0x102c37886f70dda)) (q (w 0x271472c8101062e 0x1dc13882a3098e 0x34c07e8e6b0bca 0x7ac0f98de701be) (w 0x2ab442241018d36 0x35ba162c9c10a3e 0x206c37b84c10f7a 0x277c29d83830906))) (q (q (w 0xfd635d87970fc2 0x68c627865503ad 0xb141fa86ed0706 0x1e8c76186bb0bf2) (w 0x1a6c08088410e9a 0x9c415184c705ea 0x3f473585e500ee 0x7cc6f380df01a6)) (q (w 0x1bc41c189de8203 0x1e8c0eb8f110f32 0x131c0958ebd0e9a 0xb162f280770546) (w 0x6046b58a831d15 0x27e21fac5e50496 0xb12232c0db0ede 0x379c06f8e6b01a6)))) (q (q (q (w 0x11941fa81f30202 0x40613880fd00ee 0x11440ee858f13ed 0x13420eec027039e) (w 0x255c50e80e302fe 0x7744ba8daf0376 0x179c2f685e90b6e 0x170c0e285e50202)) (q (w 0x9e406582cb0546 0x3eec32681cf0972 0x57c1918101804e 0x13ac58441bb804e) (w 0x9c4166869311aa 0x6ec06582cb1f76 0xbf417341018202 0x3dd44a041bb81b6))) (q (q (w 0x3eec1b9893d1b5e 0x9c0e782790596 0x40413c82850202 0x36c17e8a28804f) (w 0xabc23b877c8203 0x71403b800f0336 0xb2c07e8fbb04e2 0x3d5c13c894d0c9a)) (q (w 0x2fc68981cf0972 0x9c7d480cb004e 0xcb40e6400f8196 0x32c007899b017e) (w 0x237c8448614804f 0x264401381df059a 0x32c7dd80bf129a 0x9e16581cf04f2))))))) (q (q (q (q (q (q (w 0x1d7471a8acb0699 0x37c07e82a3098e 0x3c4328de71116 0x73c7dd802705c6) (w 0x1c643b58d6b0596 0x9c1658fbb04e2 0xc6418b855d1cea 0xb2c01381cf0bb6)) (q (w 0xb8c007888c839b 0x2b2c6a441dd804e 0x3f40378067069a 0x186420a900483e7) (w 0x2c1c6ef862b0336 0x2b24021838310b2 0x1d8c3ae834d0de2 0x12e415184c70b86))) (q (q (w 0x176c18c831701fa 0x157434b884118a2 0x37c0698e750fd6 0xbec10586b8850b) (w 0xa140f981208417 0x1c642ae80fd0b86 0x82c38987450eba 0x1a5c73a88410ed6)) (q (w 0x176c18b831904e2 0x73443282cd11b2 0x73c13c82cb1f76 0x130a0e6c027001e) (w 0x1f4453181211806 0x1f743df86830e46 0x36bc4ab80e308fa 0x3f413885eb12ea)))) (q (q (q (w 0x7ce0e78fbb0596 0x25c1d090371b31 0x2d405986310072 0x420c13484730ce6) (w 0x73c25c827911a2 0x3b32105c0631b5e 0x26e418b831905f6 0x1dfc3b98e59055e)) (q (w 0x19c0ad820b1f12 0x170c6f38121023e 0x3f413882a3098e 0x7cc0e78fbb0596) (w 0x2c4c0138697039a 0x36bc0ef8fbb050e 0x27e46b5812a8417 0x158c3dc412b84e2))) (q (q (w 0x220c23e89af1e8e 0x1c6452c89bd13f2 0x170c6d7820b0e36 0xb2c07e8fbb04e2) (w 0x77c34b81cd03e6 0x1d72105c1cf004e 0x131c6b58d2d1c6a 0x221a134c2710546)) (q (w 0xb3446a807708ca 0x3f47dd82710416 0x9c0ef81cd0596 0x36bc4ad420b839e) (w 0x73c1658fbb10f2 0x25e4013869703e6 0xb3446d4027801e 0x734007820b004e))))) (q (q (q (q (w 0x9e007886503be 0x12e413c8ae903b9 0x2ba20e6c1cf004e 0x73c01384b904f2) (w 0x25e46d78dc8804f 0x32c13881cd004e 0x3c16581cf0972 0x2c5c440400f9f76)) (q (w 0x123c08384d4804f 0xf442458dbc8197 0x41e1b5908d1a32 0x14ac23e81151fb5) (w 0x109c46941158d2e 0x399a0e6c5550aea 0x19145668f1f0226 0x10f466c823704c2))) (q (q (w 0x44e00380090136 0x1a942a189d90961 0x12342bf8ef8839f 0x43041ff867483bb) (w 0x31e43c98ca10c0e 0xcb410686850d56 0x225c51285871f92 0x1dcc38888e683bf)) (q (w 0x28647c481a906c2 0x38c17a82fb14da 0x35d40be847d01ae 0x9c446c88cb11a2) (w 0x5f6469838101fa 0xc5448c87a711bd 0x26cc4e487210aaa 0xb2404f80db1a72)))) (q (q (q (w 0x236446a887702be 0x3c46b83810da2 0x234c07e864d03ea 0x235c6d7817c83e7) (w 0x7cc32681f5001e 0x77e0ef8ddd1f76 0x28420f9c2e50be9 0x2de41c080fd02be)) (q (w 0xb0c57c88131192 0x19340fa800f11ae 0x82e299849303be 0x82c4688b171f75) (w 0x552105c87711aa 0x226411f8241068a 0x36cc325850b0a1e 0x19b4200842d0f26))) (q (q (w 0xa6c301827f0cea 0xea4007889711be 0x82c0ef864d03ea 0x82e2a3829a83bf) (w 0x235c2498d7302f9 0x77c32681f5001e 0xb2404f82c31192 0x3f9c8198792846f)) (q (w 0x2344275816b0a3a 0x2cea0efc1df046e 0x21dc46f885d16a2 0x16bc724854708c6) (w 0x73447042378b56 0x9c427582370af6 0xb24464809f02fa 0x3c46b84b90586)))))) (q (q (q (q (q (w 0x5f60b581df11b6 0x139400790bb11e1 0x11ec65d81da839b 0x1364269879301e6) (w 0x27c27280e3174a 0x361c84841db8592 0x73446881db1922 0x15d40fc85ab0a36)) (q (w 0x5f446984e50b16 0x5f60b5800f0752 0x73623e80dd1f6d 0x5f60be8abd119d) (w 0x383c276811511a1 0x45600788d7119e 0x1a820edc6fb1d91 0x3024180838501c6))) (q (q (w 0x3f7c127815f03d6 0x1fcc35d8e3f1852 0x28ac4e688071046 0x214c42a885710b2) (w 0x33942fd86970c36 0x14ac0ed855f0bbe 0x36b46ee41eb88a2 0x1da43c481eb13ba)) (q (w 0x76c2af85591932 0x14ac67285fb0bf2 0x114446984e111a2 0x232c08a90690bbe) (w 0x235400788d711b2 0x4560ef88db02fa 0xc0c61a815f19f9 0x1b6416987890ec2)))) (q (q (q (w 0x1f2461a902083d7 0xd7442884a503da 0x38c22881eb0f06 0x21da0f5c6d905a6) (w 0x236446581eb05f2 0x2e642ac8eaf0bbe 0x235c30d817d11aa 0x7ae0ef88db001e)) (q (w 0x21dc0af8b0f15bd 0x236c0be88d503d6 0x234408a8fbb03be 0x235483488d309c2) (w 0x236c00788d702fa 0x57c0f641eb83be 0x172c2cc82071c3e 0x208c3f682930522))) (q (q (w 0x1f24515870514ce 0x38c24f87cd0f86 0x19e434f82c9013e 0x23640f5867b0cee) (w 0x11442ef81150c36 0x41a446984e111a2 0x3c46b817d11aa 0x23445a581df11b6)) (q (w 0x235483488d309c2 0x236c00788d702fa 0x321c2cc41eb83be 0x7ac42c87f31696) (w 0x114446984e111a2 0x235400788d720d2 0x7ae0ef88db02fa 0x383c276804711a1))))) (q (q (q (q (w 0x45446f81eb119e 0x4ec7aa8b42822b 0x1b8c80e85550c32 0x21dc80b815f0dca) (w 0x45447088970d46 0x233c228800f2062 0x236c0be88d509da 0x17e41d941eb83be)) (q (w 0x198c30f824e83db 0x1d9c3cb81ed0cb2 0x43246f988c70dda 0x27344de8a991046) (w 0x1fc4039806f00ce 0x373c3f687eb0fde 0x1144299815f0b32 0x7ac46f88770702))) (q (q (w 0x1384467903111a6 0x235c46588d109da 0x23540ef88db001e 0x2c5c43b406782fa) (w 0x11c46f82c9013e 0x305447041eb80ce 0x7b60f588d3022a 0x1c1437b87430311)) (q (w 0xf0c3fb8ce101ea 0x38c2288c291cfa 0x247211bc52b04e2 0xd2442e8a250d56) (w 0xbc411b815b02c6 0x7b446f8171065a 0xb0c16488c9013e 0x19c0f588d31c1e)))) (q (q (q (w 0x225c465811511c2 0x77c46d800f11ae 0x3092033c17d11aa 0x19c34941158fe6) (w 0x5f64fe88a880cf 0x33fa0efc6791981 0x7ae2ae80fd02be 0x27a0f6c37716f9)) (q (w 0x16246ca42379952 0x1bc06f8120847f 0x19e03388dc849f 0x9864d68dad0db5) (w 0x17ba13cc0e31f35 0x161c63c42858d36 0xb2628f8a30858b 0x3dc729801d0de1))) (q (q (w 0x4944c98a7301f6 0x1c6c3f68733023e 0x14cc06d86fd03f6 0x113c2fc8ad68597) (w 0x9f613e809e85c7 0x84a172c3390419 0x11341dd42e79ada 0xa740f24301950e)) (q (w 0x1f344268b1a8607 0xc8c39a814a8647 0xc2c04f43398a6e 0xa86150809e8617) (w 0x27a077c28701dd 0x3b404f40eb81d6 0xa7614e809e81db 0x27a14cc299013d)))))))) (q (q (q (q (q (q (q (w 0x63c04f427b84f6 0x64e0c9809e831f 0xb3a0cbc197013d 0xa1c0cc42cf850e) (w 0xa7e14f809e8333 0x27a064c2870191 0xa1c18943098612 0xdce534809e8627)) (q (w 0x27a188c311013d 0x28f404f43b393ea 0xf0e1438db68777 0x27a1fac2871a7d) (w 0x1f9c04f4477995a 0x12361438f44890b 0x27a247c2871e91 0xa1c00c436f86de))) (q (q (w 0x1246664809e8033 0x3cb2253cbc1013d 0xa1c10b44a9850e 0x133e1438da2842f) (w 0x409a268d061013d 0x434c04f44ef850e 0x72e14381ca89e3 0x36121e7c3cf013d)) (q (w 0x335404f4503850e 0x1446668809e8a1f 0x38f228fccef013d 0xa1c3754529850e) (w 0x16266bc809e8a77 0x27a2cfc2871511 0x2ca404f45a39d7e 0xa1e1438ea88bb7)))) (q (q (q (w 0x27a2f6cd01013d 0x3c4aa409f8606 0x9c46ac430392ba 0x17d607c8eee8bdf) (w 0x2c410c827d0541 0x38a419f8a0305d2 0x34c2174ce4f0136 0x200c1dc433f8b6e)) (q (w 0x60414b460183ae 0xd2c33c8a868c3f 0x18ae24f84a50902 0x234a322c0730469) (w 0x21a4427824d059a 0x10fc23585df0c36 0x16c449f855512e2 0x15145e385ab1436))) (q (q (w 0x19ee275800f12ca 0x1a0e7dd89b91645 0xa5c0bf86c50b81 0xb6461d46bd85e2) (w 0x2b140eb884518ae 0x27143a98b530292 0x1c6c38c871f0e5e 0x24fc2f18077024a)) (q (w 0x57c35e835b06d6 0x8944a8854712c6 0x259c1788c071372 0x3c4b281a5115e) (w 0x1b0c4428f1d0a36 0xb344698fbb1646 0x17462e888988d7b 0x1b6e0af8b571089))))) (q (q (q (q (w 0x21a42bc8e2f0225 0x1c0ad815d074a 0x15044a883791146 0x1b6c4b18e8f0a8e) (w 0x178c03b85d112d6 0x3c4b288af0752 0xd6c28d82cd11a6 0x89456c41139022)) (q (w 0x3d46248cd312e2 0x2b1415785f5062a 0x12943e687810e46 0x694138891f12ce) (w 0xe960c2800f12ca 0x9c415788751d45 0x1b6e33e85ca8ba3 0x1a0c59982f30749))) (q (q (w 0x24fc5ac836b12a2 0x146c457835b0226 0x2c8c36188851e3a 0x1af416688d31f76) (w 0x186c56185ca8227 0x5fc781896b0bc2 0xb344698b23034a 0x1df4404800f12ca)) (q (w 0x3eec59182710526 0x2f6475b86e4874b 0x25c43519017203a 0x29145914683915e) (w 0x1bae16688d31f76 0x259c17983a50ba1 0x3c4b281a5123e 0x3eec59186831e3a)))) (q (q (q (w 0xe9637582cd11a6 0x1b0c35e81130522 0x2c8c7dd8271110a 0xb5616a85d08227) (w 0x3eea35ec6db093d 0x21144b146db8d86 0x392c6d780770dd7 0x172c33e84a112a2)) (q (w 0x25ac34985e10c36 0x234c00789650786 0x2d4c3bc8a2b06b6 0x254237dc77d1012) (w 0x1bec34146ff894a 0x3eec36d8113034a 0x259416688d31646 0x3a9c3bc8a59001e))) (q (q (w 0x9c436d877914b2 0x84a37dcb231f76 0x1a8c19d820d0812 0x174219dc97113da) (w 0x74c0ea824b00da 0xa5c3b887530e57 0x301c19d83171892 0x247c457896705e2)) (q (w 0x3e407a8ac5062a 0x17840d286fb055e 0x9c436d83c312d6 0x3c4b28b231f76) (w 0x392a19dc2cd11a6 0x172c63e867d101e 0x1dac3b88a670ea6 0x141a397c1a5052e)))))) (q (q (q (q (q (w 0x1cbc17c82d500da 0xc5c6248693110a 0x178419d86830c36 0x247c4b383c312d6) (w 0x3d4562835b0db6 0x9c437d82af01f2 0xb3446981a51f76 0xb56591800f12ca)) (q (w 0x31f449f836b0dfd 0x1dc43b9875314c6 0x2c8c1ad86db0226 0x3c4b282cd11a6) (w 0x3122089c2d50a36 0x40744b4433b862e 0x44c19d8971041a 0x3d407c82d5080e))) (q (q (w 0x1bec56282af062a 0x3eec138891f12ce 0xb344698b23034a 0x1702089c00f12ca) (w 0x4d400481cb0c1e 0x301c1838241029e 0x8344b48be7068a 0xcb4079901d16ca)) (q (w 0x3eec13888af055e 0xb344698b23034a 0x25c4089800f12ca 0x1a0c3618ea6829f) (w 0x9c40a7877914b2 0xe920a7cb231f76 0x1b0c14881cb85e2 0x9c43bc8a59110a)))) (q (q (q (w 0xb560898b231f76 0x221436181cb052d 0x2b1418b8c490226 0x247c4b380f5029e) (w 0x9c416a82af01f2 0xb3446981a51f76 0x44e591800f12ca 0x31f443285e10e55)) (q (w 0x312408987710ea6 0xabc18b80f501f2 0x259c0a782d5158a 0x6947dd8271123e) (w 0x259416688d31646 0x14ac14a4113801e 0x2a2c237895112c6 0x334c169831712e2))) (q (q (w 0x92408b806d10d2 0x74c0ea8eed0496 0x31f449f88650bc2 0x44c4b7891f12ce) (w 0x3d456287710ea6 0x9c43b589c5055e 0xb3446981a51f76 0x53e591800f12ca)) (q (w 0x392c4b1852b0c55 0x45c49f8693157a 0x14ac25241cb80ee 0x2af4725896301c6) (w 0x74e49f834b0d26 0x1aec29b852b02c9 0x19ec37542d5824a 0xe961f4895106ca))))) (q (q (q (q (w 0xb6c1d280e305a9 0x1ce43908b5305a6 0x74c49086ed0f2e 0x59c11f896907d2) (w 0x72c0eb824d10d2 0x1dc43a98705109a 0xc5410680f30bc2 0x247c562833b12e2)) (q (w 0x3e40a7818512ce 0x1dac4e282af01ea 0xb3446981a504e2 0x298c591800f12ca) (w 0x3eec089896f0ee6 0x17840e581d71e22 0x1dc43a9811312de 0x1c14426877314c6))) (q (q (w 0x3e40a781851242 0x25940d28271055e 0x234c3b589c5001e 0x247c7dd8b23059a) (w 0xffc2e041cb92ce 0x75c30282450cea 0x35842f1807712d2 0x8340e5896b10ca)) (q (w 0x53c0bf833b12e2 0xabc18a80f501f2 0x1dc44e28753158a 0x9c448f89670ed6) (w 0x234c59181a51f76 0xd1c0078965059a 0x3eec138811312de 0x3fc15741139646)))) (q (q (q (w 0x53e06f8e8081ff 0x60456283170ba1 0x1d4c63e81cb830a 0x74e3b58771138a) (w 0x259211fc69714f1 0x28a216ac303008e 0x23dc53f42db81b6 0x91e22d82468677)) (q (w 0xd1e26e848720d9 0x16dc1e3839b0a21 0x1a2c53f43a5879e 0xf4402a84850a22) (w 0x411a02ac3cf078e 0x10425983c38f2a 0xf3c499819701da 0x87610e83048083))) (q (q (w 0x3b6222dc32d1341 0x31544a5446f8aba 0x17ec7438f308967 0x25b46f1894a8a0f) (w 0x29f42c389a08ba3 0x9c44fc8705109a 0x144686462b92da 0x11dc49983990792)) (q (w 0x10044cf862b01d6 0x25b44a584df06ce 0x11de4b68c1d095a 0x20ca256c88f0ba2) (w 0x22c42e8c50b0802 0x18ae26f83cd0722 0x14fc00b90d90d5d 0x2c0a33dc8b10a8a))))))) (q (q (q (q (q (q (w 0xdac53f83c91c46 0x91c6328571090e 0x14fc27188bb0426 0x24e433d88b10a8a) (w 0x14fe4588d731bb6 0x26f46178a5d0989 0x15f437044c593e2 0x39dc150467b8d52)) (q (w 0x2d6478184070d12 0x1a0e1868a4917b2 0x312a06bc04701ad 0xbf45e2468991f2) (w 0x296451590708d5f 0x1b6e0c08f048d87 0x298c4268ced093d 0x1702375c7730e0a))) (q (q (w 0x41641e846fb831e 0x1cae089896c8dff 0x1df415f88091dad 0x244a397c1a51cd2) (w 0x20b23a2c87b05fa 0x6040c2867f126a 0x3d623b3c2970522 0x14cc37e47718492)) (q (w 0x14844f3478585fa 0x1e4e22b8f2e8f13 0x154477f86031b61 0x21bc2ae8aee8f73) (w 0x2a2c4d0899f111e 0x1f0623886650dc2 0x1f063e081e31a49 0x1cac3e081f512f5)))) (q (q (q (w 0x1364236864d0752 0x29fc017808709de 0x122428585430a1a 0x11b4238845d0f72) (w 0xdac1e683c70802 0xd9c61087b883eb 0x21a3e0c93906d6 0x167c0b68a7f005e)) (q (w 0xdac6748bd70b5e 0x6622cfc83108da 0x43c48841e183c2 0x223c4d086970376) (w 0x199457c867b133e 0xf442e08c3d0bee 0xdac017803b0dfe 0x13bc26a467b9bc6))) (q (q (w 0x19ee2438de30cf6 0x144e7d8817f0a25 0x124c2898587163d 0x1f0428585511f62) (w 0x267c447897b0a7e 0x14fc3e0867b0d26 0xf6c2f983a68a27 0xe9c2cf8c8c8cf7)) (q (w 0x167e28981f5074f 0x143453f81771a55 0xe4c6ed87b90912 0x144c0fa867b0b3e) (w 0x38ec0f0866e82ef 0x322c01d84331f7e 0x2f8c30190010032 0x7d41b581771842))))) (q (q (q (q (w 0xe9a0bbc51312da 0xdac0bb8f531e2e 0x5de545851303ea 0x1f460288310aa1) (w 0x29fc5f182870d16 0x5dc003853b0a52 0x1714077417786d6 0x12bc25b868b0916)) (q (w 0x274a0bbc36b02ee 0x2fe41fa835708ba 0x7861b590530916 0x7d6009845d1155) (w 0xf1c257846d0f71 0xd541ee83e106ae 0xdac0bb83cf20a6 0x7d42339056850f))) (q (q (w 0xdbc34583b283eb 0xdac0fa828686ab 0x17020fac17706aa 0xdac0bb8a7f053a) (w 0x2742143c1f50912 0x25ec4d086970aba 0x1994370872b133e 0x308484682870bee)) (q (w 0x415c21f850d0a36 0x414c1aa83e51aee 0x5dc257850b079e 0x5de0fa848906d6) (w 0x57c2cc871d13b5 0x1cac447897b1222 0x5de349817683eb 0x1ee2143c55d194d)))) (q (q (q (w 0x12245fc43558a86 0x3f465243a78916 0xf1e13380b88767 0xaea1eec55518f1) (w 0x14e1e5805300a2 0x170202ec05d20f9 0xd521f0c6070326 0xb846a8866b086e)) (q (w 0x13a41b58603198a 0x12240f042e182ee 0xd562858c7883c3 0x414c197805d00a5) (w 0x2a14346836b07c2 0xf848298a0280a7 0xf74739405d86d6 0x3b1c1a887191342))) (q (q (w 0x16411080ae86a3 0x21bc135807b0796 0x3ebc46e81a506a2 0x25b4274897b20a6) (w 0xdac2e083e109be 0x24440038f53130a 0x14e029817709da 0x19cc4d0861903d5)) (q (w 0x154419e850b181e 0xc147198259111e 0x1664bd85db01d6 0xd441208cd910dd) (w 0xd141a181a50ce6 0x3ebc15088dd060a 0x244402c893301da 0x414c0298237057a)))))) (q (q (q (q (q (w 0x1ac41f084e912f6 0x3d4c4c28fb106d6 0x5dc27684df12da 0x14e542868b0d1a) (w 0x3ebc3918ec711b9 0x26842ae85970fee 0x25b4488805d0dc6 0x199421f868509be)) (q (w 0x25ec43781630b82 0x14c23884e909da 0xaf40bb836b150a 0x166299888e80a7) (w 0x15542ae8c791341 0x137c4b6836b07c2 0x5dc27684e912f6 0x1c8c765405da0a6))) (q (q (w 0x165450887f706f6 0x25b407e815f0a66 0x66c0d28fa0815f 0x174057888e83d7) (w 0x137c1b582bd1222 0x5dc27684e912f6 0x1fdc0b18b1480bb 0x11c443789ab0e46)) (q (w 0x14c0c788dd00ba 0x25b415e891101fa 0x13a4276897b09be 0x13b44bd805902ee) (w 0x1b32029c17709d2 0xc2202ec873053e 0x400422e8bd90f0e 0x16e4342868b00ba)))) (q (q (q (w 0x14c4cf86031e2e 0x5dc276836b20a6 0x1c144148bd880a7 0x26842ae85950fee) (w 0x1a14170815f01b6 0x16e40bf845d111e 0xdac3018f172002 0x13b44b684e912f6)) (q (w 0x146c029817709be 0x1b8c2858fa280bb 0x223a057c32118f2 0x8de34b855d20ea) (w 0x181c05782599342 0x3ec454285c10d0a 0x13a44bd836b20a6 0x1744cf84df12da))) (q (q (w 0x2be029817709da 0x223c18a81011221 0x1a142e886e51e3e 0x83c2dc867510c6) (w 0x2bc12c836b0c0e 0x25b4029805d133e 0x13b4274897b09be 0x3c94532410182ee)) (q (w 0xf1c05c88dd04d6 0x15440af82fd01b6 0xd544cf897b111e 0x25ec82982590202) (w 0x14c26f896d09d2 0x5dc276805d133e 0x223a02ec0af02fe 0xe9a057c7052186))))) (q (q (q (q (w 0xdac4398e33180a 0x1c841df410180ba 0x83e06782970ee6 0x1c8472c874b023d) (w 0xbc43b58773138a 0x3f4138820f0526 0x21cc06782c11222 0x13a44bd80b903c2)) (q (w 0x1740bf84df12da 0x644029817709da 0x381473441e184ce 0xc54192891104e2) (w 0xecc15d8910841f 0x13bc0af82fd0382 0x1a34107888f0a76 0x181c06789850b72))) (q (q (w 0x66443981ef11e6 0x25b4274897b07ea 0x3da44cf817f09be 0x2374029836b00ba) (w 0x7860bb84ed03c2 0xf2c6748c7904b1 0x38cc080845d09fe 0x1c01d81950062)) (q (w 0x414c7b4899f03c2 0x25b4274897b06d6 0x14c0bb84df09da 0x20d44bd403b80ba) (w 0x4060bb84e909da 0x1b8c78a863705ad 0xecc4d089110642 0x223c29982fd1926)))) (q (q (q (w 0x26820f0c0cf0182 0xbc64983cb1ea2 0x14ec077853305fa 0x25b40f0896d111e) (w 0x7be19086e283c3 0x21bc03882871342 0x78421f84710cca 0x13a44bd90530202)) (q (w 0x267c7a984df12da 0x181c34686851e2e 0x2a1471980cf0b82 0x14c02e836b0076) (w 0xb040bb84ed11ba 0x24447ea83b280e3 0x137c4b6805300e2 0x5dc2768f17133e))) (q (q (w 0xec5428e33019e 0xee080805d06d6 0x2444122837b176d 0x237415e8db50792) (w 0x3ebc04b807b130a 0x414c0778933074a 0x2634498899906d6 0x14fc4b6908d048e)) (q (w 0xec2748fef1342 0x12dc345848b0b8a 0x25ec274836b095e 0x5744378bbb133e) (w 0x140c1e14053911e 0x339c056826514fe 0x1c0408cd90082 0x13a45dd815b06d6))))))))) (q (q (q (q (q (q (q (q (w 0x26c01d908d048e 0x21bc4bd80531bb6 0x365a003c88f02ba 0x24c03d87f91656) (w 0x376c720809b000e 0x57443780530a8a 0x13a48468247111e 0x1e0ad803b12f6)) (q (w 0x14e4de89f11475 0x54a003c835000d 0x1762aa855d08b6 0x317c14b82492035) (w 0x148437c8783030a 0x1654825905b088e 0x21c0b3805d194e 0x263449881c50bc2))) (q (q (w 0x40ec38c89bd14b2 0x644c287230fee 0x49438d8785133e 0x56202ec0db00c6) (w 0x268457e90171b9a 0x115c6c582870aaa 0x2dc061805d19ae 0xbc29d80ef09de)) (q (w 0x6439187f720a6 0x49438d8785133e 0x223c06d8063000e 0x342202ec03b1332) (w 0x20c7ef87f90a36 0x26640338cd700fa 0x3a344d040718076 0x146c2ca85550aba)))) (q (q (q (w 0x1c829848b10e6 0x156c38b866280f7 0x3f7c6c5824d0a42 0x24ec437407d88ae) (w 0x3c742f0807b00fa 0x2964498805d00e2 0x1fdc81d871f1046 0x267c00c89850e46)) (q (w 0x1c092871b0f0a 0x266444780db00c6 0x5147ef405d8076 0x26420740718152) (w 0x59c182821d04ae 0x3bc432b81d080f7 0x5fc48890650346 0x166403d85db057a))) (q (q (w 0x21c43983c50a36 0x414c004848b079e 0xec4cc806306d6 0x26f402181c500ba) (w 0x2efc38f87530e32 0x9340384009800e 0x1fe4040886f08ae 0x2efc38f870f0012)) (q (w 0x124c81d80e90086 0x18c003898d1262 0x33c02e803b1332 0x2644780d901a2) (w 0xdca038cdf51341 0x1c8c091807d81fa 0x18c00380090fee 0x92c3b1400980ba))))) (q (q (q (q (w 0x32741ec822904ee 0x6946f68211055e 0xf3a040c0fd0bc2 0x2f7c4998cb10782) (w 0x2044c285b706de 0xdac48880fd1426 0x71402e898d1262 0x1fdc81d8719138a)) (q (w 0x18c00481250e46 0xec4cc8007111e 0x19a004c05d057a 0x17400480819f5e) (w 0x30f426b8e128013 0x22c401d8d25081a 0x135202ec4df090e 0x137c24383a908ee))) (q (q (w 0x78c02e408392da 0xbc46e8d690182 0x176004896d1bc6 0x7544d0819b1e29) (w 0x1d3c429817f1d92 0x267c20687850b82 0x155428590011066 0x24442f08ba709ae)) (q (w 0x31451a8083130a 0x26641b583cf0182 0x22c444780630076 0xbc06784df090e) (w 0x174004896d1bc6 0x388c256891080bb 0xbc02e87f918da 0x378c458848709be)))) (q (q (q (w 0xec1d4800912da 0x69462d811a8013 0x3bc02a405d81fa 0x13a41b59053005e) (w 0x25ec01d908d048e 0x33ac19d40838012 0x13a41b580831ae2 0x20e004897b0076)) (q (w 0x18c0038dd103f5 0xbf4257851b01b6 0x223c2458d41133e 0x13a41b58083079e) (w 0x1be2004c00912f6 0x34407440839c36 0x1fac4ed892f2076 0x1b402e40878e32))) (q (q (w 0x1c4c3778c1f0496 0x3b7c18e878b0f22 0xabc655867f04ee 0x21c4e28a670562) (w 0x44407381a50bc2 0x16dc5de405d8bc2 0xe540204087930a 0x91c1e485471bb6)) (q (w 0x241b5803b211a 0x17c499404189d2 0x176c04f80ed0956 0x185c6d482150542) (w 0x410c499405f881a 0xa842ed80ed0956 0x17c04fc6c52002 0x63c37d8a850d1a)))))) (q (q (q (q (q (w 0x17e004803b06d6 0xe6421f82bd03e9 0x12ac49983cd00aa 0xa842ed80cf01da) (w 0xdac829809f1b52 0x10428d80090076 0x3b1c1b94055881a 0x166443787f70e46)) (q (w 0x146c003843f08be 0x1044bd805f11ba 0x2a67e78372813f 0xdec1c989850bc2) (w 0x40044b6809f0796 0x64c14e86171bc6 0xec4cc836b00aa 0x103402f88dd0012))) (q (q (w 0x1a3414c8a8480ab 0x2a61bd80a8813f 0x21ba056c9990bc2 0x10fc22f85990ea2) (w 0x146c80080ad0796 0x2b64cc897b0bc2 0x117c2e88cb700e1 0x1d5c4f88eed10de)) (q (w 0x10fc2cc87f70fd6 0x25ec4c285e10a36 0xf2a038c99f1332 0x25b405680710152) (w 0xa744c28de30bc2 0x170434285b702fe 0xdac04f80550b72 0x24003803b1332)))) (q (q (q (w 0x10602f88dd0082 0x1562ae861b1b71 0x24c448880fd00b9 0x3ebc02ec8dd131a) (w 0x223c7a98985057a 0x25b40038493053a 0xec4cc80411162 0x124c15e805c80bf)) (q (w 0x104458896d000e 0x223c01d8999130a 0x174c21683a680bb 0x14441cd8e630796) (w 0x122c01d836b20a6 0x1740c78a8480e3 0x17c4398e3300e2 0x176020800906d6))) (q (q (w 0x1744bd84e9020d 0x10600490530082 0xf4202ec1a11901 0x25ec274908d048e) (w 0x17e004803b06d6 0x1c61e48cdb11d5 0xf44315909711d5 0xec1b584df072e)) (q (w 0x27e02f858d0012 0x1c2054c2e30595 0x2a44b684df013e 0x24c401d899906d6) (w 0x1040048007131a 0x146c4cf805f0b1a 0x2efc7c94071911e 0x3f54038409f9186))))) (q (q (q (q (w 0x3aaa038c041133e 0x154764896d0aaa 0x27c46968911010e 0x29f442688410e0a) (w 0x268444780db05fa 0x26641b5851b00e2 0x17c02080070076 0xbf40544055933e)) (q (w 0x26644c68931111e 0x27c47d4071933e 0x1c02c8070810f 0x25b4020899f0076) (w 0x15602f80551162 0x12fa038c059133d 0xe1c4de8a67171a 0x412a054c55b0c3a))) (q (q (w 0x9243fb80ad8ec6 0x317c39182f905e6 0x1b40c2892f14ca 0x263449888dd0bc2) (w 0x281c4d040e781be 0x19e41488b9905e2 0x413c1bd84bf0d02 0x16542cb851b087e)) (q (w 0x29644de89f10fee 0x1c38d87190e46 0xec4cc805f0012 0x1540208019130a) (w 0x34e4160891081d3 0x223c07380df01d2 0x17c02a8019130a 0xec4cc80070082)))) (q (q (q (w 0x15742aa8f9081cf 0x39e02a805f01ce 0x40041c884ef186d 0x25b46f188b109be) (w 0x241b5801b01ce 0xf32073c0550082 0x22c426f90010722 0x3a602a800906d6)) (q (w 0x28442ae8afd1341 0x413a080c37b0866 0x146c80081010012 0x17c02a80e912da) (w 0x10fc4594009800e 0x146c44780db0012 0x26020805f000e 0x1574080cbb12095))) (q (q (w 0x34e44888c3f1342 0x1c4c6893101b6 0x25b407380550082 0xec4cc805f01d2) (w 0x41e44787eb0e32 0x197c29883fb028d 0x269c39a88230f66 0xb743fb87f11872)) (q (w 0x412c82089290cf2 0x157430d8e271732 0x1e443948c3f1342 0x1bdc00286f11222) (w 0x3ec07b80fd1d82 0x14a08dc98d1262 0x24420a2c55d0c36 0x281c61f82f11a16))))))) (q (q (q (q (q (q (w 0x46c00481451342 0x39c003888f01b6 0x261401d899900be 0x25b402a80410032) (w 0x41c4f889bd01d2 0x4ec25489ec8013 0x3b92083cfa50b02 0xc6c4888edf0bc2)) (q (w 0x14c33b869f01fa 0x268430d8b990dba 0x299c2aa899912da 0x41c488405393e2) (w 0x412c3fb87231a72 0x1bc43c68053111e 0x26f482d8e1b0df2 0x39c003898d1262))) (q (q (w 0x261401d899900be 0x25b402a80410032 0x14e004855501d2 0x24c444780db0201) (w 0x1c640738041131a 0xec4cc80530fd6 0x242aa80e912da 0x339a003c00700be)) (q (w 0x4152004c09b005e 0x1144850405388e6 0xd6c0bf8b4480bf 0x39e07185b90b76) (w 0x13945d28d870745 0x40670f8ed681d3 0x134c2d38d911921 0x89c76b41078d0e)))) (q (q (q (w 0xf8c074411b986a 0xfac7cd40e9801e 0x10541094159894a 0x146c2a485410d42) (w 0x64c60886c882ef 0xc343e98a030c22 0x138c0a6843083c3 0x7d6271842f03f2)) (q (w 0x7d60fa8abd17c9 0x13a42a3830d152d 0x423426741fb83ea 0xdb4077420f89d2) (w 0x83c2458dbd1a46 0x414c68c908d1a1e 0x7d42a384e903f6 0x151c0b58e0883eb))) (q (q (w 0x21bc76e890683f7 0x266421f8f7d0bbe 0xe047208f650b5a 0x223c07e8019130a) (w 0xf6c0fa894b12da 0x13ac26e854707c6 0x3b4a107c16b03f6 0x34444b642118af2)) (q (w 0x107c10742279296 0x173a0fdc1fb09d6 0x409449e420f990a 0x44c166804700ce) (w 0x91e0fd81f517ca 0x11ec07984c9093d 0x10a428d8ef309b2 0x15c40b5858b0b56))))) (q (q (q (q (w 0x2cca143c0e309ca 0x1a543ee42998396 0xbc424a86cb0b8e 0x1a840bb83b91a36) (w 0x29645158b531372 0x9c438d871f0e46 0x11540d585df01c6 0x5dc11a888e82ef)) (q (w 0x252c20a886f1dba 0x7d40fd895d131a 0x8842e041779332 0x36d466c803903c6) (w 0x118c04d82650162 0x163450581770073 0xa8c16781fb03ea 0xfcc2928dac82ef))) (q (q (w 0x1a841558d1b040e 0x27145a989b91666 0x1c6438f8a591456 0x5743228e7d0e36) (w 0x38c13882a3098e 0x26640bb888f0bbe 0x21bc4c6894b082a 0x25742c68a0b0072)) (q (w 0x7d40fd82a3059e 0x180c12a86608073 0x31144d0803908c2 0xa8c6b988bf059e) (w 0xa1c0334039848e 0x3c4b28943059a 0xb3a0bbc04703ea 0x2c046f241ab8546)))) (q (q (q (w 0x17542ec8a030c7e 0x282c0d589bb166a 0x22fc4c285b7073a 0xe4181817717ca) (w 0xe60fd858d0546 0x252a0bbc2cd2061 0x7d4023893f1ae6 0xb3410590308357)) (q (w 0x24f20f1c94b001e 0x6ae0fa81e30356 0xd1431684cd0b59 0x3f2c36785b9047a) (w 0x22ec2a48a810c1e 0x32456841e38b6e 0x53426740c99b36 0x3c79c41fb89ba))) (q (q (w 0x22e41bc42079066 0x9fc7b486a5113a 0x180c45f8ffb0d8e 0x7d401c81fb1ae6) (w 0x3240f188328417 0x26642ef89850b6e 0x82c01c81ab0546 0x5de00781768193)) (q (w 0x3260fa820b0192 0x26120bbc1f502ed 0x26644b685df0032 0x5de06481ab02ee) (w 0x78e5f28ffb1f05 0x178c2a48541040d 0xb34110c0670536 0x6ac064817703c6)))))) (q (q (q (q (q (w 0x409418140c98072 0x85a0bbc047127a 0x1a1434386a51616 0x5dc3018a4913c2) (w 0x1cac03380471bd6 0x2f920bbc03903ea 0x37ac0bb82cd1f06 0x5de3958039008e)) (q (w 0xbc44478ff10c89 0x5de10581768357 0x3b720f1c60f1a3d 0x1c642d681211efa) (w 0xe042138b8f0aaa 0x266420f89850c36 0x82e00c85471296 0x82c10bc4eb099d))) (q (q (w 0xe40fa80fd068a 0x78c1ef81770192 0x26843078d5a83c7 0xe41ef821703c6) (w 0x3dfc32c41e38e56 0x16b4373843f0c32 0x11e42d6420b9f66 0x90c21385550132)) (q (w 0xcf410586431342 0x66c07e8999068a 0x26144a58381144e 0x2614812806704ba) (w 0x6406481f51296 0xc1c36385f70e56 0x84c35286cb180e 0x22ec2a3803903c6)))) (q (q (q (w 0xd1428e40c982ee 0x1a9436580c909d6 0x5dc01c81e30426 0x32601c81fb0a8e) (w 0x282a0f1c54916ed 0x16340f1821301d2 0x3a60bb803903ea 0x139444f81f90425)) (q (w 0x1fc0cd81e483c7 0x3cc61982af0322 0xb3c3b58157138a 0x301c50189b90132) (w 0xa8c3658e3105e2 0x2474352895d04e2 0x3fec2d681f508f2 0x15d406480e903c6))) (q (q (w 0xe41098d9b0266 0x1b3a099c1771176 0x11ac201886f0356 0x3fec4ae85ad0266) (w 0x3a42ba81e31296 0x3240bb803903ea 0x19c1668be48073 0x254449e8303204a)) (q (w 0x326064803903ea 0x32401c80470e55 0xe47dd8be48073 0xe47dd895c808f) (w 0x3a62168e148193 0x4ce01c830d1b19 0x15e40d5c60f0425 0x280c1a48901018e))))) (q (q (q (q (w 0xc3468f88bb0266 0x3ebc2a383bb0d4a 0xc34524803902d6 0x31e06485470072) (w 0x1a1c2b88ba3020d 0xe418682e68193 0xf9c2ba9008820f 0x1824750800d002e)) (q (w 0x1b3c34380c9020e 0xe418681f50776 0x2f447fd40c9829a 0x32401c8fbb02d6) (w 0x69460c8984820f 0x5741268c9d0336 0x3cc447899910de 0x19c6ec84d91756))) (q (q (w 0x162c7d7842d0852 0x15c40fa80391f76 0x53408382131976 0x3eba064c0c90a92) (w 0x10a45f541078072 0x2cb42d68b87085a 0x26642538571049a 0x1a94308860f0426)) (q (w 0xeec3678f211492 0x22fc0838067061a 0x223c0ae81f51296 0x30ca099c0391f76) (w 0x1b0426d85bf032e 0x10f20a6c6850d0e 0x29c32e80950c32 0x26642fb8455049a)))) (q (q (q (w 0x1dc0a68bd90d92 0x21bc447815d1296 0x26640bf8f02812b 0xee44c2845518fa) (w 0xd6c04a837b073a 0x166c2d08ffb094a 0x2d4c41181330a36 0x1c7c515870f0ea6)) (q (w 0x223c0ae81250e36 0x252c03b80c9061a 0x41c7dd886f00ce 0x3dc40fa8039018e) (w 0x282c01c80c71f76 0x25601c8fbb0b1a 0x178c4c290b90441 0x29e4a580671bb2))) (q (q (w 0xf6c016809d03f9 0x64c1118588805b 0x1a14353891d005a 0x3c2016c30d0d92) (w 0xba2004c0c30012 0x2415081971866 0xd2448e827b05de 0xb4360861118ba)) (q (w 0xf8c2b884630b5a 0x22fc0638493061a 0x41c053809502da 0x260fa80391f76) (w 0x1b3c52486a50355 0xc340048ffb0776 0x11a004c0391f76 0x2600480c70926)))))))) (q (q (q (q (w 0x2b62016c0fd1365 0x370419886410c76 0x27c47cf8ac48073 0x4262023c319138a) (w 0x1dd471c40958d32 0x9cc13a81850ece 0x178c14882970cfe 0x3d407c86ec813b)) (q (w 0x267c2958302814f 0x1aca063c5c3001e 0x3f142ec40c98bfe 0x1a0457b41078bae) (w 0x37c0368a648267 0x1dc5c28c7c829b 0x1bc490881683c7 0x1fcc092811f207a))) (q (q (w 0x63c03341f58e42 0xf6c1f1854c831f 0x77e0ef8cb283f3 0x1afa0fdcb971279) (w 0xb34033420b9096 0x8862aa884e842f 0x81a111c6970d5d 0x66c73c42439e46)) (q (w 0x3f42ea85d706f6 0x9561698c62848f 0x9762c2857f1001 0x121c1b381cf18c9) (w 0x57c55a41cf8732 0x160c10942878a66 0xea4432429b8afa 0x1fea160c379053f)))) (q (w 0xb0c3fe902515f2 0x3c3ff82cd00ce 0xb041a990530f6e 0x24cc1a987e91576) (w 0xa0e141831e8583 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1805979735667294212),(3,16644743369),(4,16980385847),(6,119860593524869),(7,2040039),(9,119860593524871),(11,119860593524883),(12,139103723774005),(15,10920940888539839766533),(19,900788650655678517),(22,3468379737511575158804),(25,972891882211819653),(28,77078356133911629225361570),(29,16174981321),(30,1017930077441392789),(32,136353737678900),(35,15237582629110666403887),(37,1261048030455660551),(41,1085491220154384529),(42,138555109843145),(44,136347831246941),(46,419245490406791952519344049422618696253446),(47,106390084321065885277790281),(48,7305658333200229924999),(51,1376296),(52,99135754523020228232028167),(56,138555108892765),(61,8154397733216836526132),(62,136345280741399),(64,426024),(65,123625283051928448604880900),(67,479164098140114835557433659434000871399456),(70,71334740884036637108084869),(73,62871669612198455084646532),(74,1711436583985127484),(78,3992252637190523769439517654388392242075475988),(79,123622995624126565484666912),(83,1751936542622015492),(84,124825760307802113252712527),(85,4868332964281059952614886513688712),(86,479136350120297425260026634645980542402589),(87,1950194986482311204),(92,132504910110896),(94,309521885453427063433594142749),(95,138555176222816),(99,1135034113918247005),(100,138552692973661),(101,122060287959187),(102,986406527840714899),(107,8322211925),(115,12545173208565264588853),(116,127008761323727),(117,117107988783156),(118,117107988668468),(119,81923415244853),(127,2029367048981616689160),(128,7464813136390581461053062255345711),(129,25994340335139282386731012),(131,77077544414125840653402246),(132,7932987261437885997188),(133,1040435979809603719),(136,468430991934283783),(137,16711860310),(138,15827815375332706983968),(141,945894393560854487196821233711),(149,68627642574071256218776735126068305961),(151,118210050556051),(153,3394583743570578161684),(157,1139542661952872654),(161,139103389196489),(162,124826276857168573766492182),(166,2213848002167801380869),(167,1387137825644027909),(172,6896712543703496560643748416192532),(183,3456759799952514301659015063176339587286056964),(184,563003285440004149),(185,144293848102692641975435063323862073753604),(186,26643054691),(187,1139543211975827509),(188,2072739),(189,16980385975),(190,9187469458837174001826),(196,93098061391701701283872772),(197,1315079681447600132),(199,11073388584),(201,11611185204),(203,11074052148),(204,774711505958502453),(213,1139542663026655438),(214,8377363106487111451337596602859560),(215,88859811125189552046923799),(216,2150158273491089243907087965470759),(221,4612235516959246426141),(223,819750800968704134),(224,1035923583082487942),(225,1035927981531652230),(229,6287861445940965755745994382032933),(230,3394592769461329248273),(231,626464763231352861892042875042),(233,51344007465686460214930986561232511014),(237,314474553079777631738687881296),(238,1126020867820282043),(239,314470019017617731374547206164),(240,139101375815732),(241,31132533327431984753147924),(245,9150657026126594252839),(246,972895731307413637),(247,1148555359906267298),(248,1148541614467752086),(249,1144052860663316669),(250,71282427402458384919758670520266235924),(251,61146779990770191806619566153929130000),(252,123160135106767),(253,954873078675644488),(254,102266259734690),(257,7708226811039982178460666365280301),(258,126457260597391),(259,119860593524838),(261,1927609367239819324),(262,17114554558),(263,7261652348774667575209982240800791),(264,1013430876330262673),(265,131956026753228),(267,2039848),(270,7674764372901878702132),(271,1017921280677355680),(272,552159645528247352746706599984),(273,14020097521897116704797),(275,103372308125991632708026390),(280,13208337187766832455727),(281,77078282337941328869294242),(282,1261037034668171272),(283,9150157086438600663093),(286,9372026980363782439110),(287,4686035998005518549021),(289,68010121106633660036661350),(291,103374595630360214433882167),(295,1261048031395102725),(298,1720444884026368059),(300,9372062950878027112501),(301,8892267488468502978696),(302,1008928926507565152),(303,1008875042450939989),(304,519972560685190729869383577904118933987372),(308,51513832128340463358948483600830808105),(310,9335137995815655211208),(316,6896712543703496560642099014705184),(317,12550823988),(318,12013690932),(319,139104395600034),(320,1126024165952250003),(321,16980074643),(322,126035128822244115048996883),(323,4612235510913610252317),(325,314474552673922235021151223861),(326,1866130252360779871084523250941964),(330,37782326446705681499455508),(332,51513832133292224438463237182923808806),(333,1148549861341847756),(334,11074183220),(335,16711753840),(336,846774597487591476),(345,279805582297442755326731616278),(346,37782141979272091363778589),(347,614091105568179117806267916381),(348,76473450484245341641506978),(350,1499188),(351,314473646274736963220564008998),(352,108311694327940),(354,1148550410560438434),(355,1117019159009239113),(356,4612122917624860950560),(359,136351657033781),(362,1139537163924963430),(365,3210012724991399206941),(366,155039394127890),(367,15385156547615750807578),(370,17114554551),(373,136904230830120),(374,124258908332187),(379,1711436584052023325),(384,7708127775836839348035373819830280),(385,14227914836),(386,103915527094324),(389,12684992564),(390,16980090932),(392,9408979020803176939572),(393,138551150108725),(401,15938549880221713530900),(404,1144046811939856546),(405,68623971425745345577507974570825662468),(407,105015642783906),(409,1540300897656692758),(410,1040432131183337622),(411,13614165544744260255752),(412,37782068079683264107937804),(415,127007083233413),(416,38388006895679902000087060),(419,8302025744948517314766),(421,2804229396311381688324),(422,119998505593084561550655492),(423,539068416266718458408634578121970246172713),(427,950348591616016516),(428,124804368744580),(433,1459208065542299652),(434,1459212463857246212),(435,1139528917520589001),(439,124258303909940),(441,16643440692),(453,12027664488512367419398),(454,262474119257666047147497807878),(455,12027736550504854511622),(464,963883583378350214),(465,1035941177416278150),(467,117112150016204),(470,1139543211641258146),(473,3210003715043231006740),(492,15053020595190753755202),(510,128452353245149422426816524),(517,1769950940997263366),(525,13577312604388730724400),(527,16643432469),(528,15237582624165011775561),(529,4259615217133407014786686021479049996014141484),(530,7933005284632488460420),(531,4685981958111276752969),(538,4169401060402500108305),(540,932349587209011350),(556,33853944704252141176717328),(557,16644563070),(562,4611924736697375571976),(567,1022576860013929463193937829926),(570,2941225),(578,7859209280796557885492),(582,1008859098793811989),(583,1080925488924762133),(584,584376011005927966967048994868),(590,123615100264526885496700934),(601,10331293683938851291156),(610,124830113842981351662739478),(611,1491011),(616,1062973771168653364),(619,972895731106570390),(631,83023128199221),(632,1080994216388567092),(640,12986944727088527310875),(643,2535581007852476854415173825634308),(644,15495837029652341907482),(647,1062973770631782452),(648,72543888064554858070458420),(650,8892393607403165769904),(651,9372081020809457844379),(654,1013430327178862752),(655,1017926228882333748),(669,10000326709),(670,29319919473868719998107670),(671,123709488275657),(679,138553499295956),(681,111225787599515054718165033),(690,262472306053458114634320543810),(691,819743649310629911),(692,20937633108370245921905885530626293826),(694,140202833830078),(708,1139534963693428788),(721,855779047694802996),(722,8191250689517230866567),(730,26106183779),(744,1117015317967151310),(749,959370085729984564),(758,132506654711860),(759,11363577188362450542621),(760,61147003104704681136526135748672733228),(761,132506654974153),(762,1261038134985129991),(766,16912449632),(768,446499651663900788226638423720145010892808),(773,139104395952301),(778,2576128492271751832376175401181204),(779,1135039063399170220),(783,11363464594522804396052),(787,4686022490505305563183),(798,1481734860644581396),(802,1261048031395160081),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(833,9335137985366469132340),(836,9372026980363044241609),(840,1121517267924459716),(848,841831266642862133021270769670),(862,7261944470583309496451026114625556),(865,15384998935372755279892),(873,140203907670182),(877,89464532510094128935411720),(885,93394131737687874129592340),(886,1751936540138848260),(887,1769950938648330244),(888,1787965337157812228),(889,1017933926738911410),(890,124824616366432827151122451),(891,1823994134176776196),(892,1842008532686258180),(894,15385147558008749203476),(896,631418941572179507527053533318),(897,69820151992639304294129696),(898,3547445),(899,11437445226701668032534),(902,3350797),(904,1751958533056086060),(906,886458763716739102561779728391),(907,37480722203628425615786028),(912,3514649),(913,3547417),(914,3219739),(917,1753174),(919,314470019275912664308439752745),(921,3514653),(922,3547421),(926,3318049),(928,3252517),(930,1135007165749575733),(931,3252519),(937,3481897),(939,3547433),(940,2150173130585465956269840052797468),(941,31133049971391630768676886),(942,1783483730447679532),(943,14794766178158820032578),(944,1819512527466643500),(945,1842030525603495980),(946,1720444884026351671),(950,2213848007115335188500),(951,169876023050248),(952,111225344837137533896089641),(954,2150190453584585897409895756611588),(955,2548009),(957,3449143),(960,3547447),(961,14942340130748496445506),(962,15385147560757058314260),(964,2150175606465101724096830399414301),(969,12987016787981905403921),(970,138554573168781),(972,3252549),(975,69294386217543248529812264674453372978),(979,1059714759403766823952989986836),(980,3579082725447983857672),(981,15827774833589406449672),(983,129661279064764051601522700),(984,124826092304153396034289690),(985,14610298737421724516418),(986,12544348973408069525557),(989,549711271832923659125763883158),(990,27112816739),(991,1878068121400131634),(994,31433842382078812738469896),(995,4612100396326377136148),(997,29319919527911915526553620),(999,14020088513050473570349),(1003,113260906021007),(1005,1896082519909613618),(1007,1148550411231920273),(1010,1720444882952609847),(1017,3514721),(1018,4612122919274396909628),(1020,131951194325124),(1028,3481959),(1039,3121521),(1041,3481969),(1042,309519165407172379869230473233),(1045,1860053722890649650),(1047,51177427936563469212387987541813526534),(1049,136354073264332),(1050,16643792929),(1051,38388006882169101574660118),(1052,132507124900045),(1053,314470925933311839435676106760),(1054,31433842382078812067364872),(1055,32039670540121858879045636),(1057,3579060206902842753046),(1064,436895898468384797),(1071,8892371094902989766861),(1073,1148550410023805104),(1074,16711024712),(1082,11437553313092724973609),(1084,262472305758287684308461592617),(1087,132506990534832),(1098,4237311749177297981555786200275051154778791982),(1100,1139543211104600252),(1101,9372031486712457330894),(1104,7379269648765816537155),(1105,3394583752916426981384),(1106,626470505850212817036763119761),(1107,16107044936),(1108,9187478468785342161058),(1110,123709488177287),(1112,120960709206217),(1113,3579082725447983874068),(1115,436895897662758920),(1117,1966243),(1118,1139529467276435661),(1120,1265559329550417942),(1121,123622995624126564679286804),(1122,252565762797351157964002607108),(1123,1787969188669833225),(1126,257520848017045989605989679112),(1137,3579051196404717658141),(1138,9408924972110023606472),(1140,136902620020788),(1142,262474421489152474352848510994),(1143,1148544913069760719),(1146,314473646385435442613234032681),(1148,9372026984761090752713),(1150,12987079838376689000521),(1151,1585389670891126816),(1164,140204712902846),(1166,102266460979345),(1168,1787965339640979460),(1170,4685909893919564873760),(1172,123314603042287727034376258),(1173,539028372989374369486206884551102074175520),(1175,1261030437799829509),(1177,136349240836228),(1187,99135754568063921825587208),(1196,4503229787095005882048728666259588),(1211,262470492037476332790507159556),(1223,1261055727171174407),(1225,1585335794821480477),(1227,38387453493361539474243616),(1234,12618036868861838114889),(1235,12618036870511105556559),(1236,15975348768584749072392),(1238,1720444885033271358),(1239,1540282755446382614),(1240,114860497212371975625351241),(1241,3468379737510031573012),(1242,3468379737510031573000),(1244,1387155418501275701),(1246,3383639),(1247,257517825333530544712203034632),(1250,3383607),(1252,2287643992258695577620),(1253,262470492295739760873408970758),(1254,3416445),(1255,37783101264009320020279328),(1258,3456788386828252150479121184780894575161032708),(1259,131401304367238),(1262,14093884498193834369086),(1263,812186592599899355134134648836),(1264,139105000104156),(1266,31133049971391631775309844),(1268,1540282755446104086),(1269,1396149973036736534),(1270,140204713017564),(1271,1531274456680013844),(1272,3383679),(1273,1148550411634270370),(1276,1387177408264028189),(1278,122609976647877),(1279,7674638256168252833927),(1280,1067469668241768532),(1281,12819202210),(1282,1148557008100360354),(1283,140204712886460),(1284,31133234447846165530722324),(1285,16644317280),(1286,2531613),(1287,136904230830132),(1288,29319919527919614054105110),(1289,3579078225696647258134),(1290,3137889),(1291,1724931989905735712),(1296,3449141),(1297,9224191745319647240246),(1298,17114808535),(1299,3837386685926659776550),(1300,3210012724991399206932),(1301,3416405),(1302,29319919527918515348176916),(1303,972894630990889096),(1305,127008023060646),(1307,3449173),(1308,1866192158128120523177374324523020),(1313,139104395944149),(1315,136351925542928),(1316,139104395952316),(1317,139104060145843),(1318,1855536379099480096),(1319,262470492037476332793191841836),(1320,314473646385444449260585541673),(1321,15237402456538739040278),(1322,140202833264782),(1323,38387564205347329960124424),(1324,3416373),(1325,84930433299070833855250452),(1328,170428463505427),(1329,3514709),(1330,2213847999418753777672),(1331,3383655),(1333,9335052421375286984858),(1336,115465033918152339079282710),(1337,703187724824897537175839735820),(1338,8523413694330814668935),(1339,3121461),(1341,1391681012522254396),(1344,15168315597),(1345,2531625),(1349,16711852233),(1350,841892317581220102634742194196),(1351,968389382498730134),(1352,999903580410617879),(1353,15839543333),(1354,3449175),(1356,3449161),(1357,12987079838376621506589),(1358,257520848017045989606123896840),(1359,257520848090832965900962103304),(1360,140204713033950),(1361,3137847),(1362,1724912745834758182),(1363,12987079838376621940768),(1364,730469250679269276163846062086),(1365,15167496261),(1367,1135039062660972740),(1369,13614165527149926465544),(1370,37783433305410893599178784),(1371,1265541735216627734),(1372,1387141674270367780),(1374,16711950537),(1375,1040449725517127830),(1376,3991977687542609296293890848427492571015880708),(1378,1396149973036736550),(1379,277331515939624790701357154348),(1380,3514711),(1382,1148555905367113890),(1383,32039854985043498058162180),(1385,12544222866021097578525),(1386,75867696095160893629923471),(1387,37782916796576829731733536),(1390,1531274456680013877),(1391,12987016787981905764384),(1392,1261061224729313297),(1393,68010194893611054185111712),(1394,37783433354950489835978772),(1395,96767761178685),(1397,8302034751047588905101),(1401,132507124760749),(1402,436896998315450421),(1403,3394583760613008392212),(1404,16711868629),(1407,124259109470341),(1410,7159948112750666827519011227877385),(1413,119861063303365),(1414,3514697),(1415,13023838211936069525533),(1416,1144046262788145343),(1419,68725181423645),(1420,68310359903299754909147156),(1422,4612068869479248314397),(1424,7674566190327542120583),(1426,1261048029784490001),(1427,911223011752229737491532685329),(1431,12101573072442572193833),(1432,100062068129825),(1433,1387155418165714980),(1435,12818825270),(1436,1085491220020109513),(1437,4611924736697375531016),(1438,140203706245310),(1439,12101528030948740333609),(1440,1711436584052219964),(1441,279807698323500492044639010848),(1443,10331320664858443284488),(1444,12138340443856163864596),(1446,1387155418031472676),(1447,37783433282871452972195881),(1449,3481929),(1450,2695449),(1452,1139543210366304418),(1453,2576128491667288976621953020477446),(1454,108211478896886720404004943),(1455,1261038134985228295),(1457,3910993502292410744876),(1459,34155733495842073737429012),(1461,1261037035473575953),(1463,124258572861613),(1464,31435023117833409923301384),(1465,1148554259388358860),(1466,1585335794821365789),(1469,12101573063096723341353),(1472,4612235505416387600413),(1473,132507124736176),(1475,34154847844943360432537620),(1477,10920981438529343397926),(1478,13208364209916567248966),(1479,124825649627337670324174870),(1480,1531292598621872157),(1481,99136086640974748803276808),(1482,4686035991410395021341),(1485,12544348966810663755796),(1486,2576168111189560932868859259240518),(1488,12581147876616525348872),(1489,8523409190731657134287),(1490,1013430327178879174),(1492,3468402264857574031380),(1494,279807698139001512914401435686),(1495,17114808545),(1497,257515709381291294091685036040),(1498,38387564200843729929895953),(1500,257509664014224383754369138696),(1505,945894393560867997995703713862),(1508,12214255656),(1509,139654687866920),(1510,8892344075504450134176),(1511,1013428677844246688),(1512,8892344072205848141984),(1513,16644177953),(1514,15238051060649135104055),(1517,8855473099851636269140),(1518,8855401035659521876039),(1519,127008760733831),(1520,12986944728737727979552),(1522,139104865665236),(1523,140204712763580),(1524,12101532530700077006853),(1526,1301576577401798660),(1527,15348186522466875359270),(1528,108202919607636519171989542),(1529,1085497267669508272),(1530,17114832991),(1531,4612235516961259929629),(1533,111225861386506744732450857),(1534,1148544363783618662),(1535,34155733486834874482688020),(1536,14228299911),(1539,139100905914530),(1541,519972560685205588777075241721917551910956),(1542,1720444885033402430),(1544,138004548583588),(1545,1139540462862368932),(1546,17114833111),(1547,108202698242201285109932073),(1549,9408979024651333779644),(1550,136354408882380),(1551,1823994134915096582),(1553,140202833576112),(1554,12987016787981436035104),(1555,1261048030589878294),(1557,132506252402889),(1560,1711436584052031547),(1561,136353871487108),(1562,1720444884831576111),(1565,33853833920188962826453008),(1567,140204712902839),(1568,1261054627659644933),(1569,1148550411634475184),(1570,140204712779938),(1571,210015244607582),(1572,421971238626495623837783361260723659489286),(1573,130857387614409),(1574,990910129817288852),(1575,12101532530700077023273),(1576,114860939934234693262360653),(1580,76473265962750964462559420),(1587,136902620020790),(1589,1148548762098712766),(1591,999917329072046230),(1592,108202698242201285109817351),(1593,1531292598890307652),(1594,1121517267924459668),(1595,9150557956290641444996),(1596,1148550411030200482),(1597,31435023117832310411673608),(1598,10920936402533539455012),(1599,132503903371409),(1604,8523368657784785150088),(1607,139104395690171),(1609,38388006895682650913603616),(1611,51180957174877868474832976361766068253),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1614,31433842382079912250097672),(1615,12987070831177568526368),(1617,767554863178799545422083964932),(1618,2213857015963857371156),(1619,3579091732647238598664),(1623,972895731106570441),(1625,29319919527918515347783700),(1626,1860091657988292718),(1627,9408965509455546138830),(1628,9408979020254428250318),(1630,1144046262788145329),(1631,2941209),(1633,1720444885033271343),(1634,1148557009375371469),(1635,7674638264415596716172),(1638,1531292598487629853),(1641,421967749342159459622661963987299036446724),(1643,1117003217700716560),(1647,100059182440469),(1648,1589821251701178373),(1649,1013428677307343008),(1650,314474553079800153585719410768),(1656,1540298698834763798),(1657,37782510954692559136620573),(1658,81304430810679363213336642),(1659,569517707998579934010404946054),(1660,13208377720165357969481),(1661,14093884491596093440062),(1662,279807698175895011507852148768),(1665,15839584420),(1666,15839584452),(1669,3579060196456274501661),(1670,972895731307823254),(1674,56826646987983072070380302455825514500),(1675,120411020517526),(1677,12101573076290862874641),(1678,3468379729264097099796),(1684,1540278906820018231),(1686,1387141674270367764),(1687,990910679573217413),(1690,28412966764657727915606036),(1691,1148550411634524360),(1692,10330568524685056933917),(1693,1531277205324726301),(1694,16710549532),(1697,999917324843245639),(1698,140203907596463),(1699,1148539962515521686),(1700,767611684168060962188527058950),(1701,4612122915423690072093),(1702,124825649627337669183201321),(1703,1148555360108077278),(1705,1148544913673674942),(1706,1148550411231813822),(1707,279808000370424893023302664236),(1710,262474118076966323544475885574),(1711,140203706294462),(1713,17114833069),(1714,1787953244006555652),(1715,2535563662182935433296210846433284),(1720,1013428677710028948),(1721,16711950551),(1723,999917878962176135),(1725,16711868617),(1726,999917328870719623),(1727,139104396001444),(1731,1013430327178879111),(1732,72846599242925462586622112),(1735,3468402264857574285334),(1737,140202833838288),(1740,15503753380),(1743,140201759989950),(1746,103374594950229797806350343),(1747,38386973855493776128262164),(1748,1135039063399170237),(1749,309519165997544756919495245870),(1750,2576128490155799620174094440783916),(1751,16711950549),(1752,1062973771504853198),(1754,8301971678658546483336),(1757,38388006954232195318456352),(1761,31435023117833409923285000),(1765,132506990280785),(1766,131957436235919),(1767,279805884528888644087987830792),(1769,1540353673946349590),(1770,999917328870719671),(1771,968389381894627423),(1773,1117016417478811854),(1776,108210298305266000844955695),(1779,10330568534580795875348),(1780,140195182403647),(1782,34155954870289456265691158),(1783,1130525566690705558),(1784,9408807865323961450646),(1785,1540287703248609299),(1787,106390084321065883868069917),(1788,123627313031444987096932384),(1789,123709488275639),(1793,1130524467044843668),(1795,33853833920188962826395664),(1798,140204713033911),(1800,1261048031529304071),(1803,108202919607636519910301769),(1804,1080990367828746281),(1805,188022797295635),(1806,732948758678933967724783665156),(1807,13577312602188096593959),(1808,61147003104704681136571173945312116802),(1810,1040455223477985427),(1813,1130507972356915350),(1814,2576128491667288936085707345477676),(1817,1022438075987951764),(1819,252559716987521837668862312452),(1824,136354543165644),(1825,1022632168259496368033604354070),(1826,115154243070420634778779670),(1827,139104395854000),(1829,1121515609998917704),(1830,14227513365),(1831,1013423728363749521),(1832,140202833830071),(1833,119687567288493311217205314),(1834,8744770122914773704864),(1835,108203546837467422681391177),(1836,1396163717401862197),(1838,2535563670948496279326199803977774),(1840,963883583378350217),(1842,1040453574143393927),(1843,9408920463559774961814),(1844,11437445230550093045801),(1845,10330559527381406916630),(1846,4612077878326361038870),(1847,311994441502579288907440308268),(1848,1085491220020134033),(1857,140203907670151),(1858,2576128492272046993798198600974340),(1860,1711436585126027349),(1861,10920940906132697063460),(1862,140204712902818),(1864,15237474523479968129046),(1866,93096623248316213114609684),(1867,886468440103921425847780302921),(1868,106390158108042179981795401),(1869,84931097580054907558871062),(1870,34155733486834873878609928),(1871,563000536660934709),(1874,8227819876156455968841),(1878,1387177408666705956),(1879,14093884496543895789647),(1880,12101960385859286540329),(1881,3991977687542609296293890848450006720660520964),(1882,1261054626384470024),(1884,20771337592410081520240228794521468957),(1885,12101532530700077006889),(1886,2150098843603716459575852614696964),(1888,1842020080779714564),(1889,1711436585125765173),(1892,14093884498193834369118),(1895,12101532538946816909380),(1898,876598),(1900,124826276857169123925016614),(1901,1148557009979580578),(1902,136352864796681),(1904,999917328065257622),(1905,13577312602189103489072),(1907,210023767433310),(1908,115465033918169381509677135),(1909,6004321182859828938078344638955526),(1910,10920981455571303825425),(1915,104466222415921),(1918,14905446623357811671084),(1920,1000345016090395721732169203716),(1923,1148550411634614491),(1924,4612172453921891459101),(1926,7464659628803211030386869069488136),(1927,9408852906269715611783),(1928,14610330271413866733609),(1929,119688268305299409180672066),(1934,11363433064927097757716),(1935,140204511576247),(1939,10367579129515149434912),(1940,10810300992229699100713),(1945,17614218290707897049534109230584750124),(1947,37782510914157413711216669),(1950,10805313564),(1952,9408924967160140628130),(1959,1143983581094977621),(1963,138552828133500),(1966,99135754514013029111234565),(1967,100066363441206),(1969,14093884496544566591535),(1971,945897415875457571913424764975),(1973,12101532537847171063878),(1974,136351724003460),(1975,9372026980363782176934),(1976,16643694613),(1977,1261054627659563013),(1979,56494339993990114379708428226505752596),(1980,990909029164548244),(1981,1085494518957334694),(1982,1117016417277452433),(1984,37480611401557445557133340),(1986,76473450484232698465853602),(1987,140204377366732),(1988,129661205255272506666958868),(1990,136347831214165),(1991,136345952165973),(1993,1842008535035191302),(1994,17114833121),(1995,138555176222774),(1998,124826276857168573564903465),(2005,9408970012505484394658),(2006,314473646385417427662821318694),(2009,1148554259522642124),(2010,1008928926910283980),(2013,2039860),(2014,4612122915425703354421),(2016,123709958095064),(2017,136904230830134),(2019,631424986754742959875395158166),(2020,17114734799),(2021,1148557008704340130),(2022,1116961432769323061),(2023,3837386685926659776553),(2025,2535563671855448907461402672087084),(2026,136347830951989),(2028,51510140682745134901323681515174199318),(2031,1585329197751697425),(2032,108207678867607536974618697),(2035,8892344072205713907872),(2036,1148557008099590198),(2037,62568921720526574835605640),(2038,1085497266327330992),(2039,140204377383128),(2041,1121519466880598216),(2043,7637857366808617689224),(2044,12138466567739165966416),(2046,1117024113858846924),(2047,1139534964834541732),(2048,1139547059999383758),(2049,1148557008704356559),(2053,1531274456545263635),(2055,12544348973407935283220),(2057,1387141674135879699),(2058,4685909891720541544477),(2061,14905446626656480772125),(2063,314473646385417427662821318697),(2065,1387141674538803220),(2066,463918595274367017),(2070,1139528367697477686),(2071,17114833103),(2074,12618036865012607639574),(2076,126450683093025),(2077,12987016787980898795549),(2078,12986944719391476154397),(2079,900819986871287831),(2084,1062973770028130437),(2085,8276094662233603991441753449431069),(2086,1010191112170163810792387452994),(2094,15237506058024617959431),(2095,8781690634858846077128),(2098,373829008393240583),(2099,1013431976379195590),(2100,4685981958111478079561),(2101,132506654990534),(2105,1261054628464951318),(2107,111225344864155832655675433),(2111,1499176),(2112,279796514062347898620161081366),(2115,12618144960200965808201),(2121,70617752574672206731010799249809571906),(2125,1824004582758588422),(2127,8302025743299115630788),(2132,1540298698364862486),(2135,14093884498193834295375),(2138,1878069771338743868),(2139,12987070831176427577376),(2140,132506655056079),(2142,940937797626638517488289628182),(2144,132506319429828),(2145,1387177408263913501),(2148,14020088508101261893661),(2151,257520848090832965900962177053),(2155,1085480223628460205),(2157,172884213875458018691234231915361341915180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a0eec6ad03b9 0x10ac2e842cb9722 0x9762ba825c859b 0x35a0bcc17916b1) (w 0xd0406b42d38f6a 0xb861ed885e85af 0x35a0b4c1690421 0xa2c06b42119702)) (q (w 0xb8e2f48e6e8517 0x1442173c5e10ee1 0x179c56342e99176 0x46e115811a85df) (w 0x35a115c5e70a0d 0xad406b43079cda 0xc261ea8c0a856b 0x19a129c25300cd))) (q (q (w 0x99c033426584ca 0x216042806684cf 0x19a03fc07f00cd 0x6cc033407980f2) (w 0x6de0db80668367 0x19a0dac1b500cd 0x644033418d831a 0x19e0f280668323)) (q (w 0x7020dfc1c5037d 0x7140cc41c1838a 0x2260e280888333 0x9820e2c1c5059d) (w 0x179c21141e5988e 0xb3e2c38c6e84c3 0x24ca18ec18f0b79 0x6647dd431f842e)))) (q (q (q (w 0x16e42de821b063e 0xb0616083591266 0x16e42de821b0331 0x8e611c81be8437) (w 0x121c2b9870120cd 0xd3a18fc4dd0a7e 0x34437882df0a12 0x131c06c813f026e)) (q (w 0x1cdc0b241378546 0x38da16fc0db0816 0x13e0278381049e 0x37c09080210525) (w 0xc863568518849f 0xcc684d900b0ded 0xcee26d83bd09a9 0x4b428083b10695))) (q (q (w 0x2ec02280050e52 0x164c224808a800b 0x20fc0028c9b03ce 0x298c69d8ad307ee) (w 0x1bc44dc87090ee6 0x49402281030dda 0x38c58786c30e36 0x28344dc40058176)) (q (w 0x11400281030296 0x38c361871b024a 0x1a0451c40058176 0x84011801d051a) (w 0x28dc5108a8c803b 0x7400281490e62 0x38c361871b024a 0x288443a8188800b))))) (q (q (q (q (w 0x763968731138a 0xbe4179877b13a9 0x326c31486de8043 0x8e69d83f704f2) (w 0x2b14133819b00cd 0x8c3e6878110ea 0x18c0bf802110aa 0xc6437880e3024a)) (q (w 0x8a010c6f72036 0x1dac3b989f114c6 0x21441fb892a808b 0x1be401089991252) (w 0x406c18c80450526 0x8607186f10dee 0x1e04515885b0045 0x249401040238ef2))) (q (q (w 0x9c40118875042e 0xbcc17c875d0632 0x2b1411786de8043 0x1f343e1878113e2) (w 0xf541e9850504f2 0x740108147025a 0x1d7418c872701c6 0x164a00ec2f305f2)) (q (w 0x1c2c64d808b014a 0x841f885988043 0x28ac39a87ed028e 0x19e416e849f0f9a) (w 0xbe40718125003a 0x2754149401d8e4e 0x1c6c38c8a59138a 0x2484053873f003a)))) (q (q (q (w 0x38c07a80f904e2 0x57c00282f905e6 0x21644058bc2803b 0x18141b885c08043) (w 0x116243909e8047 0x63a052c2670ce9 0xdc42db85bd083e 0xf7c17089990bca)) (q (w 0x4b627584e91296 0x18c76e82650169 0x1c8408f812102b6 0x9c407e82930ee6) (w 0x41fc488812d0313 0x2a042a2804512da 0x16f40c7817f0f2a 0xf7c17089990bca))) (q (q (w 0x16e430784e91296 0x4b627583710b6e 0x79e23486050149 0x261416385e31332) (w 0x13ac274894b025a 0x268430c81ee825b 0x7be45f8e571c2e 0x267c0f780af1019)) (q (w 0x16cc342896d0d8e 0x8be83f8910815f 0x9e64378edd1725 0x36c42e0818d015d) (w 0x261409683df07b6 0x252c2a28371008a 0x1014052899909d2 0x8ba057c4eb0822)))))) (q (q (q (q (q (w 0x11545d9828d81fa 0x223c4378edd02ba 0xb76067894b011e 0x268213cc2791295) (w 0x16b42aa8ec91b26 0x2c3442b827902da 0x304c4058809133e 0x16cc71982dd03de)) (q (w 0x2bc0bf85bf1822 0x104420280a51332 0x25b44c28381025a 0x252c2a28371008a) (w 0x54a052c4eb09d2 0x364c50189a11d4a 0x2be06180c1117e 0xb044cc848b096a))) (q (q (w 0x1fc03c86050c26 0x99423580b50826 0xdc4022896d02da 0x13ac274894b0a8a) (w 0x421c08d889480ff 0x268434b8bb514ae 0x100c307899f1b26 0x24c44c683e90bee)) (q (w 0x2614146883a8183 0x18640798b8e83df 0x7bc4d08d5f1cce 0x280c06084130b3a) (w 0xe0445f858d1416 0x26f422a864d130a 0x268216ec9f114ce 0x16742d98cb71cae)))) (q (q (q (w 0x63420985bf1822 0x273453382dd0c26 0x193413c87a50f46 0x252c4c2838107b6) (w 0x20216ecedd10de 0xdc42a28413014a 0x101416e8080814b 0x4b41ef80a51efa)) (q (w 0x15141b8804512da 0x13ac0f3899909d2 0x364c0f789a0814b 0x252c4378edd08aa) (w 0x100c307879500fe 0x13a40f38999014a 0x15141b8804512da 0xdca03fc4eb130a))) (q (q (w 0x2614274894b204a 0x2bc16040a589d6 0x38cc29d816d1296 0x2be022896d0436) (w 0xbe018802f1ef1 0xbf432d881f0d71 0x2684447861b0d2e 0xbc05a8d93048a)) (q (w 0x267c0b680a5015e 0x252c812891102f6 0x1144b6898509d2 0x30415e402f89d6) (w 0x27344de8a6713e2 0x21bc13c87a50f46 0x1e543098999005e 0x4b42fb86050806))))) (q (q (q (q (w 0x24440bd80770702 0x13a44a5807f204a 0xdc4022896d130a 0x3bb2017c4eb0a8a) (w 0x1eb42e0875702fe 0x242018c86f04f2 0xd404840af806e 0xd605785bf1c66)) (q (w 0x16cc3228cbf0b91 0x223c2df82bd0c32 0xd413182190ce2 0xc44cc84690826) (w 0x24441c0812d10de 0x13a44a5807f204a 0xdc4022896d130a 0xc601784eb0a8a))) (q (q (w 0x23c2e081990149 0xc4235808d0826 0x1144b6807f005e 0xbe275854506e2) (w 0x3984120823b0bb9 0xc141a180b50162 0xd612b8cc68063 0x19e42418eb90d71)) (q (w 0x16b40ce85550982 0x27fc1228c9d0836 0x223c15080ed0582 0x26340fe82d104f6) (w 0x244cf8931117e 0x1c644de871b139a 0x3f4091871f1046 0xc401a85db02da)))) (q (q (q (w 0xf6c2df85f70f2a 0x16dc28f88bf07d2 0x21bc235816d0012 0xb844cc8823164e) (w 0x2d4c096875307be 0x244407e81230e3e 0x1144b6802f057a 0x252c03b854506e2)) (q (w 0x16b201ac4eb09d2 0x12d423d84c10aaa 0x5b42358035053a 0x26640968b2710de) (w 0x1c644de83df05c2 0x1c7c4118b530ea6 0xaf448880fd0246 0xdc4022896d005e))) (q (q (w 0x13a44a580770a8a 0x3eac372403589d6 0x1194447407f8dce 0x23e13880fd011b) (w 0x1b9a052c07712da 0x15543098f1f1f56 0xbf40bf8d350b7e 0x16dc1b890c301b6)) (q (w 0x1c6c52c888f064e 0x244403b88bf0246 0x25b400c899f014a 0x13a44a58035005e) (w 0x13ac2a28371008a 0x29547be8ad4815f 0x2bc0798d93175e 0x24441ef83db064e))))))) (q (q (q (q (q (q (w 0x25b400c899f014a 0x114274894b006a 0xbc275854506e2 0x66c77b8b86815f) (w 0x7cc7018e2b019e 0x107c5c340b1864a 0x3064c682d11e22 0x3040fe86132091)) (q (w 0x6e4160801b0de2 0x22fc1b8819b037a 0xf7c17089991262 0x223a060c5b70502) (w 0x6f652c81b993f2 0x12d406781250e36 0x30415d826f0d1e 0x3dc50583250162))) (q (q (w 0x1dc2c680f301f6 0x13a44a580a51222 0x25b401a8019133e 0x26642a28371008a) (w 0x13ac1ef802f05c2 0x345425d89de814b 0x296403b814f0f3e 0x2c63d98799137a)) (q (w 0x3d8c114822d1939 0x1e0c05882730ec2 0x27c45a987cf0666 0x1c6438f89cd137a) (w 0x295c05281230e36 0xfa405789a10d2e 0x24c44c6812d0926 0xf7c17089990b86)))) (q (q (q (w 0x267c274894b00ee 0xdc4022896d0032 0xd4275802f0a8a 0x244420f8188806b) (w 0x183c3ca817f20fe 0x36c4540831d0b7a 0x25b427483db006a 0x13ac2a28371008a)) (q (w 0xbc2db83df05c2 0xdec1b289be806b 0x6dc37c85d90f36 0x11ec24583570086) (w 0x46406f80d3096a 0x22fc0c48493019e 0x8bc4a5893112da 0x183c3ca817f0322))) (q (q (w 0x36c4540831d0b7a 0xb841b883e907b6 0x26a2052c5b707be 0x2d4426819b048a) (w 0x31404486b90576 0x223c077853b05fa 0x364c7b689a10d2e 0x13ac274894b00ee)) (q (w 0x42c1ab408982b6 0x380c25a82810d1e 0x2245e940af917e 0x17dc309832f015e) (w 0x2942db88bf0826 0x267c274812d006a 0xdc4022896d0032 0x22601784eb0a8a))))) (q (q (q (q (w 0x10442df82190331 0xd405285b70112 0x13a4275812d005e 0x2262a28371008a) (w 0xde20880370b7d 0x263c78e8f67105d 0x1c8c38289f11046 0x1ae442688411092)) (q (w 0xbf46c989a10d2e 0x223c498898d01b6 0x22401b84130bee 0xf7c17089990b6e) (w 0x13a40968035014a 0x1144b68019133e 0xbc275854506e2 0x2267be8bd2806f))) (q (q (w 0x13ac01a83df006e 0xdc0478910806f 0x1dc4b68019133e 0x4b40178035014a) (w 0x252c2a28371008a 0x20a01bc4eb09d2 0x293c1ec85550306 0x295c1998157033a)) (q (w 0x1445c58e8b05a2 0x280c1228a471342 0x27fc04b8d931642 0x5744de875310de) (w 0x223c38c871f0086 0x33c0758de70582 0x56c49888bf131a 0x2f4a041c0fd00ee)))) (q (q (q (w 0x12d434782a10062 0x20a018c15b117e 0x2c84437408381da 0x2f7c447815b02ba) (w 0xc424581970582 0x183c3ca8083096a 0x252c4b683e907b6 0x2941ef82e11332)) (q (w 0x147c274812d006a 0xdc15e89110b6e 0xdc402284eb005e 0x32f46da40318a8a) (w 0x55c02d80510bba 0x34a4260837b0aaa 0x4da02dc09701fa 0x1c8c4118de70282))) (q (q (w 0x1f643e887d5152a 0x122c1ab804300b6 0x12d202dc15b08f6 0x268452b805b053a) (w 0x223c0488d931406 0x25b445f898d07b6 0x1dc1ef82e11332 0x252c0968035014a)) (q (w 0xaf4488851f09d2 0xdc287804509d6 0xc42df85450826 0x2241b8802f0b6e) (w 0xc627583df006a 0x10b453a80330581 0xe5c62585b711f2 0x12402681208067)))))) (q (q (q (q (q (w 0xde67b8d0c806b 0x1162db819115fd 0xe2a024cd2f09dd 0x55a02dc0f9083a) (w 0xda041c4d9040a 0xbd48114037890e 0x130c20e84c08113 0x3ab424e83d8811f)) (q (w 0x1962048cdab0bf2 0xa5a052c55305c6 0x23044c740af8ede 0x2ee2058c0fb0712) (w 0x3b6a05ac06d030a 0x10a428a40c18d46 0x29240bc826c818b 0x3be13f86030572))) (q (q (w 0x1b22096c42b09b5 0x6ac4f64137861a 0x3114746813b0afa 0x4c00b82c08307) (w 0x5ec482400d801a 0xfc0cc40138012 0xfe26e88ee802f 0x18bc6218af30465)) (q (w 0x66620385ac8313 0x184c0ca83751821 0x261c8128912832b 0x354c2b682128357) (w 0x2e0c230800c83cf 0x18bc78382671886 0x19c4189864a83df 0x2f4400641f38692)))) (q (q (q (w 0x13740b58bcf0a3a 0x84e1bf8c1682d7 0x1a04241814f1a29 0x15e40064219934a) (w 0x6342dd42338a3a 0x83400642458c22 0x4416042579aaa 0x25f2005c0150016)) (q (w 0x9c4a64011982a 0x1ecc2fc86be802b 0x403a013cf13012a 0x14ac51589cd1682) (w 0x9b60af903a812b 0xb1410690d70019 0x182139c863065a 0xe7c0db8079021a))) (q (q (w 0x1e66ab85f080c3 0x359a0dbc23b0381 0x7067358b8b01ea 0x39ac0e089211e21) (w 0x50a0e0c2a3098e 0x10946be41438b6e 0x13dc6bb423b8ff2 0x8ee00587f90476)) (q (w 0x1bca03fc32d00fd 0x110c2a9428184f6 0x45c39f8e1c8573 0x1fd200fc01f014e) (w 0x35740d882f50aae 0xe0c1c084511c3e 0x16d414286ec814f 0x6141b287970e22))))) (q (q (q (q (w 0x29c5c581d50492 0xe04228855300ee 0x3c3405240a78706 0xe0405385f91d86) (w 0x1dc5978ebb128e 0x6da052c9cd08a2 0x3a0c11c405780ae 0xbd461840a78da6)) (q (w 0x3c1c41c800c822f 0x251c10c41b18c5e 0x150c00641b780ee 0x8142d283a28433) (w 0xa168178cb88473 0x2582168cb0b1899 0x3e0414942dd9e9e 0x228449342e38522))) (q (q (w 0x2c2c38a04863b 0xcf6540800c865f 0x19d433686850c72 0x28146628b728683) (w 0xb8441943438016 0x2814307829a8697 0x135c585429b93da 0x73c63b43519a2e)) (q (w 0x137c1b38d2f183a 0xd4e003894a839f 0x22c401b4355858e 0x1a4201bc4ef0a76) (w 0x5f628d800b02fa 0x42e41a543578192 0x16dc30180e68697 0xd667c7895c81cf)))) (q (q (q (w 0x1a146bf80170b71 0xda00bc60313c2 0x121c2708c751a5e 0x11ac0064037801e) (w 0x182c00b436788c6 0xdb66fd891086d7 0xdaa024c0490961 0xdac10b43758a36)) (q (w 0x138406443798a36 0x2ccc5418c7c870f 0x226c1ff85c102fe 0x242412e85850c0a) (w 0xe1c4b989530586 0x193443286d1001e 0x85c34984e106f2 0x27843018340870f))) (q (q (w 0x74e0d281d28683 0x2fa1c4c0c912a5 0x3261c480c904be 0x146c1c388a906f2) (w 0xc6417143798016 0xe1e13881d30e5e 0x862ef87ab0041 0x4942af90930e3d)) (q (w 0x14c4290815f16ce 0x114448d88831c9a 0x17843498e4b00ee 0x12e4181895b17b6) (w 0x21ea1c4c6b1001e 0x222c30d82c3070e 0x22340fd888910fa 0x3c2738e190d62)))))))) (q (q (q (q (q (q (q (w 0xe2429680e30d26 0x7ee10b837902fa 0x39ac09280a11521 0x3412e81fd1406) (w 0x1a9c30786110e42 0x1b2c367877f0d4a 0x26e459982f10396 0x35ec4a0807703a6)) (q (w 0x25d41618909034a 0x25cc4a9848d1246 0x85c0e5c00b001e 0x7ee28d817d03f6) (w 0x32212ec2fb0c3d 0xa6a064c1fb02fa 0xdc28d82dd0016 0xd5c10b851b06d6))) (q (q (w 0x97c4a9417d8192 0x25fc19780bf006e 0xde28d80c902fa 0x424062812d1f09) (w 0x3a5435283771616 0x2924301827f13c2 0x32600584870a36 0x2cbc5b3837b1bad)) (q (w 0x29645a980c91332 0x1dc092871b0e3e 0x36c24380071296 0xdc4bd888f02be) (w 0x30cc06284da8193 0x1a941bb8b0b13fa 0x180c13f89e11d2a 0x2992084c00b090e)))) (q (q (q (w 0x406c33182ab038e 0x107464c87171b5a 0x17942288b2f16ce 0x3c7443a81091332) (w 0x29644e28b531046 0x49438d87190e3e 0x2634003894b00ee 0x57c13886b11262)) (q (w 0x223c298852101b6 0x25ec28d80c91222 0x1a941a040c9806e 0x2c1d6826713c2) (w 0x4b601583648213 0x1b5456281af13d5 0x326471087490c36 0x188c710417d8abe))) (q (q (w 0x7da0bec55f02fa 0x24ac3d983190c42 0x1cc391811f1242 0x329c3f287f700de) (w 0x1ce228817d0b2e 0x2d4c14b812d0769 0x494112871f2036 0x2dc14188c703fa)) (q (w 0x136c3cc82c106f6 0x155464c8c9b1cca 0x36c0af84870926 0xa0c0fe40b78016) (w 0x3fac05582c10132 0x3b740b3826500c2 0x280c05b8ca700c6 0x1142db8c33048a))))) (q (q (q (q (w 0x21643b9807306aa 0x26340fa877f104e 0x36c0af86b11262 0x1c4a5899908a2) (w 0x41fc488800b12f6 0x25ec44785210a62 0x73a039c51b0212 0x1ca05bc00b090e)) (q (w 0x60a039c0370192 0x146c03989a10686 0x25ec1ac800b006e 0x285c7574073806e) (w 0x37c14940c98882 0x1c20bec365025a 0xde01b897b00e6 0x1ce004817b1221))) (q (q (w 0x13644ac8a0b15c5 0x34bc25880490a76 0x14fc243858d0a36 0x223c29b895d09ba) (w 0x2c01b8073133e 0x15ac2b8834682f7 0x267c29b895d0a36 0xdc447817b00e6)) (q (w 0x6be1b08be882f7 0x3b8a0e7c1a116c5 0x7ee2b2841d066e 0x60452c8089149d) (w 0x38c735883d0e36 0x2d4c300425f80ee 0x188c86d42938ea6 0x225453b80888537)))) (q (q (q (w 0x9241258655149e 0x404c37c42dd8d2e 0x3f4c0cf81850d6a 0x2245c581d90cb6) (w 0x29643a9882304ba 0x1dc071871b0e3e 0x14d429183d90bca 0x7667c6895c833f)) (q (w 0x5ec28d84e51f81 0xde01b8575006e 0x25720bdc1831341 0x3b7403584df003a) (w 0x1fdc3918235023e 0x12e40b3886f1fbe 0x57c498898d006e 0x1241a8406b81b6))) (q (q (w 0x8d64ae8487095e 0x3384391801d023d 0x21bc7ef801d8fee 0x12e4035823502ce) (w 0x2664498898d006e 0x1ae44780db02be 0xcbe0058fcb1341 0x3fac0fe80990155)) (q (w 0x9141608a030506 0x2c13285b7008a 0x21bc03180f300c2 0x1c8c3228125023e) (w 0x137c4a58adf0fee 0x57c01b895d046a 0xcbc035899901b6 0xbb2022c97b111e)))))) (q (q (q (q (q (w 0x7f40ab81550996 0x30740d9843b1406 0x28cc6258245047a 0x2c1cb85b70286) (w 0x57c00e406189ee 0x214644401d81b6 0x1664437894b087e 0x18400e8fdf15be)) (q (w 0x1b4403580450926 0x263401b84b9065e 0x223c0af89991262 0x22c44a5404592f6) (w 0x5c43f6895d15be 0x1144cf82fd0f0a 0x25ec0af8999006e 0x116117888f01b6))) (q (q (w 0x1c8c3b2864503ed 0x209c42c880b1bc2 0x7d467e87f70efe 0x252c228806195be) (w 0x263401b861b016e 0x5ec06d815f1262 0x26144cc895d06aa 0xa0c160406b8016)) (q (w 0x6340c881fd010b 0x26404b81c300ce 0x10fc0b382650166 0x16644a5886f19ae) (w 0x12e400e8adf1fbe 0x57c498898d006e 0x2682033c00b0546 0x19e03380ab982a)))) (q (q (q (w 0x223c117899900d6 0x293a035c04512f6 0x208c67c8d570202 0x1a6434d85fb14ce) (w 0x2b5c3f587f10cee 0x114456f89cf156a 0x2ce498898d1296 0xdc4ae83551162)) (q (w 0x266417e898502be 0x22c2828cf4816f 0x115c10480250292 0x33cc14a8735089e) (w 0x2dc1918f370672 0x114035899f05fa 0x2664498898d006e 0x223c06d897b02be))) (q (q (w 0x57c30d8060808b 0xa12030c45101b6 0x1844a5406b8b06 0x26840038931131a) (w 0xd544c2803700d6 0x223c09d822f1332 0x2574033822e80c3 0x223c4cc897b00c2)) (q (w 0x3cc5474061808a 0xdc4a584511166 0x32ba033c0db02be 0xe74243806709be) (w 0x252a033c9990276 0x1b4400e8adf0d12 0x24c44c680370972 0x8bc055815f1332))))) (q (q (q (q (w 0x184033895d03f2 0x186022888f12f6 0x1bf43f68adf06a5 0x19e17e80db02be) (w 0x114030854f133e 0x26644bd8037111e 0x120423f88ec808b 0x180c43f900080c3)) (q (w 0x391a035c2670212 0x740af8599087e 0x12e401b898d1262 0xd8403788b6816f) (w 0x406178817880df 0x99c03580b712b9 0x3044d0406b911e 0x3b72035c00b00d6))) (q (q (w 0x54c30681671fda 0xb1410681271066 0x5242c3832d1f92 0x3cc3908733024a) (w 0x27e43b689a10ee6 0x1ac4cf82fd047e 0x36c0af8267006e 0x8bc0058271111e)) (q (w 0x34b2022c04512f6 0x114c3d4406b94f6 0x2de4a5886f1dba 0x30617a82fb0eb9) (w 0x11fc2b441099242 0x127c61285950b32 0x1c6c3918a2b0fee 0xac1f5883e8277)))) (q (q (q (w 0x2ccc24f84a50b32 0x1c8c52c8a2b0fee 0x252a015c0e30e36 0x36c003814397fe) (w 0x25ec01b888f02be 0x127a0bdc999008a 0x1c6c0158a2b20ca 0x157c64d89291bf2)) (q (w 0x309454d85950b32 0x760af80e3003a 0x1b0c002871b20e5 0x2b3a002c15f01c6) (w 0x172c2af880b022a 0x186c2f0877503be 0x53c0bf8d99130a 0x120423f835b169a))) (q (q (w 0x127c25286810cfa 0x24c44c68a591456 0x38c0af81430752 0xae17982f912ba) (w 0x1f340458735028d 0x40c0ac870d0176 0x1664032855f1252 0x4946128a9b0b2a)) (q (w 0x1c6c3f68c4120e6 0x10d400282f90056 0x257400e815f01c6 0x12e401b898d1262) (w 0x266458b899f0156 0x5ec447895d12f6 0x43c452402b808a 0x1e144cf8167038a))))))) (q (q (q (q (q (q (w 0x1f2c09285550e36 0xdc4a580b700ee 0x25ec0af802b008a 0x223c003800b01b6) (w 0x1adc85b82ee8117 0x29644e687f704ba 0x15642af871b0e46 0x1a5c03b87cb024a)) (q (w 0x45c61d81d68157 0x1de43be89cd0ea6 0x69438386270bc6 0x2de34b8271169e) (w 0x12041d783ab1d65 0xbcc2cc89850cfa 0x1fdc0738f1d093e 0x296451586c314ce))) (q (q (w 0x1bc38d87190e46 0x26344a584b311c6 0x267c0af80e31262 0x404002406f962e) (w 0x263425c8c151342 0x267c01b806f1262 0x2574022897b162e 0xbba015c02b0116)) (q (w 0x129435b847f06ba 0x11651589cd093e 0x2a9c1f5855f05dd 0x129435b8c9f0b32) (w 0x1c8c51589cd0fee 0x223a037c6970e36 0x1ac1b6402b8056 0x36c01b89a10d2e)))) (q (q (q (w 0xac039899f05fa 0x376c01f831e8117 0x22c0f88f0f0092 0xac26e8487111e) (w 0x33e41c286a0807f 0x1265338a370b92 0x267c045cb17111d 0xfc4ae802b00e6)) (q (w 0xd8431e81ae8057 0x12941b08330807f 0x1dcc0238a630ec2 0x5ca05dc0e30ed6) (w 0x11c0a7849f0902 0x1c6c38c8a591456 0x702023c27101c6 0x2ccc0a78c490eee))) (q (q (w 0x39ac70880f50176 0xbec17a8271008e 0x11e34b80e30f8e 0x375434780570575) (w 0x22c4ae4057840a 0x2ee17886c28117 0x280a073c00b03f9 0x2c56641018016)) (q (w 0x43e00583048207 0x247208ac00b180d 0x2c63c41438016 0x5660058484828f) (w 0x27ca0b9c00b1f09 0x2c13f417b8016 0x6460058a04831b 0xca20d9c00b1e81))))) (q (q (q (q (w 0x2c3dd41c18016 0x71600582c48387 0x1ea0fbc00b0d05 0x2c10e407b8016) (w 0xe6005803883fb 0x9ca0c1c00b0305 0x2c0c442058016 0x3be00580ee8313)) (q (w 0xc4203fc00b00fd 0x1b0c38d400b8016 0x41da10ec95d0966 0x179430d81a51566) (w 0x15e02b8156846b 0x1c542e6837f107d 0x2b4c1b0835d0cfa 0x20143b98a63094a))) (q (q (w 0x9c436185ef0ef2 0x285447e40e581ca 0xbd46d5423f9d5e 0x1fc430c8292848b) (w 0x1d943b0426599fa 0x9fe10b802a84e7 0x261a141c2fd050d 0xa1681c88891e6e)) (q (w 0x2104423867d0091 0x38c17e8223172a 0x3a72024c5df0c36 0x3934441822382be) (w 0x9240d08ab2850f 0x1dc143429385ce 0x1cba15dc95b127a 0xb1613881d305c6)))) (q (q (q (w 0x222c30d82931a7a 0x1dc228800f2072 0xc7470c86b102be 0x1dc74e800f08a2) (w 0xb8e27082bb01c6 0x11c173c2c31215 0xbbe0078981130e 0x57c4c882c51f2d)) (q (w 0xbbc149861b1d3a 0xb1603b845101c6 0x1f1c11f85590489 0xb1434b81db19ca) (w 0x1dc17182ef0526 0x138415d8e1901c6 0x76e0078451063a 0x245c440801d18cd))) (q (q (w 0x12e427082bb128a 0x46c0eb401d83b6 0x27c43a9811b8342 0x1c6438f8a4f14ce) (w 0xbcc17c855f0ab2 0x143e5812506ba 0x223403b815f11c6 0x260c496898b1292)) (q (w 0x68625c800f1c32 0x164c24083851d09 0x2d4c3fb849f189e 0x1c6c38f87231456) (w 0x1dc451812506ba 0x19f463841db807e 0x28ac533849f0d42 0xeac38d87190882)))))) (q (q (q (q (q (w 0x1dc451812503b6 0x7424781a083b7 0x17c200ec4e10576 0x208c78e809d04aa) (w 0x1f243828a6713e2 0x186c7bb87cd0f86 0x8fe5d084a48343 0x20bc12a8b6319f5)) (q (w 0x1c144f88f9d1e3a 0xe1435087cd0f86 0xa4c30d81a10042 0x1e20d0c23f06ba) (w 0x1b0c413824b05e6 0x843d28b0d03f6 0x6841ea837f189e 0x1dc11f835d0526))) (q (q (w 0x25d425c888701c6 0x254c00789730d62 0x86272892309c2 0x28ac5338b8d093d) (w 0x4941d5871b0e32 0x37bc36440799146 0xc5407982f10472 0x39ac78e809d081a)) (q (w 0x299c4f8854d0db2 0x13e434e87230e0a 0x3ddc2b287cd0f86 0x25d449184b90aaa) (w 0x186c4a980e31282 0x6860fc888712e6 0xeac33c867d1739 0x7e630d84a5093e)))) (q (q (q (w 0x27412a81cf19f5 0x27c476c8f9d1e3a 0x1f343e1870514ce 0x248c44381a103f2) (w 0x56c221844d12ea 0x38c03b861b00f2 0x72c4a0895312e6 0x3c70c802109c2)) (q (w 0x7427289791282 0x1f0c34e8cb48043 0x15547bb856500ae 0x184627409d8972) (w 0x1c7c5158b53093e 0x18603b823f0e36 0x1c143c081a50531 0x173c23a8b8a8343))) (q (q (w 0x129435083ab034e 0x88402b41a78886 0x56c0b28325049a 0x39ac092873d01e6) (w 0x1dc14980610ec2 0x24244b980490c36 0x25d44918941008e 0x38c3e382fb05ea)) (q (w 0x69c23f82dc8093 0x113430d80e3093e 0x3cc04e40578886 0x1c8c4f88e6b1d92) (w 0x56c02b87cd0f86 0x124226844300f2 0x844be80471212 0x25e407180770c36))))) (q (q (q (q (w 0x25d44a0895312e6 0x1394270801d1246 0x2d1a00ec00f1c32 0x38c03b845100c2) (w 0x26544ce894f12c2 0x386400e898912fe 0x1384007803704fe 0x256a00ec02b09ca)) (q (w 0x8603b84e1050e 0x11e4c184510509 0x243c03083ab182d 0x127c33e8f271316) (w 0x1c6c38c8a2b14ce 0x12603b81251146 0xcb47338685043d 0x191a02bca250b0e))) (q (q (w 0xcb46a386e71be2 0x3fc07980798b0e 0x38c04ec271034a 0x3cc73541a782b6) (w 0x69c76a806100ae 0x1dc228823f06b6 0x3c023804902b6 0x15e161802101c6)) (q (w 0x56c02b809d121d 0x8407180470092 0x3864161800f00ee 0x52010cc15001e) (w 0x1384010893d182a 0x3cf459d886a802b 0x3cc008807902ce 0x242413881a501fe)))) (q (q (q (w 0x123400789730586 0x544a0895300ee 0x1384272801d04fe 0x243a008c02b006e) (w 0x53c08440158586 0x74c6968627016e 0x7634b807704e2 0x4601580110d25)) (q (w 0x6943e6880d0d79 0x35ec01540218342 0x58c00e40118022 0x7615184c70156) (w 0x226417880051111 0x1600789551302 0x58c1788c7f10d9 0x144c380ab0f8e))) (q (q (w 0x26244aa80e30382 0x131c3268865001e 0x3ed40ab40058546 0xd1400b82410802) (w 0x19d4336830f022a 0x257c0e0818d1132 0x2be4326800f1402 0x18943e686a0802f)) (q (w 0xa8c26380210342 0x1dc07f80f90bc6 0x2012010c1a504e2 0x26442e588990176) (w 0x224a023c5e90bd6 0x268c44c82f101ca 0x163400b80470042 0x1dc07f80f30bc6))))))))) (q (q (q (q (q (q (q (q (w 0x694138864d10ca 0x5e25c8af9000a 0x764ab801d12c1 0x17a42f5804517dd) (w 0x8434b83d703d2 0x6942f182a3098e 0x6141988768808b 0x298c36d822904a2)) (q (w 0x39a45708c7d03ae 0x1c6c3a787730dd6 0x131c36189b90ef2 0x3fc07c85e30546) (w 0x11e0d2827100ee 0x21c4229806115c1 0x70402382f118fe 0x5c00e8045132a))) (q (q (w 0x193443285e3001e 0x393425c8af9000a 0x2cc40ed400595f2 0x245448285e301c6) (w 0x3c16184c71216 0x1476a864d10ca 0x4413f803715f2 0x123401040058056)) (q (w 0x25fc4ba89531212 0x3c6b982c312e6 0x1457c864d10ca 0x9fc008802b006e) (w 0x1aa419e8674800b 0x289413186070d0a 0x228a00bc1c51f92 0x5c002401d86c2)))) (q (q (q (w 0x44326829f0022 0x6403840058056 0x26844cc9069130a 0x46002894b12da) (w 0x1dac2fd84211b59 0x14e44fc81bb1452 0x9c434b80db0a4e 0x9042d283a0802f)) (q (w 0x417c11e8b110c92 0xbf400b402181d2 0x1cc4cf888f002f 0x26844a5801112f6) (w 0x2634002896d1332 0x2d54322402b9262 0xe04163886f04f2 0x252c002896d130a))) (q (q (w 0x116165888e806f 0x21bc76e815d0239 0xae015822e808f 0x1cc4c2906912f5) (w 0x126002896d0032 0x25c41981311265 0x55c72781530036 0x15e49880f31d82)) (q (w 0xf6402b8e9b0241 0x24c406d8539006e 0x25b44c28381131a 0x3daa02bc94b000a) (w 0x1861fc83ed1ff2 0x11ac5758e550825 0xdc02b802f06e2 0x263449884930eb2))))) (q (q (q (q (w 0x6ba017c97b0a36 0x10fc4e581851692 0x16a407d80f71d82 0x257427980e30eb6) (w 0xc9403083d9005e 0x25ec2aa84fb1416 0x186c1c084271222 0x24c44c2902520d2)) (q (w 0x267c52b851b131a 0x142f2896d0092 0x4aa017c94b00ee 0x1e8c38289cd1d86) (w 0xfb45bd87ad0f4a 0x30201bc3f907e6 0x1c143df826902ea 0x1f4418c83170f02))) (q (q (w 0x13f419988370fb2 0x5c01b87590ac2 0x1a5c138887901fa 0x5e03b85e514ae) (w 0x4b43788b5300d1 0x2bc13a871f030a 0x36c03b84650242 0x3baa01bc79905fa)) (q (w 0x3b040c290c31506 0xf643a3803701f6 0x1dc29385390f66 0x170c00b8493111e) (w 0x179403b89a114ae 0x2634002896d1332 0x188c0cf40179262 0x14d42f28e6b04be)))) (q (q (q (w 0x209405a40578a46 0x3ec07b8ec11396 0xf64071824d00ae 0x1dc2f28a570a46) (w 0x9240cf40578a6a 0x22412e829b1fa6 0x186071871b14b2 0x15c03081650965)) (q (w 0x14d4291875f0e76 0x5c4ae80e30422 0x2634498802f0022 0x1244cf8a570d2e) (w 0x26642f2896d1342 0x252c0158077000a 0x267c0038be48023 0x76200bc005000f))) (q (q (w 0x3032015c6b100aa 0x5a017ce591546 0x223a008c0110056 0xc4419402b8a72) (w 0x149c44740578486 0x1a6358805480c3 0x267c5f2804906a5 0x1264d08999000a)) (q (w 0x27c5938c9702c9 0x1b5472c891120fe 0x26644c689310c46 0x144b689a11296) (w 0x346c555865880e3 0x208c4238a9908aa 0x3b0204ec5b71092 0x5948618037030a)))))) (q (q (q (q (q (w 0x13c4ef4037813e 0xabc001824f118e 0x244413880fd0632 0x303404e803720fe) (w 0x26844b6893100e2 0x144a589851332 0x1c143ab87230f02 0x2a6442089f1109a)) (q (w 0x1d1c4248823108e 0x22418d40378f32 0x26b468a80df1a5a 0x1c63af878f1986) (w 0x12c0b284550769 0x27e40be804f118e 0xc6415780031a92 0x244413880fd1cb2))) (q (q (w 0x1c401b85e520fe 0x213438287230f02 0x211c54c89f1137a 0x1ecc3cc874707b2) (w 0x2634498875f0e76 0x26844a588410842 0x124c002896d1332 0x1aec42587f31d32)) (q (w 0x444d080490d2e 0x144b6894b1332 0x20bc16f81228007 0x313c2a98383097a) (w 0x244483f8077164e 0x3d9c32c86d51cb2 0x17e434b898d1262 0x26844a58999089a)))) (q (q (q (w 0x5ba01bc00512da 0xc5c06f80d30412 0x1ac72c83191572 0xd6c48883fd04e2) (w 0x24c42f28aaf20fe 0x1ac4002896d131a 0x213438287811092 0xfa44d086970d76)) (q (w 0x252c4cc844d0bf2 0x3f4262404b8b6e 0x26844b6907f1222 0xe0c20f882e809f) (w 0xdc0278c4f0aa6 0x2634498804b1ece 0x1c143ab87230f02 0x2a6442089f1109a))) (q (q (w 0x3a644248823108e 0x1a5c35d884b0fe6 0x17e4002896d1342 0xc4a58999089a) (w 0xe0088049130a 0xc01bcadd12b9 0x25b435d8847146e 0x12434b8011000a)) (q (w 0x67484040039342 0x12e12480fd0632 0x38b46d68623005d 0xbe17d82f50ac6) (w 0xe0018fd50091 0xbec01790af03c9 0x74403686f8805f 0xa247b781b5131e))))) (q (q (q (q (w 0x8b4488882b04ea 0xbc1128c3502ea 0x293c3d983d904c2 0x16dc77481170d76) (w 0x1d5c4de89f11096 0x1f343e18a630e46 0x11f4572849f0bf6 0x24c4034895d01c6)) (q (w 0x44002896d131a 0x268402486971332 0x1a4001402f930a 0x11f4572404f8092) (w 0x17e4027895d01c6 0x144b68003005e 0x12434b89990022 0x61c86140039342))) (q (q (w 0x1e2c39286ef0252 0x3f407d831b16c6 0x386c4d68cc305b2 0x26f44f887b10666) (w 0x24c442688410e0a 0x120c2b08697131a 0x2d8a017c00512da 0x15844f889ad1986)) (q (w 0x1c67ea86ba809f 0x12434b8011005e 0x2fea001c0031342 0x41fc048828f038e) (w 0x3f433f82311222 0x37cc72b8bf113ba 0x27c482e8b8f1046 0x212438289bd14ce)))) (q (q (q (w 0x24c435d884d1082 0xb1c30d8697131a 0x158c2b083810b86 0x144b6894b084e) (w 0x1a401b402f9faa 0x144b68847146e 0xc017869700e2 0x26644d080110092)) (q (w 0x155430c8b428007 0x342c4888c3f1c1a 0x27b450385f705e2 0x223c0af896d0a36) (w 0x1cc4bd8451000a 0x34e411740119296 0x2a743fb80770e46 0x57c228801115be))) (q (q (w 0xd54447897b0702 0x645f28073130a 0xc4cc896d133e 0x2dc2008c0051296) (w 0x34c7c988c70706 0x210c72983b307b2 0xbe07e84510b1e 0x3e4c2db8043020d)) (q (w 0x163c42183b307b2 0x3f44a5898d1262 0x15a01bc00512da 0x15b437280438d0e) (w 0xc5401b897b1aa6 0x26141578e590336 0x25b448880fd04e2 0x1de201bc555000a))))))) (q (q (q (q (q (q (w 0x24441388037037a 0x1dac0dc402b8056 0x144b685b717aa 0x23201bc91104e2) (w 0xdc008404980ee 0x261400880030056 0x3f41388fd88057 0x447ea802a806f)) (q (w 0x79c0188fee8057 0x4402c807192f6 0x26140158003064e 0x25ea015c01100c2) (w 0xac27980c71fde 0x261400886b1000a 0x15b41b3402b8006 0x3b740ad83150b5a))) (q (q (w 0x36c2328ca51452 0x144b680fd04e2 0xcb401881e680b3 0x16602c888e80c3) (w 0x35c2021c0431e3d 0x23606780898062 0x25ec4cc8067111d 0xb6a033c02b0022)) (q (w 0x376c6a9888f062a 0x33c2048c00512da 0x3f437e806b0fa2 0x1642aa8fb3011a) (w 0x4400180670122 0x25b4488802b130a 0x3a7c4ae4059800a 0x3f54015801100b2)))) (q (q (q (w 0x2dd444740598022 0x107c22886fd0fda 0x19e4a5899912f6 0x19c7288d530085) (w 0x15540018327130a 0x179405240439faa 0x1d5c54c882320fe 0x1fdc3f687ef0fe2)) (q (w 0x263449884510b22 0x1b444cc800512da 0x252c03882a30006 0x10c2498003064e) (w 0x12f45974043930a 0x39ac7f7897b00be 0x1c8c5a987ed20fe 0x27bc3e687c91456))) (q (q (w 0x10c4ae84f301c6 0xc4cc896d00b2 0xac00880051296 0x14bc72e802e8057) (w 0x42a2017c55b0aae 0x3f403587a71592 0x17e485a87a48087 0x3e4c08c83d90772)) (q (w 0x263449880b30086 0x144b681110702 0x1664a584510bbe 0x1dfc4e68ac92179) (w 0xbec01b8dab0ef2 0x156c017805905ea 0x3f44c689310aae 0x25b41c08a270352))))) (q (q (q (q (w 0xbe4a585df000a 0x191c12983130691 0xcb46c98d5f1b3e 0x170c00886b11416) (w 0xac4a58911204a 0xc4bd800512da 0xac488802f0a36 0x266400186d10022)) (q (w 0x263420f8042805f 0x252c002896d0702 0x1b44008802b1222 0x447ea802f0006) (w 0x1f6438281b8805f 0x9c4008802f044e 0x2444002896d01fa 0x57c059402f8056))) (q (q (w 0xbf44a585df0a66 0xde4cc897b111e 0x29540aa81050269 0x1aac728858d1416) (w 0x1b9c6e683270dca 0xdc19385c30087 0xbc00180110056 0xac00880370af6)) (q (w 0x2c7444740118006 0x154008402b88fa 0x144b689850032 0x261400c899f0116) (w 0x86a017c00512da 0x5a01bc103032a 0x166008805580d2 0x2572015c2710055)))) (q (q (q (w 0x4400b80591f9a 0x1c02c81d8802f 0x3592003c0050022 0xa540138087004a) (w 0xbf40af8a732192 0x1f3439a872301ae 0x298c4258a2b0fda 0x223c23e80e3093e)) (q (w 0x26644c68931134e 0x127c3e189bd005e 0x257423e800701c6 0x1e002896d00b2) (w 0x170c193857b0085 0x5c488800712f6 0x2932001c003005e 0x3a42003c0a9088e))) (q (q (w 0x25b2008c7190d02 0x20ca00bc0051366 0x15744d08fc9198a 0x290c06d815f002e) (w 0x25b4039897b111e 0x267a00bc003000a 0x26141c08017046e 0x964a5800512da)) (q (w 0x146c239816903e5 0x1ac2fb8edd062a 0xbf40dd84651452 0x268434b888f01b6) (w 0x40941338271133e 0x144b689851296 0x4423240278006 0x252c4b68edd008e)))))) (q (q (q (q (q (w 0x482017c0db000a 0x41fc03b84650022 0x144a5896d01b6 0x282c0138911111e) (w 0x5c4cf802512f6 0x144b689850702 0x1f7a008c9a11296 0xecc0af897b1bb6)) (q (w 0x25b406d82fd005e 0x3f2444780050006 0x372c14140258006 0x6cc34a82630c1a) (w 0x14cc50885550dca 0x144b6838102be 0xb94419832d1296 0x364a013c0031f92))) (q (q (w 0xbe7e48ddb08d2 0xbc4bd8027111d 0x9448882e51066 0x5c4cf80111f92) (w 0xc4b689850702 0x2682008c0051296 0x9644cf40179a6e 0x44002896d0032)) (q (w 0x4400280031a6e 0x9e2398674804b 0x11940dd8edd0bee 0x244444782710006) (w 0x267c00182670d2e 0xbe002896d0032 0x244413880491295 0x7bc01789a08087)))) (q (q (q (w 0x25b400c899f0086 0x3622017c003000a 0x41ac68185d51bb6 0x130c2aa837b0b6e) (w 0x430c34089e902fe 0x644cf800313f2 0x1c6c52c800512da 0x36c0908719137a)) (q (w 0xbc83f8077111e 0x44012897b1416 0x99c57340119296 0x282c43c8e591372) (w 0x3e247de877f0ee6 0xc4c689311222 0x144b680d701c6 0x26140bd89a0804b))) (q (q (w 0xc2958a091b4e 0x144b680d701c6 0x127c15b89ae805f 0x1c6c38c8a2b137a) (w 0x25ec505907f1cd6 0x38c23e8025005e 0xc4b6801112ba 0xa34008c0051296)) (q (w 0x3a52012c00512da 0x31fc1ad81732002 0x2d4c301886f167e 0x1c7c21f845314b2) (w 0x57c0928dc30e36 0xc94001888f01b6 0xe0400880fd1222 0x178c03b800512da))))) (q (q (q (q (w 0xbe4a58985004a 0x26f45a98e53036d 0x1c6438f86f114b2 0x4940c2844b0e36) (w 0xbf40af8a651b86 0x223c2f180770702 0x144b6898d1262 0x10e4c2841f1296)) (q (w 0x2d4c3fb8c51036d 0x1c8c52c89cd137a 0x178c38d87190e3e 0xbc021899e808f) (w 0x4407b80fb004a 0x5a012c00512da 0xbf4299815f1926 0x25b400c899f0006))) (q (q (w 0x96012888f000a 0x6140c08a671581 0x2cec53287190cfe 0x178c03b815d0c8a) (w 0x3902017c2fd01b6 0x10e0298e710062 0xbc4378e4f1bb6 0xc4c68931111e)) (q (w 0x26141c08073133e 0x1264a5800512da 0x191202cc0311fcd 0x49c28d815d14b6) (w 0x393c21c85ad10de 0x36c00184610af2 0x55c0118e4080bf 0x5fc08583350146)))) (q (q (q (w 0x57459d8a6504de 0xbf406d800310de 0xbf402f8ddb0086 0x41fc03b8049111e) (w 0x25ec5058073133e 0x3cc4a58003004a 0x4407e8911064a 0x1732011c00512da)) (q (w 0x19fc402870500ba 0xb2c58e86c30f9a 0x11f407182fd0a6e 0x178c447802581ae) (w 0x24c44c2838120fe 0x244407d894b131a 0x25744b6801101fa 0x792021c0050046))) (q (q (w 0x27c417d83090896 0x1f0c1be8171145a 0x14ac169828b0aba 0x12606b847d01c6) (w 0x574437826b004d 0x14dc784821d0bee 0x35c23e80e305fa 0xc002896d12ba)) (q (w 0x2684024897b111e 0x10c2e1907f1a6e 0x3f4488802312ba 0x2634498894b0022) (w 0xc326800512da 0x2bd401d895c8023 0x25b448880110006 0xac4ae4023800a)))))))) (q (q (q (q (w 0x144b680030076 0x25ec4888073133e 0x42011c0110046 0x2e4419402780aa) (w 0x40544d08fc9041a 0x2574192896d111e 0xc1338027000a 0xf62015c0230022)) (q (w 0x11641fd81490a02 0x3c2417e88c30296 0x1fb439a852b02be 0x9743918ae11456) (w 0x38c06b87cd0e0a 0xb4c3e189bd134e 0x9c4ae888f08fa 0x263449889850056))) (q (q (w 0x441d480030c9a 0xe32015c00512da 0xbec20b83ef009e 0x2b943e1804d05ea) (w 0xa2c6c78171145a 0x31c071847d05a6 0x1a5c2ae802712ba 0x644cf817b1342)) (q (w 0x25b44c6802b0b86 0x441d48003000a 0x376a00cc0230546 0x9e59c84e919c6) (w 0x2fcc1358b6b10dd 0x3c243e685f70e46 0x1cc4cf80030596 0x223c002896d08fa)))) (w 0xc013895d20fe 0x8c00c897b1416 0x38022 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2031669),(2,1761333),(3,279805884750272102516652630048),(4,16980385847),(5,1148557009375387700),(6,14631420108),(7,2040039),(9,139103322144852),(10,136905304703030),(11,9150670555078089834622),(14,27808430126409367968350213),(15,6003850754158371204284777993789461),(16,5152326320370186281197484010700960),(18,144297005627726728850032801125157212233734),(22,3468379737511575158804),(23,20771337624595011163024664371728195601),(24,123709622493389),(25,76775645023134608787054738),(26,153936392781831),(27,631425288469576425183411347497),(28,9408979020252884426924),(30,1017930077441392789),(31,31435465893739874790572037),(32,136353737678900),(34,186933620432981),(35,3133424861849890146800422255752537301894733865),(37,38387564128778438102605865),(41,1085491220154384529),(43,74961702832842008979685478),(44,1085491219550281888),(45,98530959567315437691002903),(48,9408920468511134523605),(55,382498484449146446817419844271948442107924),(57,16980574433),(60,9408920467960707154070),(61,995409879542931508),(62,136345280741399),(63,140203236507820),(64,426024),(65,569519521424225362099119063190),(66,139100771369092),(68,123709353992340),(71,1540278906820091926),(73,62871669612198455084646532),(74,15385147560759206051860),(79,123622995624126565484666912),(83,9408924972108479905833),(86,479136350120297425260026634645980542402589),(88,3800421137434477232135),(94,309521885453427063433594142749),(95,138555176222816),(98,1085497266461532336),(100,314473646016451016044577366048),(101,122060287959187),(102,986406527840714899),(107,8322211925),(115,12483674284),(117,117107988783156),(118,117107988668468),(119,139104396042452),(128,1564844),(129,140204578291884),(135,12685000756),(137,16711860310),(141,7748766923128263027132948168384520),(151,118210050556051),(153,3394583743570578161684),(155,139105000063028),(157,382498318052243203178644266159446566371348),(161,12483698833),(162,124826276857168573766492182),(163,140203907596460),(166,2213848002167801380869),(172,959376132037197876),(181,132506252402901),(184,563003285440004149),(186,26643054691),(187,1139543211975827509),(188,139104395796668),(193,1148557009308278997),(196,1148555909863891152),(197,1315079681447600132),(198,16980517041),(199,11073388584),(200,140204712902876),(201,11611185204),(202,138002468020357),(203,11074052148),(204,8302034746649542697120),(213,76170812957718852141654057),(214,8377363106487111451337596602859560),(215,12101532533449325879301),(216,1148550411634614478),(219,255944746921214765678304919773894848500792100573847593),(223,819750800901324841),(224,139654151848127),(225,67103426737417438858125462),(226,140203907539116),(230,3394592769461329248273),(238,120960977658043),(239,314470019017617731374547206164),(240,139101375815732),(241,31132533327431984753147924),(243,9408920468511134417086),(245,9150657026126594252839),(246,972895731307413637),(248,1148541614467752086),(250,71282427402458384919758670520266235924),(251,1139543211104305204),(254,936860885363859508),(257,7708226811039982178460666365280301),(258,1148550410560676016),(259,119860593524838),(261,1927609367239819324),(262,17114554558),(263,7261652348774667575209982240800791),(265,886396504000112932569573941289),(267,2039848),(268,1139532216055480524),(273,34155733486834873677283336),(277,309519165997400627436425879556),(281,8302039254647753506976),(282,2576145825246059492003441606467592),(285,5030631860632508468849312934281348),(291,103374595630360214433882167),(299,1148550411231789246),(301,8892267488468502978696),(306,32246955917317513071421263860499643241230814674952),(310,1585329197751574557),(313,1000371008844328908163721314348),(317,12550823988),(318,12013690932),(320,1017933926738911284),(321,4612235510913610194973),(329,34155991790795351010910216),(334,11074183220),(336,846774597487591476),(345,279805582297442755326731616278),(346,3210116314929654210589),(348,111225787599514504962351145),(350,1499188),(351,314473646274736963220564008998),(352,9798992004),(356,4612122917624860950560),(358,136354408931537),(359,1148536116775272598),(360,8117549295362765340820),(362,1139537163924963430),(363,4685909891720541372436),(368,1085494518420775117),(371,136904633532470),(372,8855455086004157857844),(373,136904230830120),(374,124258908332187),(379,1711436584052023325),(384,7708127775836839348035373819830280),(385,14227914836),(387,391859898973134870),(389,12684992564),(390,16980090932),(400,8191345281055680061594),(405,68623971425745345577507974570825662468),(408,122416283436329225825599492),(409,1540300897656692758),(413,8191322758109136986262),(415,127007083233413),(421,9150670555078358393045),(422,119998505593084561550655492),(423,539068416266718458408634578121970246172713),(433,1459208065542299652),(435,123709689569425),(437,1139543211640266793),(439,124258303909940),(441,16643440692),(442,1139543203117441065),(453,12027664488512367419398),(455,12027736550504854511622),(467,117112150016204),(538,4169401060402500108305),(557,16644563070),(562,4611924736697375571976),(567,1022576860013929463193937829926),(584,584376011005927966967048994868),(601,10331293683938851291156),(610,124830113842981351662739478),(611,1491011),(616,1062973771168653364),(632,1080994216388567092),(651,9372081020809457844379),(654,1013430327178862752),(655,1017926228882333748),(670,29319919473868719998107670),(679,138553499295956),(681,111225787599515054718165033),(691,819743649310629911),(708,1139534963693428788),(721,855779047694802996),(749,959370085729984564),(758,132506654711860),(761,132506654974153),(762,1261038134985129991),(766,16912449632),(778,2576128492271751832376175401181204),(779,1135039063399170220),(836,9372026980363044241609),(848,841831266642862133021270769670),(887,1769950938648330244),(888,1787965337157812228),(890,124824616366432827151122451),(891,1823994134176776196),(897,69820151992639304294129696),(898,3547445),(899,11437445226701668032534),(904,1751958533056086060),(912,3514649),(913,3547417),(917,1753174),(928,3252517),(930,1135007165749575733),(937,3481897),(939,3547433),(941,31133049971391630768676886),(942,1783483730447679532),(944,1819512527466643500),(945,1842030525603495980),(946,1720444884026351671),(960,3547447),(961,14942340130748496445506),(964,2150175606465101724096830399414301),(969,12987016787981905403921),(970,138554573168781),(980,3579082725447983857672),(983,129661279064764051601522700),(990,27112816739),(991,1878068121400131634),(994,31433842382078812738469896),(997,29319919527911915526553620),(1003,113260906021007),(1005,1896082519909613618),(1017,3514721),(1041,3481969),(1045,1860053722890649650),(1049,136354073264332),(1050,16643792929),(1054,31433842382078812067364872),(1055,32039670540121858879045636),(1074,16711024712),(1107,16107044936),(1110,123709488177287),(1118,1139529467276435661),(1122,252565762797351157964002607108),(1123,1787969188669833225),(1126,257520848017045989605989679112),(1138,9408924972110023606472),(1140,136902620020788),(1146,314473646385435442613234032681),(1151,1585389670891126816),(1164,140204712902846),(1168,1787965339640979460),(1175,1261030437799829509),(1177,136349240836228),(1211,262470492037476332790507159556),(1225,1585335794821480477),(1227,38387453493361539474243616),(1234,12618036868861838114889),(1236,15975348768584749072392),(1238,1720444885033271358),(1240,114860497212371975625351241),(1242,3468379737510031573000),(1246,3383639),(1250,3383607),(1252,2287643992258695577620),(1253,262470492295739760873408970758),(1254,3416445),(1259,131401304367238),(1266,31133049971391631775309844),(1271,1531274456680013844),(1272,3383679),(1276,1387177408264028189),(1278,122609976647877),(1279,7674638256168252833927),(1283,140204712886460),(1285,16644317280),(1287,136904230830132),(1289,3579078225696647258134),(1297,9224191745319647240246),(1298,17114808535),(1301,3416405),(1303,972894630990889096),(1305,127008023060646),(1307,3449173),(1313,139104395944149),(1316,139104395952316),(1317,139104060145843),(1320,314473646385444449260585541673),(1321,15237402456538739040278),(1322,140202833264782),(1323,38387564205347329960124424),(1324,3416373),(1328,170428463505427),(1331,3383655),(1333,9335052421375286984858),(1336,115465033918152339079282710),(1349,16711852233),(1353,15839543333),(1356,3449161),(1357,12987079838376621506589),(1359,257520848090832965900962103304),(1360,140204713033950),(1362,1724912745834758182),(1364,730469250679269276163846062086),(1367,1135039062660972740),(1371,1265541735216627734),(1374,16711950537),(1375,1040449725517127830),(1380,3514711),(1391,12987016787981905764384),(1392,1261061224729313297),(1402,436896998315450421),(1403,3394583760613008392212),(1404,16711868629),(1407,124259109470341),(1410,7159948112750666827519011227877385),(1413,119861063303365),(1414,3514697),(1420,68310359903299754909147156),(1426,1261048029784490001),(1427,911223011752229737491532685329),(1432,100062068129825),(1435,12818825270),(1438,140203706245310),(1449,3481929),(1453,2576128491667288976621953020477446),(1454,108211478896886720404004943),(1455,1261038134985228295),(1457,3910993502292410744876),(1459,34155733495842073737429012),(1463,124258572861613),(1464,31435023117833409923301384),(1466,1585335794821365789),(1469,12101573063096723341353),(1477,10920981438529343397926),(1482,4686035991410395021341),(1485,12544348966810663755796),(1489,8523409190731657134287),(1490,1013430327178879174),(1492,3468402264857574031380),(1494,279807698139001512914401435686),(1495,17114808545),(1508,12214255656),(1509,139654687866920),(1510,8892344075504450134176),(1518,8855401035659521876039),(1520,12986944728737727979552),(1522,139104865665236),(1523,140204712763580),(1526,1301576577401798660),(1530,17114832991),(1531,4612235516961259929629),(1534,1148544363783618662),(1536,14228299911),(1542,1720444885033402430),(1546,17114833111),(1549,9408979024651333779644),(1550,136354408882380),(1551,1823994134915096582),(1553,140202833576112),(1555,1261048030589878294),(1557,132506252402889),(1561,136353871487108),(1565,33853833920188962826453008),(1573,130857387614409),(1574,990910129817288852),(1575,12101532530700077023273),(1580,76473265962750964462559420),(1587,136902620020790),(1589,1148548762098712766),(1593,1531292598890307652),(1597,31435023117832310411673608),(1598,10920936402533539455012),(1599,132503903371409),(1607,139104395690171),(1612,122408425186410819356295234),(1613,119688342092277903713206338),(1617,767554863178799545422083964932),(1625,29319919527918515347783700),(1634,1148557009375371469),(1638,1531292598487629853),(1641,421967749342159459622661963987299036446724),(1647,100059182440469),(1648,1589821251701178373),(1666,15839584452),(1669,3579060196456274501661),(1678,3468379729264097099796),(1686,1387141674270367764),(1690,28412966764657727915606036),(1692,10330568524685056933917),(1694,16710549532),(1697,999917324843245639),(1698,140203907596463),(1701,4612122915423690072093),(1702,124825649627337669183201321),(1703,1148555360108077278),(1705,1148544913673674942),(1706,1148550411231813822),(1711,140203706294462),(1713,17114833069),(1721,16711950551),(1731,1013430327178879111),(1737,140202833838288),(1746,103374594950229797806350343),(1748,1135039063399170237),(1749,309519165997544756919495245870),(1750,2576128490155799620174094440783916),(1751,16711950549),(1757,38388006954232195318456352),(1761,31435023117833409923285000),(1766,131957436235919),(1767,279805884528888644087987830792),(1769,1540353673946349590),(1773,1117016417478811854),(1776,108210298305266000844955695),(1779,10330568534580795875348),(1780,140195182403647),(1782,34155954870289456265691158),(1787,106390084321065883868069917),(1795,33853833920188962826395664),(1804,1080990367828746281),(1806,732948758678933967724783665156),(1808,61147003104704681136571173945312116802),(1810,1040455223477985427),(1824,136354543165644),(1825,1022632168259496368033604354070),(1826,115154243070420634778779670),(1833,119687567288493311217205314),(1842,1040453574143393927),(1860,1711436585126027349),(1861,10920940906132697063460),(1867,886468440103921425847780302921),(1869,84931097580054907558871062),(1870,34155733486834873878609928),(1880,12101960385859286540329),(1882,1261054626384470024),(1885,12101532530700077006889),(1886,2150098843603716459575852614696964),(1888,1842020080779714564),(1895,12101532538946816909380),(1900,124826276857169123925016614),(1904,999917328065257622),(1907,210023767433310),(1918,14905446623357811671084),(1920,1000345016090395721732169203716),(1928,14610330271413866733609),(1929,119688268305299409180672066),(1940,10810300992229699100713),(1945,17614218290707897049534109230584750124),(1963,138552828133500),(1966,99135754514013029111234565),(1967,100066363441206),(1969,14093884496544566591535),(1976,16643694613),(1977,1261054627659563013),(1979,56494339993990114379708428226505752596),(1981,1085494518957334694),(1987,140204377366732),(1994,17114833121),(2006,314473646385417427662821318694),(2013,2039860),(2017,136904230830134),(2019,631424986754742959875395158166),(2020,17114734799),(2023,3837386685926659776553),(2025,2535563671855448907461402672087084),(2032,108207678867607536974618697),(2035,8892344072205713907872),(2036,1148557008099590198),(2039,140204377383128),(2041,1121519466880598216),(2043,7637857366808617689224),(2046,1117024113858846924),(2047,1139534964834541732),(2048,1139547059999383758),(2049,1148557008704356559),(2061,14905446626656480772125),(2063,314473646385417427662821318697),(2066,463918595274367017),(2070,1139528367697477686),(2074,12618036865012607639574),(2076,126450683093025),(2077,12987016787980898795549),(2078,12986944719391476154397),(2079,900819986871287831),(2085,8276094662233603991441753449431069),(2086,1010191112170163810792387452994),(2098,373829008393240583),(2100,4685981958111478079561),(2125,1824004582758588422),(2139,12987070831176427577376),(2140,132506655056079),(2144,132506319429828),(2148,14020088508101261893661),(2151,257520848090832965900962177053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614025 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19b433a88bd1ff9 0x40d414840119486 0x1c6c38c8a59137a 0x9943c940198242) (w 0x114403a824d02c2 0x178c54f40238bca 0x6246a740278702 0x242a015c57708c2)) (q (w 0x242a01dc00f01fa 0x2202021c00f1a72 0x2234444889320d2 0x41a481f81448093) (w 0x1c8c69c82e6809b 0x41a422885970fee 0x14089855d001e 0xb400a404f8006))) (q (q (w 0x13c4c18bdd01b6 0x14089855d001e 0x44c024815f0006 0x56001800f000a) (w 0x13448187191a71 0x250c4a482c302be 0x44c0248015001e 0x56001800f000a)) (q (w 0x2454024d025042d 0x3c00a8989129e 0xb0c00180050226 0x3f474d40158006) (w 0x40947e1404d9a72 0x544a08973042e 0xc00780050226 0x373c33b8b04802b)))) (q (q (q (w 0x1fdc47f86e4809f 0x36c4e48723062a 0x10e351803b0086 0x26f45338e970dc5) (w 0x2fd42cb87eb065a 0x114435180430bbe 0x6b43918aa88087 0x3dc07d87f70fd6)) (q (w 0x177c1598597219e 0x10c4858a230702 0x114426386a3001e 0xc542aa86e48087) (w 0x36c07e89c9005a 0x10c4c18bdd121e 0x1a8c0018113001e 0xb0c0014043800a))) (q (q (w 0x57c00a804300ab 0x85c8128d3c8087 0x44c00780431112 0x342a021c0050006) (w 0x40ec0d487832036 0x37b44e287f7055e 0x3f438c87231426 0x319c0af82711a72)) (q (w 0x25144a189491102 0x44c0078043122e 0xbaa021c003000a 0x3f0c0078973204a) (w 0x44c021894100bb 0x1caa021c003000a 0x352c4c3405f800a 0xb46f489c880cf))))) (q (q (q (q (w 0xe0406d80fd009a 0xc00780670bbe 0x10c02f801502be 0x546a5899a802b) (w 0xa0a00ac04300be 0x11440af8b75009e 0x244c29985df0702 0x17c00a890f1216)) (q (w 0x10c001800f098e 0x124444401580aa 0x144428d3d001e 0x24fa00ac0150006) (w 0x253444080051a96 0x240a016c0150086 0x5600a802d00aa 0x144a0805d12c5))) (q (q (w 0x2f2a00ac0150006 0x34e438c89c50e0e 0x2454007898901fa 0x3b9c056402d8aba) (w 0x1c8c11689f10fee 0xbe468e89c90e32 0x342c07e8d3905e6 0x6140a6404381b6)) (q (w 0x4940e482968093 0x1fac391870508de 0x124760904b0fee 0x1362f080db1a6a) (w 0x1b3c34a85f711e9 0x13e28d87890d96 0x1fac5b1822d08dd 0xbe40278595132e)))) (q (q (q (w 0x1c02682f105e6 0x24342638bc90bc2 0xc007890b0c36 0x131c02189151226) (w 0x229c02f8003005a 0x1e0af80150752 0xabc4c381a5042d 0x1c6418a89c51232)) (q (w 0x9c407e8d391392 0xb606d8003001e 0x15540168fe91225 0x26443c4402d8da2) (w 0x165c28d8447140e 0x1c8c11687f70b2a 0xbcc17c8d1d1392 0x342c07e8d3905e2))) (q (q (w 0x2a2c482404381b6 0x35c0168043009b 0x256a016c003098e 0xc06b802d1516) (w 0x17c00a800702be 0x5c4026400780aa 0x5400182fd1a96 0x1e02a805f000e)) (q (w 0x34f457a8a8b1105 0x1444280150006 0x1c1c10b4007800e 0x25cc38c802d938a) (w 0x28ba021c0fd001e 0x13b42f08fcf06f6 0x25cc06b8953042e 0xb43b5404d801e)))))) (q (q (q (q (q (w 0x484031804d13f2 0x36c13880fd0086 0x221c7e1800f12e6 0x54003897912c6) (w 0x4a003c003000a 0x2fc02f80d71b5e 0x4e00180070b1a 0x1c843838de71285)) (q (w 0x34b43b58773138a 0x1514119401581fa 0x14741b385af0b62 0x2184012890509d6) (w 0x64017856701f6 0x240c48580770702 0x163470c8015121a 0x3c02f84c701b6))) (q (q (w 0x4c10b82fd0006 0xc16180070006 0x5610b80028027 0x1c0098abd0005) (w 0x409455e88808027 0x2224161887b042e 0xc0028885001e 0x40b2003c0070026)) (q (w 0xb5449e90250586 0x44c06b895f001e 0xb2404f904c8027 0x32200cc077004e) (w 0x19c44440278abe 0x64431a8218805b 0x1c62017ccc51542 0x185461380df0656)))) (q (q (q (w 0x3c4c0890b0076 0x54003864d0006 0x10e02f855d098e 0x5400383750f95) (w 0x6ac021902519be 0x157400a8003001e 0x11c00c404d80be 0x40941c08027121a)) (q (w 0x5402686970086 0x6602f855d098e 0x57c81c902510f5 0xc007805f0032) (w 0x19340018865002a 0x5dc4854019800e 0x1c001800f12e6 0x40b42a3836a804f))) (q (q (w 0x1401390251212 0x9e00a805f000e 0xec13884651111 0x9c0d580771216) (w 0x3c02f80190077 0x16ba021c0150006 0x155421f84eb1ebe 0x1d6c4da8b71120a)) (q (w 0x24241c085e300ee 0x2f340064047a04a 0x13ac7f3851d0466 0x27bc5ae8f12809b) (w 0x1bc451589bd14ce 0x370c1b0871b0e32 0x241407189e5024a 0x3dc07d8567009a))))) (q (q (q (q (w 0x178c03b84c7008e 0x4094484890d0702 0xc003805f002a 0x1360ad804c808f) (w 0x27bc62784451e25 0x1f443ea8a2b16a6 0x1ce40b28b5b134a 0x3dc1b080250de2)) (q (w 0x38c3ad89e50162 0x11c026890508fa 0x40941c0890d1212 0x9c0d580430bc6) (w 0x17c2638015000e 0x219400c8003001e 0x66003864d0006 0x3c6628bfd005d))) (q (q (w 0x242c57a8955005a 0x1c001800f1312 0x4a012c05f0032 0xea400781ab198a) (w 0x351434280368027 0x26d42aa8a231616 0x834006838100ee 0x409448a8fc9166e)) (q (w 0x1c02f80150032 0x1bc43a28048804f 0xb648684c71ca6 0x1c145868ac9036d) (w 0xbe2f1880d1016 0x1a142d98fe10dc5 0x3458590c0806f 0x3ec016802f006e)))) (q (q (q (w 0x178c263802701ee 0x4c35883e9121a 0x3f2459b820d001a 0x5400c9025122a) (w 0x14001800700be 0x948128b311fe6 0x17c00180050b1a 0xec002c3a9002a)) (q (w 0x54001800f00be 0x966d789088027 0x2ebc12b86852181 0x38c4f2835b166e) (w 0x242448a8025120a 0xc0028013204a 0x5400c805f000e 0xc003864d10ca))) (q (q (w 0x3552001c0030586 0x57c0fa4005864e 0x1b5a003c2a3098e 0x3992009c6210abe) (w 0x2fb40b240158aaa 0x961968d5e8033 0x32013ce650581 0x2f843c1402d85c2)) (q (w 0xbe81e8a9b1932 0x86201bc2ed0641 0x14053403b8a96 0x55a002c8e51aa6) (w 0x312c344843b0b0a 0x138c71280328087 0xae01581b08067 0x9a023c0030501))))))) (q (q (q (q (q (q (w 0x9e243837713fa 0x7b2024caf9133d 0xc040404d81da 0xb3461984da809f) (w 0x64c07386390ce2 0x1a1406284d10922 0x323c09b8a4b0076 0x121c301818d1492)) (q (w 0x9ca02ac003061a 0x78c3a68c1f13e2 0x307426d405d98fa 0x1a341748fff021a) (w 0x388202fc003090e 0x1c2ac8531104e 0xa840678b671d3a 0x1740bf85db00be))) (q (q (w 0x2eb41bd837f070a 0xc3411a81a50496 0xa4c30d8931131a 0x223c03b85e508a2) (w 0x25ec02a8999130a 0x13c020894b00e6 0xaf2003c0030092 0x20d4003405d8006)) (q (w 0x174488807312f6 0x59c0aa40078092 0x8c09a80a110de 0x150c01d810101ce) (w 0x9ec25a85890a36 0x3ffc1508027183a 0x252c18684870bb6 0x16dc039897b0082)))) (q (q (q (w 0xb42011c003111e 0x4c4013403ba002 0xec626857f14d6 0x65c6198abf2002) (w 0x8e00184870046 0x3b45b380151265 0x121c01180cf01d6 0x1044a580551332)) (q (w 0x20d4001807312f6 0x13c039897b000e 0x60c4d040078092 0x3eec0248055000e) (w 0x63400840078006 0x1f429e40118c06 0x5600184510aba 0x400c48890251309))) (q (q (w 0x306c6b18f870072 0x57c00a89a117ce 0x13c0088999111e 0xc34039897b09ea) (w 0x267c020894b12da 0x3eea003c003000e 0x1e00380118006 0xb2011c27d0199)) (q (w 0x2bfa013c5790ade 0x3bf2016c003032e 0xe615882ad033a 0x7c201dc0030099) (w 0x20a024c9a11866 0xc5450585751866 0x115463d404d8b1a 0x42dc64d899280ab))))) (q (q (q (q (w 0x7c49087550fe6 0xa8c2638125125e 0x178c0d2815f00ee 0x1da4128401f8006) (w 0x1664017820108a6 0x1fdc08d8c7d03ae 0x1c8c53389f10ea6 0xa8c26387190e3e)) (q (w 0x178c0d2815f00ee 0xbc00f8122805f 0x7e299815f00ee 0x3458586850a3d) (w 0x3f2451281c5041a 0x7c4d08003065a 0x223c4c680071332 0xc02780411296))) (q (q (w 0x307c3ab8f00803f 0x23343fb83850052 0x114456f8dcf0f52 0x131c0d285e3003e) (w 0x13c4a580770546 0x1c299815f0082 0x1ba200fc003111e 0x18bc05386a90afa)) (q (w 0x8c16040298696 0x30cc73284db02b2 0x121c1a5802d0afe 0x2312011c0030b6e) (w 0x1c8c4f88b5f0026 0x1fdc3f580d101b2 0x179456f8dcf1d3a 0x131c34b80231332)))) (q (q (q (w 0x13c4a580770546 0x1c299815f0082 0x25b400f8985111e 0x3cc16740138006) (w 0x1fdc1bd87230246 0x26642f28adf1b9e 0x261400989a10052 0x1c0af8533003e)) (q (w 0x1044a580770546 0xc4b6888f009e 0x5ac7d689988027 0x170c26e8697009a) (w 0x1244a585e3034a 0xec020804f000e 0x25b4009897b09ba 0x5645d2401f8006))) (q (q (w 0x376c02b84b11b0e 0x137400f89851746 0x25b4243801312f6 0x14cc38140138006) (w 0xdc419401f82be 0x18c40738ddb074e 0x27144de82470c66 0x9c2f685b70e32)) (q (w 0x2614447801f12f6 0x1044a5804f204a 0x8e00180070026 0x21bc23981fd18fd) (w 0x25ec07e8023164a 0x223c2f68101003e 0x252c0099025130a 0xc003804f0082)))))) (q (q (q (q (q (w 0x7c4bd8a0b00b2 0x13c8128985111e 0x1c00980411296 0x261425c80170006) (w 0x252c0278013204a 0x5200bc0030082 0x57402a401582be 0x1e0c7998038803f)) (q (w 0x1f12011c2a3098e 0x7fc12586171526 0x26f426283330046 0x31ec38c844d138a) (w 0x1dc52b80fd0246 0x16dc557835b0bca 0x11343d7820a804f 0xccc4bb40298bf2))) (q (q (w 0x131c4e289bd1b4a 0x195475d402f8546 0x1d343d186bf1d16 0x4fc014802f1082) (w 0x34406c813d0282 0x179403b8a5701fa 0x3aec22680228053 0x26f42628b530666)) (q (w 0x1c6438f824b138a 0x3f40148de7107a 0xa62f2807714ae 0x854499802113fd) (w 0x1e546d486170bb6 0x9c014817f0b76 0x2abc1ad801f10de 0x12e44c686b1005a)))) (q (q (q (w 0x179481289850b6e 0x390407e8a0b0da2 0x544bd80770112 0x223c00b8999000e) (w 0x13c020894b0026 0xd7c011401f8006 0x861998a711946 0x15c2d4847b1ba5)) (q (w 0xf7c018854508d6 0x1b541a6402387b6 0x36ac1a7835f0cb2 0x154c01083171b5a) (w 0x12c15184c716f6 0xccc2f2807714ae 0x7fc01c402181fa 0x1440ab83150202))) (q (q (w 0x10fc22680930f06 0x25c0118e410042 0x208c1998b2710de 0x26f44f8875316a6) (w 0x24cc38c871f138a 0x33c07580ed1bce 0x544bd8a0b003e 0x263415184c714ae)) (q (w 0x26642f2902500ee 0x223c0278007002e 0x104009894b01fa 0x8c0f340158006) (w 0x37dc4bd816d08b6 0x208c3fb8b2710de 0x1c8c4de875316a6 0x1dc09187190e3e))))) (q (q (q (q (w 0x26642f29025130a 0x223c0278007002e 0x104009894b01fa 0x1e00180151342) (w 0x57c4bd80611fdd 0x5c00a89a1000e 0x4c8128985111e 0xc02780411296)) (q (w 0x1e008800306e6 0x23a2009c0cb0581 0xc50740158006 0x7e4e28e42802f) (w 0x25b2010c30d02f1 0x257406b899f0016 0x82005c003000e 0xbfc04a40218006))) (q (q (w 0x57c296871b00de 0x340ee80e68047 0x96c33a86050c0e 0x9ac0b384711fee) (w 0x494570806310de 0x3dc4010854f02be 0x16344cc888f12ba 0x267c0278023000e)) (q (w 0x25b426389990042 0x3dc4447815f05ae 0x2612006c00712ba 0x3bc0bf818f03c6) (w 0x86001800703ee 0x267c01184b3009d 0x2664006894b0042 0x1c4ae8f7102be)))) (q (q (q (w 0x362638911111e 0x860e282630409 0x8e4b680fd060d 0x2444447815f0042) (w 0x25744cc800d1342 0x41943504021800e 0x1c6c20c8a2b1736 0x12cc03b87cb0f52)) (q (w 0x2c010894b009e 0x26644c6800d1342 0x25747b8815f0a5a 0x2e488888f000e) (w 0x3608f8133156d 0xdbc1b48c1d0475 0x9f400180070b7a 0x19342c6868d0d1e))) (q (q (w 0x35343f540218006 0x326c3ce826d0716 0x3d407c89210dde 0x17840ef800d0abe) (w 0xcfc4c2861b034a 0x14b41d4898d0036 0x9e0af800712ba 0x4043088c5903c1)) (q (w 0xa6001830d000e 0x26142aa861b03bd 0x30c014804302a6 0x30040138c330582) (w 0x19342c680210542 0x21bc0b3830d02be 0x25b460a89a1086a 0x25747b8888f0a5a)))))))) (q (q (q (q (q (q (q (w 0x39a014c003000e 0x55c04c8097010a 0x261430d81df0aaa 0x65c0808c330086) (w 0x59c4d080290326 0x35c4cf896d182a 0x10d4437815f0c9a 0x25747b8888f0a5a)) (q (w 0x2444005804f000e 0x2942014c003098e 0x26c34489850c36 0x19340a98151062a) (w 0x419441f402d8da2 0x32cc1f48ce10c42 0x155460e89931b76 0xbe0af852d131a))) (q (q (w 0x30cc07880c30059 0x21bc01080270542 0x3dc4447852d086a 0xc25c800712ba) (w 0x25c09782c08043 0x30cc1a481570286 0x64c0cb829d0202 0x10d443781670042)) (q (w 0x25747b8888f0a5a 0x2f2010c003000e 0x1a5c017802105e2 0x223c7b8852d02be) (w 0x147a010c00712ba 0x1a1c08181c30676 0x37347e38b3d18d6 0x26404b81bf1466)))) (q (q (q (w 0xcb408f80f302ae 0x844d0813b0b0e 0x59c0af864d0972 0x131c488898d0052) (w 0x14b47b8843510de 0x13c003895d111e 0x57c01180030016 0x2444003895d111e)) (q (w 0x3dc429682228043 0x25740278077111e 0x2c010894b000e 0x35c089400b8022) (w 0x8e001830a8043 0x9f2013c0030541 0xc0c540298006 0xbe0018196805b))) (q (q (w 0x3872018c003021d 0xc27840378006 0xee00185a28073 0x1ea020c0030bd9) (w 0xc11540438006 0x2c00b897a8007 0x1bdc4638f5c802f 0x3f4c3b0875d06fe)) (q (w 0x12e15a88888093 0x268481280051309 0x14a002c96d1296 0x10e2398c7f0086) (w 0x381a026c1991a09 0x31f40eb815d1bc2 0x1c8c3ab8a670966 0x9dc66687cd0f86))))) (q (q (q (q (w 0x1dc4c682ab0d02 0x1464a585e3034a 0xd841988743006d 0x1d4c39084a50bea) (w 0x1de43be877f1456 0x7401b405380ee 0x1c4461d873f02ba 0x1dc63e81d70402)) (q (w 0x1a8200ec5e3034a 0x33342fa867d0426 0x1d545158a670e42 0xc6400e874f0e9a) (w 0x14dc0298051062e 0x6942f1888f1ee2 0x244cf898d098e 0x25740278c2b1296))) (q (q (w 0x7600b8d73000e 0x199c334804d040d 0xc40738349008e 0x1042db8f7b0bae) (w 0xc66b989852172 0x5740ab80f30019 0x66c021886f0fae 0x282c2ba81010062)) (q (w 0x42e44478f710a6e 0x2c00e89850082 0x1c4ae8009133e 0x308a006c0171ae6) (w 0x15cc0a382630046 0x5c6b9800d1342 0x21bc2aa8042801b 0x3dc429b81cd1752)))) (q (q (q (w 0x257407e81c1111e 0x1b441d4886512da 0x7600380091eae 0x444b690251295) (w 0x342e1804f003a 0x734437401d802e 0x8e021888f0a36 0x282c0808e410b5a)) (q (w 0x261407e80410be6 0xea4236886512da 0x223a018c0070606 0x25b44a58041856a) (w 0x13c00880070606 0x34005801d0062 0x8c6c9401d802e 0x2684236832d0af6))) (q (q (w 0x4094432895d1296 0x1cac07e8017009e 0x8e003800d003a 0x21944c2802b1341) (w 0x44002402b8752 0x74011802b009e 0x2662002c017001a 0x2442002c0050022)) (q (w 0x16002800d8022 0x1a04240836119a5 0x273466684a52192 0x80a00ec5371456) (w 0x17f2011cfd31b56 0x2600b800b0012 0x252a015c0f51d69 0x2572018c00f0066)))))) (q (q (q (q (q (w 0x35cc4c240339ae6 0x7c02d85ce8087 0x11e30d8a671db2 0xd8c37b84810945) (w 0x4a026c06500da 0x1f0c02680370036 0x1e8439f80470e9a 0x1d8438885f90f36)) (q (w 0x131c86486b70ec6 0xafc18c83170972 0x138c4c68697034a 0x14dc7b888ad0aea) (w 0x13c2f0861b111e 0xcc00480051296 0x83a009c007002e 0x4c4208e4514ce))) (q (q (w 0x6944a584e30aea 0x5c00285e10c36 0x4e00b8d73009e 0x193400980310085) (w 0x4e00b86d1000a 0x1d3c4478f710039 0x14263817f18fa 0x3b84013401d931a)) (q (w 0x16ec01e84090072 0x16cc1bd801d0b7a 0x7c2e585cf01e6 0x193400389c514ce) (w 0x69400285e50752 0x38402484a4803b 0x1d04016800106c2 0x31f45c5824b1e22)))) (q (q (q (w 0x1d343d187c30056 0x15d403b801d0e32 0x1c01984c7131a 0xc6418b861b034a) (w 0x4c2f28043203e 0x13c00b80090d2e 0x600b8d73000a 0x4324327803f1d79)) (q (w 0x223c7b885370d6e 0x263400285e5098e 0x3dc47bb401d801e 0x28dc54c83b706ba) (w 0x179400584c7108e 0x9e03b898d000a 0x74447853705ed 0x17741bd8027005b))) (q (q (w 0x30344d686190c42 0x1434b84b914c2 0x2400380170066 0x400785b70026) (w 0x13c0cd89f1138a 0x2e5409c8af68063 0x3dc424086f50a6e 0x1a5c027801d111e)) (q (w 0x5c01980130012 0xaa418b800f000e 0x760008031054a 0x426c24c87bd0fb5) (w 0x1c8c54c8121076e 0xdec00e884d108e 0x1a5c26386190bba 0x170c00285e50012))))) (q (q (q (q (w 0x1c00b80330b6e 0x66c009800100ee 0xa94154804f0346 0x1074627401d8062) (w 0x2d4c4d88f770886 0x48438d871f1456 0x1ada01cc0770bca 0x1ef42fd882b092e)) (q (w 0x38406a909b1d7a 0x6201ec1a30072 0x3dcc0918b2701ba 0x2a64411802b0242) (w 0x211c42487230eae 0x7436b803d109a 0xc418b82a9054a 0x12e400584c70346))) (q (q (w 0x142f280090d2e 0x5c019898d0b86 0x40078077000e 0x664f88013009e) (w 0x2d4c5c58653035d 0x12843e687c90eae 0x1ada00ec5e506c2 0x1bc43b08f130bf6)) (q (w 0x38400e40318dee 0x1e741c78026803b 0x9dc00e86ef0062 0xaac31080f90d02) (w 0x30344d68f630562 0x13c25c84c714c2 0x170c00480050d2e 0x4c000800f131a)))) (q (q (q (w 0x271400380170066 0xb02013c01913e2 0xa673285170052 0x74619847b02a6) (w 0xc200ec00f0036 0x3f4a01ec0f501f2 0x1d4c24f8b8b0496 0x48438d871f1456)) (q (w 0xabc3408f7100ee 0x263400284c7007a 0xfe7948036807b 0xf442687571716) (w 0x1ac43688621003a 0x142f280090d2e 0x1c019898d0b6e 0x282c009804f00ee))) (q (q (w 0x400785750016 0xc5400c89c5002e 0x760138319062e 0x5d43e68f111351) (w 0xa2021c82b0942 0x54c153804308f6 0xd840708c330072 0x12e436884c70036)) (q (w 0x16dc2e185e50d62 0x1dc0038033131a 0x2c5058013009e 0x5c000800f0aea) (w 0x9c18b83150032 0x1a5c4f8801d0dae 0x196200dc0050012 0x1d5c41381d50006))))))) (q (q (q (q (q (w 0x10741dc87ad161a 0x179400d803d0886 0x1dc00380170066 0x40078013009e) (w 0xc6418b8019138a 0x27c400e86d7004e 0xe00280090d2e 0x6bc767844d1eed)) (q (w 0x1d0401b836101c2 0x28dc54c8b8b1e22 0xc42688470eae 0x9c18b801d0dae) (w 0x2c26389f10032 0x179400486970972 0x5c019898d000a 0x40078077000e))) (q (q (w 0xb2001c013009e 0x110c0114019801e 0x3840d784a518e6 0xae4018401b86c2) (w 0x68c2f2801b1d7a 0x350c250401d833a 0x8e1b080e1076e 0x20fc26d84431d61)) (q (w 0x1bdc3de87bf08f6 0x1e0415680f30046 0x1a5c606885b10a6 0x9dc18b80770bca) (w 0x131c0d18019003a 0x1f0c2ba898d0b86 0xc0438c802b103a 0x1a5c00188410f46)))) (q (q (q (w 0x2400380170066 0x1794000800f00ee 0x6602780050026 0x313c4e5849b0069) (w 0x194c74486b71d76 0x179434b86210ca2 0x179400d803e803b 0x6e5c5824900ee)) (q (w 0x9dc18b8aa50ec9 0x645c5801d0036 0x1e8c3e1881d0056 0xc42087190e9a) (w 0x4007898d00ee 0x2434b80330026 0x142638007009e 0x845f24001802e))) (q (q (w 0x2af44ae40039eae 0x112004c007127a 0x6600f80138f86 0x30341bd861903d5) (w 0x27144f88a530562 0xc4b680fd0026 0x5c000804f0012 0x2fdc447401b800e)) (q (w 0x26f404783331b56 0x3f423e8697098e 0x14004800312da 0xc5c00380170002) (w 0x25b4009801b0632 0x2af400b80010012 0x544a54003802e 0x44b640038006))))) (q (q (q (w 0x24020895c8013 0x260038003009e 0x1cac812804b12a9 0x1c0278009001e) (w 0x30ca000c0030002 0xe03c8b19005e 0x6544eb8c3314a9 0x1fc0f38e650076)) (q (w 0x1a1434386950006 0x282c012832d175e 0x25744478f710a6e 0x26847ca85fd0ae6) (w 0x14326800112f6 0x62001c00b000e 0x6942f080250c32 0x3f4027895d130a))) (q (w 0x25ec00189a112da 0x1c00580050002 0x13cc1b48b6e8013 0x3fbc196807f03ce) (w 0x26842bd80090b6e 0x2c003897b0006 0x4400080050c9a 0x5d001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h12 h15 h28 h32 h44 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R Z2778 u50 50)⟩,⟨⟨Z180,(R Z3949 u78 78),Z180,Z180⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,(R Z1521 u32 32),(R u37 Z2285 37),Z3335⟩,⟨⟨Z894,Z4148,Z894,Z894⟩,Z1773,(R u79 Z2424 79),Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2814⟩,⟨⟨(R u79 Z346 79),Z3991,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1339 u122 122),(R (R Z2141 u44 44) u58 58),Z3129⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4084,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u96 Z1583 96),Z2333,Z3437⟩,⟨⟨Z943,(R Z4166 u60 60),Z943,Z943⟩,Z1813,Z2472,Z3651⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,(R u85 Z1171 85),Z2016,Z2852⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u92 Z1425 92) 96),(R (R Z2193 u44 44) u59 59),Z3192⟩,⟨⟨Z684,Z4105,Z684,Z684⟩,(R u96 (R u92 Z1638 92) 96),Z2358,Z3491⟩,⟨Z985,Z1853,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3694⟩⟩,⟨⟨⟨Z139,Z3902,Z139,Z139⟩,(R u96 Z1222 96),Z2045,(R Z2884 u64 64)⟩,⟨⟨(R u12 Z474 12),Z4033,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1475 85),Z2252,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z792,Z4123,Z792,Z792⟩,Z1727,Z2394,Z3524⟩,⟨Z1027,(R u101 Z1894 101),Z2654,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),(R u101 Z1937 101),Z2793⟩,⟨⟨(R Z191 u76 76),(R Z3954 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1293,(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,Z1533,Z2299,Z3372⟩,⟨⟨(R Z906 u50 50),Z4153,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1785,(R u79 Z2428 79),Z3603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1985 101),Z2826⟩,⟨⟨Z379,Z3995,Z379,Z379⟩,Z1358,Z2154,(R u121 Z3143 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4090,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u96 (R u79 Z1587 79) 96),Z2340,Z3446⟩,⟨Z954,Z1818,Z2483,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,Z2020,Z2856⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 (R u92 Z1433 92) 96),Z2198,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z694,Z4110,Z694,Z694⟩,(R (R u96 Z1656 96) u128 128),Z2369,Z3505⟩,⟨Z992,Z1866,(R Z2615 u59 59),Z3712⟩⟩,⟨⟨⟨Z151,Z3908,Z151,Z151⟩,Z1227,Z2051,Z2895⟩,⟨⟨Z484,Z4038,Z484,Z484⟩,(R u85 Z1487 85),Z2260,(R Z3263 u123 123)⟩,⟨⟨(R u79 Z812 79),Z4128,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u114 Z1750 114),(R Z2408 u15 15),Z3550⟩,⟨(R u21 Z1048 21),Z1905,(R u37 (R u21 Z2716 21) 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u114 Z2797 114)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z3959 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R (R Z1311 u28 28) u58 58),Z2112,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z558,(R Z4062 u60 60),Z558,Z558⟩,Z1544,(R u101 Z2313 101),Z3401⟩,⟨⟨(R u114 Z925 114),Z4158,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1796,(R (R Z2456 u44 44) u64 64),Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u101 Z1995 101),Z2838⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R (R Z1366 u28 28) u59 59),(R Z2166 u122 122),Z3158⟩,⟨⟨(R u79 Z657 79),(R Z4097 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1592,Z2344,Z3454⟩,⟨Z962,Z1831,(R Z2487 u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1206 u32 32),Z2028,Z2863⟩,⟨⟨(R u12 Z460 12),Z4023,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1447,Z2211,Z3211⟩,⟨⟨(R u79 Z772 79),Z4114,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2379 u78 78),Z3510⟩,⟨(R Z1010 u28 28),(R Z1870 u116 116),Z2636,Z3718⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3917,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1239 57),Z2056,(R Z2909 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4043,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1500,(R Z2271 u76 76),Z3321⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4132,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u114 Z1755 114),Z2413,Z3568⟩,⟨(R u85 Z1061 85),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2806⟩,⟨⟨(R u79 Z334 79),Z3983,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1316 92),Z2126,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z576 12),Z4080,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1571,Z2325,Z3432⟩,⟨⟨Z930,(R Z4162 u60 60),Z930,Z930⟩,Z1800,(R (R Z2461 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u101 Z1999 101),Z2842⟩,⟨⟨(R u1 Z411 1),Z4009,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1375 92),Z2170,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z674,Z4101,Z674,Z674⟩,(R u79 Z1598 79),Z2349,Z3471⟩,⟨Z980,(R Z1843 u44 44),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1217 96),Z2034,(R Z2880 u64 64)⟩,⟨⟨(R u12 Z470 12),Z4028,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1461 21),(R Z2221 u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z776 79),Z4119,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2385,Z3517⟩,⟨(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),(R (R Z2644 u116 116) u123 123),Z3724⟩⟩,⟨⟨⟨Z173,(R Z3944 u78 78),Z173,Z173⟩,(R u57 Z1251 57),Z2060,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z520 12),(R Z4047 u60 60),(R u12 Z520 12),(R u12 Z520 12)⟩,Z1517,Z2276,Z3327⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4137,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1760,(R u79 Z2417 79),Z3574⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),Z2767,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u114 Z2790 114)⟩,⟨⟨Z183,(R Z3950 u78 78),Z183,Z183⟩,(R u121 Z1280 121),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z538 u15 15),Z4053,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1524 u32 32),(R u37 Z2287 37),Z3337⟩,⟨⟨Z895,Z4150,Z895,Z895⟩,Z1774,Z2425,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u37 Z1972 37),Z2815⟩,⟨⟨(R Z349 u69 69),Z3992,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1341,(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4085,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u96 Z1584 96),Z2335,Z3439⟩,⟨⟨Z944,Z4167,Z944,Z944⟩,Z1814,Z2474,Z3652⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,Z1180,Z2017,Z2853⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 (R u92 Z1427 92) 96),(R (R Z2194 u44 44) u59 59),Z3193⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,(R u96 (R u92 Z1643 92) 96),Z2361,Z3495⟩,⟨Z988,Z1855,Z2594,Z3707⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u96 Z1223 96),Z2046,(R Z2885 u64 64)⟩,⟨⟨(R u12 Z475 12),Z4034,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1478 85),Z2254,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u12 Z795 12),Z4124,(R u12 Z795 12),(R u12 Z795 12)⟩,(R Z1735 u50 50),Z2399,Z3525⟩,⟨(R u92 Z1029 92),(R u101 Z1895 101),Z2657,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),Z2794⟩,⟨⟨(R Z270 u5 5),(R Z3955 u78 78),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1294,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z555 79),Z4058,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u96 Z1537 96),(R u101 Z2304 101),Z3375⟩,⟨⟨(R Z908 u50 50),Z4154,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1787,Z2429,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u101 Z1986 101),Z2829⟩,⟨⟨Z400,Z3996,Z400,Z400⟩,(R (R Z1363 u28 28) u59 59),Z2156,(R u121 Z3144 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4092,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u96 Z1588 96),Z2341,Z3447⟩,⟨Z956,Z1819,(R Z2484 u128 128),Z3658⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1195,Z2022,Z2858⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1435 92),Z2200,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z697,(R Z4111 u60 60),Z697,Z697⟩,(R u37 (R u1 Z1666 1) 37),Z2372,Z3506⟩,⟨Z993,(R Z1867 u116 116),(R Z2616 u59 59),Z3713⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3909,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u96 Z1228 96),Z2052,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z495,Z4039,Z495,Z495⟩,(R u85 Z1490 85),Z2261,Z3317⟩,⟨⟨(R u96 (R u79 Z813 79) 96),Z4129,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,(R u114 Z1752 114),Z2409,Z3563⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z1957,(R u114 Z2798 114)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3960 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1312 u28 28) u58 58),Z2117,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z562 u76 76),Z4063,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1551 u78 78),(R u101 Z2317 101),Z3408⟩,⟨⟨(R u114 Z927 114),Z4159,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1797,(R Z2457 u44 44),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2839⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,(R u92 Z1369 92),(R Z2167 u122 122),Z3168⟩,⟨⟨(R u79 Z660 79),(R Z4098 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u79 Z1595 79),Z2345,Z3456⟩,⟨Z969,(R Z1839 u44 44),Z2488,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),Z2029,Z2869⟩,⟨⟨(R u12 Z462 12),Z4024,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u21 Z1449 21),(R Z2217 u123 123),Z3227⟩,⟨⟨(R u79 Z773 79),Z4115,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2381 u78 78),Z3512⟩,⟨(R Z1011 u28 28),(R u37 Z1875 37),Z2639,Z3719⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3941 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u57 Z1242 57),Z2057,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1506,(R Z2273 u76 76),Z3322⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4134,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1756,Z2414,Z3569⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2811⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1325 92),Z2135,(R u57 Z3112 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4081,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R (R Z1574 u15 15) u32 32),Z2329,Z3433⟩,⟨⟨Z936,Z4163,Z936,Z936⟩,Z1801,Z2462,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z2849⟩,⟨⟨(R u1 Z417 1),Z4010,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1393 u123 123),Z2181,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z677,Z4102,Z677,Z677⟩,(R u79 Z1599 79),Z2351,Z3472⟩,⟨Z981,(R Z1844 u44 44),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2042,(R Z2881 u64 64)⟩,⟨⟨(R u12 Z471 12),Z4030,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1462 21),(R Z2222 u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z777,Z4120,Z777,Z777⟩,Z1712,Z2387,Z3519⟩,⟨(R u92 Z1017 92),(R u101 Z1889 101),(R (R Z2645 u116 116) u123 123),Z3733⟩⟩,⟨⟨⟨Z174,(R Z3945 u78 78),Z174,Z174⟩,(R u121 Z1268 121),Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u12 Z521 12),Z4048,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1518,(R u37 Z2278 37),Z3328⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4138 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1765,(R u79 Z2418 79),Z3575⟩,⟨(R u85 Z1068 85),(R u37 Z1915 37),Z2768,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u114 Z2791 114)⟩,⟨⟨Z186,(R Z3951 u78 78),Z186,Z186⟩,Z1282,(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z550 79),Z4054,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 Z1527 96),(R u37 Z2291 37),Z3339⟩,⟨⟨Z897,(R Z4151 u60 60),Z897,Z897⟩,Z1775,(R u79 Z2426 79),Z3598⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1129,(R u37 Z1974 37),Z2823⟩,⟨⟨Z366,Z3993,Z366,Z366⟩,Z1352,(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z4086,(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R u96 (R u79 Z1585 79) 96),Z2336,Z3443⟩,⟨Z945,Z1815,Z2479,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,Z2018,Z2854⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1429 92),(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨⟨Z689,Z4108,Z689,Z689⟩,(R u96 (R u92 Z1644 92) 96),Z2366,Z3500⟩,⟨Z989,Z1862,Z2598,Z3708⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3906,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u96 Z1225 96),Z2048,Z2888⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R u85 Z1482 85),Z2255,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R (R Z801 u15 15) u32 32),Z4126,(R (R Z801 u15 15) u32 32),(R (R Z801 u15 15) u32 32)⟩,(R Z1737 u50 50),(R Z2404 u15 15),Z3545⟩,⟨(R Z1038 u116 116),(R u101 Z1898 101),Z2666,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),Z2795⟩,⟨⟨Z286,(R Z3957 u78 78),Z286,Z286⟩,(R Z1309 u28 28),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z556 79),Z4059,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u96 Z1539 96),(R u101 Z2310 101),Z3380⟩,⟨⟨(R u114 Z922 114),(R Z4156 u60 60),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1788,Z2435,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u101 Z1987 101),Z2832⟩,⟨⟨Z401,Z3997,Z401,Z401⟩,(R (R Z1364 u28 28) u59 59),Z2161,(R u121 Z3150 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4095,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u96 (R u79 Z1589 79) 96),Z2342,Z3451⟩,⟨Z957,Z1822,(R Z2485 u128 128),Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2023,Z2859⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u96 (R u92 Z1438 92) 96),Z2201,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z751 79),Z4112,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2377 u78 78),Z3508⟩,⟨Z999,(R Z1868 u116 116),(R Z2618 u59 59),Z3715⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3911,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1231,Z2054,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,(R u85 Z1493 85),Z2263,Z3318⟩,⟨⟨(R u96 Z823 96),(R Z4130 u60 60),(R u96 Z823 96),(R u96 Z823 96)⟩,Z1753,Z2411,Z3564⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z1958,Z2799⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,(R Z1313 u58 58),Z2122,Z3105⟩,⟨⟨(R u12 Z566 12),Z4064,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1553,(R u101 Z2320 101),Z3417⟩,⟨⟨(R u114 Z928 114),Z4160,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1798,(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z2840⟩,⟨⟨Z405,Z4004,Z405,Z405⟩,(R u92 Z1370 92),(R Z2168 u122 122),Z3178⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4099,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u79 Z1596 79),Z2346,Z3458⟩,⟨Z971,(R Z1840 u44 44),(R Z2511 u50 50),Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2030,Z2875⟩,⟨⟨(R u12 Z463 12),Z4025,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u21 Z1452 21),(R Z2219 u123 123),Z3231⟩,⟨⟨(R u79 Z774 79),Z4117,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u101 (R u65 Z1698 65) 101),Z2382,Z3514⟩,⟨(R Z1013 u28 28),(R u37 Z1879 37),(R (R Z2641 u116 116) u123 123),Z3721⟩⟩,⟨⟨⟨Z160,(R Z3942 u78 78),Z160,Z160⟩,(R u57 Z1245 57),Z2058,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u12 Z515 12),Z4045,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1507,(R Z2274 u76 76),Z3323⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4135,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u114 Z1757 114),(R u79 Z2415 79),Z3570⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2812⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,(R u92 Z1328 92),(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z4082,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R (R Z1577 u15 15) u32 32),Z2330,Z3434⟩,⟨⟨Z941,Z4164,Z941,Z941⟩,Z1808,Z2466,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3869,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),Z2009,Z2850⟩,⟨⟨(R u1 Z421 1),(R Z4011 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1421 92) 96),Z2188,(R Z3183 u58 58)⟩,⟨⟨Z682,Z4103,Z682,Z682⟩,(R u96 (R u92 Z1633 92) 96),Z2354,Z3473⟩,⟨Z982,Z1846,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3677⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1219 96),Z2043,Z2882⟩,⟨⟨(R u12 Z472 12),(R Z4031 u60 60),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u21 Z1467 21),Z2250,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z788 12),(R Z4121 u60 60),(R u12 Z788 12),(R u12 Z788 12)⟩,Z1723,Z2388,Z3521⟩,⟨(R u92 Z1020 92),(R u101 Z1890 101),(R Z2646 u123 123),Z3735⟩⟩,⟨⟨⟨Z177,(R Z3947 u78 78),Z177,Z177⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z522 12),Z4049,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1519,(R u37 Z2281 37),Z3331⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4139,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1770,Z2420,Z3577⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1931,Z2769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u114 Z2792 114)⟩,⟨⟨(R Z188 u76 76),(R Z3952 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1288,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z551 79),Z4055,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 Z1530 96),(R u37 Z2296 37),Z3341⟩,⟨⟨Z900,Z4152,Z900,Z900⟩,Z1782,(R u79 Z2427 79),Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z1983,Z2824⟩,⟨⟨Z378,Z3994,Z378,Z378⟩,Z1353,Z2145,(R u121 Z3138 121)⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,(R u96 Z1586 96),Z2339,Z3445⟩,⟨Z946,Z1817,(R Z2482 u128 128),Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,Z2019,Z2855⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 (R u92 Z1431 92) 96),(R Z2196 u59 59),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z693,Z4109,Z693,Z693⟩,(R u96 (R u92 Z1649 92) 96),Z2367,Z3501⟩,⟨Z990,(R Z1865 u116 116),Z2610,Z3710⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3907,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u96 Z1226 96),Z2049,Z2889⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,(R u85 Z1484 85),Z2257,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4127,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,Z1749,(R Z2406 u15 15),Z3547⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u114 Z2796 114)⟩,⟨⟨Z289,(R (R Z3958 u60 60) u78 78),Z289,Z289⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z557 79),Z4061,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u96 Z1541 96),(R u101 Z2311 101),Z3395⟩,⟨⟨(R u114 Z924 114),(R Z4157 u60 60),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1791,Z2439,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u101 Z1988 101),Z2837⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,(R (R Z1365 u28 28) u59 59),(R Z2164 u122 122),Z3155⟩,⟨⟨(R u79 Z656 79),Z4096,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u79 Z1591 79),Z2343,Z3452⟩,⟨Z959,Z1830,(R Z2486 u128 128),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u32 32),Z2025,Z2862⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,(R u92 (R Z1444 u76 76) 92),Z2205,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u79 Z771 79),Z4113,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2378 u78 78),Z3509⟩,⟨Z1001,(R Z1869 u116 116),(R Z2619 u59 59),Z3716⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z3915 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1235,Z2055,(R Z2908 u116 116)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4041,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1496,Z2266,Z3319⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4131,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u114 Z1754 114),(R u79 Z2412 79),Z3566⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2803⟩,⟨⟨(R u79 Z331 79),Z3982,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1314 u28 28) u58 58),Z2124,(R u57 Z3106 57)⟩,⟨⟨(R u12 Z567 12),Z4079,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1566,(R u101 Z2322 101),Z3427⟩,⟨⟨(R u114 Z929 114),Z4161,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1799,(R (R Z2460 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2841⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,(R u92 Z1372 92),(R Z2169 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z672,Z4100,Z672,Z672⟩,Z1597,Z2348,Z3470⟩,⟨Z972,(R Z1842 u44 44),(R u121 (R u114 Z2516 114) 121),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1216 96),Z2031,Z2878⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,(R u21 Z1456 21),(R Z2220 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z775 79),Z4118,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u101 (R u65 Z1703 65) 101),Z2383,Z3515⟩,⟨(R Z1014 u28 28),(R u37 Z1880 37),(R (R Z2642 u116 116) u123 123),Z3722⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3943 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1248 57),Z2059,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z516 12),Z4046,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1510,(R Z2275 u76 76),Z3325⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4136,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u114 Z1758 114),Z2416,Z3572⟩,⟨(R u85 Z1065 85),(R u37 Z1912 37),Z2753,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2813⟩,⟨⟨(R u79 Z343 79),Z3986,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1331,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4083,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R u96 (R u79 Z1582 79) 96),Z2332,Z3436⟩,⟨⟨Z942,(R Z4165 u60 60),Z942,Z942⟩,Z1811,Z2468,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3872,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2011,Z2851⟩,⟨⟨Z429,(R Z4012 u60 60),Z429,Z429⟩,(R u92 Z1424 92),(R (R Z2191 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z683,Z4104,Z683,Z683⟩,(R u96 (R u92 Z1637 92) 96),Z2356,Z3488⟩,⟨Z983,Z1849,(R (R u114 Z2592 114) u122 122),Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,Z2044,(R Z2883 u64 64)⟩,⟨⟨(R u12 Z473 12),Z4032,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1470,Z2251,(R Z3237 u59 59)⟩,⟨⟨(R u12 Z790 12),Z4122,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1725,Z2390,Z3522⟩,⟨(R u92 Z1026 92),(R u101 Z1891 101),Z2653,Z3737⟩⟩,⟨⟨⟨Z179,(R Z3948 u78 78),Z179,Z179⟩,(R u121 Z1274 121),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,Z1520,(R u37 Z2284 37),Z3333⟩,⟨⟨Z883,Z4140,Z883,Z883⟩,Z1771,(R u79 Z2421 79),Z3578⟩,⟨Z1076,(R u101 Z1932 101),(R Z2776 u50 50),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
