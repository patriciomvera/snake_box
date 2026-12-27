import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2743075 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482905) (lf 140752589668512) (lf 3391797)) (node (lf 1812127763) (lf 15369576645) (lf 68726792429645) (lf 3506535)) (node (lf 87971467526284) (lf 1695823) (lf 2056439) (lf 15771828248)) (node (lf 1532079) (lf 1540282755446358086) (lf 141304359002337) (lf 16912449571))) (node (node (node (lf 4630814725) (lf 131954818023496) (lf 4630814725) (lf 4630814725)) (lf 4362510365) (lf 1044961022799544484) (lf 3227973)) (node (lf 10537345173) (lf 113812943986823) (lf 1957999) (lf 3539313)) (node (lf 1466531) (lf 13893165199) (lf 17114783959) (lf 126454307012636)) (node (lf 7449468967) (lf 6376087635) (lf 3162371) (lf 131952670539816))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 11732417495893935505438) (lf 9076870068535266164902) (lf 3260747)) (node (lf 10256777031044682629126) (lf 114912455614661) (lf 140203773452495) (lf 3441023)) (node (lf 8412526037914533249156) (lf 101553310987325458780586000) (lf 17114816699) (lf 15301640222)) (node (lf 62125695639569) (lf 69825498701911) (lf 3375385) (lf 139650057355316))) (node (node (node (lf 40134926016521) (lf 17046683755) (lf 40134926016521) (lf 40134926016521)) (lf 680003) (lf 15638012073) (lf 3408225)) (node (lf 10805780631) (lf 1794253) (lf 141303419363565) (lf 139647641436176)) (node (lf 1333091880732508196) (lf 1728595) (lf 1720444884832075838) (lf 1597603)) (node (lf 3557072917) (lf 140202699612375) (lf 3375401) (lf 109964048269376)))) (node (node (node (node (lf 1204359) (lf 1597547) (lf 1204359) (lf 1204359)) (lf 864791196094234776) (lf 6913040483) (lf 3211583)) (node (lf 14161191059) (lf 15369543813) (lf 110016824868412175078228012) (lf 3342701)) (node (lf 88521223381137) (lf 6375989319) (lf 2056419) (lf 10469228572)) (node (lf 7315267629) (lf 122609976631495) (lf 17249067201) (lf 98967321215016))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 8389140509) (lf 61029808136231) (lf 3227975)) (node (lf 12147990677) (lf 127008023109831) (lf 69826572574799) (lf 3449251)) (node (lf 55528357437477) (lf 8781650092566125265038) (lf 16577650871) (lf 139648446742556)) (node (lf 16040452263) (lf 68725987057755) (lf 3252619) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 15772450916) (lf 13355901063) (lf 13355901063)) (lf 140200686117039) (lf 128108608659657) (lf 3293521)) (node (lf 118209782145159) (lf 128106595131529) (lf 8855513644349823500462) (lf 83572547584016)) (node (lf 10846892702916925472774) (lf 132506252353743) (lf 8389501021) (lf 16912449566)) (node (lf 132503030849681) (lf 69825498701855) (lf 3490073) (lf 13423263816))) (node (node (node (lf 110510650499205) (lf 139654889193596) (lf 110510650499205) (lf 110510650499205)) (lf 1728707) (lf 876643) (lf 3514795)) (node (lf 32437673631771) (lf 1679437) (lf 9445818464107210014896) (lf 10939990040)) (node (lf 11342766245) (lf 1794259) (lf 141304358953199) (lf 14362632278)) (node (lf 99517749035156) (lf 1144037465621479630) (lf 3506473) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 4228341811) (lf 59930162274341) (lf 3375425)) (node (lf 15944596496389) (lf 56630687899719) (lf 139104396091597) (lf 3309935)) (node (lf 123708011454621) (lf 7449731087) (lf 1859763) (lf 12215091228)) (node (lf 15906218149) (lf 1108007568553951382) (lf 17249050817) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 1564735) (lf 131407277777095) (lf 3408201)) (node (lf 17044108140563) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 55528894341157) (lf 62128917192783) (lf 8523849851) (lf 12080021534)) (node (lf 26941189333009) (lf 68725987057693) (lf 3350935) (lf 117659824472116))) (node (node (node (lf 22541666164743) (lf 15435915366) (lf 22541666164743) (lf 22541666164743)) (lf 4362592305) (lf 15638257865) (lf 3473751)) (node (lf 1253401) (lf 1044949476249747592) (lf 62129856946225) (lf 12214992912)) (node (lf 127005875364007) (lf 114912724066449) (lf 140754468946156) (lf 12080021539)) (node (lf 1466419) (lf 69825364418639) (lf 3326235) (lf 15436529766))) (node (node (lf 95118293082253) (lf 42336097181701) (lf 1925347) (lf 3424613)) (node (lf 120407060603027) (lf 6241755205) (lf 9445818463007429755056) (lf 105563317338136)) (node (lf 385069) (lf 14698569875) (lf 9445881521099734106334) (lf 15302156388)) (node (lf 12282290327) (lf 1585320401457348688) (lf 3244331) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 8389140539) (lf 1603340847750348836) (lf 3506497)) (node (lf 10182836931262867980292) (lf 98530627489893313900199942) (lf 130307497500845) (lf 3441009)) (node (lf 417827) (lf 16040730831) (lf 2023655) (lf 109961632350236)) (node (lf 4228259887) (lf 6376104027) (lf 17248952545) (lf 125355600674856))) (node (node (node (lf 4764803079) (lf 126458870415456) (lf 4764803079) (lf 4764803079)) (lf 69823350956079) (lf 9076870068535266394310) (lf 3539273)) (node (lf 47830433718279) (lf 1477224663142154308) (lf 132507192058063) (lf 3539325)) (node (lf 125905424130181) (lf 62128917192777) (lf 17114833147) (lf 1597470)) (node (lf 62125695672361) (lf 1826911) (lf 3178773) (lf 12080472116))) (node (node (node (lf 40133852209157) (lf 16107044971) (lf 40133852209157) (lf 40133852209157)) (lf 17248559265) (lf 15638241481) (lf 3277149)) (node (lf 153933305790484) (lf 745539) (lf 1657386792662171696) (lf 125353990062096)) (node (lf 1384489) (lf 132506252353737) (lf 2089087) (lf 12885426211)) (node (lf 12550856883) (lf 140202833862875) (lf 3211559) (lf 16912924796))) (node (node (lf 7674638256168252850316) (lf 11953940561512599404548) (lf 62129722662989) (lf 3359079)) (node (lf 6241361941) (lf 15906513101) (lf 811091) (lf 123155503644696)) (node (lf 1433773) (lf 14094467220) (lf 9445881518900173848766) (lf 1335403)) (node (lf 1499305) (lf 193520556802128) (lf 3178801) (lf 14362001475))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 1581225) (lf 1153045214564843680) (lf 3473717)) (node (lf 10134659219) (lf 13490495621) (lf 68726792429613) (lf 3539303)) (node (lf 10551960982613777399830) (lf 5436465223) (lf 2023651) (lf 131951596797976)) (node (lf 1925295) (lf 1540282755446358038) (lf 141304359002305) (lf 16912769148))) (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 8389140533) (lf 1062975421309026468) (lf 3293509)) (node (lf 10268876933) (lf 127008023060679) (lf 69826572574823) (lf 3359091)) (node (lf 1859747) (lf 16040845519) (lf 17114783927) (lf 10469859356)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3187075) (lf 138549740404776))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 11732696719070832476190) (lf 9076870067985174806694) (lf 3293515)) (node (lf 118207768879239) (lf 128106595147973) (lf 140203773452463) (lf 3473791)) (node (lf 1368103) (lf 123709085573321) (lf 16846119099) (lf 15435874334)) (node (lf 62126769446929) (lf 53332690001951) (lf 3408153) (lf 12886392896))) (node (node (node (lf 40134926082057) (lf 17047576702) (lf 40134926082057) (lf 40134926082057)) (lf 811075) (lf 8855486620552901755048) (lf 3440993)) (node (lf 10805780629) (lf 1794255) (lf 132507192074417) (lf 85772107743256)) (node (lf 1333088032240467976) (lf 6107619411) (lf 1720444884831944766) (lf 13422362659)) (node (lf 1387137825643986964) (lf 140202699579599) (lf 3408169) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 516155) (lf 15504023779) (lf 3277119)) (node (lf 1220629) (lf 8412634141899923931268) (lf 139104396091621) (lf 3211631)) (node (lf 123705863938201) (lf 7449731143) (lf 2056403) (lf 10940022812)) (node (lf 368677) (lf 118211661586583) (lf 141304358904001) (lf 12215189544))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 3557138461) (lf 1612349146651181126) (lf 3293511)) (node (lf 12147925125) (lf 127008023044231) (lf 69826572574767) (lf 3187075)) (node (lf 29139809902597) (lf 1712209) (lf 2105577) (lf 286750)) (node (lf 16040583343) (lf 53332555816989) (lf 3260675) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 131956697071716) (lf 13356032135) (lf 13356032135)) (lf 140200551866551) (lf 128108608659625) (lf 3359063)) (node (lf 819738705199775878) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 10939924496)) (node (lf 10847144907794593103878) (lf 123709085573265) (lf 1711436586065690716) (lf 17046683678)) (node (lf 132504104607917) (lf 69825364451415) (lf 3522841) (lf 14362787926))) (node (node (lf 110512261177481) (lf 1859779) (lf 1007723) (lf 3539297)) (node (lf 50029725442067) (lf 5436448837) (lf 8892402629997261095088) (lf 92369177608216)) (node (lf 11879653543) (lf 1728659) (lf 141304358887647) (lf 15033172003)) (node (lf 12282388647) (lf 1144037465621446862) (lf 3522857) (lf 12885778496)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 16845889723) (lf 1603340847750594628) (lf 3408193)) (node (lf 29139004497941) (lf 47833655336967) (lf 139104396091565) (lf 3342703)) (node (lf 123708011454609) (lf 100949364644900102929432590) (lf 1728691) (lf 105563585773596)) (node (lf 15906218125) (lf 1108003719927611542) (lf 141304224686305) (lf 109962437656616))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 35738356244511) (lf 128108608413863) (lf 3424585)) (node (lf 47830433718291) (lf 1646665) (lf 110621361578709332567638062) (lf 3416479)) (node (lf 55528894275589) (lf 53331750395977) (lf 8389615707) (lf 1490974)) (node (lf 62125695688745) (lf 12839492374438441861148) (lf 3547567) (lf 123157382692916))) (node (node (node (lf 40133852209159) (lf 131956831289446) (lf 40133852209159) (lf 40133852209159)) (lf 175926223028272) (lf 15638257833) (lf 3490135)) (node (lf 13745439023113) (lf 1044949476249731208) (lf 62129856716849) (lf 105562780467216)) (node (lf 127005875298439) (lf 132506252353741) (lf 17181942010) (lf 12080930868)) (node (lf 3959857203) (lf 69825364418591) (lf 3359007) (lf 1491051))) (node (node (lf 112710479126669) (lf 55530236715013) (lf 2056427) (lf 3457381)) (node (lf 119859250946194) (lf 7315497029) (lf 1007715) (lf 10201096216)) (node (lf 368675) (lf 1720516) (lf 9445881521099734106302) (lf 15435874339)) (node (lf 9076653868811560468630) (lf 193520556818524) (lf 3260715) (lf 139650862661696)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 3959857181) (lf 130307766132933) (lf 3522881)) (node (lf 10268876947) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 3457393)) (node (lf 811043) (lf 14027448463) (lf 2023639) (lf 117658213859356)) (node (lf 3288719375) (lf 6241869907) (lf 17248952513) (lf 126455112319016))) (node (node (node (lf 2617434119) (lf 15033262176) (lf 2617434119) (lf 2617434119)) (lf 69823350956063) (lf 9076870068535266394278) (lf 3162443)) (node (lf 47830836371475) (lf 1477220814650114056) (lf 132507192058031) (lf 3359103)) (node (lf 125906229436549) (lf 53331750363153) (lf 16980599003) (lf 13422362654)) (node (lf 62126769446957) (lf 53332690034775) (lf 3277077) (lf 15772057652))) (node (node (node (lf 40134925950981) (lf 16108052592) (lf 40134925950981) (lf 40134925950981)) (lf 1597507) (lf 15638241449) (lf 3293533)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 1657386792661942320) (lf 126453501706256)) (node (lf 26940786663461) (lf 123709085524113) (lf 69827243663423) (lf 12886237248)) (node (lf 12282388627) (lf 123710025162959) (lf 3227943) (lf 17047142526))) (node (node (lf 7674638256168252850312) (lf 13758963909) (lf 62129722662957) (lf 3408231)) (node (lf 87971467575444) (lf 15906480325) (lf 811059) (lf 125354526933016)) (node (lf 1417379) (lf 1605780) (lf 9408965512754617893054) (lf 1925283)) (node (lf 1499289) (lf 141302345490593) (lf 3227955) (lf 14362894422))))) (node (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 1581209) (lf 140752589553824) (lf 3506485)) (node (lf 10403094675) (lf 125907571875973) (lf 110016382146554406048989228) (lf 3178861)) (node (lf 10551960982613777399822) (lf 6376005711) (lf 2023635) (lf 138548666662936)) (node (lf 1053944579064430754) (lf 1540278906820018198) (lf 17249067249) (lf 17046683683))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 4362444829) (lf 1062977070777794724) (lf 3342661)) (node (lf 12147957909) (lf 118210990497927) (lf 62129856897103) (lf 3391859)) (node (lf 1351717) (lf 14966972559) (lf 16577781975) (lf 131951865233436)) (node (lf 11879702695) (lf 16846151899) (lf 3195139) (lf 139649252048936))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 140200686117051) (lf 132506789404901) (lf 3342667)) (node (lf 118209782161559) (lf 110514274869385) (lf 131407143362735) (lf 3506559)) (node (lf 56628003282983) (lf 132505178595529) (lf 9372081034554964132026) (lf 876574)) (node (lf 91882494649641645491191824) (lf 69825498701903) (lf 3424537) (lf 1491011))) (node (node (node (lf 110510650499207) (lf 138554572243056) (lf 110510650499207) (lf 110510650499207)) (lf 1614019) (lf 893035) (lf 3473761)) (node (lf 1269787) (lf 1794243) (lf 141303419363537) (lf 10200793112)) (node (lf 1333091880732508168) (lf 5839151123) (lf 1720444884026638398) (lf 13423108168)) (node (lf 12148170901) (lf 9371954918371161194702) (lf 3424553) (lf 123158187999296)))) (node (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (lf 483379) (lf 8634112179769926238370) (lf 3309887)) (node (lf 15944596496403) (lf 1630279) (lf 132507057823949) (lf 3244399)) (node (lf 106113677893777) (lf 5302181903) (lf 2056371) (lf 92369446043676)) (node (lf 15906250925) (lf 1108007568553951430) (lf 17249050865) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 14362173526) (lf 11074183301) (lf 11074183301)) (lf 8389042221) (lf 1612349146651181094) (lf 3342663)) (node (lf 6641530511650192507012) (lf 7896134315035445444742) (lf 69826438291535) (lf 3219847)) (node (lf 55528894308389) (lf 53331750412361) (lf 17181884648) (lf 1335326)) (node (lf 1450033) (lf 68725987057741) (lf 3293443) (lf 13087703092))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 140200551833775) (lf 16175145191) (lf 3408215)) (node (lf 963870386017198226) (lf 936859236700815496) (lf 1974385) (lf 92368640737296)) (node (lf 127005875314855) (lf 123709085556937) (lf 141304224768237) (lf 11274616867)) (node (lf 132503030833297) (lf 52232909938719) (lf 3244315) (lf 15033876576))) (node (node (lf 6198790635083801870468) (lf 1613893) (lf 1941739) (lf 3375461)) (node (lf 10404224882845128286226) (lf 6241787981) (lf 9445818464107209818288) (lf 98966247473176)) (node (lf 11342766217) (lf 14698602707) (lf 140204578824415) (lf 15033720928)) (node (lf 12819292327) (lf 1843297) (lf 3162411) (lf 15772155968)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 4362559541) (lf 1603340847750594596) (lf 3440961)) (node (lf 29138736029701) (lf 56630687948871) (lf 139104127590605) (lf 3375473)) (node (lf 303139) (lf 14027448519) (lf 1126035161941164210) (lf 10469531676)) (node (lf 1433647) (lf 1108007568553853078) (lf 141304224686273) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 69823350956091) (lf 127008828350631) (lf 3457353)) (node (lf 17044108140551) (lf 44535120453701) (lf 110621361574202983892762670) (lf 3441021)) (node (lf 88253503491431971867082756) (lf 62127843418185) (lf 8523833435) (lf 12885426206)) (node (lf 62126769446959) (lf 12839492372788972978204) (lf 3383707) (lf 125356405981236))) (node (node (node (lf 40134925950983) (lf 138553901154406) (lf 40134925950983) (lf 40134925950983)) (lf 12953575585) (lf 16175145189) (lf 3539287)) (node (lf 1261021641035644936) (lf 630851) (lf 62129722499121) (lf 13087408144)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 16980590828) (lf 1490979)) (node (lf 3557187603) (lf 69825364353055) (lf 3522847) (lf 1925302))) (node (node (lf 9961593105863934074886) (lf 11953832472922519257092) (lf 1941613) (lf 3506533)) (node (lf 1286173) (lf 7315628109) (lf 1007699) (lf 109961363914776)) (node (lf 876603) (lf 1720468) (lf 9445881521099733975230) (lf 15436374118)) (node (lf 1499317) (lf 1585320401457348688) (lf 3309867) (lf 13422362691)))) (node (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (lf 8389091381) (lf 1062977070778040516) (lf 3547567)) (node (lf 10537312403) (lf 118211393167559) (lf 9298240007368015970476) (lf 3482023)) (node (lf 1351843) (lf 14966972615) (lf 2023607) (lf 123155772080156)) (node (lf 7449485359) (lf 8255152219) (lf 17248821441) (lf 11275165736))) (node (node (node (lf 4764917767) (lf 15772418144) (lf 4764917767) (lf 4764917767)) (lf 69823216705567) (lf 8781695141208057757862) (lf 3195211)) (node (lf 47830836371463) (lf 1477224663142154248) (lf 140203907735759) (lf 3383707)) (node (lf 6641602578041397330052) (lf 62127843385361) (lf 16980598971) (lf 14362001438)) (node (lf 35737416572945) (lf 69825498701915) (lf 3211543) (lf 131953475846196))) (node (node (node (lf 22541666230281) (lf 16912449643) (lf 22541666230281) (lf 22541666230281)) (lf 565315) (lf 16175145161) (lf 3318163)) (node (lf 153933305790472) (lf 1695949) (lf 1657386792527724592) (lf 131951059927056)) (node (lf 22542605918217) (lf 132505178546321) (lf 69826438225983) (lf 548899)) (node (lf 6863008549520194945170) (lf 140202833862871) (lf 3309863) (lf 12885450816))) (node (node (lf 7674638256168252833928) (lf 125907840344261) (lf 68727060930637) (lf 3424615)) (node (lf 87971467575436) (lf 13758931085) (lf 679987) (lf 126454038577176)) (node (lf 1532077) (lf 1761367) (lf 17249067261) (lf 16107044899)) (node (lf 1581237) (lf 140752589668560) (lf 3309875) (lf 15033172035))))) (node (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 1384601) (lf 1859683) (lf 3522869)) (node (lf 12013707411) (lf 15369609413) (lf 110016824881924623630434348) (lf 3309933)) (node (lf 10551960982613777367054) (lf 7449747535) (lf 2023603) (lf 139648178307096)) (node (lf 401453) (lf 1540282755446259734) (lf 17249067233) (lf 17046986878))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 8389140525) (lf 1892455) (lf 3211591)) (node (lf 10537312389) (lf 127007083520135) (lf 62129856897071) (lf 3252619)) (node (lf 29140078370853) (lf 16040714383) (lf 16577781943) (lf 138548935098396)) (node (lf 11745419407) (lf 1126021967331868826) (lf 3227907) (lf 12215287860))) (node (node (node (lf 11208417415) (lf 15301697636) (lf 11208417415) (lf 11208417415)) (lf 140200686117047) (lf 15638257893) (lf 3359055)) (node (lf 118209782145171) (lf 128107132035271) (lf 9372026984762366017742) (lf 3539327)) (node (lf 56627600613383) (lf 114912858284177) (lf 2072701) (lf 16107044894)) (node (lf 132504104607919) (lf 53332689936415) (lf 3473689) (lf 1597622))) (node (node (node (lf 110512261111943) (lf 139654083887216) (lf 110512261111943) (lf 110512261111943)) (lf 1630403) (lf 909419) (lf 3490145)) (node (lf 17044376608787) (lf 1053962173398220994) (lf 141303419347177) (lf 10200834072)) (node (lf 1333091880732491784) (lf 1761491) (lf 141304358985967) (lf 14362001443)) (node (lf 12148056213) (lf 1144037465621479638) (lf 3457321) (lf 125357211287616)))) (node (node (node (node (lf 1335443) (lf 16912449603) (lf 1335443) (lf 1335443)) (lf 483355) (lf 1876069) (lf 3350935)) (node (lf 29138736029715) (lf 47834058006599) (lf 132507057823917) (lf 3285391)) (node (lf 123705863938193) (lf 7449862223) (lf 1859795) (lf 98966515908636)) (node (lf 11611185293) (lf 999917328870719638) (lf 17249050849) (lf 11274838056))) (node (node (node (lf 13221666949) (lf 15772336214) (lf 13221666949) (lf 13221666949)) (lf 8389042205) (lf 1612345298024710182) (lf 3375433)) (node (lf 1237015) (lf 8486430125394151096454) (lf 69826438291503) (lf 3375485)) (node (lf 55528088969221) (lf 62127843434569) (lf 2056315) (lf 11274616862)) (node (lf 35737416622121) (lf 53332555702301) (lf 3326211) (lf 109963242962996))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 1581121) (lf 132506789404873) (lf 3424599)) (node (lf 963870386017198214) (lf 1044945627757707400) (lf 62129856946257) (lf 98965710602256)) (node (lf 127004935774343) (lf 132505178579145) (lf 140754468946156) (lf 11275624488)) (node (lf 132504104607889) (lf 69825364451359) (lf 3293467) (lf 15302312036))) (node (node (lf 86321394720901) (lf 55530505183301) (lf 1958123) (lf 3391845)) (node (lf 10404369013426366930962) (lf 7315529805) (lf 9445818464106941382832) (lf 12215058456)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 140204578693311) (lf 15301640227)) (node (lf 12819292311) (lf 53332690051153) (lf 3195179) (lf 131954281152576)))) (node (node (node (node (lf 1409359877) (lf 117661166649416) (lf 1409359877) (lf 1409359877)) (lf 4362559517) (lf 1603336999258325028) (lf 3473729)) (node (lf 10182728842672787832836) (lf 56630687883271) (lf 139104127590573) (lf 3408241)) (node (lf 319523) (lf 14966989007) (lf 2089207) (lf 13087506460)) (node (lf 3288719399) (lf 1794139) (lf 141304224555201) (lf 123156577386536))) (node (node (node (lf 2617319431) (lf 125359358771296) (lf 2617319431) (lf 2617319431)) (lf 35738356146207) (lf 131407143297191) (lf 3490121)) (node (lf 47830836387863) (lf 40136939708425) (lf 140203907735783) (lf 3473789)) (node (lf 125905692598437) (lf 62128917192781) (lf 8523833403) (lf 548894)) (node (lf 35737416605737) (lf 12839492374438441746460) (lf 3293455) (lf 126455917625396))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 17248559281) (lf 132506789388489) (lf 3359067)) (node (lf 1261021641035644936) (lf 745549) (lf 1657386792662171728) (lf 109960827043856)) (node (lf 8486322024707362447522) (lf 132505178579089) (lf 17181941996) (lf 1491107)) (node (lf 11289668610479358230546) (lf 123710025195735) (lf 3227941) (lf 16107618416))) (node (node (lf 6493974569610265067656) (lf 11953940559313576148996) (lf 68727060930661) (lf 3539301)) (node (lf 51129237069845) (lf 14027432133) (lf 1007667) (lf 117657945423896)) (node (lf 10994736881380318609442) (lf 14094467220) (lf 9445881521099197104318) (lf 876579)) (node (lf 1581239) (lf 193520556818512) (lf 3326251) (lf 13423370312)))) (node (node (node (node (lf 4630683653) (lf 13422649416) (lf 4630683653) (lf 4630683653)) (lf 4362510381) (lf 1062977070778040484) (lf 3178821)) (node (lf 12147925139) (lf 127007486189767) (lf 9298226494919463764140) (lf 3506545)) (node (lf 1368227) (lf 16040714439) (lf 17114783975) (lf 125354795368476)) (node (lf 4228243495) (lf 6241869851) (lf 9482770506746634698944) (lf 15771959336))) (node (node (node (lf 4765048839) (lf 131956428636256) (lf 4765048839) (lf 4765048839)) (lf 69823216607263) (lf 9076843046387410583718) (lf 3244363)) (node (lf 10256524826167014998022) (lf 1477224663142137864) (lf 140203907735727) (lf 3408255)) (node (lf 8412490009117514285188) (lf 62128917192721) (lf 17114816731) (lf 15033171998)) (node (lf 62126769446953) (lf 53332690001999) (lf 3277079) (lf 138550545711156))) (node (node (node (lf 40133852274697) (lf 16913358972) (lf 40133852274697) (lf 40133852274697)) (lf 581699) (lf 16175145129) (lf 3375457)) (node (lf 153933305774088) (lf 1679555) (lf 132507192107241) (lf 138548129792016)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 1720444884832075870) (lf 1335363)) (node (lf 1482805) (lf 140202833862863) (lf 3326247) (lf 13087801408))) (node (node (lf 1543675923) (lf 112713432342661) (lf 68727060930605) (lf 3457383)) (node (lf 86321998758028) (lf 15906480269) (lf 1666398938913718322) (lf 10201423896)) (node (lf 1433763) (lf 52232641372183) (lf 141304359002353) (lf 16107462768)) (node (lf 1482921) (lf 123709957996704) (lf 3375413) (lf 15033983072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198a435c2910701 0x21be2e2886d8d52 0x14c42b1487187e6 0x914124818490e7) (w 0x92627a8562848b 0x1a5c337c6b30cdd 0x16d4325838690eb 0x21e606e88778b82)) (q (w 0xf0c1c3487b8786 0x14841f1838c90fb 0x220635e864a90ff 0x1acc35848838c5e) (w 0x152c442c6610d63 0x12041d6888787e6 0x3fe17e80fe9113 0x141e28385110875))) (q (q (w 0x15c2445c4a30ac1 0xa2a446c5050a16 0xdcc1ba848b005e 0x223e1b4853b0a9e) (w 0x22461c188810b81 0x4a449c4fd0705 0xdcc1ba802f013a 0x225e29c854e912b)) (q (w 0xaba44cc5210721 0x226e1c783910a4a 0xe5244ec6bd0d75 0xa741c7c38f0a0a) (w 0xa0c1bb439587b6 0x1a5a450c0ab113f 0x228e26b854b0d62 0x225a43ec0b710f9)))) (q (q (q (w 0x163c3f248a58afa 0x16743f848a78b22 0x10aa454c8a71082 0x160c2a948ab8812) (w 0x15f43f845838a72 0x16443f948ad8b12 0x18f2457c8ad10d2 0x14e42a948b18d5a)) (q (w 0x22d635e865e9167 0x22e61fb88b78d76 0x1a8e2da86a309fd 0x14b245dc5811165) (w 0x1a7432848bd8afa 0x116c3f348bf8cfe 0x22d432548c18f1a 0x17fa461c381116b))) (q (q (w 0x19a433348c58b6a 0xfdc463c6190ccf 0x1b1433383f49193 0x233615183929197) (w 0xe04467c4f50abd 0x234e13d837291a3 0x2fa46ac6bd0c21 0x29438740bf8b7a)) (q (w 0x235e13d837a8b7b 0x155246cc3590809 0x157c12148db88ea 0x1a5246ec4f703a6) (w 0x238633c88df8d7a 0x1ed2471c48b0aad 0x197c1fb48e58502 0x17d432e864291cf))))) (q (q (q (q (w 0x4a474c17705b6 0xc4446848eb813e 0xa94009430d861a 0x5dc2d885f68623) (w 0x23461b383748bef 0x94a476c2490701 0x2842de48ef8462 0x23c635986008b7b)) (q (w 0x612479c4910aad 0x235435d424b8496 0xc4247ac25311ab 0x144c1c9431184ce) (w 0x23e623a855691ef 0x19b447dc6bd0cf1 0x23fe29a856291fb 0x1aea2fac5f502ed))) (q (q (w 0x159426d88df91be 0x240e46f85609203 0x3c61b880f1074d 0xdc62da86790855) (w 0x4a482c8d51115 0x13a239cc72d0e72 0xa7c40b49078322 0x6040ee49098552)) (q (w 0x47c10181fd02aa 0x243635486b49217 0x1f82475c0ab11d5 0x8bc41185910442) (w 0xbc009809f0f5e 0x225438c837506e6 0x99c15683670a5a 0x10cc025811f0a32)))) (q (q (q (w 0x20cc2c887e2921f 0xdea488c22f0442 0x24443d84913805a 0xb9a488c5190a5a) (w 0x24561ba836911ae 0x47c488891791d6 0x29c1bd4911905e 0xdac173801304f6)) (q (w 0x1c6c48cc89506d2 0x99c48a49119222 0x28c04d8012922b 0x245613389151237) (w 0x2476195804f05a5 0xdd248fc3670721 0x1bba48dc3671236 0x1e9a490c6ed03ea))) (q (q (w 0x2484491c1fb0402 0x246e08f891a9243 0x2496375814d0ddd 0x249e2f286a90c29) (w 0x12c08f829f1229 0x24a61408420922b 0x1bc2495c36905cd 0x1bb437781f70442)) (q (w 0x245e08f8916925b 0x24b2497c22f0e09 0xa7c48c86e3122e 0x1c04025811f04ce) (w 0x1bc42c887048e03 0x1b92496c221045e 0x24b429649318786 0xbc0418012925b)))))) (q (q (q (q (q (w 0x24ce1b983750722 0xdd249ac367074a 0x7ac104890b010e 0x10cc28c892c9217) (w 0xd9c485492d8dda 0x16240c085449217 0x24de08f820902aa 0x47c133850b1129)) (q (w 0x24e649686e30096 0x12c416d88b10d15 0x88c38248b18472 0x3ea49ec6ed1277) (w 0xdac00980a701e6 0x3ee13382e3112a 0x99c15683671129 0x3ea49fc04b023e))) (q (q (w 0x8240aa82590302 0x1464296804b023e 0x24b4371893f0866 0xae207dc1590e02) (w 0xdec317894184da 0x192c05383390b6a 0xf041c080130e06 0x1c1c1b0836b0b1a)) (q (w 0x1bc42bd8515127a 0x3ec0fb81ed03d6 0x12c08f828d04ce 0x14b437a8435086e) (w 0xc7449c84330a32 0x1b8c49f82a90dee 0x3ee4928701125a 0x1b04327c6a90c9d)))) (q (q (q (w 0x2482492c3810e03 0x3ee07d892d83be 0x18ca49cc23b04a5 0x250e331893d8d52) (w 0x251e1fb8945857a 0x1b224a4c5390ae1 0x1a9c2d346c980c2 0x12724a5c0010be2)) (q (w 0x253620e84210322 0x1a644a7c6a90bc9 0x254e1e0838092a3 0x158a4aac12d082d) (w 0xf241fb8957916e 0x16c42d749598476 0x16c60ec85148b5f 0xb4a329c6690ca5))) (q (q (w 0x4b40b0406980d2 0x257629d851492b7 0x1f5a461c8c307e5 0xfe24afc7cf08ee) (w 0x22d41f949618672 0x14b24b2c87d12c7 0x25a621989678a32 0x5ae0d2816b02a9)) (q (w 0x1cca4b5c5410309 0x25b62da864b10fa 0xce403182bd0c5e 0x21ea4b8c28d12df) (w 0x25ce39a887b816e 0x18c43d497580c6 0x18da4bbc7890e62 0x25e62f486378cd2))))) (q (q (q (q (w 0x6fc19c8165057a 0x172e2d985ca92f7 0x24bec33f07ed 0x37a2d3c5a90b4e) (w 0xbe424f45a990e2 0x25ea438c4e909de 0x17406e497f80c6 0x260e03182ba9303)) (q (w 0x3624c2c5f70d25 0xbcc2a54987815e 0x179643685e49313 0xaf22f5c5b30bd5) (w 0x262e031886d8672 0x5da2d9c5b30c0d 0x250c1fc494b9296 0x263e19c82b8931b))) (q (q (w 0x152a2f8c5f102ed 0x13cc209499189ea 0x18fe31f82da9327 0x265619c80630f41) (w 0x199434dc69d0d35 0x15ee1dc857a932f 0x263619c898d10d9 0x213a4ccc9430571)) (q (w 0x21924cdc84d0afa 0x219a4cec57d0b0a 0x267e4ce88690b1a 0x170a4d0c04f01bd) (w 0x18c2300c6010d66 0x6fc4ad49a38cde 0x269e33785e2934b 0x171c4d4c69d0c69)))) (q (q (q (w 0xfda4d6c0df1357 0x25fc3c549af9286 0x17c36649b18f86 0x26b443649b380c6) (w 0x125c20f49b580c6 0x26e627b8562936f 0x16862d185a10001 0x171c2d1c69d0bcd)) (q (w 0x26f605783869377 0x25aa4b2c3c312c9 0x14bc2bd496b88e6 0x4b421087e68af7) (w 0x1aa42e249bf824a 0x254a4e0c6150b8b 0x15ca4b1c3c112c6 0x47c0b549c38a72))) (q (q (w 0x271627b855e82d7 0x1f8c4e3c1f70f95 0x272e05b87329393 0x68c25882351309) (w 0x1d1a4c2c55f0ac6 0x8ec39d49cd90f6 0xa7c3c981bf04a6 0x37c30081e2939f)) (q (w 0x274e02c80de93a3 0x26bc43649d5812a 0x25b432f486d8672 0x1cf24b6c33907ee) (w 0xdd24d7c3c90782 0xd9c49949d78116 0x12c08f851904ce 0x205a499c3b9135e))))))) (q (q (q (q (q (q (w 0x1e544bf89091222 0x99c3f1882f1062 0x12c0a1811f051a 0xd9c44d482f8866) (w 0x7c441782a30552 0x226e0a6804b04ce 0x20c43ca897f102d 0x18444e749098fc6)) (q (w 0x208403189cc9223 0x21f439d49af8f42 0x25fc48885b50c96 0x22543864911851a) (w 0x192c4a9822106c2 0xce41fb865f0b6a 0xa3448887890f26 0x2446133837d055a))) (q (q (w 0x1e343f0806310d9 0x244614689af1222 0x26b603189ad1305 0x266619c899907ed) (w 0xdcc13689ad0f42 0xe2448783750116 0x244444d8909063a 0x12c0a1811f051a)) (q (w 0x25a4499858d0b22 0xb9a1c4c14d01f6 0x226e28a853b11a6 0x8c1fb832b05a5) (w 0x9ec2da837b0cbe 0x254c17380130c96 0x226c1b0836906d6 0x243e14682670f3e)))) (q (q (q (w 0x22c06f891d07ed 0x244632f85c106f6 0x216a48ec92b1135 0x21243f687bb134a) (w 0x244413d8281123a 0x21262c685910bc2 0xd8428a84731135 0x21242da864b12a6)) (q (w 0xa8c14f882f121e 0x99c0a681eb0712 0x50c08f8519051a 0x164421a84330096) (w 0x3ec4b489330b1a 0x1c4411087a68713 0x1f5448c882f8f86 0x12c08f8267053e))) (q (q (w 0x164441748498b22 0x22541b387ca905f 0x12c08f8267105e 0x1c441b08894905f) (w 0x16d4325822112a6 0x1f5c19c83f70cbe 0x20bc3e187a70f92 0x47c14682671092)) (q (w 0xe24499858d0096 0x1f5a1c4c9690b22 0xa343e587c912da 0xe242be87da8b6b) (w 0x884394464b92d2 0x209414f8919105f 0x192c0a687a512fe 0x22bc4cf87c110c6))))) (q (q (q (q (w 0x47c14682670712 0x151c07d804b0286 0x245a1c4c9690afa 0x192e0258267053e) (w 0x212613388d10559 0x24243e489710fad 0x50c0fa828d02b2 0x164432588490552)) (q (w 0x47c02588eb0b1a 0x3ec4b4838904ce 0x60c0fa81549093 0x12c08f81591092) (w 0x7d44d848498712 0x1e7c3d0864b0f26 0x21240ff8143051a 0x25a42c8858d0712))) (q (q (w 0x7d43c5438981f6 0x1e7e14484208c97 0xdac0f480310025 0x23ac1ba837b0a26) (w 0x2126133811f0096 0x372431c9c101b9 0x25406f489b80c6 0x243e09681629213)) (q (w 0x24da44ac8950e25 0x80c4858515126a 0x47c13387d50f86 0x1f62485c3670096) (w 0x146448589118446 0x10d64248389086a 0x47c13389190559 0x8bc388490b8096)))) (q (q (q (w 0x242c14f85b4922f 0x1f64266822f0e22 0xf043ea80fb0712 0x1f0a21ac4350f96) (w 0x24662cd85b58446 0xe243ec84350fae 0x1c60388078886b 0x1e648582a3127d)) (q (w 0x1f643ed85890b69 0xfda21ac4350712 0x372485c387116a 0x7dc21a491d9356) (w 0xa7c4ba87e09257 0x1cd2499c78d051a 0x1e438983b112ca 0x3ec14687e31266))) (q (q (w 0x10d40a6892b0fda 0xd9c11788949267 0x47c133892b1266 0x7dc3f848958096) (w 0x10d41c488951257 0x24ce144837a912b 0x208c031887b0e91 0x1e8c07d828d053e)) (q (w 0xe244198435029a 0x1e41108726926b 0x217c44a8935126f 0xaa449b49358712) (w 0x22541c4885f126a 0xfda49bc223126b 0x22c1bc493f8cc2 0x25b6031890e92cb)))))) (q (q (q (q (q (w 0x1e924b8c50b06e5 0x14524bac7950782 0x1eba4bfc36b03b6 0xa3449b87b112ee) (w 0xa7c154884901f6 0x194443e8730926f 0x1ef44c586350d3a 0x1ea43d787890b36)) (q (w 0xa3449b88950f62 0xa7c154884901f6 0x10d621a87a681f7 0x25a442480fb029a) (w 0x14b4424843481f7 0x1c3a21ac4330a32 0x1ea403c86358452 0x7dc07d88490f76))) (q (q (w 0x88c44a4079886a 0x10cc28c852d00f2 0x1e449a87be80f3 0x14641c488490a5a) (w 0x3ee49180798866 0x17821c4c1fb00f1 0x99c48d44358d7a 0x1e2328c0790096)) (q (w 0x8843884895840e 0x1b4403d81091237 0x1f244bd804f00c2 0xc8418a828d0fae) (w 0xc862c684ee80f7 0x5543c581a500f6 0x10cc08f8143112a 0xe2407d8079086e)))) (q (q (q (w 0x99c32882ad062a 0xdac1ba407b8096 0x14b42c887c2834b 0xe24219851900f6) (w 0x5540c1891480f7 0x12c08f807b040e 0xe243ec838900f2 0x60e23b854a80f7)) (q (w 0x16d21c4c1fb0e65 0x1ec03c8433840a 0x1f6a03cc07903f6 0x8bc389407b83f6) (w 0x13be0fd87c2886f 0x136203cc07901f5 0x6cc07dc55f11be 0x88c43446518956))) (q (q (w 0x163c2ce87f3112b 0x24564b480791086 0xdea49ac07b0e0d 0x21243e0493784da) (w 0x25440b24849922a 0x25de2f58160922b 0x3724d5c1fb0f99 0x179e2f3869d0b8e)) (q (w 0x2dc39f49ad82ca 0x210411187b2935f 0x161c2c487e50afa 0x7d403c89691092) (w 0x25a442485870f9a 0xd9c1bb484980f2 0x26c635e866c92d3 0x27361e9823b0ac5))))) (q (q (q (q (w 0x78c4e7c4fb0829 0x1aa4303867113b3 0x181e35c86b50c3a 0x18c0b289bb01bd) (w 0x2776031816493b7 0xe1a481c90309b1 0x10aa4efc29107a6 0x278e1c289e189f2)) (q (w 0xb324f2c4a30abd 0x26c435d49e786b6 0x27a635486c09363 0x1464223840b087d) (w 0x2436486867093d7 0xe324f6c3db0719 0xe4a4f7c36d07ae 0x14a406389f186de))) (q (q (w 0x27d61b3839293e7 0x1b5e031805d0dad 0x132a4fbc0b70e69 0x12bc47449f9863e) (w 0x99c47549fb895a 0x1364470842a91d7 0x27fe205843a93fb 0x1364500c6a90d31)) (q (w 0x1a5426d4a038cfa 0x280e501842c940b 0x10aa503c87509b1 0xd342024a0989e6) (w 0x19c635486709417 0x1aea506c6690ce9 0x27a433e46bb918a 0x19fe34e867e918b)))) (q (q (q (w 0x100e1a483db0805 0x19e24f4c3d70801 0xa342214435886a 0x19ca33cc1430942) (w 0x280431946738d3a 0xcf415f84dd0c67 0x122c2a8469d80c2 0x283e022843e9403)) (q (w 0xafa508c5090ae5 0xbe42024a1384da 0x16be2d78000942b 0xe3a50bc3d7071d) (w 0x9341254a1987ba 0x93646a85648497 0x226250dc4090859 0x128c26c4a1d87ba))) (q (q (w 0x6fc0de86dc943f 0x186e30e861a9443 0x10ba511c33d09b9 0x15ca512c2910812) (w 0x28342e44a2792d6 0x33c00480cc941b 0x33e4628564819b 0x100233ec6a90cf9)) (q (w 0xa344f346a98772 0x1b4c0e087ee93cf 0x175630e85d49453 0x273230ec41b0a9d) (w 0x8a43884a2b8a62 0x25aa517c7d9145b 0x12fe2bc8575097e 0x23d2518c61b04a5)))))))) (q (q (q (q (q (q (q (w 0x15e247aca2b0476 0x4fa2bbc5770a02 0x15e608e8029031e 0x7720abc11f02ad) (w 0x11cc2a241dd8242 0x131e23784c68a8b 0x1322158c2670561 0x99c15744c988de)) (q (w 0x1036135840c855f 0xa2a156c2670559 0x47c0aa428b84ca 0x132e23784ca82ab) (w 0x127224dc46d0935 0x11b424f449d88da 0x4fe08e813e893f 0x50209ec11d0279))) (q (q (w 0x146c2964141823a 0x11be23789f89457 0x121a244c4650911 0x1194242448788ca) (w 0x52608b8148890b 0x75a0a5c1170295 0x97413b41d78232 0x9e612e827884ef)) (q (w 0xa6a14cc25f0531 0x45409a429b84be 0x12ce23384b2826b 0x12d213ac25d04e9) (w 0x119c25844b588ce 0x277e05b89de8963 0xc32447c2e5111d 0x70434e430d87a2)))) (q (q (q (w 0x27e623389fa8d3b 0x22d6c5ad0001 0x16ac00045a58b4a 0x16ae2f681768003) (w 0x5da2f6c5ef02ed 0x17ec0eb41778be6 0x75e2fe81d68bdf 0xb6a2f9c63b05b5)) (q (w 0x190416d45fb8c7a 0x18ee32182da8bfb 0xc4a16dc64505b5 0x195c1d143138c8e) (w 0x13fe35284fe8747 0xc4a2e9c6bd0ba5 0x1af41d143138d7a 0x13fe35984fe8747))) (q (q (w 0x16aa2e4c6690b91 0x1aac2f945ab8d56 0x169635685a48be7 0x17ea2f6c6ad0bd9) (w 0x1a9c2eb45fb8d5a 0x176e35385da8baf 0x18a2310c6a70c41 0x1a9c2f746298d4e)) (q (w 0x634780008bdf 0x17f20bbc68f02ed 0x19742db45fd8d1e 0x173e32e85ce8b6f) (w 0x18aa311c65d0c45 0x1974324462b8cba 0x190632e865a8c7b 0x18ea2d6c65d0b59))))) (q (q (q (q (w 0x183c2e8463b8cba 0x177e30785de8ba3 0x4a134c2690025 0x2024009426584ca) (w 0x96e12d80128c1f 0x4a133c2670025 0xb7c009426b84d6 0xb96172801285bf)) (q (w 0x4a321c7910025 0x1fdc00946459006 0x19263ef80128c8f 0x4a32bc8110025) (w 0x2034009465b902a 0x19a63fd80128cbb 0x4a347c7c70025 0x1ffc00946a5900e))) (q (q (w 0x1aae3d680128d4f 0x4a356c6d50025 0x4417340138e2e 0x1ace3b082e68023) (w 0xb9a003c00705cd 0x1dec359400d801a 0x1036091840c85cf 0x96a307c7790c1d)) (q (w 0x48c135425b8ebe 0x190e3a7864284d7 0x191a322c7710c89 0x1d6c32446478eca) (w 0x195e3c186568c93 0x197232dc7870cb5 0x1da4334465d8efe 0x1a3e3ab868e8cd3)))) (q (q (q (w 0x1a9a352c7750d49 0x1d4c35546a78eda 0x1ab636586ac8d57 0x223a009c70b0025) (w 0x4b44ec46b385c2 0x1b2e09684188d7b 0x1c9a36ac28304d1 0x1052385c2210446)) (q (w 0x142c2a947178cde 0x190a3bdc3750ec3 0x288a3c8c09b0146 0x1eda3d6c1c308ee) (w 0x169a3e3c7af0522 0xe0c1c383650526 0x1ef425187b68fbf 0x1fee11d87da8fef))) (q (q (w 0x137231ac2230c69 0xcfc0b387ff92a2 0xe4a401c1c100ba 0x13cc2a54807815e) (w 0x202633786b1082a 0x126a406c339057d 0x51c4a548118322 0x14e42ba4815828a)) (q (w 0x25461de88fe911f 0x2766198833705b5 0xe4a4fdc47909ad 0x24406f4a238a16) (w 0x28d646d84dc9467 0x157626d855d07ed 0x28de232846709b1 0x28e608b811502c1)))))) (q (q (q (q (q (w 0x157251dc5cb0d41 0x16fa2aec66b0d42 0x1222060c0c10002 0xfca2dfc63b0d0e) (w 0xef41f94a3d916e 0x1ccc123874a947f 0x600085ba848f 0xdd22ddc3ab147d)) (q (w 0xa841664a3f8152 0x290614e887e859b 0x10aa521c08d0b59 0x1922522c4090946) (w 0x291e003800d0022 0x135a11ec23d0ac5 0x1dba524c46508ce 0x292e08a811b082a))) (q (q (w 0x1702526c80701b9 0x17540814a4f913a 0x11dc2094a518d8e 0xbf4015828a94a7) (w 0xae054810106f2 0x158252ac367147d 0x121a52bc199033a 0x17ce23285f30d0a)) (q (w 0x7160e285ab0bf1 0x17e629282a30719 0x1892342c189090d 0x97400f82750b5e) (w 0x296e2bf894894b3 0x17c252ec4690829 0x13fa108c2110bde 0x4540b145ef8812)))) (q (q (q (w 0x264c2a54a5f822e 0x2624c9c48105d6 0xf421740018002 0xc24187842a807b) (w 0xf601d803c8133 0x104a187c2eb04e9 0x3bc0824a618812 0x2996031816294c7)) (q (w 0x299e17882f50831 0x169c32c808d0769 0x1a22534c63f0bfa 0x1a1623286850bee) (w 0x29ae23584670abd 0x29b611a85370ac5 0xf2537c2f50825 0x18c15e4a718812))) (q (q (w 0xfdc183855e94e7 0x119452e4a75878a 0x29de19682bc94bb 0x99253cc07f0001) (w 0x66c5314a7b8062 0x4bc02b816694c7 0x23361b388cc94fb 0x59a53fca550e21)) (q (w 0x29d24ddc0df1376 0x47453d4a8189e6 0x2a0e1dc838e94f7 0x2a0a523c7ed148d) (w 0x73c3684a83851a 0x1a342584a858fae 0x2a2629b8560950f 0x99a545c57f1165))))) (q (q (q (q (w 0x1a1c2424a8d8022 0x1a4c25844858c76 0x18a6314863e8d0f 0x17d2547c86f01b9) (w 0x10ea548c1af036e 0xafa549c4bb02a2 0x90a4a1c3f71286 0x249c0b242438c16)) (q (w 0x3241c94a9584a6 0xdd254bc529054a 0x25141fc4a99813e 0x29b653688e8928b) (w 0x94a54dc89d0ac9 0x14f42aa424d849a 0x71c1228a26953b 0xaea0e3c58b0396))) (q (q (w 0x243420941cb84e6 0x91624082eb0a96 0x17e22c5c1890829 0x12842af45f986ce) (w 0x154629e8550921b 0xe340248a990195 0x289e28d83670722 0x289a51eca3d10e5)) (q (w 0x18c3e44a2781a2 0x283406f4a9f83ea 0xe3402480ca941b 0x7d45134aa18722) (w 0x2a8e13682ba944f 0x7a407f800d14f5 0x15040798a2f0152 0x3ce2a387d50a2a)))) (q (q (q (w 0x1f6207fc0070515 0xdd40f280f3112e 0x10341b980ff05f6 0xf841f18a2b089a) (w 0x2a643ea851b0b0a 0x28fc51740f386ce 0x172c52640ff86ce 0x158c1f486c7063a)) (q (w 0x154c1dc852f074a 0x1f6c3fd80ff0b1a 0x146c1f6873301e6 0x289c0fa83670f86) (w 0xef431d40f3953e 0x269c20b40ff878a 0x79608a811b14be 0xdca2a0ca9b0cbd))) (q (q (w 0x22c46849a786ce 0x201e1468806949b 0x21ca52fc5851455 0xa344c14a9b913a) (w 0x7d43e44aa59352 0x269c1368942954f 0x7d43eb4aa98672 0xee454f8aa71552)) (q (w 0xfca079c0f3144e 0x21bc1fb4a278762 0x3ca554c0df153f 0x2ac00940f383fa) (w 0xa9454640138152 0x7d43994a8d853a 0x2ab60fa8a7e9557 0x216c008800d0cb9))))))) (q (q (q (q (q (q (w 0x1f0c11487d8955f 0xfd2559c58d1563 0x2ade26e8ab5932e 0x2ae60fa857d1561) (w 0x39c02881291295 0x40c54a816101d2 0xe4c22080af0286 0x174c4a782a314fa)) (q (w 0x12ac30886150fa2 0x93412984a10946 0x1d543fd83c9037e 0x1f3c3eb87c50fa6) (w 0x2acc55c87c30fb6 0x14ac0fa851b06ce 0x3a60798aad1556 0xb424a5c5330a95))) (q (q (w 0x27c0094aab80ca 0x4844ae82e68027 0x552556c26b04ce 0x2ace21f84390352) (w 0x2ae6032835d05a1 0xb2a206c4710819 0x932238c2d1004e 0x6fc25187fb0792)) (q (w 0x1f5c3e887330fb6 0x27c1bb4abb8f86 0x29fc4598ab0957b 0x6ac2644ab183ea) (w 0x2ac60748ab08357 0x2416298890504a5 0x114422e81f51575 0x3cc28d80e90a5a)))) (q (q (q (w 0x56c26c40e99562 0x3ce34d84151436 0x2ac615280c9071d 0x22de1f988b70abd) (w 0x157a074c1fd01d1 0x124444b4abb8a62 0x3a40fa87ca957f 0x2b0611d824c81d3)) (q (w 0x16142964ac38792 0x144c0f44ac58a2e 0x145c45e45798af2 0x2b2618c84ca958f) (w 0xcb415c830907ed 0x9bc24084129597 0x2b3e17d828a959b 0xa6204cc09907ed))) (q (q (w 0xc0c2154ad1807e 0x12ca04cc099060e 0xf841c644b38d16 0x10e4424843a8d17) (w 0xaba424c5170ab2 0x2b562188ad3863e 0x4fa109c2130a89 0xcec1fb413f8502)) (q (w 0x128c29888a295af 0x128c29880fa9147 0x11dc298890281f7 0x2b6629189c29207) (w 0x283a56dc69b09b5 0xa444a34a0f8086 0x2b7e27a838295bb 0x22d61f988b50705))))) (q (q (q (q (w 0xe4c1c8831d055d 0x2b8e28d836f15c3 0xf24572c4a30ac9 0x265c1fc4ae78476) (w 0xa0c09f4ae989b6 0x10e403c843a827f 0x2bb61e183f695d7 0x1072577c8810705)) (q (w 0x11d4578c4470816 0x4fe09f837a95e7 0x2bd6055809f0c85 0x2bba57bc15313d5) (w 0xfdc4ac865f09ea 0x255e4ab83f295df 0x1464223840b15d5 0x2cc05c85ae95f3))) (q (q (w 0x2bee31f82db0fbe 0x12a4147830d0625 0x10aa186c89d1102 0x22fe1c38313917e) (w 0x18fa529c40914a5 0xb2a09ac1350bae 0x237c26b45d78546 0x2bfe136837295fb)) (q (w 0xdca580c517111d 0x23ec4f14b038502 0x18bc15e49e39102 0x2c1e06489f4960b) (w 0x22d2584c4090829 0x2c2e1d483bb06c6 0x1002586c40b0a29 0xbc1ba4b0f8b3a)))) (q (q (q (w 0x24c06c4b1186e6 0x2c562508af89627 0xdea58bc35907f9 0x10e258cc0a70506) (w 0x14941c94b1b853e 0x98c12e8954963b 0x2c860c8813c963f 0xdda591c28106f5)) (q (w 0xa8c1674b258502 0x25de4bb8676964f 0x2ca61c8831d0725 0x2b12595c51b0721) (w 0xc741f44b2d88ba 0x15f45804b2f8726 0x2cc622889669603 0x105a599c5e302cd))) (q (q (w 0x2c7a59ac6030ce6 0xf8c5954b1f8cde 0x2ce6462842a966f 0x2cee28c844d0a59) (w 0x14b259ec44712cd 0xe3259fc5870a2e 0x1241c84b4186ce 0xbec24d4b43871a)) (q (w 0x146c1b38b42968b 0x2d262cc852c968f 0x122c20f4b4b8a36 0x2d3e0238392969b) (w 0x2d46209887509ad 0xff25a9c4990279 0x2d5e1958b558772 0x2d6624584910515)))))) (q (q (q (q (q (w 0x2d6e2b881ab0ae9 0xd9c4694b5d8a2e 0x2d86050837496bf 0xd141694b6386ce) (w 0x2d9e25e857696cb 0x2da6280850b1685 0x2c8a50aca150aad 0x122c2a840a5814a)) (q (w 0x2dae0c9849c8aa3 0x153a5b6c5970aa5 0xbdc17c83730a16 0x2dc61b68b4296df) (w 0x136a5b9c93d0c29 0x24f415c4b75837e 0x2de645c856496ef 0xfca039c07300f9))) (q (q (w 0xabc1c64b7b8786 0x2dfe14089a696fb 0xe425c0c23103e5 0x2c8420e4b8386da) (w 0x2e162878b218842 0x7ca5c3c1fb0f89 0x160444b4b898a52 0x2e2e17083e88b03)) (q (w 0x52a518c2311461 0x63c09e4b8d8bb6 0x233629288cc831f 0x4f22d8c5270b61) (w 0x16344714b8f8062 0x10bc0d0814891c7 0x16542ab4b918856 0x2a7654e81849727)))) (q (q (q (w 0x2e561a1834d0019 0x2aba56cc24b15b1 0x1a2a42dc85b000e 0xa6a345c52106da) (w 0x11dc20a4aaf8606 0x10bc21a8a38972f 0x1dcc3be8291037e 0x46c08b844708aa)) (q (w 0x2e6e0fd87549733 0x2e76031829110f5 0x299608a811714c9 0xe0a4ffc15113fd) (w 0x17406f48cf919e 0x2e860fa8754973f 0x10b25d1c50f1251 0x1c5c2f140cf819e))) (q (q (w 0x279458a87728e2f 0xf042af4b158abe 0xab25d3c531174b 0x1d425d4c43b063e) (w 0x1d625d5cba10446 0x1d545d58bad83ee 0x145c2c4852c975f 0x2ece0fb87549763)) (q (w 0x2dc3954bb58eb2 0xbe617c841c8e57 0x21225dbc36106e9 0x64c24d4bb9896e) (w 0x2e643b14bbb85fe 0x14b428e87549733 0x2ebc3c0858f177b 0x172439580dc977f))))) (q (q (q (q (w 0x17a4532472b80c6 0x142c1bc472b8e56 0x11d4045855514cb 0x6fc0af4bc184da) (w 0x78c1c1874d01a6 0x2c543aa84f503f2 0x17ac2d98881113a 0x46408b866b0cbe)) (q (w 0x1d645d08751022a 0xf042c6877d1766 0x1e045de857d0f0a 0x2f0e5df876b175e) (w 0x105c49bc08b126d 0x178c478866f03c6 0x45408c8117134a 0x2f165d087510236))) (q (q (w 0x14d42ad85bf09b1 0x2c54129833105da 0x185c35083f707e6 0x168c2f58bc3113a) (w 0x2f1451c876f0bc2 0x1d540fc874d037e 0x1d643bb875d02e6 0xf042c6877d1766)) (q (w 0x1e045de857d0f0a 0x5ce5df876b175e 0x5ce0b98b9b0dcd 0x1d760b984591731) (w 0x1d8c22e8bc50ef9 0x7ec37381730e56 0x105a395c75d0ede 0x19bc0f18a4b1782)))) (q (q (q (w 0x2894341867b0b66 0x114c3b1876f0ee6 0x46408b846108b6 0x2e843a8811b022a) (w 0x5ce0b98baf0f02 0x5cc3a6872b1759 0xc5c20241738eaa 0x1d7617683b48e57)) (q (w 0x29d418184f512a5 0x1dde29389fe8ed7 0x1e023c2c44d1771 0x10ba3c0c58d1756) (w 0x19cc0b18417056e 0x17fc30188fb0b46 0x45e08d8115022e 0x1dcc08b89d703c5))) (q (q (w 0x1174226876f0ec6 0x4643c08a2b08aa 0xd9c5d08751022a 0x1d5208dc1730ece) (w 0x46c15bc74d03f2 0x1d5622f8a2a8237 0x1d642cd81730ece 0x9b44b247818236)) (q (w 0x18c08b81e503c6 0x1b9c3b787630ee6 0x81422a845d089a 0x1e043a683671456) (w 0x46408d87590b36 0x1d9c5d08751022a 0x29343b3411782e6 0x45408c81e302e6))))))))) (q (q (q (q (q (q (q (q (w 0x2ed208acba10ea2 0x28e408b877d037e 0xadc08a86030b46 0x45e2498556822b) (w 0x1bca08cc8c513c9 0xbfc5b5411b970e 0x7961b38b2a82e7 0x2cda15bc51915d5)) (q (w 0x146458646e786ce 0x1d362948b068de7 0x16fa3a8c00915c5 0xbb412245bf88ca) (w 0xc361e8830c848b 0xfaa3acc3c115dd 0x11021f3c3e705c6 0x2a621f5c43d0a06))) (q (q (w 0x15f4459443d86d6 0x1d8e17689928883 0x27c2186c32f0619 0x10244aa47678106) (w 0x87411681c48edf 0x2445214773822a 0x2a43bd477d822a 0x1b5c36486f48f03)) (q (w 0x18fc31082748d93 0x259609981e28daf 0x264e0a3805102c5 0x1f0a4f8c2fb0aad) (w 0xd6c20249ff83ea 0xd9405983849473 0x2cd40f14a438522 0x2a66148842a9497)))) (q (q (q (w 0x148c28a4ae38812 0x1fc52c4aeb8a72 0x2bbe08a80df01ba 0xe12583c0b30705) (w 0x11e42094b158522 0x20d2595c4f904de 0x1d2a59ac3c90786 0x2cd659a873d0782)) (q (w 0x15a62b485670a29 0x1af2395c72b0801 0x22e44f24b378cde 0xbcc23d88e896d7) (w 0x2e1e08a8417082a 0x2e6629282a313dd 0x2e6e29a83cb0abd 0xf3605b83cd0705))) (q (q (w 0x23a214dc62d0535 0x18b608a83cb07a2 0x3725d0c50f06f1 0xbb41f94bab816e) (w 0x16342964bad87ee 0x26125d9c51b175f 0x4544fc4985822a 0x205608a881493f3)) (q (w 0x16922d0c1150b41 0x4542d745a5822a 0x169e08a85a68b5f 0x17d22d6c1150b59) (w 0x4542fb45f5822a 0x17c608a85f08bef 0x17b22d5c1150b55 0x4540bb45ed822a))))) (q (q (q (q (w 0x1f7e08a87de82ef 0x29b2060c1150181 0x4544744a6d822a 0x84608a821091d3) (w 0x712548c1151521 0x45452c41c5822a 0x29a608a8a6894b3 0x29e2000c1150001)) (q (w 0x4543424a79822a 0x45608a8afa8d0b 0x1f4257dc09d0c85 0x17f432c4bb58a32) (w 0x1a3232cc75d0bfb 0xc2c14984b10b4e 0x412346c86b12a6 0x7c41f5407580ea))) (q (q (w 0x1e523aec8cd0546 0x1d725dcc829025a 0x128c067475d88a2 0x173453140cf8812) (w 0x17362d685a70bea 0x5262f885db0291 0x136a480c3391201 0xf042b24a638672)) (q (w 0x145c28c8856977b 0x1c00686a6977f 0xb6a41ec83d0022 0x31c1c84bc18b5e) (w 0x78a5e1c36f0a52 0x64c0804bc5825a 0x2fe2d280be8327 0x14940a782ab087d)))) (q (q (q (w 0xefc1dd863e978f 0xa0c051837a9793 0x2f360a184429797 0x240a5e7c12d02cd) (w 0x116420f49038946 0x2d1c1b38b7c97a3 0x11fc4744bd38a36 0x2f5e0fb87d497ab)) (q (w 0x15ca4bbc9770829 0x18c5094bd98a3e 0xa6e2d7829a9427 0x26f60f9828d1379) (w 0x136242fc55510bd 0x2e3c20e4bdb88ee 0xd9427f4b8f883e 0xbc042826689ff))) (q (q (w 0x11cc111885e805f 0xd9c588408588da 0x220444e88ec88db 0x217e2c3852c88e7) (w 0x23b610a821f0bed 0x220444e824910d5 0x74c0ea881497bb 0x2a560318a9497bf)) (q (w 0x17c25f0c22711d1 0x2dc43c4be3895e 0x2f5c04287ec97cb 0x1eec0fa87d4810b) (w 0x18c0b34085810a 0x58640a81608f77 0x23a2025c04b169d 0x10d450d47d5894e)))))) (q (q (q (q (q (w 0x23ec54c47ed92b6 0xfdc5b5865f09e6 0x2d3e1e084a30672 0x2f5e5c885ad0bb9) (w 0x10b25f3c3a913f1 0x19bc33e8b0902b6 0x23ec33880f282b7 0x102435786b50d6e)) (q (w 0x21ac27c8a9881e7 0x2e9c360864f0cfa 0xf245b54be98782 0xce41e083f097d7) (w 0x1364128888a97db 0x23ec33f86950d86 0x19fe29884a308ee 0x23a2470c8e11531))) (q (q (w 0xee455b4bef8a66 0x11ec23c88e897e3 0x2fd6079854a97e7 0x2a62492c92513c9) (w 0x249436084f90cfa 0x19f614884a313ca 0x2496204812d172d 0x2e5e1e284ad0abd)) (q (w 0x4d25fbc01f14f1 0xf2c1c041358906 0x59a241c29106c6 0xfe25fcc129036e) (w 0x2fee19982bf05e2 0xccc1378a6f07f1 0x2ff611a8a8894df 0xffa5ffc063057d)))) (q (q (q (w 0xd942d34c0186b6 0x14cc1cc854a9807 0x301644981e28733 0xfcc1fb83a913b1) (w 0x2cc05c85ae980f 0x302e02b85a69813 0xfda606c53113c9 0x17b42ec4c0f93b2)) (q (w 0x8e411a85f49823 0x3056504888a9827 0x10b2499c0a71265 0x128c4f28c1789e6) (w 0x16842dc80969833 0x14405c80da812f 0xe041858aba8b73 0x65c0a54c1b87a2))) (q (q (w 0x59a60ec16302ce 0xfc0b14c1f80ba 0x308e26b88589843 0x75a612c8151349) (w 0x2e342f841d78b5a 0x30a60a9843e984f 0x7600b801d02cd 0x30ae23584690d45)) (q (w 0x8f2616c5d91839 0x14d416d423d8a6e 0x14dc1058562985f 0x6e40d985f09863) (w 0x87c10a81609867 0x8cc11b85f082c3 0xb6c2ef814a8467 0x30822efc28f0522))))) (q (q (q (q (w 0xd40b14c218072 0x308661083850076 0x63a61ac2f309b9 0x30d416d40298052) (w 0x111420e418f93b2 0x30d624b813c888b 0x612222c40b0889 0x2144384185810a)) (q (w 0x2536042894c90e3 0x1a125c0850495 0x2140064007810a 0x460428010801b) (w 0x2a320e3c085038d 0x21456c4a8d810a 0x2e560428b9495b3 0x2fa042c0851539))) (q (q (w 0x137254ec11b00fe 0x12d626b84b50366 0x137261bc0070d55 0x67c6134c39837e) (w 0xbfc0c9849a9877 0x4434741938aaa 0x4432b42ff800e 0xd0c5ca8007187b)) (q (w 0x64c0804c3f869a 0x4400686a48327 0x3461b4c41800e 0x443214c378022) (w 0xf45c84c43800e 0x1c0068c3c807b 0x85410f85f49723 0x3116114870c987b)))) (q (q (q (w 0x1cd2623c0b71625 0x346214c498222 0xbfe00682fe9887 0x1aaa625c4a709b5) (w 0x12ac26c4c4d8106 0x2ea65d4843e989f 0x265c26d4c5188a6 0x5c00f880c98a7)) (q (w 0x315e2c7855298ab 0x101209bc137136d 0xa3c58249b786be 0x128c5044c59861a) (w 0x107c17d849c9413 0x317630d86a098b7 0xefc19882951215 0x2f5623e8bd498bf))) (q (q (w 0x22d262ecc5d04a5 0x13cc5c34c618786 0x31964d482bc98c7 0xac2633c0b70e8d) (w 0xac616782d3062a 0x22fa634c2911489 0x2f0245fc3d1052a 0x8e40a44c6b8526)) (q (w 0x31be30080d898db 0x128c14889e31609 0x135c1368af2960b 0x21ac279831295e7) (w 0x8ca189c67d0522 0xd4c2024c718b4e 0x314628c8c5098e7 0x31d614b82951781))))))) (q (q (q (q (q (q (w 0x94a63bc8c515c9 0x31e619f88c90386 0x1f4263dc23b15c9 0x128c1894c7d83f6) (w 0x31fe05b80d88627 0x320626b899707ed 0xe02486c90d056d 0x17940b34c838ca6)) (q (w 0x1f4459887c88bcb 0x1f4422387ce990b 0x1f3c22a87d6990f 0x1f2422c87ce9913) (w 0x71e27181c69917 0x14e42b98323111d 0x323634d8a6289c7 0x27aa647c35d09e1))) (q (q (w 0x30ca648c28d0286 0x324e60e81670bb6 0x32560fe81f70f4d 0x14b264bc8f90d79) (w 0xcc45344c9988b2 0x327625c83ea9937 0x318a64fc9ff0f51 0x15942b184ab0952)) (q (w 0x30d4210423d847a 0x4ec2104c35883a 0x11c21f4c63850a 0x23ec44e8c18808f) (w 0x327614f8c9c9833 0x12ec25c82e70309 0x142429d853d056e 0x612650c4910926)))) (q (q (q (w 0x12e458d4ca38926 0x32964dc81e29637 0x2c2226fc4df15b1 0x14ec2aa45f38be6) (w 0x329e44e855e95b3 0x27e2249c49309bd 0x137e2b1855f046a 0x1bf2654c143121d)) (q (w 0x7ec3eb4cab98fa 0x2432657c703195b 0x1362486c5090a5e 0x13244e14cb18d2e) (w 0x270e5038b088993 0x281e53589b114b9 0x30f2659c05d1375 0x18ec6094cb58b5a))) (q (q (w 0x303e2fb8c0e996f 0x12842518af90fa1 0x32ee02880dc9973 0x32f62508af90f69) (w 0x132265fc0631551 0xce465f44c989c6 0x125e24b855689c7 0x11a451b88e110a1)) (q (w 0x237c51b48e188ce 0x21d461c4cc194d6 0xc342548a049987 0x9b461a4a05865e) (w 0x331e0da8c3c998b 0x231e49c88c715d9 0x744bcc9791019 0x130c3bb4cc9802e))))) (q (q (q (q (w 0x8dc5c682328eef 0x1f5625287d4971b 0x59c10f80371719 0x186c2f58253134a) (w 0x5825c6c12d037e 0x113c64e416183c2 0x2a4e2938a92993b 0x1a1258dc44f1635)) (q (w 0xd8c1e646858312 0x2fe08d80be879b 0x328214dc25f0535 0x139c2494ca1889a) (w 0x139e2328bd48927 0x31d25eac46517e5 0x119c3ea4bf384be 0xcbe1978c588fab))) (q (q (w 0x26122efc2930bbd 0x9740c7498594d6 0x2e1e52e8b86831f 0x318200ec01d02c1) (w 0x97c2ef4161816e 0x63e51b818e8bbf 0x19aa51bc58f1661 0xd2c6214a319462)) (q (w 0x155c29e8ca298b3 0x7e4377453d8aa6 0x31d61e98c7a98c3 0x1f0a651c53b0aa5) (w 0x14340f94ccb840a 0x128c4e1450d8a02 0x12a4251829a999b 0x121e3448486999f)))) (q (q (q (w 0x1b1c652c8f11949 0x6fc1298b8d0c26 0x78a668c12d0476 0x22746524cd38256) (w 0x33563088613194b 0x4b42f18ca50bc1 0x50c548815e994b 0x34c05c81f30b5a)) (q (w 0x25e40b3415f815e 0x111c260884892f3 0x11d44bb4cd78816 0x336e255824c99b3) (w 0x21266ec58d1675 0x8c42b240858936 0xfac28884a103e6 0xe0c14680af087e))) (q (q (w 0x149c440889d12a6 0x2dc4484cdf8782 0x8543424ce198fe 0x19ac35e8bfb0d0b) (w 0x6bc478866f1352 0x26ec2e185c70b96 0x1af6031812d01be 0x22c2671c2210e31)) (q (w 0x29ac124855f14ea 0x22c633586c7175a 0x22c2672c2210e19 0x2742458c26109ea) (w 0x339e03189d1825a 0x325e478866f192d 0x824293844d175d 0x149c2964baf849e)))))) (q (q (q (q (q (w 0x224644880d899d3 0x170c32a88f11809 0x1d2c63f80b7171a 0x213c430812d166a) (w 0x2e36213837d10ce 0x78a602ccd504a5 0x31be0ea80b318de 0x78c27b8a751309)) (q (w 0x23c444e866b043e 0x4b42e185c10b96 0x2a446098c0499ab 0x33ae0968215043e) (w 0x37c2dc80570b5a 0xf04405885919aa 0xed266ac12d18de 0xb5416c88c30442))) (q (q (w 0x19042d6825f04c2 0x26ec675805100ae 0x31bc66a81bf140e 0xb561e08547025a) (w 0xb662d682391879 0x1441e08c6f180a 0x336c2fa4cd580ae 0x2cc4484cdb9826)) (q (w 0x85466d489186ca 0x15c66a81270b5a 0xf0444881bf00a2 0x186449c874099d7) (w 0x212c0df8ced8b92 0x85410f8cda99df 0x33bc67580de99e3 0xb5440088471096)))) (q (q (q (w 0x1cba5c6c427171a 0x646028cef8476 0x36200cc9750f4a 0x2e401c887790ee) (w 0x33c400c85ac99e7 0x25d43d2879d0f1e 0x1aec4b240198f42 0x1cba35dc4fd0492)) (q (w 0x30f42d686bb19c2 0x1e3c00c81b504a2 0x1e9444887a10f3a 0x661be897519e6) (w 0x18ec557839b0701 0x331c67846bb8c56 0xe6c05c8382955f 0x2abc1cdc63b0d76))) (q (q (w 0xfcc5d683f70662 0x17042e588810cd6 0x25d43d0801901be 0x1e3c3ce87990f4a) (w 0x109c1be857d171a 0x23c459b40198566 0x94c0cf895a8d77 0x18446678472966f)) (q (w 0x11ce1e08253049a 0x11cc5c6c23b0e61 0x1ef40df805100ae 0xcc41cd4ccf8f82) (w 0x28d41f98bad19b6 0x1a6c335890d1862 0x172c0948881113a 0x37c4dd85c10b8e))))) (q (q (q (q (w 0x1eac3dc8427199e 0x1f041e08891037e 0x1e243da857d0f7a 0x2ebc67482b30032) (w 0x333e09689ba8033 0x209442781bf00c6 0x138c40d4ce190ce 0x33a61e082d51096)) (q (w 0x33c642586bd1041 0x33a6674844119c1 0x19ac2e58c7f0e5d 0x33cc576872e99e7) (w 0x1e4c3d08cf38672 0x2b6a67ac42719d2 0x50c1f585c70942 0xce44ed828d01be))) (q (q (w 0x1ebc0df89b500c6 0x6467a87bd0f12 0x28dc41f4019975e 0x184c23c86ba95b7) (w 0xf2c1e8825305b6 0x16b42d78aaf1826 0x6fc41d87fd1086 0x14402b8a37043e)) (q (w 0x6fc0968c6f1376 0x33de51b883699eb 0x33d2658c6bb1961 0x149c56d8cf7117a) (w 0x33d62c7852c95b7 0x33d440c4cf7907e 0x33e403189ba99f3 0x20da67dc1bf025a)))) (q (q (q (w 0x2b6c67d4cfd99ea 0x2b6e2938cfd19ee 0x1eca67dccf50f2d 0x6467d8adb19ea) (w 0x33a200cc527175e 0x1e4a56dc42708a2 0x2b6c3d0845119e6 0x1f0429c8a3495b7)) (q (w 0x32fc2e383c10d36 0x1ebc031833901be 0x1ef43c48451037e 0x31fc3a34a3595b6) (w 0x20fc2c78c970b86 0x1aa45574adb9096 0x207c2d6810f0b1e 0x1b2438c87f51032))) (q (q (w 0x884031805100ae 0x6fc63789bb19c2 0x1aa6220812d15b6 0x3382364cced01bd) (w 0x206c03186c91176 0x2b6c0df86a9106e 0xa2a354ca3508a2 0x43c0538373142a)) (q (w 0x88462b870d0a16 0x17c364c6cd0b1e 0x33bc129405f8f26 0x17c06f85c90c32) (w 0x17c0e186c880bf 0x1b2645d87a480bf 0x11442c7877b00be 0x28d435487970f42)))))))) (q (q (q (q (q (q (q (w 0x18645c6825280bf 0x18c0df80df0b92 0x1aa445d87c08d53 0x1e243d984510f5e) (w 0x6451a805f0f7a 0xdc0a54019975e 0x78c26788dc806f 0x23c435d889d0aba)) (q (w 0x4b42f185e10bd6 0x269401b816680bf 0x17b430585d900be 0x87c602823902ee) (w 0x6fc0968cd1042a 0x17b42ec803680bf 0x17e1e0805e8c17 0x17c354c4410e0d))) (q (q (w 0x182a46ec4270dfe 0x94c10a821f033e 0x178c4d28167037e 0x163c64b860b8c26) (w 0x4b40df88dd0df2 0x1bac37d87030dfe 0x2ebc21380190dda 0x4fa00cc24f0412)) (q (w 0x107461a8191005a 0x303a09fc2811252 0x2274335821f1736 0x8d411c85c10b96) (w 0xf04675824d01be 0x111c205813e91bb 0x2eb41968cb6946b 0xf045cd8cbf0aca)))) (q (q (q (w 0x172c33585c1113a 0x219a56dc06301be 0x2b6c5d7c99f1166 0x20844058859043e) (w 0x2b6e57c84a10a8e 0x6fc4da8c9113b5 0x23760df88dc980b 0x2374607c4411049)) (q (w 0x2b6c60287f5103e 0x2be42508a3519ba 0x2a8e1468aa295b7 0x4944d489eb0842) (w 0x276c4dd85c70286 0x18c223840b01be 0x33e466e8cf7037e 0x111c28c8adb146a))) (q (q (w 0xda42d84adb8032 0x2e402c82d88b63 0x227406c80df0aca 0x2244335865f0b96) (w 0xdf43d2897507ee 0x310a16cc79d0f1e 0x125c24a81850b62 0x1ddc66b857d0a9e)) (q (w 0x1e8419c82d90a72 0xadc3c98cdd0942 0x14642238cfb027e 0x102c56d874f0f16) (w 0x30143de42d98032 0x33d43d78cdd0f66 0x1e2428c8447027e 0xb6600c840b05b2))))) (q (q (q (q (w 0x199c24bcaed0dc9 0xce425084db0d3e 0x1be43818af9037e 0x4fc67a86f519ba) (w 0xb643758519088e 0xfda00cc0190816 0x9ec52342d998a6 0xb441698397053e)) (q (w 0x16bc16c832b13b2 0x26ec027805100ae 0x78a1cbc7eb0fba 0x197c2d9889d138a) (w 0x14dc2fa45b18cd6 0x193435f839b0abe 0x2eb419884d50d76 0x6e42d883f707e6))) (q (q (w 0xacc21383970366 0x31bc1e087eb0fba 0x133c2ae4397825a 0x256c4bb85eb194a) (w 0x15c2d685dd0296 0x12ac09689bb00a2 0x134c35d893e8297 0xadc203814b09a2)) (q (w 0x109c63783970942 0x4b41e087dd08a2 0x2c441538aac8297 0x14ec1b4843f12fe) (w 0xd445648a4702a2 0x16442c688bd0632 0x54628c84510a5a 0x22ba1cbc09d0349)))) (q (q (q (w 0x16343f785470296 0x1464228852d0b22 0x14b42c887e70f52 0x52e28c801908a2) (w 0x133e06f8c970b85 0x1fbc3f380630b1a 0x18c26744d18fc2 0x7dc3e787c909ab)) (q (w 0x13442eec5910b63 0xfdc1dd85de89a3 0x19ac23c890f1316 0x6cc35d85a31352) (w 0x26ec2e185c70b96 0x18c19c812d01be 0x17743f087eb0fce 0x7dc3d444d189a2))) (q (q (w 0x52c26885dd8f4e 0x22a44b3414b8032 0x13543f344d18a8e 0x16c42a388a90fc2) (w 0x2cc42ee85471152 0x642a3814b1152 0x135643780d88297 0x16c61e180b707ee)) (q (w 0x1e2c3bbc1f70f19 0xce42d8873490df 0x111c26887ef0fc2 0x24fe223840b027e) (w 0xf043ed82471601 0xce42d88aa90772 0x7dc3eb87c900c6 0x134409f8cdd127e)))))) (q (q (q (q (q (w 0x21bc0a5840b088e 0x7dc378414b8032 0x52c49fc6ef048f 0x244c3cf40198032) (w 0x1dac1fb414b8512 0x97c13089528ed7 0x304c663825284c3 0x1bc05381009227)) (q (w 0xe14184829a80df 0x13ec13a84168537 0xe1635d81e308f2 0x25de20584491251) (w 0x2b7a554c0b70e61 0x2762556c9cd07a6 0x5dc1214adb873e 0x90e0fc801882ef))) (q (q (w 0x22c256fcca10aa5 0xe0c1fb83630672 0x259a458c66b0782 0x62c66d4c0588a6) (w 0x78c269839b0416 0xfdc1f9830b0492 0xe0c4498387175a 0x227433588b1119e)) (q (w 0x17042e588f11102 0xf044e580d90b86 0x15f42c687db0fae 0x1f4c3e687c3180a) (w 0x109c12187c50f4e 0x31942e3418b8032 0x14642298cf48487 0x6410180190316)))) (q (q (q (w 0x102c09c879e8317 0xfac28389bc8273 0x9242af82310942 0x149c1e08cdf09ea) (w 0x17d21cdc89d1102 0x18fa269c217044a 0xe0c3ef83631656 0xc3644083c1061a)) (q (w 0x1cca283c2f70515 0x9ec17f49bd87a6 0x301600d84169657 0x244e48981711879) (w 0x62c6304c358b5a 0x27435540198032 0x314e28c8cf48317 0xab415d80031989))) (q (q (w 0x27ac21d828d063e 0x146441b840b088e 0x16cc5e24c658566 0x312662487129923) (w 0x992650c08b0ef5 0xa1c173800d0022 0x14461a4ca58512 0xe6a65bc08f012a)) (q (w 0x2e461a414d829a 0x31aa61ac08f012a 0xafe15f82bd04de 0x233c3ef830b150d) (w 0xa4c43c4a87870e 0x4b460e4c6b80a6 0x254411c868c998b 0xcb408a83631736))))) (q (q (q (q (w 0xcd450941158782 0xd841b1863f06f2 0x30b2346c3830fbe 0x2edc1c147df8b4a) (w 0x30b605c8cba9427 0x922635c0b918d5 0x2a1c46783830346 0x2ab6556873e9977)) (q (w 0x22042298c5309a2 0xf045094cc7913a 0x1cca663c881198e 0x22c66380b703f2) (w 0x314c0fc87cc998f 0x1b541bd4c5388a6 0xcc36ac375072e 0x244c19c85ad0f92))) (q (q (w 0x1c443e187d707ee 0x7e43e287570fa6 0x184432f8c530782 0x254049808b198e) (w 0x33741018019011e 0x331e2c7877a98a7 0x168c668c1e102cd 0x2ab266fc0dd0b8e)) (q (w 0x2274440808b198e 0x59c0968836955b 0x4b46324ce1888e 0x1e5c4ee81670286) (w 0x28d45e78cfc98cb 0x28d66708c6519f2 0x30d430a893d129e 0x146400c837d01a6)))) (q (q (q (w 0x1e5c0df883b0ffa 0x18bc65b8a3498cb 0x319455686110bc2 0x20fc3f28797037e) (w 0xdf466387fd1076 0x314c28c80190116 0x6fc66f4a3599ba 0xf040458a12955b)) (q (w 0xce44644a139102 0x1e343d08793186a 0x30d2632c3c10f1e 0xfdc12e866b0c36) (w 0x34c1e083391286 0xf0444e8a6b0e76 0x4541fb4cdf816e 0x29ac31b866717f6))) (q (q (w 0x78460e41158782 0x16942ec81150bd2 0x202c4108095011e 0x2274440842719be) (w 0x1f9a0f0c0d30172 0x307409689bf088e 0x19ac13685eb1742 0xce42ec83f71286)) (q (w 0x1f743f787e10b4a 0x22c2138c6503c2 0x2274535808f012a 0x284c06980b90782) (w 0x253c093815e83c3 0x11cc30a82351826 0x2542d681bf186a 0x1c92093c08f0172))))))) (q (q (q (q (q (q (w 0x57e049808b0daa 0x57c09386d50e25 0x47c0a9872f04c2 0x11441cd81eb03da) (w 0x284c05b81e10566 0x22c440889d14d6 0x49e1e080930a32 0x1e4c40f87f5196d)) (q (w 0xda4173826682bf 0xa9c141827b06d6 0xb441698375053e 0x57c41041e188a2) (w 0x13c4ca832b03c2 0x184404580dd07ee 0x9e20afc65f0b82 0x169430f85d9198a))) (q (q (w 0x2fb414982f10b42 0x1784031898b101a 0x7820f6c65f0c5e 0xadc1348151141e) (w 0xdec1cb850f0506 0x7b43f0845106ea 0x1fbc3c689810da6 0x57c3ee875b0e26)) (q (w 0x24c28c808b084e 0x17041e0808f012a 0x1fd461a4151824e 0x47c134415f903e) (w 0x143c1b5843f141e 0xdd41bd8027058a 0x9e28c845103c2 0xce43f0833902bd)))) (q (q (q (w 0xfdc19580270e8e 0x184432f8151016e 0x8241e0808b024e 0x337451a8c530032) (w 0x5460fb87cc824f 0x268c186415f998e 0x7dc3c587cf0d1a 0xe1c1858a6b04c2)) (q (w 0xf0446784a115f2 0x7860af889d1102 0x2cc4239c1f70f91 0x784543468d8b22) (w 0x233c12481a30d1a 0x22741e084270706 0x7860af888104c2 0x33142a98c871219))) (q (q (w 0x19ac2f581f70f16 0x1644213833907ee 0x176439d87470782 0x2dc05c80d30b4a) (w 0x220444e826103c2 0x1644598808f012a 0x1e2a0f0c08b02be 0x109c0fb87c503da)) (q (w 0x9260fb87d683db 0x57c0f0847303da 0x2cc404780950116 0x2b7c5c9415f8b22) (w 0x57c22684d103c3 0x64093824f0b22 0x227465d412798a6 0x16340f0415f9102))))) (q (q (q (q (w 0xd9462a800083c3 0x1eac48583830526 0x198c49e865f1102 0x7b61e0833907ee) (w 0x29e43c4801f17fd 0x24f40f680b903f2 0x1eac19c83f70cc6 0xc6461b41ed8782)) (q (w 0x143c1b4827b056e 0xdd41bd8451004e 0x7b466387b30f5e 0x7b60458cc70f66) (w 0x1ee41868cbd119d 0x227444083c10f56 0x198432f866f1552 0x2441e0833907ee))) (q (q (w 0x22c66387b303da 0xb04614826883db 0x9c141850f06d6 0x114428c837b06ea) (w 0x1d4c0f687af0583 0x3720f6c7a70116 0x1ef2186c15f0b82 0x49c00c81ed19ba)) (q (w 0x7b60cf8cb4824f 0x326a268c0631559 0x3741fb8bad0072 0xf0c43e83cd16f6) (w 0x17ac6684039816e 0x262c1bf83f68b4b 0x13442d286390cd6 0x13460318339037e)))) (q (q (q (w 0x37403181f90f49 0x2cd41fb866b0b96 0x17663a580b706fa 0x14f40e484bb0641) (w 0x267c43386e1089a 0x176419583390676 0x210c2a382c1104a 0x49c3c3808b198e)) (q (w 0x49e09387db0032 0x49a190ca9f01b9 0xd8c1c141278882 0x25a2ecc3cb0977) (w 0x197c24b40978236 0x1be419c8453029a 0xec4bd414d998e 0x1561498055070e))) (q (q (w 0x25c54e83650705 0x1a3600f8cc8892f 0x220402a8221092d 0x1a3419c88c70782) (w 0xce41e088e7037e 0x53437582470e06 0x1c0c0458cc70df2 0x49c00c87070dda)) (q (w 0xb020a6c1270dde 0x53437a86ef0dd2 0x337409380190116 0x5361d788e88033) (w 0x1b3200cc4410031 0xdca160c1bf0386 0xb9c24bc26904ca 0x1b5600680070022)))))) (q (q (q (q (q (w 0x17dc343487d86a6 0x231e14583728d0f 0x10142a98b6f0a16 0x28dc05180e3088e) (w 0x14646638cf50b1e 0x26561b48374921b 0x26fe38382050fe5 0x2eda507c36906e5)) (q (w 0x6b44ad4a138116 0x1b6c19d881c946b 0x2a1e1b485148db7 0xde248dc91b0f85) (w 0x1c0068269015a 0x125465282e70022 0x2c445678372892b 0x14042a94a9d8a9e))) (q (q (w 0x2c4c3008bc4953f 0x7dc3c546018126 0x2b7e0fb86ee955b 0x170430088811125) (w 0x1c42300cc47016e 0x11742964b1383ee 0x1ccc5ce87c896f7 0x2dec0fb87d11727)) (q (w 0x2a7c0f08aad15be 0x90c06f41e1840a 0x2ed628e8bb48487 0x20925dbc1970389) (w 0x2fb63a58707173a 0x243a286c50d0aa5 0x2a725fdca25086a 0xaf260ec5010a0a)))) (q (q (q (w 0x1154562491d923a 0x7d45c9878a986b 0x7d466e87d09727 0x24b428b8b7b1726) (w 0x27fe0fe89fe9727 0x1d2a623c26d0d95 0x9cc20b4c53816e 0x2c444634c55825e)) (q (w 0x31961348372918f 0x2b2643c34307f9 0xd341fe4c9b8106 0x32ee1028ade996f) (w 0x32ec65ec4ef0de1 0x332628588c6998b 0x12462ab85530922 0x142c46389f106e5))) (q (q (w 0x2b3c4b848c78aa6 0x2ac668c5570aa6 0x124e249858099bf 0x16062a98b6f1991) (w 0x283a664c50119e9 0x25c230ec53b0c3a 0x33862ab85530836 0x2cca664c5531992)) (q (w 0x325c09681c100ba 0x2f961e98be49667 0x33a619983af07f1 0x1cfa675c1af04a5) (w 0x11d45844ced87a6 0x153c0458a6499df 0x102404c4a65992e 0x33ae11c8cea99e7))))) (q (q (q (q (w 0xc4a0e4c1c90309 0x154a189c67d09ea 0x15e4080467d92e2 0x17f41da402b8056) (w 0x16c139880c8af3 0x25c602b8c088bfb 0x2422519c0571465 0xa544554cfb80ae)) (q (w 0x22043b54cfd894a 0x29645e2476b913a 0x1b04327895299ff 0xf041fb8a750606) (w 0x28408481928607 0x157c0d184b094eb 0x34062d0861e8963 0xa441b08aff0575))) (q (q (w 0xf41c34d0390d6 0xf6435829109f2 0x276227cc3af14d1 0x29a61fb83f30756) (w 0x1592682c4a31735 0x2e5c31f4d07847e 0xf427a83630bb6 0x29ac47d888110d6)) (q (w 0x2b8c428403d913a 0x119c61145db88ce 0x6842594c2388ca 0x176c5718a250bf6) (w 0x25404785ae8967 0x24240998c048bb7 0x301600c86fc8bf7 0x21aa684c2911305)))) (q (q (q (w 0x22044e683d309ea 0xd9405f4d0b913a 0x343611a8814817f 0xc4a687cbab0e61) (w 0x30243124ced99da 0x344651980dd04f2 0xb2a051c0a31709 0x72a689c2d3008a)) (q (w 0xa5c1c341cb80b2 0xd945834d158172 0xa445218bd6960f 0x30060878c0097af) (w 0x2a6268bcced107d 0x70460f4a99918a 0x346e46d86ca9a33 0x20462aa881103d1))) (q (q (w 0x1df63be89d30b59 0x1fa43f083130fdd 0x229c2c889d38782 0x229e2c68547115e) (w 0x1e92457c1fb1995 0x1e6c4ba87a10626 0x2fa665c37d0f2e 0x2734435838714e2)) (q (w 0x14bc326867b0d7e 0x11d4148854f14ca 0x3154584854f84da 0x330c5844a65882e) (w 0x29c402d80be9987 0x9440b3886b070e 0x220447d8d0b17ba 0x4b433b866d0bd6)))))))))) (q (q (q (q (q (w 0x153a02dc3c10522 0x105c62a8b090b1a 0xf04189805b0fae 0x1f3c3ed8409025a) (w 0x1f443d3878b0f92 0x3440fd8ac70f9a 0x16c53240bf915e 0x2a2c3ed805b8782)) (q (w 0x1e2c3e48409025a 0x32243e687d10f4e 0x16340fd84cd01a2 0x2fe45780bf08c6) (w 0x1cd2128c8a71165 0x1f922a7c6f1173a 0x7dc3e84a6582a2 0x7842a74a718fd2))) (q (q (w 0x1f5c5a787da83c3 0x1fcc5a787ee8a9f 0x2fc0f0854f03ee 0x2994128886f114e) (w 0x11cc3f041e194e2 0x1cc20f0c1e104a3 0x1ecc3d78789173a 0x2f5a437c7b70dda)) (q (w 0x16432f888111f6 0xa444a383f700a6 0x2f5e26889b4914f 0x36410f8c09090d) (w 0xdd4136808b14c2 0x142c20485fb06e6 0xf42e0866d0aa6 0x1e9420488a70666)))) (q (q (q (w 0x1e643c786eb12ea 0x13341be85470f36 0x1024096805a807b 0x32d202dc6fb0e0e) (w 0x121e04a8147028a 0x1f4c35e8bfb011e 0x229e03187c50f9e 0x19b412986851611)) (q (w 0x5140968bdd0c22 0xa444a3833317f6 0x8c4286468580c6 0x21e40578bed0d0a) (w 0x50c2a384cd0522 0xdf459a806317f6 0x16c5ce88a70e82 0x32d202dc4cd0a8e))) (q (q (w 0xc3429e80b9032a 0xf04031808f012a 0x211442b86fd0d7a 0x16c40288510eea) (w 0xf62a384cd007a 0x16e3838b4f0e05 0x21e411880af0a19 0x2fec1e086850286)) (q (w 0xa442a3884b10ce 0x153c02d8bd700c6 0x134416a430d8522 0x211442b86fd10a6) (w 0xf601e8ccb061a 0x6fc634843502cd 0x1cfa16ac46319ee 0x1be4148806317ca))))) (q (q (q (q (w 0xf441c87971086 0xf605f81e11166 0x16e2be858d00b5 0x23c186c0951969) (w 0x202c42c8cf1086b 0x18c5fd8145028e 0x15f46658bd71096 0x151c148805b0b1a)) (q (w 0x16e01e80bf03c2 0x215c42984d100bd 0x1e6c37e857d0b1a 0x78402d8851108a) (w 0x210a02dc03d017e 0x15f42c6851d05aa 0x1f3437c812d00c6 0x16c41c88370f2e))) (q (q (w 0xf605f81e1007a 0x6543fa881f0869 0x16e3b2853d099e 0x16b429e81951879) (w 0x1fd43b2881f011e 0x31bc0d78cb480bf 0x16c02b805f19aa 0x1bd409687f5103e)) (q (w 0x21e202dc819104a 0x17e05c8051052e 0x22cc41283c100b6 0x343202dc8190dea) (w 0x1fb4047809508f6 0xb5646e89c3049a 0x22cc41283c10946 0x207c02d8821037e)))) (q (q (w 0x1e4c40e812d0fea 0x206405f86f51036 0xb5202dc1e1007a 0x20841e084a3037e) (w 0x16c2be858d104a 0x1fd43c986f5025a 0x207440c881b103e 0xf605f81e1007a)) (w 0xb6c1b183ab1185 0x2dc0911812 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,99515802632220),(12,1139537711398584407),(14,49183586034495472141633224403134357522),(19,127007553298580),(20,98967322140813),(21,68916151230907249048395924),(23,7342691439533838475398),(27,1324114368627269641),(28,32156849829845669214598772023220833537783253606404),(30,5132019151058980652382885805482037),(35,74357498236005667501695111),(37,1108003719927357575),(42,6936863888217669286326006142279687),(45,1182071540700682063875114361678087732961927189),(47,3800452665380647936007),(52,8560226109437798129797),(55,87971467501701),(56,62870636653085369849487502),(57,62871706577752443885592712),(58,47525377332660032134062992879830302726),(60,127006949040225),(61,17046904958),(66,76473413554713552789799074),(75,1033125766064871882756),(76,13209454080476299665487),(81,574473397016998188673163010197),(82,125907571744921),(95,5132019151058980652382885806022743),(96,25994340227052891329839108),(102,117659959230615),(103,38387564200851427920691238),(116,8412530502476195242009),(120,1126021967331434643),(121,115154353777909426801123369),(125,38388006967749042118574128),(127,122408425186410819356295234),(138,321050808801649750487067023197903052693447705091964932),(139,140754468872365),(140,13245334269153927553118),(141,548888),(147,9335092931777203462169),(154,1393944955634461165888940487110925186152833028),(155,9335097462319832473769),(156,1044962122512277637),(158,810742502202318980),(159,76473118411324069504254120),(160,1026919682362613892),(164,32038674249289998237229062),(165,127558718603397),(166,17614238568165740544017971682778382365),(168,15033966688),(170,819750800968704134),(171,1035927981531660455),(173,8539926918379562255679575762018345),(175,68623971425745345577507974570825662468),(176,3579082729299630088217),(181,100067437764742),(185,138554573168781),(187,38085074311363110877102110),(193,14020088513050473963612),(194,102266259734690),(197,6641535013599545688116),(199,1010270297401675909507230244912),(201,76473782543651415709163668),(210,1212563),(213,1080995317645164735),(226,277330607695589446404865884176),(227,77078097884012491241300130),(228,8892168410377017901201),(229,12101519016052702519301),(235,19949416080169151068422148),(238,837769598330101906),(242,14899929238),(246,2150098845719631832337928748580868),(264,32038858743756181790359570),(265,1144052860663316671),(281,14610298723676822274079),(286,4259926916113631044249863330461796784100638751),(289,2951807853050911162376),(290,4612235513113841639501),(291,100615515013144),(292,16107708528),(293,1148522920622260386),(294,4685968442362645954608),(296,13422362688),(301,80273342496835),(304,1540300898059345987),(306,887298196832829572),(307,896305396087570564),(308,950348591616016516),(309,124804368744580),(314,1459208065542299652),(315,1459221259681832964),(316,1459221259950268420),(325,1026932878649892996),(332,12027664488512367419398),(333,56826565860819630663410164219372421124),(342,963883583378350214),(343,1035941177416278150),(344,70126184003803232857030790),(347,1071984270166999137),(351,3657466509065925752195006043365936717879115780),(352,756683909819277361),(358,7674777890300112208007),(364,4169459609949992255536),(365,15053020595190753755202),(367,923326993851793540),(370,986377388634980484),(371,119860593524899),(380,8560320698774741164228),(383,119860593524918),(385,106390158148574576292544591),(390,2150098845719262865923560785985542),(391,1459210814321369092),(392,7933005284632488460420),(393,4685981958111276752969),(400,3579091732646768853000),(407,4685981949314176983048),(440,1860047126156558406),(450,4650189989824111432634163584393999357374005252),(452,1253406),(455,122060220711062),(458,1013428127551529110),(459,1286291),(460,1711436585126060123),(461,1022608598670481767612419940439),(465,124826092304153396034289690),(486,1540281106178498585),(499,139653010940118),(501,1071984270166769830),(513,9445818456958974943392),(518,15436906723),(537,100065826807861),(538,262463238002839705312934666246),(539,864776898751234101),(542,1482899),(544,2089213),(546,1085497268072390852),(566,1761413),(567,1144046262788087982),(568,1044949476249747589),(569,13423353928),(577,12618144960200965808201),(578,2271899778577775274351287710793772),(579,17614360195767043623807584966459695122),(580,13429788191944442740780),(584,1153060609002864840),(585,77078356138429525322555554),(586,626469297182805269617078141080),(587,89070240841860),(589,1080994217999302828),(590,1135039063399170220),(591,1135037413527748780),(600,7748786679091591283086777245089855),(601,3992146471252161624255490651304732565120294978),(602,7464832944337904382840132212473897),(605,1540282755714834454),(607,633902378211998707192077582498),(611,1144046262788341966),(612,633902378470275652120437309614),(613,1144046262788145326),(615,633901768398686342254898085896),(616,2292152471877090215695431558701077),(617,1819512527936405533),(618,194065480204308),(623,63473212966837899587181743815665393708),(625,34155733495842073737371668),(627,309519165997544756919495245870),(631,12886155328),(636,1382790498151249048521751127997607798269591556),(639,15385134050510213890067),(643,1026935627428962436),(670,1153060609002422434),(672,1589840494832894014),(674,1144052860663316666),(679,76775644802396096719151177),(680,1153060609002873019),(686,130568674500334762670415920),(692,9482775003198496850098),(699,1153061708313116862),(700,307041169708493860410606764060),(701,9408947493954839863391),(704,1153060608130293960),(705,17114833089),(709,13134536697922923634724),(720,1751936540138848260),(721,3481897),(722,15975119085003753037832),(723,1787965337157812228),(724,3579091739243838603272),(725,1751958533056086060),(726,1823994134176776196),(727,1842008532686258180),(728,3579060207449779937300),(729,3547445),(730,105565331103797),(731,3318031),(732,10330568516986596392967),(733,1585336894333083677),(734,84122639171612),(735,307042076661112988414421516332),(738,3449113),(740,3514649),(741,3547417),(742,214020291254243630300654520572190951052600703864324100),(743,3318043),(744,3350811),(745,3383583),(746,3547423),(747,8560329699926614810820),(748,1540300897656692758),(749,15089733919008555704326),(750,12080119860),(751,262470492369517729969126883367),(754,1589797059492610056),(755,163279154626568),(757,3547433),(758,1769972931565568044),(759,15385134053259932745778),(760,1783483730447679532),(761,484582695801235959953653036336204828999716),(762,1819512527466643500),(763,1842030525603495980),(764,127008492937417),(765,107604728577300715888910341),(766,99136086627477144262221829),(768,250092300902379941463010287641),(771,14056905428455328612372),(773,69122147955574957693191730501930786852),(775,80273342496875),(781,3547457),(782,1153060608466002139),(784,3252549),(785,3318085),(788,12064648055249806393410),(789,3318087),(790,2576128491667288936085707345477676),(793,3023177),(794,98966516506689),(795,3514697),(797,14942340130748496445506),(798,3318097),(799,14610298737421724516418),(800,3318109),(801,756685010740740136),(802,1026900988382969956),(803,900800198816596040),(804,864771401797632064),(805,12148080680),(807,3449175),(808,38387896287284599256899625),(809,3514711),(811,1134987379439861884),(812,2515281262251981717995589676318748),(813,1143994578694602878),(814,1080944183911415920),(819,3514721),(820,963850593599782998),(823,3416421),(824,3449189),(825,3481957),(828,9076838540031285583911),(830,17181941956),(831,108505778346419773397311553),(835,277332120402588641210264829996),(837,140202431144134),(838,34155733401252737667211269),(839,100065357119620),(845,3481969),(846,4169450589554852831249),(849,1860053722890649650),(850,1035908187637710950),(851,1008886589873487968),(852,139098422493208),(853,810728206269186100),(854,657604719426961424),(856,3416445),(857,1153060609002791112),(861,15385071001762416369684),(868,1139534412058181672),(869,13134568224770857803817),(874,14631420108),(875,262470492037476336092465086468),(877,8486403073003550941265),(883,140202162643094),(889,1126026915805282482),(896,3137879),(901,138548934615093),(907,1337628469735735332),(917,140752589545632),(924,80273342496798),(934,118210789040263),(936,1035946125218201747),(938,140753663353001),(940,38386973832971928358608918),(942,1071983719337238711),(944,17181941971),(945,14021128846212858519629),(947,1108003719121903763),(949,124834577955048839111696463),(951,13134545706772720951337),(953,309518863655292281484596330512),(955,100616588754984),(957,17181941908),(958,1002816059322052934992117514246),(960,140754468380829),(962,140203907670242),(968,756688860038086696),(975,1044961022799282309),(982,111225787599526599590420497),(989,10920801280799883427865),(995,8486403092793753395252),(1002,279808000370424893023302664236),(1007,6003845802397697481859374094794756),(1014,33249260523574189116170278),(1019,8855473082259450224692),(1021,1144014365272825887),(1023,1337631218984419376),(1025,34156139337704901708029969),(1027,1108003719926571031),(1028,15385147566807594008612),(1030,12101573072442572177416),(1032,626473226597592421680335437972),(1034,2150190453584585897409895756611588),(1047,1144000075715321909),(1054,1008926177124515936),(1060,1148548762434330850),(1069,1080983771162443888),(1071,140204243222753),(1073,176473294159880),(1077,12618036868861838114889),(1078,4169401061504159629320),(1079,569520125296681715473306017844),(1080,633901471333153050184327233708),(1081,1720444885033271358),(1082,3023205),(1083,3468379737509561810964),(1084,3468379737509561810952),(1085,3579060201952221798408),(1086,1085491219885859022),(1087,1148536116574019782),(1088,3383639),(1089,2810185),(1090,3121505),(1091,4612235516962065334364),(1092,4612235513113774637133),(1093,14093884496544566927422),(1094,1153061708313116883),(1095,9445881522749001416894),(1096,423386195406520339),(1097,1540282755446104086),(1098,1144052852273455157),(1099,140754603188460),(1100,1148539965200285846),(1101,1261048030589820950),(1102,3383679),(1103,115462211010693),(1104,115462211281029),(1105,38388006967749042118557776),(1106,17114833132),(1108,141295566454848),(1109,1612349146651205702),(1110,141304357945408),(1111,1253440),(1112,8762847738151551168705754112204822),(1113,17181958397),(1114,3579091739247999860758),(1115,4686022494356415168604),(1116,210562987049040),(1117,17114833121),(1118,140204713099496),(1119,38387453520385335926317078),(1120,1049444273005002792),(1121,3579091739247999860806),(1122,3137895),(1123,140754468765896),(1124,176478126587984),(1125,1724931989905834064),(1126,127008023060630),(1127,115465033918161135642271766),(1128,1761428),(1129,14094541001),(1130,3137857),(1131,13758963860),(1132,1153054010859135136),(1133,16980590701),(1135,3137905),(1136,8486011239493997764656),(1137,16980517093),(1138,905331839077220404),(1139,226505905651792),(1140,262470492037476332793191841836),(1141,896315842521899142),(1142,1842030526073315374),(1143,175934678769712),(1144,3416373),(1145,140754468872397),(1146,4686035992508765700127),(1147,1108003719122149526),(1148,17181941869),(1149,3383655),(1150,2941285),(1151,1720444882952871998),(1152,314470926191611300160465256496),(1153,38388006967746293205024816),(1154,38388006967746290789105712),(1155,77380144857964061660651685),(1156,1261037034399662085),(1157,3579091736498750930966),(1158,139103724904601),(1159,10920927384338228887560),(1160,138550679445557),(1161,122113314269304002955452469),(1162,1661854653530554376),(1163,100066028134453),(1164,1157557607600201781),(1165,105565331357749),(1166,2951807853050911178760),(1167,135254830145686),(1168,426008),(1169,1253428),(1170,107599010140683813456879657),(1171,2629929),(1172,1044961022799585444),(1173,138550747037760),(1174,1482776),(1175,1134990672538083352),(1176,684600476050317336),(1177,15369216133),(1178,17046683672),(1179,565269),(1180,1441221704109391903),(1181,1134990673343586328),(1182,3449161),(1183,10201071640),(1184,1477288985042165830),(1185,3579091732649990455304),(1186,3579082725450735730696),(1187,3579091732649990471688),(1188,9445881522749001547998),(1189,1711436585126035547),(1190,76171182117838041390874820),(1191,3449129),(1192,1720444883154198590),(1193,12618144956902162448454),(1194,13134536697924198768681),(1195,4686022487209388245054),(1196,4686022487208448499743),(1197,10920927384338698674214),(1198,9335160511064878760114),(1199,1080989267109322861),(1200,1585329197751697481),(1201,4685909894469455069254),(1202,11363649242107861958661),(1203,17181769959),(1204,14430011540),(1205,1148555905367113890),(1206,89464237222577360865640473),(1207,450644330033342736941573283865),(1208,123615875086324775648419849),(1209,58032018401704154822287368),(1210,9371909852130196578344),(1211,127008962584740),(1212,279803768023152502811975254024),(1213,279803768023161519357078847496),(1214,1585329197751713809),(1215,1126035161940942995),(1216,1261030437330010129),(1217,12101392913613734617113),(1218,7748194942241286616875219410231340),(1219,153941761531924),(1220,14020088513049064480837),(1221,99136086609449551411879961),(1222,4169401060404648001544),(1223,12101573072442572193860),(1224,1711436585126035539),(1225,10920936384940078211079),(1226,1794196),(1227,3023201),(1228,4169401061504159629380),(1229,1157550457016516708),(1230,141304357945456),(1231,141295700902000),(1232,153940822007828),(1233,2924873),(1234,89464680070542517336350758),(1235,1761476),(1236,3481929),(1237,15033639008),(1238,1771072099553237975048),(1239,1008859098927800343),(1240,3137893),(1241,756683907134595081),(1242,34155733401264832295149588),(1243,1153054010858799249),(1244,1720444882952634419),(1245,1771072098453726330888),(1246,100064081731671),(1247,139646432968728),(1248,2629913),(1249,34156213174254881670037540),(1250,1720444884026638387),(1251,14362878038),(1252,14362001472),(1253,100061396803607),(1254,14093884496542821785631),(1255,1603340847750209572),(1256,30527332525343722908581896),(1257,594280739471172763566899650624),(1258,1261048031395127301),(1259,1720341),(1260,123314603042287727034376258),(1261,2693440830086247030804),(1262,10920801280799883444249),(1263,103367843513964111937658905),(1264,1612349146651058246),(1265,15237506057473788264470),(1266,14093884496544566927454),(1267,8301940164456271118407),(1268,1153045214363574432),(1269,127008962560166),(1270,9076811512392852299974),(1271,1108009218089869510),(1272,140754468577477),(1273,118210789040275),(1274,135254360244374),(1275,864738961506115607),(1276,314470321470415540720478142508),(1277,13577312605488041033805),(1278,34156213174254881468891184),(1279,1482816),(1280,1153060609606951141),(1281,34156213174254881468710950),(1282,4685981949314176983088),(1283,572015983326904356),(1284,13208440781556264263750),(1285,1153045213423935648),(1286,196264503443464),(1287,1794244),(1288,9445881518900173889726),(1289,679957),(1290,1153060607928934560),(1291,1013430327111630998),(1292,1148541614467629206),(1293,1612349146651205670),(1294,1148541614467727510),(1295,13577375657532561612848),(1296,1080943079768596521),(1297,1130538760830238870),(1298,13208332683068834390054),(1299,1585335794821480477),(1300,8855301925678172479529),(1301,17181769943),(1302,100066028134465),(1303,138550680191041),(1304,194076620628016),(1305,1261030437598470149),(1306,10921269684298993442854),(1307,139103724904649),(1308,1153045213155164305),(1309,3023129),(1310,4686035998008270356542),(1311,14094344349),(1312,1148536116574019785),(1313,12618036865012607426579),(1314,13208440776058035019846),(1315,981897982156210240),(1316,202317723689040),(1317,30528992813381748808515604),(1318,1761301),(1319,3137817),(1320,14130629332913430413334),(1321,13134644792563942072388),(1322,14429888669),(1323,1720444884831576111),(1324,2804229396311583113222),(1325,9408979023553701462238),(1326,195720251220004),(1327,140203907678423),(1328,1603340847884836932),(1329,13577312605487772540976),(1330,15033172032),(1331,1603336998922854436),(1332,1010265461698437987236542169117),(1333,210015244607582),(1334,519972560299795235629690440237428496515116),(1335,107607384908447333017559113),(1336,15435874368),(1337,12101424440460527869977),(1338,76473782543651415507804305),(1339,12101501004952929615880),(1340,19949194611138482535448580),(1341,108312969494662),(1342,10920927381589449711621),(1343,118209715281948),(1344,14094897809208564785231),(1345,118207567093831),(1346,869294795519819792),(1347,1126035161941237938),(1348,1720444884026376251),(1349,17114833137),(1350,65894390187793823386845316),(1351,194065480204296),(1352,14905446628855839596585),(1353,8892375605650314944687),(1354,22065294563946132607909913),(1355,968389382095954055),(1356,14130701413051953504329),(1357,1860056473481756734),(1358,9445872513899271176392),(1359,17181942007),(1360,74357129229057802105979026),(1361,1477290092405530632),(1362,15680628719115703754777),(1363,13423255624),(1364,810695765172363287),(1365,8560226109437932347527),(1366,12953387048),(1367,122106193763037307189338165),(1368,999917328266616967),(1369,609136625549358428175966994566),(1370,1661881595122647120),(1371,34156139337734042524713008),(1372,8892375589155761168519),(1373,1720444885033402462),(1374,115461875736723),(1375,1153061709319905485),(1376,4685968442362645839903),(1377,4685968444011913281567),(1378,17114734824),(1379,17114833128),(1380,1144046262788169902),(1381,12987985061900918005828),(1382,13134644785966536564809),(1383,1067478469435760772),(1384,12027664488512367419431),(1385,1076486768202145926),(1386,1076488417469587590),(1387,1585320401457192977),(1388,16980476123),(1389,1010193228122421061514877747227),(1390,31133418946813199999639560),(1391,12953255960),(1392,74357424376962982666748038),(1393,13208364209366677250121),(1394,14093884491596093440062),(1395,115457101755155197662339103),(1396,4169459609949858037808),(1397,9408979012556504359090),(1398,1585320400987488287),(1399,84627611602420354080899078),(1400,129757876101316),(1401,111229698831694382343258181),(1402,815243901531111464),(1403,1040457421293019271),(1404,130857387728993),(1405,6198813155830516449320),(1406,1724940787072729168),(1407,1720389),(1408,140204712902846),(1409,15369650377),(1410,314470925933311839435676106760),(1411,1540282755445891091),(1412,1603340847884836900),(1413,563003285842878486),(1414,9224480049372071608498),(1415,123709957873824),(1416,1720453),(1417,12953288732),(1418,12618036865013211799574),(1419,1153054010859307209),(1420,13490167941),(1421,9076883578784056991945),(1422,1040449725517054102),(1423,1878056574447427625),(1424,70126147164355531113824388),(1425,15369576596),(1426,125908175888532),(1427,8560329699926145007752),(1428,1108003719927685270),(1429,981897981954924726),(1430,17114734793),(1431,628947897160025246942979834006),(1432,17181761737),(1433,5192923290350586916079080717844497),(1434,139652338819167),(1435,792371089379829924499756015657),(1436,1724939137335443526),(1437,17181843687),(1438,17181761765),(1439,17114661089),(1440,135254830145734),(1441,1108007568553951367),(1442,1080994217999245484),(1443,14899929223),(1444,135256105353441),(1445,132506722246871),(1446,9335137996365948010660),(1447,4685981958111478079561),(1448,34156213174253781957345348),(1449,71637304344289428509073540),(1450,140752589553759),(1451,140752588628049),(1452,9335137999112780685444),(1453,633902378359595187678180262094),(1454,77380661420845722727334094),(1455,14430085321),(1456,14094147737),(1457,14429692057),(1458,8892375592454497796232),(1459,9445881516150320914622),(1460,138003609215111),(1461,38387896287281850679541840),(1462,139104999973057),(1463,140754468610253),(1464,1108007568822427783),(1465,2695489),(1466,13577312605486631624745),(1467,1896059428487610436),(1468,4685968444013859700798),(1469,140753999110345),(1470,609136020754357694537387278470),(1471,15369691337),(1472,9076622340864584368191),(1473,1108007568822427798),(1474,70126147096801536703266948),(1475,59152937974807478921969944492704645156),(1476,7932955736241568268438),(1477,1144037465621381325),(1478,810717756277645364),(1479,71335183677961894102401192),(1480,1135026966690889852),(1481,633902378470253101682545926231),(1482,1013429776953188487),(1483,14093884496543895789647),(1484,1040455223679312073),(1485,1720444884026613847),(1486,31133418915280303409061913),(1487,1261030437329993745),(1488,15235317908),(1489,1044961021792952484),(1490,14093884496544365551703),(1491,14093884498193632993367),(1492,609136625549358436973267959942),(1493,1261055726500126728),(1494,193520556818509),(1495,1139542655576801392),(1496,17114661057),(1497,139104396050647),(1498,2023526),(1499,277330607695589446404731625488),(1500,8412679160296561352741),(1501,131957302001805),(1502,14093884489946423287870),(1503,16576921702),(1504,262470492037476332790507159556),(1505,122060220588179),(1506,11363649242107862130708),(1507,8560329705974398263431),(1508,119687567288493311217205314),(1509,13490135173),(1510,9076870067985174806567),(1511,10920927384338698674184),(1512,1062975421309067428),(1513,1035949974515990728),(1514,279807395833728110513388732462),(1515,2292152471877090238220027570757657),(1516,9445881521099197178046),(1517,13577366650333441073200),(1518,124826276812127629019258942),(1519,2150190453584401461496005454520324),(1520,2535563670948496279326200072454190),(1521,119688342114800850189107244),(1522,4685864846374794895368),(1523,21104030009139818081447655068085469228),(1524,38388006954235494054682697),(1525,38387896287281850679427103),(1526,628933991856331619699601891369),(1527,2535605765745535260714062871642156),(1528,67401783894118327093166128),(1529,262474421489161483201370275844),(1530,2535603291982257610035363467460649),(1531,20856405592772658254225414),(1532,10920927390935567114248),(1533,255046176679795866753950859272),(1534,1720444884026400827),(1535,12101424440460393652249),(1536,1013431975439212689),(1537,14647106653327127003140),(1538,9334863232799689334808),(1539,1010265462141191375150966882370),(1540,15089828501747556081668),(1541,119988322751631005075972102),(1542,14093884498193834369118),(1543,139101643718728),(1544,1328620168083259436),(1545,14905541226988472623148),(1546,945894393560868001294238400574),(1547,1612356293946564646),(1548,15237582624166085640230),(1549,115465033918169381509677135),(1550,1153060609405518024),(1551,10920688686960572833809),(1552,103374078441400680801665031),(1553,202326246514768),(1554,27039040427022260400586103174857123343236390338564),(1555,32040297616812779986280454),(1556,74357498236005667501957255),(1557,227056332455986),(1558,1261055727171215367),(1559,123315119627687931564097602),(1560,210015244501051),(1561,14610330271413866733609),(1562,17114734821),(1563,981897982156111924),(1564,13577312604387119996969),(1565,32040297639337375192899590),(1566,1819512527936462894),(1567,9298172442926567202940),(1568,1035947774888738918),(1569,981897982156013608),(1570,756690507694350376),(1571,13134969048988199067689),(1572,8301899612812734611484),(1573,13577312601638340788271),(1574,6641507992001781465140),(1575,13577375657532561162287),(1576,69823804974946434319433862),(1577,1143983580423331863),(1578,13134536697924534214661),(1579,16980590817),(1580,68010121075103512023670824),(1581,623994323909329235073576566948),(1582,202864257908784),(1583,4169428084752130891798),(1584,11342643224),(1585,8560320698774204096645),(1586,882794597205459076),(1587,1080925489058750487),(1589,423386198627786759),(1590,2576128482599459764183561348112390),(1591,3209972179398599802899),(1592,2150098845719631791801134055735300),(1593,1153054010859167904),(1594,115457101755155196991250463),(1595,13245334264205454065726),(1596,4169401061503622692881),(1597,115457101755155197461012511),(1598,15436292198),(1599,1261055726500126740),(1600,4169459615997507649616),(1601,1932095923027591238),(1602,140749703004232),(1603,1153045214564835529),(1605,128105319268424),(1606,15680241429890661425200),(1607,77380144848956864083656849),(1608,15975335260535250034708),(1609,6003873049170070558240544252821510),(1610,1581108),(1611,126039962567257065372590100),(1612,140753999012041),(1613,6641530511650326749316),(1614,1085494517682479270),(1615,12885426228),(1616,17181941781),(1617,17181941979),(1618,125908712800453),(1619,1860056473280561246),(1620,10921224648302719737864),(1621,15435874328),(1622,16107380848),(1623,16107044888),(1624,279807698323486957053413761044),(1625,1771072098453726330897),(1626,262463238002839705312464781316),(1627,1153045214564819145),(1628,8449428510717728645217),(1629,1581080),(1630,12885426200),(1631,29319919473868719998050324),(1632,572019282264440880),(1633,279807093676109723846278717476),(1634,524312),(1635,16980385940),(1636,140754468774113),(1638,38387564223370526038818852),(1639,30527332516336523653840904),(1640,1153060608130220164),(1641,11363433067675876753413),(1643,140203236565199),(1644,71632581495848822443917348),(1645,8194407950801318875095517500932140),(1646,16980517095),(1647,9445872501802763985045),(1648,140754468806885),(1649,900805692213436469),(1650,756690503667720232),(1651,30528070408622419048865812),(1652,1585320400316342301),(1653,1441221704109383721),(1654,67704531880377345194516553),(1655,1603411766384828452),(1657,13209454080476500992079),(1658,139104731594977),(1660,9335160514362137641032),(1661,1261037035473543173),(1662,13208377720165559361615),(1663,51177326549277879107529656045695811590),(1664,1463706163987136516),(1665,103375259105085592407973896),(1666,14093884491596093415511),(1667,14093884489946221633567),(1668,99135717629532080812924953),(1669,124826276812123779788972063),(1671,10330987377042521268232),(1672,46525008308856959690852429910967001096),(1673,1044949476249731207),(1674,12618036868861837647879),(1675,72543813890236556329541705),(1676,10920981420936351916049),(1677,107603733124158730325631017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743075,get4 s2743075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d45fc85bb13f1 0x2f742d1866b15c6 0x17042e385cb11f6 0x21ba0f0c05b01be) (w 0x124201ec0bf007a 0x307429640bf8b26 0xf405f84630b1e 0xb565f28730807b)) (q (w 0x2fb2248c92d0079 0x1c42286c0d11726 0x21e43e287d303c2 0xf044a38333065a) (w 0x14340fa80630522 0x1f320f0c03d0f02 0x192c0f0850d83ea 0x78601e89ff0922))) (q (q (w 0xf40f081f50f9d 0xefc1dd84f883c3 0x51c4a389450d1a 0x6fc4bd8339136a) (w 0x1f343e987d70e22 0x12443c580630f86 0x7840fe81f50f8a 0xa4401e85470f02)) (q (w 0x153a248c58d03c3 0x12442be850d03ea 0x29b20f0c03d03c2 0x7d43e84491865a) (w 0xf20f0c1e1007a 0x1dea0f0c1e1154e 0x7842c7803d19be 0x1842f283f6807b)))) (q (q (q (w 0x172c44088b083c3 0xe8a2a7c0dd0b82 0x2f541b280eb0756 0x17f461c85a70ab6) (w 0x1a6c2f8825300aa 0x85c30d8881127a 0x198c33284ab044a 0xfdc16c866b0cbe)) (q (w 0x6fc50283c10672 0x12841dc82d880ab 0x147c29c8bd9111e 0x147e29b8b8681d7) (w 0x19bc5e28c55012d 0x2ec27b84f30b66 0x25643358661017a 0x78204bcaed0eb2))) (q (q (w 0x304205dc1bd0676 0x256c11a8037043e 0x17ac096825302ce 0x29b201bc61b19d6) (w 0x227467589850a6a 0x9bc14780bd8c36 0x250c4a3866b0cbe 0x197a0f0c3c107ee)) (q (w 0x134a05ec66b017a 0x6bc248455b99d6 0x2fe467483f70b76 0x22744a7866702ce) (w 0x124630886150c32 0x2f42dd863b0ab5 0xf040f0832d0666 0x4bc08a40bd844a))))) (q (q (q (q (w 0x18642488881113a 0x2f403183c10c22 0x2cc3e787d30e22 0xf205ec7c500c6) (w 0x59a08ac58d1676 0x6fc4068c390822 0x1a6c4d485a30672 0x3ac30b88ee83c3)) (q (w 0x1f6c19c81bf03c2 0x7d403187d70f9e 0xfdc51880ea8823 0x1c1c19c81bf1262) (w 0x192c00c84110e06 0x6408a8aa70032 0xf400c850d007a 0x1046050877a81d7))) (q (q (w 0x7ec248c8b30fb5 0x104400c40eb81d6 0x154642455b8f02 0xf040968a070e22) (w 0x1c3a2f2c0d10236 0x1ee43d785fd80aa 0x1796068811b0bca 0x1ed4342c2210e3d)) (q (w 0x7ec3c587d70bca 0x4542ad84270032 0x153a2f2c0eb007a 0x1b8a05ec063017a) (w 0x1c0c37d86ff00aa 0x154388454f8dea 0x1f143e487cf0fa6 0x1af405e88208d7b)))) (q (q (q (w 0x192c05ec7c50a9e 0x109c2f2820103ea 0xf408a855b01d6 0x26ac286801881d7) (w 0x3ae01e80eb0a1b 0xf211ec8ff0479 0x2f43ed450d8a1a 0x155417d8810817b)) (q (w 0x28fc1bd850b0a26 0x2f43c5454f8152 0x109c00c854f03ea 0xb6205ec57d007a) (w 0xf0429582b70942 0x1b722aac50f0672 0x1ef409680bb14ea 0x142c2a785551096))) (q (q (w 0x288205dc3c116c2 0x2d8428580bb14ea 0xae433c8a628177 0x178c318869712b6) (w 0x19bc68d42b98672 0x266c3e081bf0572 0x143c13680bb133e 0x153c5b0837b0a16)) (q (w 0x15f428c85470142 0x1ca411087c08177 0x15404b87088573 0x34408d812d140e) (w 0x15634283390782 0x15404bc2210e49 0x1ee42fe87bc80ab 0x2ec15c80550f6a)))))) (q (q (q (q (q (w 0x156068811b0afa 0x1cbc366823b18f1 0x142c0c9870d0212 0x88438680a116c2) (w 0x1e243d087a512ea 0x15f401e837d00aa 0x45428680bd0402 0x7ec3e4405581d6)) (q (w 0x143405e80550177 0x6202ac11501d6 0x22bc01e805513fe 0x243400c405580aa) (w 0xf42c78cc719be 0x27c424d403d80aa 0x216419c8c2280ab 0x3ae111885c817b))) (q (q (w 0x293441641098afa 0x1a5c0df84d8822b 0x64e23384650d76 0x216415cc44d1589) (w 0x64e0fb87eb0326 0x2cf40fb81090fd5 0x7e43ce8193108e 0x1ee20c9c8610fa6)) (q (w 0x1f4c08a819303ea 0xf74294891e822b 0x45608a88508327 0x17e43ae856b1661) (w 0x7bc58080ea8937 0x7d43dc83dd143a 0x3242286c1f70fd6 0x29740e88677149a)))) (q (q (q (w 0x211c206812d15d6 0x7d43dc81f90f3a 0x172c2d280de8aab 0xce40df8a490d42) (w 0x115440f885900c6 0x1554075455b88b2 0x4241b38a2b0ab6 0x7dc3ce87b90fd6)) (q (w 0x218421381f903ea 0x1bfc08a87d3105a 0x1f4c0c9883a8213 0x2d041c5850c822b) (w 0x4543e983dd0a52 0x218441681091076 0x4560fd87d28213 0x88c3f541098212))) (q (q (w 0xff21c5c7b90327 0x183a286c3490b32 0xd9c5a385559622 0x15ae0888b0e8ab7) (w 0x1f4c4168bc30ab5 0x325c47188468ab7 0x15940df86bf10b2 0x1ee411d824d149a)) (q (w 0x7e40fa87eb0f3a 0x17962c7846703ee 0x21740fa81f70715 0x156c1dc87450bca) (w 0xe2e3e9882d0212 0x15522adc3c90e89 0x17961b389f30e9a 0x21622fec33916d5))))) (q (q (q (q (w 0x1e74471806310da 0x29aa33cc28d03f2 0xaac42886859672 0x2c441b9809d04ca) (w 0xec4391836711a2 0x119433c885d110e 0x11a4233846b0ef2 0x26c45304679851a)) (q (w 0x994155885114d6 0x2c441b9809d04da 0xec4391836711a2 0x11ac3bc8465110e) (w 0x11a4233868488d7 0xfdc4cb80bc8d0b 0x214466e88590672 0x211c235885d0d0a))) (q (q (w 0xa3440f855b0cf2 0x23f452e446b8bca 0x156e233812d1156 0x3aa2f2c1bf13f9) (w 0x179429688590b1a 0x1fac2ad884708b2 0x11940fc81f70f3a 0xa34294846908ce)) (q (w 0x1552075c2a310a2 0xd9c07589f3152e 0x20ec0fa87b908d6 0x42408a86ff0716) (w 0x2192075c7d3105a 0xdca084c8410b32 0x248a051c37b0146 0x48c28a41158e16)))) (q (q (q (w 0x165c463438b8242 0x165e14e838c8aab 0x18c487819702cd 0x19bc53045e5825a) (w 0x165e1ed85968cf3 0x2ac45e1847104d1 0x14a41a1829d0b2e 0x34157468587b6)) (q (w 0x140451146bd862a 0x1d16101878a8dff 0x15923aec063151d 0x992436c3c50952) (w 0x362437c0c9018e 0x18b200bc0dd002e 0x1b02316c2270432 0x128c07d86bf02b6))) (q (q (w 0x56e23b8409181a 0xdd2447cca506e5 0xea416d48a78a26 0x99c134838c9163) (w 0x17dc344848891bb 0x1a2619b89fa8913 0x135a477c4470841 0xe8425948fd8faa)) (q (w 0x220447d8acd162a 0x170c2e083050cde 0x109c43c80dd123a 0x10fa182c2910812) (w 0xa8c1d0c11f0246 0x30da259c7690a4a 0x2cea47fc3e307c2 0x1154590490d8b32))))))) (q (q (q (q (q (q (w 0x3c0fd868e923f 0xe2a496c00b000a 0x1322498c53906ce 0x190a264c5170afa) (w 0xce44854959837e 0x24b437449858522 0x47c0058ba88dd3 0x8ec396492d8246)) (q (w 0x24c62908930932f 0x48c08e848b0845 0x266e18a82ae8847 0x1dc44d8c4591251) (w 0x1d4c00981e88ee3 0x27ee62e8a628027 0x144ffc1f90d1d 0x94a503c00f0016))) (q (q (w 0x288e0df898b16e6 0x28c633489310f0d 0x1cb24acc95913f5 0x140078a310786) (w 0xf2439649fb8016 0x288c321472d93f6 0x10ec2218453051a 0x47c0058005001e)) (q (w 0x2562221c6e90246 0x2c002800f08a6 0x1594563878692b3 0x146422184a112b2) (w 0x256649886688887 0x14e41c5836110d6 0x1a9457287870a2e 0x197c440889d0886)))) (q (q (q (w 0x14007872d07ee 0x1e0a1c5c3390016 0xe2e1c584438446 0x1d4c29cc1f50d1d) (w 0x3c002838b0e5b 0x15a4515438b8016 0xd9c0918121056e 0x88c07487528ad3)) (q (w 0x3c22984470c86 0x21ae374800b000a 0xadc1d0856908dd 0xe8628c817f0246) (w 0x1aac3c380370ab9 0x1e0c0df80e91262 0x111c43586430c8a 0x3c26683a108a6))) (q (q (w 0x1ba43bc800b000a 0xe2c19c837d0eea 0x1fc05c8000806f 0x258407c84d10d1a) (w 0x171c33280df01ba 0x191403181bf03c2 0x24b462884470c86 0x1dd428c80370ed2)) (q (w 0x47c0058005001e 0x1ba4159875f0246 0x1400785388003 0x27fc3a740378016) (w 0x1e1c264844280ff 0x13341c58231132e 0x1cb40bf8001084e 0x60058005001e))))) (q (q (q (q (w 0x1a3c00081f70eb5 0x60058005001e 0x2b0a07cc59113e1 0x18a414c438b8946) (w 0x10aa1d0c7790ebe 0x9d2221c42d15a2 0xea44a544d18c4a 0x3c02b807e8a73)) (q (w 0x259203fc00b000a 0x4cc478866f139e 0x170c03f89088ad3 0x4743b880950ad2) (w 0x1fe00087650246 0x15a6091811d1361 0x1fe03f80370ea5 0x48e091811d17a1))) (q (q (w 0x1a3a314c1bf1375 0x14007872d83ee 0x18a43ad87698016 0x4cc503864300ae) (w 0x1aac04a81230c8a 0x3c03f8475006e 0x43b2800b000a 0x114400c84b280ff)) (q (w 0x88c0fa87528247 0x1400787830c92 0x1ac35641338016 0x3c0d681c302de) (w 0x47c08e800b000a 0x1da4099868e80d7 0x4ce007800b000a 0x4e11182290025)))) (q (q (q (w 0x6fc3a7846100d5 0x48a035c0010eca 0x3440008765006e 0x1d7c01c8c7e806f) (w 0x171430888810ef2 0x256430c86670c2a 0x2c002800f0e72 0xfc1d040398a8e)) (q (w 0x136c215842d066e 0x222c25184f3177a 0xe43c3895110da 0xdc352807f0002) (w 0x184444e88fb0266 0x1ac12986170d36 0x2c002800f0c92 0x265c3c340018ed2))) (q (q (w 0xdc00082310992 0x13343b486490266 0x5fc0058005001e 0x48400940018dd2) (w 0x3322009c11d0016 0x1db409980378b1e 0x141598cd10002 0x43b681330b1e)) (q (w 0x155c02a867c8073 0x133401c87650ad2 0x1db4099858f02f6 0x146c1c640018002) (w 0x1562be8a2a8073 0x125a035c47d0a95 0xad4209407f8002 0x10e40d484ca823b)))))) (q (q (q (q (q (w 0x1446054121887e 0x58c0ea81d31866 0x48e0968bc512b6 0x2532099c3dd0071) (w 0xf6c5a1416f88b2 0x5fe1eb8b4282f7 0x70e06e8bf701bd 0x25321d0c53f150d)) (q (w 0x1c03f42f985f2 0x2e5400884b390b6 0x10141ec84c9869a 0x13ce2c384010e56) (w 0x1ab6047812d18dd 0xfe239cc5e702cd 0x1d96199875f875a 0x1f6a190c0630641))) (q (q (w 0x5023b8c7c103ea 0x1de61bd8b230062 0x11641408b851605 0x5063bc802d0282) (w 0x1fcc3bcc1f70fb5 0x1f418d80768f0f 0xf0c4c24077821a 0xc6e2048a4a80fb)) (q (w 0x216e1df832d1215 0xd9c018802d06ed 0x21b60bc84ca90d7 0x149421c83230719) (w 0xc7c191838e9117 0x14c01d80dc8647 0x11e0238ab29213 0x179e03185e7121d)))) (q (q (q (w 0x242e29282a913d9 0x9e2496c36b1579 0x4b418d427985d6 0x24c656785568637) (w 0x2e0a4a5c9a708da 0x102c477494d87ae 0x2566050872891df 0x28624b2c45d1765)) (q (w 0x15d42b881ef0862 0x7bc2bb443187ba 0x2da450e813315aa 0x147459884310a16) (w 0xff2218c3dd0b0e 0x7bc2bb8ad5058e 0x142c5b48a1d0266 0x792163c3dd0b0e))) (q (q (w 0x1474163857503de 0xb1e59f83dd0b0e 0x265e15180190f61 0x1e546829d000d) (w 0xa761d885bd06e9 0x26c61aa834b186d 0xff40708315071d 0x1e9a070c3db0e56)) (q (w 0xa040b749cf83f6 0x5be282850311a6 0x29124f6c51b1681 0x1e9a4fdc7b70cfe) (w 0xc3c61c4a07818a 0x2876230852c9433 0x1e9a511c4410f7d 0x7c43d34a3183f2))))) (q (q (q (q (w 0x292656184a107d6 0x50c14688f703e5 0x2f52215c42d0856 0x286c54484d9028a) (w 0xf5447d889d0d36 0x9343088617079e 0xf3e0df823b04a6 0x23321eac58d16f5)) (q (w 0x265c3d887b31492 0x1efc00c8a3708a2 0x23de3d78a230f82 0x1ecc3da858f1931) (w 0x1edc3fb8ae7079e 0x94c308889d11ee 0x1ef40df87310476 0x1eac104851d07aa))) (q (q (w 0x1ebc51187c10f7e 0x1cc247bc7a90f12 0x1ef43fb81bf1586 0x325449188f6932f) (w 0x238c3de48f79462 0xf451187c1169e 0x286e47b82b30f7e 0x62480c1bf1201)) (q (w 0x1efc50d87b71246 0xf243984a1b9462 0x2bc146891c9493 0xd9c28d81e5071a) (w 0xc8440389469497 0xce453aca4b0772 0xd9c47b80630f7a 0x1ec428d8a310f12)))) (q (q (q (w 0xc0564a879436 0x1d4415783751513 0xd9c28d83931652 0x286c23687b0951b) (w 0x2a9c64d8374954f 0xd9c5438cdd151a 0x23dc15987bf01a2 0x1bb2546ca1b0f62)) (q (w 0x286c3d88a8d140e 0x1ef43fb8900940f 0x8ec170828b11c6 0xfb4159873107d2) (w 0x1f043df82050f52 0x23dc51887891446 0x2c4404d86ab0556 0xe4c59488d106e6))) (q (q (w 0xd9c5248a0703ca 0x2a343768a230f82 0x240650d87b10a36 0x2a1c503cb630dd9) (w 0x29264808a1b0f62 0x2ffc4ee89090385 0xce43d586ed00c6 0x17ac2e58789037e)) (q (w 0x242634c893d0d42 0x2a1e3df8cdd1491 0x155a546c5911295 0xd9c1b98a2b0836) (w 0x286c3d887bf0b22 0x1e244718996954f 0x1ea454387bf1462 0x265e51187c1154e)))))))) (q (q (q (q (q (q (q (w 0x37c37f8aa50b8d 0x2a74045826d10de 0xd9c46883731622 0x1d4c06880630412) (w 0x23dc51887890566 0x1ec4524858d132e 0x281c12787bf1436 0x240650d87b11202)) (q (w 0x265c4808a8d0f51 0xacc3df8a1b0f62 0xd4c61b490191ee 0x252c3d843498692) (w 0x23dc1598159007a 0x1efc48087b30b1e 0x163c4a54997881e 0x1ecc3df82b31297))) (q (q (w 0x281e47b840f1202 0x1ef42c08b550625 0x1ec460e8cf508be 0x103c4cb8789140e) (w 0x23dc1598a230f82 0x24043d987bf0b1e 0x1ecc01b87be932f 0x265e4cb87b51202)) (q (w 0x643d88b3d1295 0x273c2c789970f6e 0x23dc15989010f66 0xf5c4d848f78f7e) (w 0x24060878401080a 0x2741c982ab00fd 0xdcc4688b1110de 0x118c10483670c6a)))) (q (q (q (w 0x146c4e7875302b2 0x23dc3d484cd0566 0x26c65188788932f 0x24124cbca2b132e) (w 0xb1c3e08a07971a 0x116c3c48209037e 0x265c59e852d0f6e 0x1ea428d89cf11ee)) (q (w 0xff44cd8038932f 0x266e28d836d02fe 0xee44cd834907f9 0x94c308889d10e6) (w 0x1cc415988f70476 0x82422f8b4a8693 0xd22163c9cf058e 0x1d543c443499676))) (q (q (w 0x24043678349037a 0x265c3de82c70f82 0x326c3a842c78f52 0x2344588890d015a) (w 0x1ef416389cf06ce 0x3254163c2b3132e 0x234c2cb8c368693 0x1ebc5cc851b06ce)) (q (w 0x23dc0df8a068eab 0x4ca480c7890f6e 0xf742858b6915aa 0x265e22a8b3e8267) (w 0x22aa1a4c3490f5d 0x1ad447d8671023a 0x1d3208ec4090d5e 0x56c3c446718556))))) (q (q (q (q (w 0x145c50882b68d5f 0x4bc38b8a7c8d6b 0xc841dc8a4a8e2f 0x1154296499b80c6) (w 0x266a508c59b140f 0x6e426e499b8672 0x286e13d8c368373 0xe441d2c3a50a29)) (q (w 0xdd4511c083010e 0x2926205852506ce 0x3294525c48d0889 0x135626a83f8950f) (w 0x5fc1ba8b111899 0xd9c485888f129a 0x2dc41574a9d8a4a 0x14c2d34aa58d16))) (q (q (w 0x223443f405380b2 0x1bb218cc319062a 0x70c5ff4aa7939e 0x11120e1c063185a) (w 0x7e43c44445891e 0x2ac60458968891f 0x2ace17183d717a5 0x305255ecaed0e61)) (q (w 0x2b3625188fb113a 0x2b461e4823b0ac9 0x102c22481a9087d 0x131c26585250546) (w 0x10fe16e8b8a8353 0x12f41f1852114b5 0x12f62a388f68893 0x2afa258c4b10ac5)))) (q (q (q (w 0xaac58e44c78afe 0x296e601863e8a4b 0xd9c3d78a970f4d 0x19e633c8696957f) (w 0x2dec50e89010f79 0x146c16387af1662 0x22aa571cc950f52 0x1edc3fb87b50cfe)) (q (w 0x1ea447b8b3108b2 0x1ed2575c7bd192a 0x1e2422d845313f6 0x1ef457587af1336) (w 0x273c3768a2b11ee 0x27b41468c950f52 0x2a6a4cdc1e5015e 0x1cc42e0823b0792))) (q (q (w 0x117c3d787891136 0x794057899b16f6 0x1ecc51588f70a36 0x1ea44e786ed15c6) (w 0xea426f499b992a 0x168c3358bf907e6 0x17042e385cb113a 0x37a26fc5311112)) (q (w 0x18c26f89fb93ae 0x1ebc3db87890f6a 0x2dec59d845f08aa 0x146c47b83670f56) (w 0x1bb457187b31456 0xee464a87a9139e 0x1abc3da4a9b9336 0x17f43d78459143a)))))) (q (q (q (q (q (w 0x19922fec8f70a62 0xce403183f703c2 0x2cf43d787890f6a 0x17f43db845108a6) (w 0x266c1dc8a9b0f7a 0x1bb45158ae30f66 0x32543d4851b139e 0x1eb401980748bfb)) (q (w 0x1a6c03f80e50b6e 0x12ac07e8cdb0ba6 0x184430b809d0952 0x18d412682270432) (w 0x1ee43c481bf1272 0x23dc54e87b50eaa 0x28c464a87a90476 0x1cc4588837305fa))) (q (q (w 0xf5c1fd8c3706ea 0x167c1b3890b0772 0x15642a385fd192a 0xb7a03ac8f70f7a) (w 0x2c44468828b0106 0x2d1c0f2837306ce 0x1d5454e82b300ea 0x32542cf83670ea6)) (q (w 0x156447b85470bfa 0x1ea4518890080eb 0x1d603a8c950f7a 0xdcc072c43f0515) (w 0x15641b380fd9622 0xb7e2fe80750b32 0xdd40c5c0a70315 0xacc55f82290e1e)))) (q (q (q (w 0x32543d4836705be 0x2c4464d42df91ee 0x2d1c0f288d10316 0xb7e4e7836705be) (w 0x2d1c0f2808304cd 0x18c4d842fd93da 0xfcc33585cb01be 0x2c402c85cc87f7)) (q (w 0x24e406c80df030e 0x186c2e585d50432 0x158c0c586c70066 0xec41d4823b0e1e) (w 0x22c1dc83fb0e62 0x1ebc58888d105fa 0x1ee43d582df16fe 0x23dc29883670ea6))) (q (q (w 0x17f403a85990f66 0x32543d489cf0dda 0xb7e1e483f280eb 0x30c447482270481) (w 0x14c42b18abb0346 0x2a221fdc63b0c1a 0xbc1d3443f8012 0x14fc5ad402f86e6)) (q (w 0x9ec0c5837a874f 0x1efa254c7af157e 0x12a425e870f0762 0x1f041ee87b311fe) (w 0x2b2c09a44a980ea 0x298420b89830396 0x172c33789a90cd6 0x4d620485c30b8e))))) (q (q (q (q (w 0x22c06f8063091d 0x149414687b7026a 0xa1c437874d0f6a 0x23441b9818b04da) (w 0x1d4c3dc87ab1622 0x1bb447f87a705d2 0xea42548367139e 0xf743d983b10e1e)) (q (w 0x2f8209ac0750f82 0x8de10c8253046e 0x234209ac13511ed 0x12a61b38b1105fa) (w 0xb1a09ac753026a 0x22144b042c78b0e 0x117c3da87bd0306 0x14bc0f7820908b6))) (q (q (w 0x2b5429585710aee 0x25a2255c8f70f5e 0x24f406c808b1282 0xce433586630b96) (w 0x1bb456287bd12c2 0x4d403a87c1139e 0xb1c3d984ab015e 0x27b45a381e5051a)) (q (w 0x1f0429089cf192a 0x12ae3d7813500ea 0x128c26cc67909b1 0xa0c43788cc8b6f) (w 0x31ec4628a448b9b 0x17f61e0876a8ba7 0x2dd40b284a11799 0x24c38d460d837e)))) (q (q (q (w 0x9d233cc7b10dee 0x2d463842758036 0x2d42d346af8162 0x43c51c47538162) (w 0xedc16b83b28eab 0x149c1538c288767 0x10843cf8264876f 0x197603f865c8ed7)) (q (w 0x30a209dc76b0276 0x1dfa3b5c5270556 0xdb44ae40018002 0x151417184ca8eff) (w 0x8ec1e9824c918b 0x13041d0800c91ff 0x130643189388743 0x1072431ca211451))) (q (q (w 0x250624c890b994a 0xdca4aec08b06f5 0x126457849838a26 0x32944c181f30496) (w 0x340a980010a4e 0x23ba024c65d0092 0x102c652890b16a6 0x2e8415b41f3888e)) (q (w 0xd74272806d0046 0x1b622782cb059e 0xf921aec2810889 0x169a222c2dd05c2) (w 0x2aea227ca33185a 0x55224cc8730346 0x108c00041a7834e 0x4e622581388847))))))) (q (q (q (q (q (q (w 0x5fa0c5c0a90315 0xf8c18c417f86da 0x112e23284888633 0x1a1a232c2a91115) (w 0x12b445f448988ce 0x216e147885a8d0f 0x31ba445c1bd1965 0xbb432c48bf811e)) (q (w 0xae054802a8cb3 0x3442215c5290855 0x29ac1fd498384ba 0x8f652e823c87f7) (w 0x402014c0290201 0x9f4525410182e6 0x148c12584be82e7 0x75c61582da8497))) (q (q (w 0x88c05c80b31812 0x5d660482db02ea 0x1a4c16d83cb0961 0x14c40c141d7985e) (w 0x14841ee8b42897f 0x164e2c985568a47 0x16024cdc4551695 0x328c6208343006e)) (q (w 0x1e6a514c58f16de 0x273450e86bf192e 0x14bc422828b10ae 0xdc4f888bb0a02) (w 0x22c0538c570cfa 0x4443f487810f6e 0x163c51484050e86 0x31024e6ccc71056)))) (q (q (q (w 0x269c25483db13e2 0x27342c78ca30eea 0xe341a682ae8eeb 0x140416e83fd16d2) (w 0xbc4035434d8a16 0xd8c138863a80d7 0x12c41c1815f0d22 0x57e44e888104ba)) (q (w 0x2582138c0c91711 0x9e415d44b18eba 0x7ec3ec4279857a 0x1d7622e8b4a8d23) (w 0x2b524e6c3dd13d9 0x146c2b88b3f168e 0x27b64e6858707ba 0x161c4f68c3f07f9))) (q (q (w 0x32da4f6c2e107ba 0x1f624f8c3dd0b0e 0x2cfc4f882af0862 0xb744e689ed16d2) (w 0x1c01c42af87ba 0x15dc285853f0266 0x146c59f81ef0aea 0x7943ec83dd0b0e)) (q (w 0xe6157878307ba 0xe4a099cacd0c21 0x7e43ec42af90de 0x52c0f949cd8f46) (w 0x30fa4f6c4470816 0x27c6013837506d2 0x1d2250ec1f50fb1 0x172446888331756))))) (q (q (q (q (w 0x28743df8bcf0bd2 0x1a443828063037e 0x22c41189cd109a 0x25544d18d089453) (w 0x23441bd883304da 0x7d442a87bf0812 0x1c144e68865121a 0x213441187d90d22)) (q (w 0x1f644958a290116 0x7d466787be9347 0x2134348870500c6 0x268c3ec8823139a) (w 0x28a60fa88f69347 0x24ac4e681bf1345 0x43c4db4a338fb2 0x6f411086df0e4e))) (q (q (w 0x4240fa89a30f7e 0x24ac4e68a3310ca 0x9e20dec3ed0fb2 0xa4452181471a02) (w 0x21a42c38b3d10aa 0x168c4d489dd0982 0x17042e3812b1102 0x1d2405b8bab0e72)) (q (w 0x1a443828063101e 0x24ac0df8823081e 0x1efc4e687d9037a 0xf5c5c849a3943a) (w 0xdcc254828707b6 0x268c41983670f06 0x42450349a3837a 0xfb40de89a310ca)))) (q (q (q (w 0x2dea0dec7d90a3a 0x14741f688650212 0x1d224d1c1bd0fb2 0x31fc3a449b7816e) (w 0xa6a4eec6910e0a 0x7544498bdf00a2 0x48c53e816709fa 0x22042d18bc5043e)) (q (w 0x170c2e085c711e2 0xacc407885d13ba 0x1a4438289a3037e 0x1f640de892b025a) (w 0x1a4438289b7139a 0x2c645c2429b9066 0x564140870b06e6 0x1f6449581df139a))) (q (q (w 0xa6c42681bd08b2 0x27761e787488537 0xa6e3ec829b1451 0x1d2411d81331271) (w 0x21a44e681bf051a 0xb2a099c9a30072 0x27bc61f8b9104fa 0x1e0c22c86850266)) (q (w 0x4ce0de87d90a3a 0x128c09989dd1099 0x268c01c8869101e 0xb2a099c29b139a) (w 0x30fc2878471055e 0xa8c5cc86850242 0x1f6428e878308a2 0xe44d184cd037a)))))) (q (q (q (q (q (w 0x1f64099892a8073 0xe614d803910aa 0x1dbc33b85eb0039 0xdec0df884d04da) (w 0x1efc047892b1646 0x1c14407885d03ea 0x22c0de87d90d22 0x764d189cd0072)) (q (w 0xe404589f10379 0xe400e88548073 0xe61b48b02803b 0x17f2099c429119d) (w 0x6f62e085cb0cd6 0x1ad214dc1290b15 0x208a157c585096e 0x1d222c5c855169e))) (q (q (w 0xda4586407d80fa 0x6145c881d90a86 0x1e0c2938a931636 0x6160b9835d0816) (w 0x20420ecc01d1081 0xdd446b850b0a26 0x18c2d4435d8152 0x2afc0c586348a4f)) (q (w 0xee41ba808b0a4e 0x2bc1b3813503ca 0x3644b880de8a87 0x17f659687ae8b53) (w 0xeec16d89d90ebd 0x362342cc07077e 0x18542e286b593ae 0x199c34287b106ce)))) (q (q (q (w 0x150c3dc87ab0c32 0x186433386850f62 0x1f023afc7b90f56 0x17f43e0481180ea) (w 0xf0424c492b80ea 0x1ec447a873092e3 0x1ef403a81bf1347 0x14b459f85990f82)) (q (w 0x1ea428e84bd0f7e 0x12f60fc8789192a 0x23dc0df81351345 0x277625e82088f7f) (w 0xada3dfc7bf0f81 0x235c289850f0742 0xec428c85bd053a 0x21d4209429d88a2))) (q (q (w 0xdcc250826d17b6 0x54c287840707d6 0xa9c14e8209076e 0x2c6422883970d56) (w 0xec4387847702b2 0x199c55e429d91ee 0x1ebc19c84dd0d3e 0x23dc1278477053a)) (q (w 0xa7609a87b1037e 0x273c37685cb1a1d 0x101408786348743 0x30e43d6832b0d9e) (w 0x1ebc03183a10d42 0x273c2c386ed1662 0x1ec43df829d0f66 0x23dc3db8477026a))))) (q (q (q (q (w 0xc1c19a8bee853b 0x2f6c61c81830342 0xe844d686a10d72 0x1ec411380b70432) (w 0x1cc43d7843100c6 0x161c59f8b310412 0x93c0ac87ab0f72 0x11dc4e786ed037e)) (q (w 0x1d44d141a191ee 0x6fc47b81a10f82 0x6861538aaa80eb 0x11440d0818b004d) (w 0xce419f87af0d9e 0x17e43d843078656 0x1cc41fa83b90786 0x6fc26e869f0cce))) (q (q (w 0xe844b087ae8743 0xc1c26e869f0cce 0xa7403a87b30c6a 0x1edc0df88f708ee) (w 0xa7622885d680eb 0x2bbc2d4862504e9 0x1772183cc2d14b2 0xbac5f8407580ea)) (q (w 0xbae25087d50ae2 0x5dc14c83c7156d 0x94c342862b13b2 0x186c33385f50bee) (w 0x1a8434f8147028a 0x14bc1758bdb085a 0x8640df84090306 0xe8623b8539044e)))) (q (q (q (w 0x172c67e817501b1 0x4bc3d883610116 0xdcc1bd86a10d2a 0x1f545ed89c3026a) (w 0x8640df807505e2 0x1eac4e786ed044e 0x4be47b84770a72 0xe8429782eb1155)) (q (w 0x11dc29c812f0306 0x8643e081bf00ea 0x23dc3dc87ab044e 0x17d4311830e82eb) (w 0x30e45ed81a305d7 0x17ac34d825314fa 0x5d435c86b70c36 0x11dc3dc8219044e))) (q (q (w 0x6fc47b89cf0dda 0xc3e10c82ea82eb 0xe8625381450859 0xf1e376895d01a9) (w 0x57436789e7085d 0x1d4c1e3804f00ba 0x94c10c81770be2 0x330c350861b0b96)) (q (w 0x1eac3dc830f09ba 0x1ebc4e786ed08ee 0x10241d081bf11ee 0x5d43d9822700ea) (w 0x1ea40df87170a3a 0x10244e786ed192a 0x57647b847700ea 0xe64184806b0c75))))))))) (q (q (q (q (q (q (q (q (w 0x240c0ad80f31826 0x14c41138a450fee 0x11dc26687ab0f72 0x6fc47b8075084e) (w 0x32543d4815d00d7 0x4a4253830e82bb 0x1a545848c3917b6 0x11dc33d88fb0cde)) (q (w 0x5741044129837e 0x6fc38b812902b2 0x11dc20489cf0dda 0x1ea43dc88f700ea) (w 0x1a6c50c415d992a 0x15ec55b41758d6e 0x5d409782eb0306 0x188c3af82530462))) (q (q (w 0x128425385f50bee 0x1c5c094806b0f82 0x1d423b8409037e 0x273c37682270432) (w 0xfd20bac8f70f72 0x1a144ec84430612 0x22ac2fa85f70c56 0x199c09785390742)) (q (w 0x2f6c34b869f0d62 0x1ecc10c822702ea 0x1ac3e0815d0b0e 0x14743d587b90252) (w 0x6fc38b81590412 0x273c3768c950f52 0x23dc23b80750812 0x11dc29c89d88253)))) (q (q (q (w 0x1741228340825f 0x15cc3a983c70a5e 0x161c129823102ee 0x17c431e812f0f66) (w 0x1eac3dc85f50bee 0x1d420487170a3a 0x273c37687c108ee 0x32543d481bf11ee)) (q (w 0x1adc61c8219044e 0x129c30d85cb0d2e 0x19bc33984a1094a 0x298426c85b70cee) (w 0x82403a84770252 0x6fc47b89cf02b2 0x1f52094cc950f52 0x86429c8337044e))) (q (q (w 0xf7c50d412f88ee 0x8c42b985770a7e 0x4bc3d9858704a6 0x186c34b86b71872) (w 0x19bc33984a10f82 0x298426c85b70cee 0x6fc28e812904da 0x1eac64a87a90412)) (q (w 0x1d447b847702b2 0x2422094c7af139e 0x56431a8c3901ea 0x23dc23b85dd0672) (w 0x217a097c9cf0252 0x19fc035415d8a3a 0x1d447b84770b6e 0x5743e0406b837e))))) (q (q (q (q (w 0x32543d4820900d6 0x4a41598463139e 0x1d42138159099a 0x1ae09787b3081e) (w 0xc1203acb490f79 0x1d8c15f41299552 0x4be2d781d705ae 0x2d220aec28f14ed)) (q (w 0x1ac3da4175889a 0x8220c1c7bd08b2 0x91664a80d102b2 0x1ed43db84470979) (w 0x1e2403581bf120a 0x23dc64a87a903f2 0x260c53c42bf8f4e 0x37406f8021066a))) (q (q (w 0x18c3dd8c2d14e6 0x24f44a785c51a12 0x18543db87c70f5e 0x1ed41298b3d1932) (w 0x7e43c4806b037e 0x1eac15f87c10b0e 0x1e9c28e8c950f52 0x27ac55188ee8043)) (q (w 0x5943dd8143024a 0xafe031893d129e 0x864e780210dd9 0x8464a8b8d0f51) (w 0xbae19e891c85af 0x1cc43678309816e 0x2aa443c430f821e 0xc3c31a433d8772)))) (q (q (q (w 0x1f1c031833d0802 0x1f042c38c990f5e 0x147464a87a905ae 0x273c37688f7048a) (w 0x28c43c4806b0f6a 0x2cfc5c687c085af 0x1ac3da82d7088e 0x32543d48a310f12)) (q (w 0x7340e440218042 0x840ba87bc8393 0x8403a41758a3a 0x18c16a40758a3a) (w 0x28c43c489cf0dda 0x4a415981750f8e 0x1edc03a84550f6a 0x1ef447b87ab02ea))) (q (q (w 0x273c37680630042 0x1bb41228a310f12 0x1d65188789139e 0x1d43d7845d13b9) (w 0x325401087bd1462 0x16641a44021939e 0x1ec43ae80210f62 0x24043e040758042)) (q (w 0x326459e87af058e 0x28c43c4806b0f6a 0x1ec428d8c950f52 0x1d603a87bd0042) (w 0x1ec403a85871021 0xf244ab40218042 0xd9c35a40758476 0x28c43c486ed0a86)))))) (q (q (q (q (q (w 0x1ecc1f9866b0b96 0x1ea409a83b90042 0x1e9c0fd88f7192a 0x1ac5bf87b4826b) (w 0x24ac51887890f7a 0x11740c141758566 0x5d409a84aa8307 0x5d656287c0826b)) (q (w 0x1f04562898d0f79 0x1ecc09a87b112c6 0x70a0e6c0630042 0x198c2e5893d0452) (w 0x1eac15a83f90cd6 0x1ea401087b311ee 0x5d43de42c7992a 0x22c29389b50782))) (q (q (w 0x1ec40e6836106ee 0xb1c01087b3026a 0x5d609a87b104da 0x16c059844f1791) (w 0x30b406f889b14f2 0x843d987ab0f72 0x2054512405b80c6 0x220447d82191486)) (q (w 0x89c139805b0b82 0x115422687b50f6e 0xccc19683390f7a 0x1ee40ba82c7128a) (w 0x32543d487b10f56 0x843d988f7026a 0x11343db405b80c6 0x26d41f787bd1a06)))) (q (q (q (w 0x26a42e08881057a 0x1ec403180df0b8e 0x5d601087b3026a 0xad4226860d0f79) (w 0x14740ba828d0f8e 0xdcc28782b3048a 0x37c2e3869b0b46 0x9b402d837b0116)) (q (w 0x1ea409a87b100c6 0xf040af4175992a 0x30243e08b150a62 0x5743de82db158a) (w 0x2e143da806b04e6 0x171c44089a902ea 0x22c05380df0b82 0xdcc1bd870f06c2))) (q (q (w 0x16c1d483ad0762 0x1ec43d587b900c6 0x23dc09a815904da 0x1b5a02dc0210f66) (w 0xc1c0de84df00ae 0x2b143e083c11122 0x1edc3da806b0f7a 0x1eac3dc83b7170a)) (q (w 0xea43d8824502b2 0x22c1b9850f075a 0x2c64136837b0316 0x32543d483b10e1e) (w 0x843d988f7026a 0x30da0aec05b0f5e 0x1b3c18a8351141e 0x13c02e82d3059e))))) (q (q (q (q (w 0x5045d1415f8306 0x1ac3da814186e6 0x9da0bac18302b2 0x7c60488890c4a) (w 0x30b406f80dd15de 0xf041f9866b0b96 0x1ef456287c10a62 0x60c0ae815f02ea)) (q (w 0x23dc3d5805b0f5e 0x4d43d880210f66 0x30e200fc9b104da 0x7e43c489090a92) (w 0x1ea406888f70762 0x843d98339192a 0x24f45ff848e80b7 0x7c02d89610cc6))) (q (q (w 0x1ef401087b30672 0x23940ba405b8f4e 0x16c3d787bd00d6 0x8442f7405b9362) (w 0x2cc330830b0912 0xfcc46182190472 0x22dc1138957116a 0x29b2035c3c10a62)) (q (w 0x227467582271836 0x19ac32f861b1102 0x5d610c88e882bb 0x21cc0c1c8d519d5) (w 0xc0c31d8c1302ea 0x1ee403583a902ba 0x89c1e088890f56 0x1ea401087b30a62)))) (q (q (q (w 0x25c20c5c8f7192a 0x27ea0e6cceb11aa 0x8642f885a700ae 0x7340ba81bd185a) (w 0x62c1b0836306ca 0x14c41e08889044e 0x13343d887ab0f72 0x1ea4518878900b6)) (q (w 0x843d98135192a 0x18c094418b91ee 0x1f0415c85fd0f6e 0x16c26687ab0316) (w 0x4d451887890f62 0xccc5f0412991ee 0x254c1b183c1128e 0x84614081408317))) (q (q (w 0x1eac3dc818b0f5e 0x21cc11a8881039a 0x128457c87b7172e 0x14c43d883c11576) (w 0x115456287c1113a 0x1e2402d81290f6a 0x4d464a87a91462 0x62e01087b311ee)) (q (w 0x2be40c582110f8d 0xf0444e8abb0942 0x1ed422a8ac50f82 0x23dc518805b0252) (w 0x4d43d880210f66 0x1edc25c8af88317 0xda43d7800d1a12 0xdd414082870d56))))))) (q (q (q (q (q (q (w 0x1c3c1bd8015072e 0x37c513808b14f2 0x18bc32f8c2d01ba 0x7c3d5818b0b82) (w 0x115456287c10782 0x1e2402d81290f6a 0x843d988f71462 0x57a00ac1350f62)) (q (w 0x5403187af0502 0x28c43c481290f6a 0xafc34c4015954e 0xce457c84a116ea) (w 0xa3c4a3401f837e 0x16e0ba8021865a 0x4a61dd83631185 0x152a09ac32d07ed))) (q (q (w 0x57e1d683f105de 0x6e20c5c0b7070d 0x62422541b988fe 0xb8c1d341898332) (w 0x84617380068333 0xc1a122c2f11311 0x9de20b841505e6 0x5fe0bf817b0019)) (q (w 0x291a15ac3c30641 0x149432e42bd950e 0xb5650489e4858f 0xb5e053809d0cb9) (w 0x247a173c0a7113d 0xa045928929005a 0x14143e7802d88ba 0x77c2cd8b7b0a06)))) (q (q (q (w 0x57c02b8bf285df 0xe1c583836302c6 0x1a8c2d186670d72 0x180c30285b31102) (w 0x275c5e2415f8bfe 0x4b41e0815f05e7 0x59a0afc5310812 0x172c2f589810ee6)) (q (w 0x1b1c0998386860f 0x23c40a41338caa 0x8b410e80570617 0x4cc2d98307178a) (w 0x154c3ec815f028a 0x4b41e087c5049e 0x11d464741338fa6 0x260458486d1150a))) (q (q (w 0x195432685cb0cde 0x4b41e081331126 0x10243e282768267 0x1740c381c482bf) (w 0x10a4257816312b6 0x220444e8953174a 0x172c2f5815f0cda 0x2cc3e9812d049e)) (q (w 0x9de0e984fd09ee 0x10a427485a31469 0x2e9423a85c70942 0x1b1c4a98b0902be) (w 0x13f413b86550cee 0x9de059812d09ee 0x181433985c902bd 0x2cc13b82f30c06))))) (q (q (q (q (w 0x4b428285010266 0x2ec45bd87db05de 0x80c0fb845d0b36 0x2dec5da8c950492) (w 0x7dc3c582490b36 0x57e12789c90406 0x57a13bc6070a95 0x9242cd845d1456)) (q (w 0x1414016415f88e6 0x2b7a177ca110a06 0x1f320afc20502be 0x57c0fb859b11b2) (w 0x2dea0afc4730492 0xc1e2cd82f3953e 0xbbe23981df05dd 0x4ca187c111122d))) (q (q (w 0x272418787cd1396 0x140412787cf0fa2 0x2dec5d887db0a0a 0x166c0fb8a2b1662) (w 0x7dc3ec878b08ba 0x11cc0af830705de 0x4ce1028adf0406 0xf0445a84f512ad)) (q (w 0x9240998c9482bf 0xf8407883108267 0x44420040f18a7e 0x1524623837a85df) (w 0x14841f08b82860f 0xa8615082ca861f 0x1972188c1d509fd 0x127a18ac0c9018e)))) (q (q (q (w 0x2534003433d82f2 0x31e29480c713e6 0x2f9a1a0c3d7162d 0x18241204349875a) (w 0x4dc48842418bda 0x7fc00a84470816 0x23ba09bc2030f86 0xdde223840b18b6)) (q (w 0x7fc1c3c9110029 0x242a1ccc2030f86 0x1fc5248397092a 0xe6400c87cb178e) (w 0x5a44f5843b063e 0x81c223840b0a32 0x5a609c87d703fe 0x234403f80870a29))) (q (q (w 0x643e58bc706ce 0x5a420f83770a9a 0x111c20585190272 0x4dc0ff8207167a) (w 0x163448840878fae 0x543e18087026f 0x21e59e81ff0406 0x2b24265832700e1)) (q (w 0xb844f6407182f2 0x1c45c7849d05ba 0x1c44333897d0da2 0xf045d3822f0d8a) (w 0x95c12c87d70fb6 0x344104859b0b12 0x1f6400a8087167a 0x111c20582b70942)))))) (q (q (q (q (q (w 0x4e621986ee80e3 0x543e587cd00e2 0xa420f40718fb2 0x45408580a10202) (w 0x16642ce82090f86 0x2cf4223840b00e2 0x79c1bd4029810e 0x1cca038c9770502)) (q (w 0x18543ed81019272 0x7c3e682bf0b0e 0x6fc0ef8921167a 0x21c3c581fd0f86) (w 0xa43eb80710f92 0xdd41b4890a80e3 0x138425c841f03ce 0x1c42cc87cd056e))) (q (q (w 0x2cf4223840b0052 0xaac02385248053 0x329449681f2808f 0x11943478a4905fe) (w 0x111c0438367008e 0x1e7a023c5190816 0x111c205804710d6 0x2b0c39940298052)) (q (w 0x32e4043878b037e 0x16443e1858d0fae 0x1f6c59e858f0f9a 0xa62238029158e) (w 0x128419c8af31019 0x11e223840b056e 0x87c5fe8ceb0bed 0xccc44e861903ae)))) (q (q (q (w 0x32fc2e085c9037a 0x1c61e0806301be 0x612043cceb1879 0x1dac419410b888e) (w 0xe5c0458a7b00e2 0x1c9c485836906ea 0x133425084270442 0x21a442e880f0972)) (q (w 0x107c08588230f0a 0xadc59e84e1083a 0x7d400a84470816 0x7ec38281f90f46) (w 0x42e0fa80150446 0x20c400fc01f0f29 0x102c1db876b102e 0x102c0a54115888e))) (q (q (w 0x61632e8169888e 0x7d40f3c2230029 0x208c1468bd683e7 0x102c1db8af7022a) (w 0x21940fa8015088e 0x61208ac7a30216 0x616205851912fe 0x159c0fc81f3022a)) (q (w 0x167c223840b056e 0x93c1f6810b167a 0xadc2b38184822b 0xfb459e859f0816) (w 0x95e223810b049e 0x283c34c826d16ed 0xa34024833914c6 0xc1db8af70dea))))) (q (q (q (q (w 0x1bac0df82570012 0x167c66b81150e06 0xfb40fc81fb167a 0x111c20582b70942) (w 0x1c12001c10b049e 0x12745c7404983f6 0x7e400f88168217 0x4560fc813e803f)) (q (w 0x15344bf814b0cb9 0x11942658179171e 0x7e4515876b06ce 0x1464205844703ea) (w 0x1bdc00f8830827f 0x7e0fa80030032 0x45400f8055027d 0x102c15b81f503f6))) (q (q (w 0x33740148003088e 0x1bca001c0290006 0x1dac53d81db06de 0x226a00fc4470816) (w 0x2e9c36385cb13ee 0x1dac5248a7a822b 0x107420f81151392 0x1bc43f88b3d09c2)) (q (w 0x1f840fd8cdd057a 0x1e143f984b90942 0x102c15b81f90f1a 0xa40fb8003088e) (w 0x4fe0f88392822b 0x5cc52383690059 0x7dc25c81f9022a 0x102c15b802903ea)))) (q (q (q (w 0x167a016c003088e 0xedc59881850ace 0x25ca08ac4470816 0x159c0c28af7051a) (w 0x7e43c68063167a 0x34400c81150fc2 0x111c20582b703ea 0x2504523417387da)) (q (w 0x11a0f8c96b0a7e 0x1b04361893d0d36 0x2e9c0b987f2808f 0x7e43c68063008e) (w 0x12841f681150fc2 0x1fbc223840b056e 0x7d406880190fe2 0x11c0fd86f0808f))) (q (q (w 0x135c319898a808f 0x11d43f0828d0672 0x13145c781a90242 0x128420581790986) (w 0x61208ac78d0fde 0x119408a84cb03e2 0x7ec378836703f2 0x146402387e30ed6)) (q (w 0x102c15b802903ea 0xb40008003088e 0x328a001c02903ee 0x21ac09e402d8b1e) (w 0x7d457888ef0322 0x11c1448314808f 0x1dfc4a6859e822b 0x7dc59e81eb194a)))))))) (q (q (q (q (q (q (w 0x212421d8115008e 0x111c28c84390552 0x159c23741738816 0x2e3c00f81790dfe) (w 0x7d4223840b083e 0x2b0439f401f967a 0x2e0c42183b90353 0x1f940df883d061e)) (q (w 0x11ba0f5c797107e 0x2cfc085812102f2 0x7c17d81eb0b1e 0x5cc2508b3d0646) (w 0x102c28c8047022a 0xc0fb81f5088e 0x2bdc0c2401f8052 0x5e40be846f118a))) (q (q (w 0x102c2c7810b008f 0x45659e81f5088e 0x48641380190b3d 0x2e3a08ac2fb0229) (w 0x4842c78115008e 0x111c0fd8b3d0816 0x1f92023c1f503ee 0x161c42081158446)) (q (w 0x7dc2238047158e 0x11e59e81f5002a 0x2bc40c881690279 0x209a090c8ef03ea) (w 0x6120b4c0190b1e 0xb8c085817d0a8a 0x7d420582ad05ba 0x54c0908281088e)))) (q (q (q (w 0x11c21d84391092 0x7ec59e81690242 0x7d4223840b0a32 0x7e0148003003e) (w 0x33740ec890d0229 0x7d400a81f7003e 0xa40fc80030052 0x7e0ff80188007)) (q (w 0xe62014c0ff1225 0x3f4254404783f2 0x3f61b380030566 0x1f2a085c5cb130d) (w 0x11c563801f01fa 0x7e422982070002 0x1ccc2508ad0803f 0x1d9c03f814f07d6))) (q (q (w 0x170444e88d11622 0x2d12023c2a306ce 0x53c56c83eb10da 0xbfc468876700fe) (w 0x2c9c1688283062e 0x275c02380d5009e 0xd9c5af85f9015e 0x1f6c3e588cd0546)) (q (w 0x1f5c0018ac70032 0x146422982070dde 0x7fc10187c30f9a 0x24440fc801f0f92) (w 0x80c3e181ff002a 0x163c1c3401f83f2 0x1f0c229896703fe 0x7e00f81f90406))))) (q (q (q (q (w 0x18c2e58bab0e65 0x1a6449e81c2808f 0x8a40f08c390b8e 0x18c23b80e90672) (w 0x43c01540d583be 0xdec136869d0da2 0x1f3c23b878b0152 0x3543e68a2f0566)) (q (w 0x1f3c3e281fd0f86 0xae2a3878b0006 0x3560e087ff1a31 0x1bc17f828b141d) (w 0xcac06a86d106aa 0x1c44088872b080a 0xacc23b859d045e 0x3563e78015025a))) (q (q (w 0x202435d808b060d 0x262a07ec12d0cde 0x18c44878c93007e 0x45609680630bc6) (w 0x1f34090c21d01fa 0xac00a820901aa 0x7c3c587d3084e 0x1f3c3eb847701a2)) (q (w 0xe5c03f402b8006 0x23c5e240d59632 0x19dc2d385b303aa 0x9b426e86cb1866) (w 0x324c167832b00ae 0xcc15380650342 0x1c442f1869701aa 0x8bc10e80fd0da2)))) (q (q (q (w 0x1f14213812d1006 0x1f3c23b878b0fa6 0x10620b4c4510006 0xcac1368c3910ea) (w 0x1b4403281a1059e 0x49406a82a71006 0x28bc05488a703d2 0x5a400a8c950f86)) (q (w 0x11dc2a3801f0f16 0x114400187cf0fae 0x2e52092c02b0f92 0x3541ba802706d2) (w 0x1f0c1048a2f0152 0x2cc409287cd0b3a 0x1f5c2a3802b0f92 0x16b2015c0d1003e))) (q (q (w 0x17145838a7d185a 0x184430a8881129e 0x2204583844e824b 0x29a4335865f0b96) (w 0x49467585f10bee 0xf0410b822519b6 0x6fc1ae80e90e22 0x16443ed87c30412)) (q (w 0x28dc5988ac70f9a 0x1e2c3e987c508a2 0xc3e787d7003e 0x49601587d901a2) (w 0x1f2c074894b0f99 0x275c2c884ce82d3 0xd9c0b480150412 0x1f2401e80630f96)))))) (w 0x1f3c00f878b024a 0xac3ec80d10006 0x57 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966243),(1,1892581),(3,8043748802220925706402),(6,119860593524871),(8,119860593524883),(9,10939768897),(10,1474612),(11,153933305790469),(12,1139537711398584407),(14,16913277052),(15,16108019881),(16,3579091736498683846664),(19,127007553298580),(20,53171695977222787670108087562583679029),(21,131956898971673),(22,16980386011),(23,619037123106298518987569537158),(27,16980418785),(28,15369724105),(30,1139536063473451095),(35,15975700070798308220953),(36,138550747037720),(37,1108003719927357575),(41,14647043593583743614985),(42,140204712984791),(45,11419163613188379791399674601730467779819749081096),(47,3800452665380647936007),(52,8560226109437798129797),(53,1416267479901497165219266876700362193884315673),(54,42706337997293956447681746303615811681),(55,87971467501701),(56,95042914203951230266087134462209335562234463837691924),(57,62871706577752443885592712),(58,4686022487209253806111),(59,62569032400989367489888392),(60,127006949040225),(61,17046904958),(62,623959260669667796805705342998),(63,80273342496881),(66,76473413554713552789799074),(67,122113314269300151913193513),(75,1080949679992610869),(76,13209454080476299665487),(81,8560320682280120287385),(82,125907571744921),(93,13423026248),(94,1657456611449118793),(95,1139543212178546888),(96,25994340227052891329839108),(99,68010010372119423368839315),(102,117659959230615),(103,38387564200851427920691238),(106,110511455780977),(112,1153045214095073433),(114,76775202269755489650253956),(116,8412530502476195242009),(117,876630),(120,631415616657173125778357067908),(121,115154353777909426801123369),(124,139101979844801),(125,38388006967749042118574128),(126,15385147566807593689129),(127,122408425186410819356295234),(128,1441251944840044592),(132,1157563651021733984),(133,238054401056788),(138,566248636052070053423807337970025328091161),(139,140754468872365),(140,13245334269153927553118),(141,548888),(142,115154243088435036375621705),(144,170159960996672404982436055760425189711897),(145,419277059774614987902954369941925930410004),(147,9335092931777203462169),(148,436899747497435206),(151,1287493794168585036344339250396331564879129902389621647573349841289220),(153,12952928328),(154,1585320401457242185),(155,1157557607599710261),(156,100063947169816),(157,594281345004146879235148103814),(158,810742502202318980),(159,9076766473646994022567),(160,8560320685029973196968),(164,32038674249289998237229062),(165,127558718603397),(166,17614238568165740544017971682778382365),(168,15033966688),(170,819750800968704134),(171,1035927981531660455),(173,38388006967746293205286953),(174,3936254411754388423537722687305561487817842729),(175,4685909894469454905366),(176,3579082729299630088217),(181,100067437764742),(183,1135042911891398857),(186,2535563670948496279326200072355884),(187,38085074311363110877102110),(189,9076811512392852299911),(191,9076811512392852275335),(193,1724948480633724969),(196,37480722248663321505382449),(197,12617996332615759814681),(199,1010270297401675909507230244912),(201,105561505751093),(204,77380661402831324217852123),(208,8560329696077853892743),(210,1212563),(211,819747502366515334),(212,67704531866862697887309872),(213,1080995317645164735),(220,13577366650331427348521),(222,1265581320789745743),(226,277330607695589446404865884176),(227,77078097884012491241300130),(228,1085469776657268881),(229,12101519016052702519301),(230,38388006895679900658032681),(235,67798375979969928268801065987965812802),(236,16912449632),(238,837769598330101906),(240,1052283189273656539128162230280),(242,14899929238),(243,12080619585),(246,2150098845719631832337928748580868),(249,12281946177),(264,8043748803320638677191),(265,1144052860663316671),(281,14610298723676822274079),(283,53171655395067583412431608611286155295),(286,63477857651019558785384092990754291743),(288,32038895686787773401235486),(289,2951807853050911162376),(290,1711436586065436741),(291,100615515013144),(292,16107708528),(293,77380661380303427321823394),(294,4685968442362645954608),(296,13422362688),(301,80273342496835),(304,1540300898059345987),(306,887298196832829572),(307,896305396087570564),(308,950348591616016516),(309,124804368744580),(312,7932955736241568268423),(314,1459208065542299657),(315,309521886043794948979329105940),(316,99143871148959455724503044),(325,1026932878649892996),(332,12027664488512367419398),(333,13134536697922923634729),(334,1040449725382860996),(336,8560226112736668975239),(343,9408924972660920139873),(344,70126184003803232857030790),(346,240186664709748228623375212566),(347,1071984270166999137),(348,17114734823),(352,756683909819277361),(355,72544072541029182968316036),(358,7674777890300112208007),(362,115465624213973144219402310),(363,131951932645510),(364,4169459609949992255536),(365,15053020595190753755202),(367,1585336894333091871),(370,986377388634980484),(371,115462211084421),(373,34154847944013755067801608),(375,1153045214564720797),(377,140754468872393),(380,76171182117838041390915780),(382,999917325649092740),(383,119860593524918),(385,106390158148574576292544591),(386,171523084387472046681721807486919905558536),(388,279800745708612464091370496008),(389,144296838723706290205792430200727596605444),(390,2150098845719262865923560785985542),(392,15385134050510213914643),(393,4685981958111276752969),(394,1080982120351064196),(396,1153061706769506511),(397,31133566403653505653219348),(400,29319919473868719998050326),(401,131406069620886),(407,4685981949314176983048),(414,1135037413527748783),(416,9445818456959243444425),(420,2576175538225075449395465035399212),(422,77380513756812893629374669),(430,9335133490565417967773),(440,1860047126156558406),(450,4650189989824111432634163584393999357374005252),(452,1253406),(453,38387564200849226951163935),(455,122060220711062),(458,1013428127551529110),(459,1286291),(461,1022608598670481767612419940439),(464,13208377720165357707305),(465,124826092304153396034289690),(466,9076816020391130185906),(473,1567320846489067548),(475,8560329705973458854023),(486,1540281106178498585),(487,2576145827361901163364765198000159),(490,139104731668681),(499,139653010940118),(501,1071984270166769830),(509,7748194943147316844747545991725086),(513,9445818456958974943392),(518,15436906723),(520,140754468184217),(529,139103590449315),(533,886430054901723552358106718306),(538,262463238002839705312934666246),(539,864776898751234101),(542,1482899),(543,810733705035423879),(544,2089213),(546,1144037465621446861),(548,1148557009375387855),(549,37480722248663321169739820),(551,983009019209995691254937231378),(565,64987142326144359939711001),(566,1761413),(568,1044949476249747589),(569,13423353928),(577,12618144960200965808201),(578,2271899778577775274351287710793772),(579,17614360195767043623807584966459695122),(580,33854018585804027250196524),(584,140754468388990),(585,77078356138429525322555554),(587,89070240841860),(588,1720444885033271343),(589,1148544913002537143),(596,14899929250),(600,34155733486834874482630678),(601,8855419053362740609158),(602,7464832944337904382840132212473897),(605,1540282755714834454),(607,14020097521898996146268),(608,38385793065683884760547336),(611,140204713058509),(612,8855450585157538005193),(616,1837510434241421316),(617,1819512527936405533),(618,3579082725447514112020),(625,34155733495842073737371668),(627,309519165997544756919495245870),(631,12886155328),(633,1148549861475950752),(636,1382790498151249048521751127997607798269591556),(643,1026935627428962436),(646,132506252460239),(655,484583194484865643738354659482244573675556),(657,1148541614467727495),(659,29319919527911915526496276),(670,1153060609002422434),(672,1589840494832894014),(679,1139542662422372509),(680,1153060609002873019),(682,1139536065151434945),(685,3948067158065498464297),(686,130568674500334762670415920),(692,15369576611),(693,123709957873821),(699,1153061708313116862),(700,307041169708493860410606764060),(704,1153060608130293960),(705,17114833089),(709,623991300413729154540505931863),(713,139104396083425),(715,9076811512392852299977),(720,1751936540138848260),(721,3481897),(722,15975119085003753037832),(723,1787965337157812228),(724,123622995624126564679229460),(725,1751958533056086060),(726,1823994134176776196),(727,1842008532686258180),(728,3579060207449779937300),(730,105565331103797),(731,38387564223370526038982704),(732,10330568516986596392967),(733,1585336894333083677),(735,307042076661112988414421516332),(740,3514649),(741,3547417),(742,8523364146487838040226),(743,3318043),(744,3350811),(745,314470925933374897526839713823),(746,3547423),(748,1540300897656692758),(749,15089733919008555704326),(751,262470492369517729969126883367),(754,89464237222577361268318233),(755,30528070408617471045214230),(757,3547433),(758,1769972931565568044),(760,1783483730447679532),(761,484582695801235959953653036336204828999716),(763,1842030525603495980),(765,107604728577300715888910341),(768,250092300902379941463010287641),(773,69122147955574957693191730501930786852),(775,80273342496875),(781,3547457),(782,1153060608466002139),(784,3252549),(788,34154552665510234036535304),(790,2576175536713622981926657091706926),(795,3514697),(797,14942340130748496445506),(799,14610298737421724516418),(800,3318109),(801,756685010740740136),(802,1026900988382969956),(803,900800198816596040),(804,864771401797632064),(805,12148080680),(807,3449175),(808,38387896287284599256899625),(809,3514711),(811,1134987379439861884),(812,307041169708493862060008423452),(813,1143994578694602878),(814,131951194325124),(819,3514721),(820,963850593599782998),(823,3416421),(824,127008022913159),(825,3481957),(828,7896017197252722999317),(830,17181941956),(831,108505778346419773397311553),(834,1010265462141191375150966825026),(835,4685936919365754150934),(836,13577312605488041173069),(837,140202431144134),(838,34155733401252737667211269),(839,100065357119620),(840,16912687228),(845,3481969),(850,1035908187637710950),(851,1008886589873487968),(852,139098422493208),(854,3726634145196720463891),(855,2150098845719631791801134525636612),(856,3416445),(857,1153060609002791112),(858,153945720954902),(861,15385071001762416369684),(862,8486484173537817460935),(868,1139534412058181672),(869,13134568224770857803817),(874,14631420108),(877,8486403073003550941265),(883,140202162643094),(884,1335320),(896,3137879),(901,138548934615093),(907,32644723813277031559536645),(917,140752589545632),(918,106112671072388),(924,1771072098453726347272),(930,12953501736),(934,118210789040263),(936,1035946125218201747),(937,14647012049144898576388),(938,1153045213155139729),(940,38386973832971928358608918),(942,132506252402889),(944,17181941971),(946,1585335794821341257),(947,1108003719121903763),(948,1581219),(949,8560329705974398378119),(951,13134545706772720951337),(952,17046683700),(954,1139537164662710374),(955,100616588754984),(956,17047232638),(957,17181941908),(958,1002816059322052934992117514246),(959,9335160511064878801074),(960,140754468380829),(962,140203907670242),(963,17046683712),(968,756688860038086696),(989,10920801280799883427865),(1007,6003845802397697481859374094794756),(1014,33249260523574189116170278),(1021,1144014365272825887),(1027,1108003719926571031),(1028,15385147566807594008612),(1034,2150190453584585897409895756611588),(1047,1144000075715321909),(1069,436896997912944662),(1073,1080969473349263401),(1079,7932987261437885997188),(1080,633901471333153050184327233708),(1081,1720444885033271358),(1082,3023205),(1083,3468379737509561810964),(1084,3468379737509561810952),(1085,3579060201952221798408),(1086,1085491219885859022),(1087,1148536116574019782),(1088,3383639),(1089,2810185),(1090,3121505),(1091,4612235516962065334364),(1092,4612235513113774637133),(1093,2398261396959851085841),(1094,1153061708313116883),(1095,125908712833230),(1096,423386195406520339),(1097,1540282755446104086),(1098,1144052852273455157),(1099,140754603188460),(1100,1148539965200285846),(1101,1261048030589820950),(1102,3383679),(1104,115462211281029),(1105,38388006967749042118557776),(1106,17114833132),(1108,141295566454848),(1109,1612349146651205702),(1110,141304357945408),(1111,1253440),(1112,1010196854899879905402200621122),(1113,17181958397),(1114,3579091739247999860758),(1115,4686022494356415168604),(1116,210562987049040),(1117,17114833121),(1118,140204713099496),(1119,391842307055493139),(1120,1049444273005002792),(1123,140754468765896),(1124,176478126587984),(1125,1724931989905834064),(1126,127008023060630),(1127,115465033918161135642271766),(1128,1761428),(1129,14094541001),(1131,13758963860),(1133,16980590701),(1134,74357129229031411410845828),(1135,3137905),(1136,8486011239493997764656),(1137,16980517093),(1139,226505905651792),(1140,262470492037476332793191841836),(1141,896315842521899142),(1142,1842030526073315374),(1144,3416373),(1145,140754468872397),(1146,4686035992508765700127),(1148,17181941869),(1149,3383655),(1150,61146779985817524438604509915531132972),(1151,4685968438514355142687),(1154,38388006967746290789105712),(1155,77380144857964061660651685),(1159,10920927384338228887560),(1160,138550679445557),(1161,122113314269304002955452469),(1162,1661854653530554376),(1164,1157557607600201781),(1165,105565331357749),(1166,2951807853050911178760),(1168,426008),(1169,1253428),(1170,107599010140683813456879657),(1171,2629929),(1174,13154820243),(1175,1134990672538083352),(1176,9445872501802764116100),(1177,15369216133),(1178,17046683672),(1179,565269),(1180,1441221704109391903),(1181,1134990673343586328),(1182,3449161),(1183,10201071640),(1185,3579091732649990455304),(1186,3579082725450735730696),(1187,3579091732649990471688),(1188,9445881522749001547998),(1189,1139536065151557832),(1190,1108009218089869462),(1192,1720444883154198590),(1193,12618144956902162448454),(1194,13134536697924198768681),(1196,1143998427991883804),(1199,1080989267109322861),(1200,1585329197751697481),(1202,139104395911369),(1204,14430011540),(1206,89464237222577360865640473),(1207,450644330033342736941573283865),(1210,9371909852130196578344),(1212,279803768023152502811975254024),(1213,279803768023161519357078847496),(1216,1261030437330010129),(1218,34155954870293305093595158),(1221,99136086609449551411879961),(1222,4169401060404648001544),(1223,12101573072442572193860),(1224,1711436585126035539),(1225,10920936384940078211079),(1226,1794196),(1227,140203907653857),(1228,4169401061504159629380),(1229,132506520920279),(1230,141304357945456),(1231,141295700902000),(1232,153940822007828),(1234,89464680070542517336350758),(1235,1761476),(1236,3481929),(1237,15033639008),(1239,1008859098927800343),(1241,756683907134595081),(1242,34155733401264832295149588),(1243,1134975281656963095),(1244,1720444882952634419),(1245,1771072098453726330888),(1246,100064081731671),(1247,139646432968728),(1248,2629913),(1249,34156213174254881670037540),(1250,1720444884026638387),(1251,14362878038),(1252,14362001472),(1253,100061396803607),(1254,16912449576),(1256,30527332525343722908581896),(1257,594280739471172763566899650624),(1258,1261048031395127301),(1260,123314603042287727034376258),(1261,2693440830086247030804),(1263,103367843513964111937658905),(1264,1612349146651058246),(1265,15237506057473788264470),(1266,14093884496544566927454),(1268,1153045214363574432),(1271,1108009218089869510),(1273,118210789040275),(1274,135254360244374),(1276,314470321470415540720478142508),(1278,34156213174254881468891184),(1279,92918531539076),(1280,1153060609606951141),(1281,34156213174254881468710950),(1282,4685981949314176983088),(1283,140753999110373),(1285,1153045213423935648),(1286,196264503443464),(1287,1794244),(1288,135256105328833),(1289,679957),(1290,1153060607928934560),(1291,1013430327111630998),(1295,13577375657532561612848),(1296,1080943079768596521),(1297,74357276821027540949966995),(1301,17181769943),(1302,100066028134465),(1303,138550680191041),(1307,139103724904649),(1309,3023129),(1310,4686035998008270356542),(1311,14094344349),(1312,1148536116574019785),(1314,13208440776058035019846),(1315,981897982156210240),(1318,1761301),(1319,3137817),(1320,14130629332913430413334),(1321,13134644792563942072388),(1322,14429888669),(1323,1720444884831576111),(1324,2804229396311583113222),(1325,2150158273491347520844867620093956),(1327,140203907678423),(1330,15033172032),(1331,1603336998922854436),(1332,1010265461698437987236542169117),(1333,210015244607582),(1335,107607384908447333017559113),(1336,15435874368),(1338,4990005140187388196255666880585736),(1341,108312969494662),(1343,118209715281948),(1344,14094897809208564785231),(1345,118207567093831),(1349,17114833137),(1350,1139536064480346305),(1351,194065480204296),(1352,14905446628855839596585),(1354,22065294563946132607909913),(1355,968389382095954055),(1356,14130701413051953504329),(1359,17181942007),(1360,74357129229057802105979026),(1362,631423777459952433327421112520),(1366,12953387048),(1367,122106193763037307189338165),(1368,14430011413),(1369,1035951624051941576),(1370,1661881595122647120),(1372,8892375589155761168519),(1377,4685968444011913281567),(1379,17114833128),(1382,15237582624166085443646),(1383,1067478469435760772),(1385,1076486768202145926),(1387,1585320401457192977),(1389,1010193228122421061514877747227),(1390,31133418946813199999639560),(1391,12953255960),(1392,74357424376962982666748038),(1394,14093884491596093440062),(1395,115457101755155197662339103),(1396,4169459609949858037808),(1399,84627611602420354080899078),(1402,815243901531111464),(1405,6198813155830516449320),(1406,1724940787072729168),(1407,1720389),(1410,314470925933311839435676106760),(1411,1540282755445891091),(1412,1603340847884836900),(1413,563003285842878486),(1416,1720453),(1417,12953288732),(1419,1153054010859307209),(1420,13490167941),(1421,9076883578784056991945),(1423,1878056574447427625),(1426,125908175888532),(1428,1108003719927685270),(1429,981897981954924726),(1430,17114734793),(1431,628947897160025246942979834006),(1432,17181761737),(1433,5192923290350586916079080717844497),(1434,139652338819167),(1435,792371089379829924499756015657),(1436,1724939137335443526),(1437,17181843687),(1440,135254830145734),(1441,1108007568553951367),(1442,1080994217999245484),(1443,14899929223),(1444,135256105353441),(1446,9335137996365948010660),(1447,4685981958111478079561),(1448,34156213174253781957345348),(1451,140752588628049),(1452,9335137999112780685444),(1454,77380661420845722727334094),(1455,14430085321),(1456,14094147737),(1457,14429692057),(1458,8892375592454497796232),(1459,9445881516150320914622),(1460,138003609215111),(1462,139104999973057),(1463,140754468610253),(1466,13577312605486631624745),(1468,4685968444013859700798),(1469,140753999110345),(1470,609136020754357694537387278470),(1471,15369691337),(1472,9076622340864584368191),(1473,1108007568822427798),(1474,70126147096801536703266948),(1476,7932955736241568268438),(1483,14093884496543895789647),(1485,1720444884026613847),(1486,31133418915280303409061913),(1487,1261030437329993745),(1491,14093884498193632993367),(1494,193520556818509),(1495,1139542655576801392),(1496,17114661057),(1497,139104396050647),(1499,277330607695589446404731625488),(1500,8412679160296561352741),(1501,131957302001805),(1503,16576921702),(1504,262470492037476332790507159556),(1505,122060220588179),(1506,11363649242107862130708),(1509,13490135173),(1511,10920927384338698674184),(1513,1035949974515990728),(1514,279807395833728110513388732462),(1515,2292152471877090238220027570757657),(1519,2150190453584401461496005454520324),(1521,119688342114800850189107244),(1522,4685864846374794895368),(1524,38388006954235494054682697),(1525,38387896287281850679427103),(1529,262474421489161483201370275844),(1530,2535603291982257610035363467460649),(1533,255046176679795866753950859272),(1534,1720444884026400827),(1535,12101424440460393652249),(1536,1013431975439212689),(1538,9334863232799689334808),(1540,15089828501747556081668),(1542,14093884498193834369118),(1543,139101643718728),(1545,14905541226988472623148),(1547,1612356293946564646),(1548,15237582624166085640230),(1551,10920688686960572833809),(1552,103374078441400680801665031),(1554,27039040427022260400586103174857123343236390338564),(1555,32040297616812779986280454),(1558,1261055727171215367),(1562,17114734821),(1565,32040297639337375192899590),(1569,981897982156013608),(1570,756690507694350376),(1572,8301899612812734611484),(1573,13577312601638340788271),(1575,13577375657532561162287),(1577,1143983580423331863),(1578,13134536697924534214661),(1579,16980590817),(1580,68010121075103512023670824),(1583,4169428084752130891798),(1584,11342643224),(1585,8560320698774204096645),(1586,882794597205459076),(1587,1080925489058750487),(1589,423386198627786759),(1590,2576128482599459764183561348112390),(1593,1153054010859167904),(1594,115457101755155196991250463),(1595,13245334264205454065726),(1597,115457101755155197461012511),(1598,15436292198),(1599,1261055726500126740),(1600,4169459615997507649616),(1601,1932095923027591238),(1603,1153045214564835529),(1605,128105319268424),(1606,15680241429890661425200),(1608,15975335260535250034708),(1609,6003873049170070558240544252821510),(1610,1581108),(1611,126039962567257065372590100),(1612,140753999012041),(1613,6641530511650326749316),(1614,1085494517682479270),(1615,12885426228),(1616,17181941781),(1617,17181941979),(1618,125908712800453),(1619,1860056473280561246),(1620,10921224648302719737864),(1621,15435874328),(1622,16107380848),(1623,16107044888),(1624,279807698323486957053413761044),(1626,262463238002839705312464781316),(1628,8449428510717728645217),(1629,1581080),(1630,12885426200),(1631,29319919473868719998050324),(1632,572019282264440880),(1634,524312),(1635,16980385940),(1638,38387564223370526038818852),(1641,11363433067675876753413),(1644,71632581495848822443917348),(1646,16980517095),(1648,140754468806885),(1649,900805692213436469),(1650,756690503667720232),(1651,30528070408622419048865812),(1652,1585320400316342301),(1653,1441221704109383721),(1654,67704531880377345194516553),(1655,1603411766384828452),(1657,13209454080476500992079),(1658,139104731594977),(1660,9335160514362137641032),(1661,1261037035473543173),(1662,13208377720165559361615),(1663,51177326549277879107529656045695811590),(1666,14093884491596093415511),(1667,14093884489946221633567),(1668,99135717629532080812924953),(1669,124826276812123779788972063),(1673,1044949476249731207),(1674,12618036868861837647879),(1675,72543813890236556329541705),(1676,10920981420936351916049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743075 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f2080c1010f85 0x184444e87c50ff6 0x4b439986130cde 0xf0408087db0f86) (w 0x28dc56387cd0fb6 0x1f640df803d08a2 0x1e2c3eb87c30446 0x40600187cf003e)) (q (w 0x4043e58b631235 0xac3778921040a 0x4061aa84048057 0x49629983bb110d) (w 0x91a0b4c1f50055 0x7ec375417383f6 0x541118172830b 0x17da0e1c02b02d2))) (q (q (w 0xd6c0d041eb844e 0x8f60fb87e683e3 0x11440f842478446 0xcc64980630fc2) (w 0x3464369806f00fe 0x109c10e80fd0bc6 0x1fac123812d08ee 0xac0e18223072e)) (q (w 0x24dc365406f8006 0x34642f1866f0d76 0x88c037810f0da6 0x70c123812d08ee) (w 0xac0fb80030056 0xac00f82230eee 0x70e0fa801480df 0x1e32037c02b00de)))) (q (q (q (w 0x8bc00a41f18446 0x88c0fb8712848f 0x1c4a123c015048e 0xaa12bc22f0446) (w 0x1be0b4806f048e 0x1eea0b4ca371295 0x205c64b81bf0bc6 0x272441486f71772)) (q (w 0x22c00a81690f2a 0x163c663803d03ea 0x1bc00e81fb146e 0x1be00f802b0006) (w 0x7ec00c81691061 0x91e11187ee82d3 0x540b4801d03ee 0xac001806f03ea))) (q (q (w 0x22240cb85de80df 0x96618a82c682d3 0x25a144c3971622 0x11b412c8375013a) (w 0xeda154c7ef06ce 0x88c43242ab8a1e 0xaa441881270fde 0x540fd81f70e06)) (q (w 0xfda154c02b03ea 0x78439c837f0cca 0x4b419c806317ae 0x6fc42688331046) (w 0x142c46d42ad8446 0x9b4350837909ba 0x18a44bc85a50116 0x205c5dc833900c6))))) (q (q (q (q (w 0x540df82ad0032 0x1fc423b8120855b 0x1fac3f089c9024e 0x7c21382ad0fce) (w 0x540fb81fb0552 0x486001802b03ea 0x1bdc11180190e09 0x7ec09082ad82e6)) (q (w 0x48601581f5002a 0x1e5409382230f45 0x48415ec6eb0f1a 0x540fb81fb003e) (w 0xaf2090c02b03ea 0x540fb81fb003e 0x1ce215ec02b03ea 0xafe60485af00a2))) (q (q (w 0x9e1fb832b004d 0x11e453388750969 0xefc4ec82db07f2 0x1a4c21380270776) (w 0x30b40f689a4858f 0x186c2e585eb04a6 0x156415f82c70cd6 0x49c42e8b310b3e)) (q (w 0x23c04a808b037e 0xafe00a8223025a 0x19e406a82ab06e9 0x11440fb81fb057e) (w 0x1a12155c1f50116 0x213215fcc2d0b5e 0xaac41481270446 0xaae0fa801503f6)))) (q (q (q (w 0x1fe41118127101d 0x16c43a442c7802a 0x1b7c06a81a10656 0x2134096888b0e16) (w 0x7ec00a812708a2 0x16a434241a183ea 0x5411181a0859f 0x19bc1c241a183ea)) (q (w 0x269216ec61311e2 0x78c30185a31876 0x94c35780c103aa 0x3ac0df80d905ba) (w 0x14402b821f042a 0x7540f640c18c52 0x18645e2812304a6 0x171c2e488f10b46))) (q (q (w 0x14402b81bf0b86 0x168c3098b368247 0x7540f1860311e2 0x8540df85a10b56) (w 0x187c06041ed843e 0x15c028812303da 0x2ee441480eb0c52 0x109c16382ab0342)) (q (w 0xaa4037801f0006 0xac0fa801503f6 0x14615e81210566 0x1aec2e18661059d) (w 0x1fc423b87dd0fd6 0x7ec4e481270552 0x7d400a80030fce 0x14401581f7057a)))))) (q (q (q (q (q (w 0x170c33082be8183 0x30404a808f01fa 0x272409387f108ee 0x1443f387eb0fba) (w 0x7dc0fd82a90006 0xaf401581f5002a 0x7d400a81fb055a 0x4b430540518056)) (q (w 0x88437140c1837e 0x48e1b382888243 0x540fd81730242 0x49e028802b03ea) (w 0x7842ae861704a5 0x6fc19c80630b4a 0x78611080148343 0x2f1427d8aff082d))) (q (q (w 0x4b406088f10cde 0xc21381e10e3e 0x3ac0fa80150552 0xac028836706fa) (w 0x17340d087188183 0x24c4b4871f0e52 0x400180c10116 0xac0fa80150552)) (q (w 0x7c672812700a2 0x14409181f5002a 0x138c3f040c18056 0x6860f288cd0772) (w 0x6840f0cb110629 0x3043c687130126 0x7d400a82a9003e 0x7dc028812306ce)))) (q (q (q (w 0x225a060c1270056 0x2cc45888373159e 0xc1b380c10afa 0x27462240c180a2) (w 0xd9c4688b1104b2 0x208a0f6c78d0f46 0x201c4c642898446 0xaae14480630962)) (q (w 0x11dc404821d0229 0x1f9c3f087f1025a 0x4561be80eb0556 0xc5427182890341) (w 0x12a4588808b0772 0x41b3849b11a2 0x14409380c103da 0xaa40fb81f5002a))) (q (q (w 0x29d20d0c01f0056 0xab619c82ab80c6 0x27438942bd8512 0x234458883b104b2) (w 0x2cc408a82bd0fe2 0xc28c842706ce 0x1440fa80150552 0x1bc0d0859f024e)) (q (w 0x7b401581f70182 0x7c0fb80510182 0x232449c401f8056 0x3a400a40518792) (w 0x45605b82b48183 0x1f8c093c2231065 0x884091871c8343 0x88c4208019104e))))) (q (q (q (q (w 0x7d40fb80150fca 0xac037801f03f6 0x7e11181088033 0x11345d984cd1456) (w 0xf5400f402b8032 0x133428c881916f6 0x2cc3ef401f8032 0x762037c0db0b72)) (q (w 0x209c01e81098446 0x7c15980030056 0x7dc3f2401f82b2 0x7e3e6801f0057) (w 0x1f3400f81f90f2d 0x14645a487cd0386 0x1bba00fc019089a 0x1f6a091c20101d2))) (q (q (w 0x4ba0f6c0190572 0xc4444e863718aa 0x17842f4866f0d62 0xfac0a1890f0bc6) (w 0x109c146828f0526 0x712097c0630a62 0x1eec10e8ad70536 0x17ac337865f0bca)) (q (w 0x254c32a864d1102 0x133415b8407025e 0x1f4c3e28019089a 0xf0400187cf025a) (w 0x309a097c01f03da 0x243c10e8c21030e 0x17ac32785e50f76 0x18c09686c70d82)))) (q (q (q (w 0x1284111812e838b 0x1f4c21381c5174e 0x7b400f80030f9e 0x2464515412f8272) (w 0x64226812f0f96 0x48e0918014825f 0xea40ba815d0605 0x1ac0e682271112)) (q (w 0x1cca035c5310782 0x241c438415d90f6 0x50c54a81ad03d2 0x2a40ae828d07d6) (w 0x50e11884b700c6 0x1e141578511145e 0x804377806b0fb6 0x1f3c3e987c5099a))) (q (q (w 0x1f0c00181230a8e 0x1134097801503fa 0x1aa0aec01f0032 0x24843e187d30f8a) (w 0x7f40ae85850fb6 0x133409780150246 0xc3e7801f0032 0x734444805a80d7)) (q (w 0x1c4202dc2270782 0xabc28882290286 0x16c3ed85850f0a 0xd8c3e1892100c6) (w 0x113400a812303fa 0x1f4c3e2801f0032 0x13d400187cf0a8e 0x2545e0405b80d6))))))) (q (q (q (q (q (q (w 0x27444448c6b0042 0xd941b183c100c6 0x1f4c3e2801f03da 0x1f3c03584f509fa) (w 0x822035c05b0006 0x1ac3e58a2b0b36 0x56400c844d01a2 0x16c09c805b03be)) (q (w 0x28b2035c74500b7 0x7fc0f34123813a 0x16c3c5806b0f86 0xd141a782fe80b7) (w 0x8a453f801480d7 0x4cc3e18223025f 0x6402d87cb099a 0xb4414f8b2a8273))) (q (q (w 0x10c0d3414385a6 0x12e464e832902da 0x50c165827b05fe 0x113402d87c900d6) (w 0x48c133415d8032 0x114162837b0046 0x1d5c226814302ba 0x1ac26681330f86)) (q (w 0x8e00c805b0f92 0x53c16884e507d5 0x284153820900ce 0xe5c1ba82e50152) (w 0x1334099875705ce 0x6428c8b7b089a 0x48e51683690f92 0x16c09987c30046)))) (q (q (q (w 0x1f0a011c019099a 0x16c26681330246 0xcf427541238032 0x10c0b6816b02aa) (w 0x1ac25c8c9d0286 0x1614222812307ca 0x1134001851916f6 0x1f242a3801f07da)) (q (w 0x4e41be801900b6 0x33743ec40238046 0x4fa011c0190046 0x8c00f851900f2) (w 0x16bc53781d68087 0x254337889d0cce 0x26ec2f185e10bd2 0x31ac09688bf0f76))) (q (q (w 0x16e03183c10042 0x18bc2f58ca90735 0x2cec00c406b8c72 0x2c2c0b485e68247) (w 0x4b403180b70e72 0x14c43f583c10e6a 0x1d3458886488273 0x4e44e4836713e6)) (q (w 0x16343f887e7051a 0x8c0fa8015003e 0xc00c81230b36 0x192404e83748273) (w 0x1784037413f9622 0x1ac1cd81cb0b82 0x54c338808b1392 0x1134213813f06ea))))) (q (q (q (q (w 0x4b421b81390fba 0x7d400a80030fce 0x16343f880630046 0x7c00c81230b36) (w 0x12840e28ba680d7 0x143c1b382b71392 0x1f9c226842706c2 0x7c2c687f10fd6)) (q (w 0x166c01181f5002a 0x1ac00180190246 0x1ac0fc878c80d7 0x8c00c81230b36) (w 0x192413f829c80d7 0x1dac58d8a4709ca 0x1464287836d056e 0x48c2cd801f089a))) (q (q (w 0x8c15189f30032 0x139402183ea80df 0x1bc54b864908e2 0x8c22682a313e6) (w 0x10e00c81230b36 0xe6c36985c11301 0x1be0a982a71572 0x2dc03783970c91)) (q (w 0x8bc3898b190e6a 0x7e40fa878d002a 0x1ac3f080430fc6 0x1fc4011801f089a) (w 0x64091859b0b1a 0x8a021c02302e6 0x7e4011406b83f6 0x4e60f9802280df)))) (q (q (q (w 0x27432b41438086 0xd9c3388b1106ea 0x3a400a82210e4e 0x1ac38280030046) (w 0x64091858d1066 0x7e43d1406b803e 0x1634011814300d6 0x1ae02180190246)) (q (w 0x1c44e881d30911 0x6dc1e080630042 0x16c0d7830d035e 0x22fc1e08c6b080e) (w 0x249c043405b825a 0x1c404a85ad0fbe 0x22fc02d82b70942 0x31ac0fa8015025a))) (q (q (w 0x12403787a300c6 0x2134407885d1046 0x11342668003084e 0x64091858d0046) (w 0x7c03583c10086 0xc11180428007 0x1260fa80228007 0x49a001c003002a)) (q (w 0x22c4d0405b8b1a 0x197c272802705a2 0xa9c1cd83eb0b82 0x1134091802302a6) (w 0x1ac1e080030032 0x217465a406f803e 0x79c6758057101e 0x1cbc1e08891002a)))))) (q (q (q (q (q (w 0x36406f803518fe 0x170432f80270116 0x48c2c6839b0c22 0x6422681f90092) (w 0x10c1e080230006 0x992013c01f00d6 0x7e40368283034a 0x47c01181fb00de)) (q (w 0x7c01380790246 0x1c2a01ac0030032 0xa0c1328035013a 0x9c08f807900da) (w 0x10c091858d00de 0x7e40fd8049002a 0x7c01180030032 0x12400a81fb1276))) (q (q (w 0x64091858d0046 0x4e44cf40038086 0x161400187f3099a 0xe00c81230b36) (w 0x5200cc3bb0975 0x29c03f401f83fe 0x1c72011c8d1072e 0x38c663402796c6)) (q (w 0xd42c08404806b 0x10e0ef8208806b 0x1e8a024c53100e9 0x12ca035c78d188a) (w 0x402036c011001a 0x2a400a406f821e 0x1e62a083f280e3 0x1f82054c26f0c7d)))) (q (q (q (w 0xf6403640e98266 0x1be03784010e56 0x270a080ca9f0a59 0x47e0dd847b0262) (w 0x1e2a091c535116d 0x146c4f7412783f6 0x14ec01783748263 0x2de456d80788273)) (q (w 0x1754081820f0bee 0x2b0c36381b50376 0x128c11d83c915ce 0x145c1ec81988287) (w 0x32944d3414f8006 0x21fc18f894882a7 0x1ca0aac52107c6 0x36a039c10d039e))) (q (q (w 0x2bea02cc059012a 0x265462c40db814e 0x28e14080a2821b 0xd9c52088d31885) (w 0xd9c0f0415d8d16 0x1e2c266851b13ea 0x295400a4169851a 0x1ac111807082d7)) (q (w 0x1e6a0b6c78d0a8e 0x1e943d084a30006 0x6961ed850c82eb 0x2ab41b3816d06e9) (w 0x192c00a41a78f46 0x6de55681f0835b 0x1baa094c3a90251 0x6dc0d64127824e))))) (q (q (q (q (w 0xf8455241b78f46 0x26cc48e41bb85c6 0x165408b41c58522 0x7360ef81dc8397) (w 0x52056c1df0159 0x2ac00a409f813e 0x4f60ef813c8157 0x520e7ca3f0029)) (q (w 0x228400a41d3887a 0x77657a801483af 0x2e12052c0a50029 0x1e0400a41e183be) (w 0x7a6475801483cf 0x30120f6cc630029 0x77c64d41f183be 0x7d62a7801483e7))) (q (q (w 0x520fec92d0029 0x77c21f413b8276 0x5060ef814083ff 0x28a00ac35d0029) (w 0x179447440a383be 0x25466941df890a 0xa630d80288403 0x53c03683df190d)) (q (w 0x1322104c8d70b0e 0x143c592420f8686 0xb4c02281e90276 0x306209dc1fd0596) (w 0x8640f541e98782 0x9661b38a4083d7 0x31a046c08d1121 0x1972063c00f16be)))) (q (q (q (w 0xd9c54b846d0eba 0xbc00840c7818e 0x2b41ca838f001e 0xd9c2808b1103e6) (w 0x8441c9402f96be 0x165c0bf80cb129a 0xe5450b800c8197 0x146c065417f854a)) (q (w 0x2d7c06383670197 0xf5c0178b828423 0x74c04183950022 0x261088b5f0012) (w 0xdcc13280c302fd 0x3445e5809b0dd2 0x32a008cb5f06ce 0xd9c0088009013a))) (q (q (w 0xd9c1ba8b5f018e 0x4609987ee8013 0x164c2368b59134d 0x243f2402f8012) (w 0x123422b841c8107 0xa040a0409b84fa 0x70c3e5409d88b2 0x31e0fc87ca8187)) (q (w 0x163c0d040cb8f2a 0x128c561873c82ff 0x6fc0d08ac7106a 0x5fc41380031056) (w 0x1f8c29680c30f2a 0x16c418417f938e 0x271c06187e302fe 0x27440b405b8a5a)))))))) (q (q (q (q (q (q (q (w 0x88c2ab883282ff 0x8460fd87ca8343 0xb62133c23b0e79 0x128c5ba427f8382) (w 0xa4e22a8ac6851f 0xa6e388822f0fb1 0x28e10384590145 0x53214ec1b31895)) (q (w 0x28c052414d8756 0x2961a382cc8147 0x143c1b5814b0159 0x28c140837306f6) (w 0x2d9400640a388ae 0x784134809b00ce 0x24cc1cb850f06d2 0x115c140856906e6))) (q (q (w 0xd1415040678146 0x15a4632400d801a 0x26e140806703fa 0x36006834f1a25) (w 0x28e0f6850f03ad 0x28c140800d0135 0x19e01c845700ce 0x36204dc9cb0f95)) (q (w 0x19405240a3949e 0x220444e88ce80cb 0x137451d8b9e814b 0x2fca0a5c1c1067e) (w 0x30b42ed41d78402 0x7f634281ed8b52 0x220447d89e10701 0x9a61df84a5052a)))) (q (q (q (w 0xeb423e899102c1 0x5861e18bad110a 0x2eb43628b9b0af1 0xe0c45a865f0ca6) (w 0x317c1e084a3014a 0xf0425180a4853f 0x8cc04785a6814b 0xa861d483f28467)) (q (w 0x1e3406d8ce503b9 0x232c63d42a3955a 0x190c0f98750854f 0x11b406d81dd0f22) (w 0x36e1b3800306ea 0x1a0aac15502a5 0x1d3c0ae857d1946 0x1e620aec36711a6))) (q (q (w 0xf2415185d3164a 0x1e5c0b4815d0f4a 0x36c1ea80090f42 0x2ab43c680030f36) (w 0x36e397851b06ce 0x5a42e98b7f0f31 0xf540ae87a10f4a 0x2ab43c680030f36)) (q (w 0x36c5a183b90e5e 0x2de20aec3670a36 0x57411d87930672 0xc3cd87a10946) (w 0x146c06d8b430772 0x1cbc556878d06ce 0xb40bd888e82d3 0x146c1b381690f2e))))) (q (q (q (q (w 0x1d343c5416981b6 0x5a43cc85d3051a 0x1e34001879b0f42 0x2d0c1dc872f155a) (w 0x5a61b3851b01b6 0xfa459480c90f15 0x146c06d8b4307da 0x1634359855906ce)) (q (w 0x1e5a0bdc16902ba 0x5a60b4817b005e 0x1541f1815308c5 0x5a43d28a8b0376) (w 0xc06d8b4302ba 0x36e0d3851b06ce 0x310c3c9834b0389 0xff41958b6f041e))) (q (q (w 0xc3cd858f005a 0x1cbc06d8795016e 0x1b344d982ea82bb 0x5ee11081ac82d3) (w 0xa440b4810f0e1a 0x1e34001879b0f26 0x36c3ca80b7155a 0x300403541698f42)) (q (w 0x83c1fe406b955a 0x1e9428b85870332 0x5a403582c111ea 0xc3d0815d0f46) (w 0x36c3ca8aad0f1a 0xd7c0e2406b8e5e 0x2c5c1fe87930656 0x1e6c05b806b0b32)))) (q (q (q (w 0x1cbc06d87950006 0xd54086406b824e 0x1e5447f82c102da 0x2ab43c687a301b6) (w 0x16640ba87a50f42 0xffc200858f0b0e 0xf2035c72f00d6 0x4361ea852d08aa)) (q (w 0x49e556817b0f19 0x1e7439780b70285 0x1e34001879b0f1e 0x6dc22087a5155a) (w 0x1e543c581fb0dd6 0x50e035879701b6 0x1e540a1810d0f41 0x522086c1b701b6))) (q (q (w 0x50e0da80cf042a 0x128c08f8ac30476 0x1e743cc80150e5e 0xcc4ba8aad0f1a) (w 0x1e845a7879301aa 0x1e2c28e810d0b1a 0x36c3ca80030f36 0x49c38684410f4a)) (q (w 0x560358797036e 0xa040e181e106e5 0x1e4c58c801508b2 0x4342c687a1169e) (w 0x11043d2878b0a3a 0x1e5c0db81270e1a 0x1e54001879b00d6 0x5040e1401581b6)))))) (q (q (q (q (q (w 0x1ae3c584590502 0x1c3455682210f19 0x49e2be83e6821b 0x19b448985fb0b59) (w 0x31b20a0c6110b82 0x22740f4856517fa 0x1024251811f0282 0x50422087a48283)) (q (w 0x28401986eb1122 0x1e74045810d01aa 0x1e54556878d0f1e 0xee4001879b01b6) (w 0x4360358799002a 0x36c08681270ef5 0x1e2c0e183ed002a 0x23fc14b8142821b))) (q (q (w 0x128c08f85d30476 0x1e5c0e1872f0d92 0x1ac3cc878b021a 0x1e34001879b0f3a) (w 0xee406d8795155a 0x22c663406b802a 0x2dc4c288770f2e 0xa4400a83b90e5e)) (q (w 0x1ac3c980030f36 0x1e2c0c280db0f2a 0x5447187a0802b 0xf5428e878a80d7) (w 0x543d0806b007a 0x560db80db0f2a 0x522035c0b710ed 0xd3435e403f807e)))) (q (q (q (w 0x36e285838d07fa 0x43652b8197182d 0x1342093c0031565 0x105400d84790b5e) (w 0x464522401b882e 0x33ec2d680868233 0x5066308014810f 0x226201fc1b5007d)) (q (w 0x161c1ee81ef111a 0x7bc19181aa8287 0x33d20a1c0030286 0x231a0a4c7cb0a3a) (w 0x16340a4845508ba 0x33ec185890e8293 0x19dc2e585eb01be 0x87c2ab8475082a))) (q (q (w 0x10245dc8063042a 0x117441480c1102e 0x20ac3fc882d08aa 0x524413858d0006) (w 0x52610886f702b2 0x576296851d0085 0x172c2f58993010d 0x16340ae41698c36)) (q (w 0x5241088159049e 0x7c00a40c38186 0x272406180ca803f 0xb6401486a08187) (w 0x270a014c1bf16ea 0x20a45dc852b11f2 0xce440b809d00b6 0x1f8c00a81bf15d2))))) (q (q (q (q (w 0x30c41884a3138e 0x46202dc0031056 0x23a4313839d0532 0x1fb408f81470bda) (w 0xcc440b809d1052 0x8d411c8339066e 0x128c0df824d05b2 0x1fe4001882b002a)) (q (w 0x5fc414409d905a 0x19bc49e876f17fe 0xa434b869905e2 0x16c04e83ef16ea) (w 0x1bdc00a87f9105a 0x128c4e387e30422 0xc41580c31062 0x16e22088348053))) (q (q (w 0xa60e1851d0052 0x37c2148c8d0b8d 0x6fc03189b513b6 0xa401b8826813b) (w 0x32c4251805a8197 0xc41580cb1052 0x271c3f18831037e 0x30c663808b002a)) (q (w 0x68202dc029104e 0x271c3f1805b08ea 0x70c01488270b1e 0x1582014c0c70f96) (w 0x29442b1405b95fa 0x2d7c09c80068187 0x23b2063c2a506ce 0x11b446e40cb99d6)))) (q (q (q (w 0x1b209cc3671686 0x1d6a0a4c3e107c6 0x1da413240138026 0x1a3a009c2650026) (w 0x1634498415d8a3a 0x1974009878312ca 0x992009c66904ca 0x1fc099416d8dd2)) (q (w 0x5a433b407f8566 0x70c096876f0d5a 0x2cb4352865b0eae 0x197403f875b0006) (w 0x994136825b0c1e 0x1fe009816d0c8a 0x1d5c337876f0385 0xc3528d090c62))) (q (q (w 0x4c322826504da 0x4e03f864702da 0x4e00989ff0029 0x195c0fb82230eb5) (w 0x9ac32e8455169a 0x1a3c009826514f6 0x1fe0e1868e8027 0x14a45c040138026)) (q (w 0x5d600989a682db 0x19a401e815d07a9 0x5d400984230cba 0x4e24b89ff0cae) (w 0x83a01ec2030029 0x161c0a7415d86b2 0x5ee0018bd2829f 0x6ea0bfc00318f9))))))) (q (q (q (q (q (q (w 0xd5c03941858a42 0x65e0018b5c80e7 0x288a0b7c06702dd 0xefc01040898112) (w 0x1be087806e8043 0x492086c19d0219 0x244a541258752 0x36e28080da8333)) (q (w 0x520cec4a3079d 0x117c00a41a1840e 0x6ae22d8014834f 0x520d6c4610029) (w 0x5640ab401583f2 0x4f60ac813c82af 0x10a0dac15908c5 0x64409e404382b2))) (q (q (w 0x2eda0acc41d0842 0x59e0b38163030e 0x1cb432482230025 0x170c61680868027) (w 0x4c03f41918c26 0x30b410f82328027 0x170412980d9002e 0x2dc42e880f0c22)) (q (w 0x8045d68bf2802f 0x170c2e588f10cd6 0xe0c44983610d6a 0x22040c583cd160e) (w 0x70c00a81bf002e 0x7641e180b710ba 0x145c296899d0fb2 0x39c02980d6802f)))) (q (q (q (w 0x254432c863f01ee 0x17042ea86c50206 0x342c42d86550ca6 0xf0c42e880f13be) (w 0x1d64176800310aa 0x76405b823b02be 0x5a4363895080a7 0x4b434388bf0cb2)) (q (w 0x884033884d0812 0x14b40e180150b3e 0x57c28e80531046 0x21a411d87590fb2) (w 0x217440787f1002e 0x21540ec801d016e 0x2194099845d0006 0x4cc3f540179046))) (q (q (w 0x1f8c4b287e080a7 0x1fe00881330fe2 0x1fa206bc4ad1155 0x39e00186fd040a) (w 0x3de362868105a9 0x78a07ec47701f9 0x1f32081c08f03aa 0xe94003415f952e)) (q (w 0x1a9c4fa840d03b6 0x9ec43785cd0722 0x2a5c294876d0506 0x3c4345418b86ce) (w 0x6d40d040f19632 0x1f320dbc0030a5a 0xc543e641bb802a 0x7560e187cc838b))))) (q (q (q (q (w 0x29920edc44103b1 0xd9c0aa41dd8446 0x2b945418acc82ab 0x31dc52241e1913a) (w 0x27d40f2828d0772 0x143c0ac41e38a36 0x36507800c83f3 0x8065d98043034d)) (q (w 0x146c0648b2f168d 0x80e2c686b306ce 0x23441cb80a70025 0x81e1b38ae0814f) (w 0x106020804513e9 0xdca022cd171071 0x83e22c828103f2 0x4c3b38089000d))) (q (q (w 0xd9c0af8b5f11a2 0x1e001840d0eda 0x92a0afc3c11a29 0xc409e4117822e) (w 0xf742918b7c8063 0x31cc36a413d8a42 0x1b52119c40313d2 0x282c20083df07b2)) (q (w 0x2da4569838c8497 0x14842ba85770a16 0x64e0c9885c84b7 0xea41d6854911f9) (w 0x1b541f0811684cb 0x45e2bf8449098e 0x2132135c9ab0df1 0x31c5a04117822e)))) (q (q (q (w 0x42908b5f0292 0x1400580128003 0x6e41324005801e 0x9a005c21d0672) (w 0x204077400f8442 0xa3a013c107020a 0x5b44dc40818672 0x32c16d40c783a2)) (q (w 0x23a2065c3bd0666 0x1b92077c9f91a0e 0x6b445e40c5818a 0x4163e487db0a36) (w 0x9a083c1a10ddd 0x934363819b0baa 0x9e0b884af01de 0xf1419684ad16f1))) (q (q (w 0x1b1c540809881df 0x28aa04cc66b0d06 0x5c62c6816d834e 0x1f5a0cdc547175d) (w 0x543ed41b9802a 0x19ac08589f484cb 0xce44cc83f7051a 0x146c00a87c90217)) (q (w 0x2d8c0a0826d0772 0x5f40c080848507 0xc5c036877f039a 0x6b4152840d05a2) (w 0xa0c5af8b7f002a 0xe5c04580410372 0x12a44d388d1014e 0x140b8851b0006)))))) (q (q (q (q (q (w 0x1b542068088810b 0x81c5948b5f16fe 0xd9c0f981ff015a 0x234458881a10113) (w 0x214001851b06ce 0x2b600a8710810b 0x2140bec2231399 0x1c8405086fc810b)) (q (w 0x73661a81488303 0x1420f9c9590e0d 0xed419686411522 0xbc44a140518af2) (w 0x21a028c0510cb2 0x2c4043c61b0b96 0x254406186c7016a 0x3bc0288535073e))) (q (q (w 0xf24031823b042a 0x8542f58c2480a3 0x2c63b78677043e 0x22c65f82210301) (w 0xc25488d10772 0x21440e80050672 0x1f42061c00310a6 0xd9c0018023152e)) (q (w 0x606110872081df 0x3be001885301de 0x115407240c38186 0x12a44d38b111456) (w 0x11044b2858d06ce 0xfb442a80c3000a 0x1f62061c0030446 0x1c1404e8823152e)))) (q (q (q (w 0xd9c46882d70142 0x2a5c3ed41ff90ca 0x11040f9809d104a 0xd9c46882d70336) (w 0x27437241f381ea 0xa0e0df838b0e76 0xe2c1418a970e65 0x1d1a141c367037e)) (q (w 0xa3e42c880b00a2 0xa3c4108a970fad 0x2d8c16b82830e06 0x7cc07a836711a2) (w 0x7fe38581f383fe 0xe2c141c2210e11 0x11044178097037e 0x21452681f303fe))) (q (q (w 0x21a20f9c0c30446 0x23cc28a8b890ade 0x213a0ffc31b03a2 0x103414581ff022e) (w 0x115402180c90096 0x9b404580a102ea 0x2c441cb8b7b1456 0xd9c25489a711a2)) (q (w 0x133428d8003133e 0xc420e4117800a 0xc65008509169a 0x31e336889d018d) (w 0xc6c3b780c90096 0xee413681750fb2 0x12a44d38b11072e 0x326002851b06ce))))) (q (q (q (q (w 0x7fe05382030401 0x7fa147c203014d 0xfb406481ff92ca 0x293412781170ab2) (w 0x30c042822303e6 0x1443a440c996c6 0x213438280671046 0xa3a028c80f10ba)) (q (w 0x7fc028428f92ca 0x45c2ac80f507da 0x21411180c303e6 0x2eca028c0c9049e) (w 0x2d8c028408588aa 0x2344588808880a3 0x22628d800306ce 0x30e12781fb1235))) (q (q (w 0xc2028c0510112 0xc62c684550916 0x269c58888f30515 0x5e4018896506ce) (w 0x326002858d0a7a 0x5b208bc7751071 0x1d32064c58d0192 0x18740218153063a)) (q (w 0x7ce0018a2b036a 0x20fc0df84a30351 0x1a0d4c3b90b1e 0x2c4428d800916fe) (w 0x6a4421400786ce 0x110400381f30b1e 0x93c25488d105ae 0x2d8c0028003022e)))) (q (q (q (w 0xa5e0cc8836800f 0x146c0d58cf50375 0x304c0e281e28533 0x20ec41f84a3023e) (w 0xa640cc82971086 0x45c1b38b110882 0x190406480070006 0x3d402885470766)) (q (w 0x16641a08126800f 0x65a0e2c87d0193 0xff40ae831901b6 0x53e2c3814f07ba) (w 0x1e02880070211 0x65e50f88df13c9 0x7120a7c003029d 0xf740a783fd0a1a))) (q (q (w 0x1c044414f8b0e 0x246528034838b 0x163c070802d134e 0x714007870b006b) (w 0x7fa003c051000e 0x2ecc22a8965151a 0xd22007c5590112 0x227410e855f045a)) (q (w 0x14c403182bb0c5e 0x1bc43f4828d002a 0x1f943f087dd0fe2 0xc0fb874d152e) (w 0xe5c0ba89a704da 0x1461b38b110112 0x1bec36c833b0555 0x39c36d82aa81c3))))))))) (q (q (q (q (q (q (q (q (w 0x146c00180e10636 0xacc07240e18566 0x1f0c508813301cb 0xd9c4d38b1100a2) (w 0xee426685590a36 0x14254800f000e 0x14dc17a8188801f 0x2fac64082d916f2)) (q (w 0x2dfc3f087350672 0x1fa425183b9081e 0x156407240518fde 0x1f8454b87c281cb) (w 0xc3f2805101ca 0xd9c58889a70952 0x28c4f24051800a 0x2bc03f86ef0fa2))) (q (q (w 0x1b545468b290566 0x28ac651852f0836 0x16442ab855301f2 0xee4045805103ee) (w 0x269c4688089014e 0x1c1be83670952 0x151c007851b0006 0xf242714051800a)) (q (w 0x16e251805a8147 0x23045bf800b0fc1 0x19bc34d8a530fce 0x9b44f286bf0d86) (w 0x12a44d38a2b0772 0x1fbc3f4859f0a62 0x1c3f287dd0fe2 0x39600285590006)))) (q (q (q (w 0x1f5c3e480a30e65 0x56c3e740a396fe 0x28c3eb87d10fb2 0x12a41dc800303ee) (w 0x28e00288d10116 0x2dfc34d800b0de9 0x56c60686fb0d86 0x46c37e87050e06)) (q (w 0x14407280030146 0x1425483b9001e 0xaec146874c8017 0x24f440c80630f9a) (w 0x303441b86c116fe 0x20e40ec883f02b6 0x144001800b0df2 0x269c13684a90772))) (q (q (w 0x22400788d105ae 0x144072803d000a 0x160c3ed400b801e 0x1dbc0318a0c801f) (w 0x28e00a87c280a3 0x1f9c13d87e100a2 0x9b40458ca50daa 0x269c46883e107c6)) (q (w 0xc3f987e90952 0x74407040e5800a 0x71c276856d0a2a 0xa2c28380730fb6) (w 0x10345158b7b159e 0x1334508859b0266 0x1044d3826d0006 0x2c440ba81f70a36))))) (q (q (q (q (w 0x23440458089072e 0x10600283670952 0x734433810b1049 0xee428d8b7f050e) (w 0x22c4d3826d0952 0x6d2039c00511a2 0x16240a48a2b04f6 0x7dc02080730fb6)) (q (w 0x1400184a9134e 0x1c49f80e5007a 0x2e0038a650016 0x10619688b9172d) (w 0x171c2d1821d02cd 0xf5c1ed815280e7 0x39601e80a281c3 0x57406d410b800e))) (q (q (w 0x285206dc3fd16da 0xf6c36a80890222 0x1674001802d01b6 0x1b5417b89a6805b) (w 0x444395840513d2 0x36e005859d0112 0x46e07080050951 0x146c67a8003036a)) (q (w 0x5261f681d90012 0xee4070815b0fcd 0x1fa40a787f30952 0x27f20a9c0050006) (w 0x10942108475080e 0x11c4169828d004a 0xa341b84025850a 0x136c09884070d2a)))) (q (q (q (w 0x94195815d05f2 0x522098c459050a 0x42c06d87ef02a6 0x2552085c00b000e) (w 0x21bc025831b018e 0x2c4409f826d0116 0x146c1b389a711a2 0x1f9c204814f0fe6)) (q (w 0x1f0c00280030fd2 0xee406d808902da 0x32436a835307fa 0x42c4cd81a50b32) (w 0x13ba005c0070016 0x1e0058205000e 0x2e10e822d0be1 0x8742a5876503bd))) (q (q (w 0x1ac42d1866b045a 0xf142e185c70b96 0x18c29380df077a 0x4b403940c78a62) (w 0x2c11f887280e7 0x172c44e889b0ea6 0xf2416f866b0cbe 0x2a3c16f400b812a)) (q (w 0x19ac05a80868193 0x2d9a05ac2df0192 0x253436a40db87c6 0x1429e410b872a) (w 0x53e00284928293 0x7220a9c00505f9 0x1409d4167800a 0x4e600281388277)))))) (q (q (q (q (q (w 0xa9a002c00501e1 0x1dbc22540f18792 0x6cc0a2891482db 0x4340b24175853a) (w 0x2704065410d828a 0x149c06f832d0197 0x6260d5852c82cb 0x27d41468aff131d)) (q (w 0x135433180af127a 0x1c1b3833912c2 0x5040dc8a4d0a36 0xce428d82aa8283) (w 0x15f40aa41a586ce 0xaaa0d5c18502ab 0x1f5c0fb87ef02ca 0x216440580630a36))) (q (q (w 0x6ac526886706ce 0x2a420b2c1a50006 0x26ec13780ff041a 0x2934028852719ce) (w 0x4b42c8899f0fde 0x5940da884b0a5a 0x694429880b10b2 0x18c001851b0a8e)) (q (w 0x71612487ee82cb 0x69443281c78446 0x3c4372416582ca 0xc37e8adf0de2) (w 0x6ac38341a58e06 0x10aa0d2c003034a 0x31447d81e10462 0x128c04080f10d2a)))) (q (q (q (w 0x164438386f10086 0x1bec2968ac70812 0x1bf428d81a5036a 0x59438183390006) (w 0x7dc11186f08103 0x59404087050dde 0x1f22040c0070282 0x50604080c5802a)) (q (w 0x1cea0b2c03d0b3d 0x1f840d2c1bf0716 0xc40e87c903ee 0x72604081411042) (w 0x61456381550369 0xc0e48825039b 0x9420a0c1410102 0x1f820e4c8230446))) (q (q (w 0x5040e441df8446 0x6640dd40818102 0x16d20a0c0810532 0x228a0e4c03d002a) (w 0x128c23b84bf023a 0x1f9c3f987e9023b 0x5040e481d883c3 0x130439f41418102)) (q (w 0x6a40f941e3815e 0x6fc0f181e5040e 0x20fc42181510fca 0x54628d80031072) (w 0xdd423680e102a5 0x762070c36702a2 0x18c070815183ba 0x3860a080810236))))) (q (q (q (q (w 0x4744548a4d0c51 0x20fc4218837025a 0x54e03180031072 0x764123822303c1) (w 0x14b40a98cf50b3a 0x146c00380e1036a 0x38600181410102 0x7620a9c11b0df1)) (q (w 0x54c37d8199023a 0x1bf438186f90e0e 0xc040800701c2 0xee45e1813881c3) (w 0x1f2439d823b049a 0x146c23987e1037e 0x207441088250946 0x3860a080e10006))) (q (q (w 0x3840a880030399 0x1002040c0810282 0x96c0a1804304aa 0x20400183dd0b0e) (w 0x1cca040c14101c2 0xc3ed87d101e2 0x26ac45781fb0672 0xd4111801c81c3)) (q (w 0x1c04080e1115e 0x6da01ac081195a 0x61428d857d02aa 0x7ec48840e18006) (w 0x20401a88af01c2 0x28aa01ac0810176 0xfa040c1ad02ca 0xe2c2e980cf042a)))) (q (q (q (w 0x1ccc08f83c90476 0xdf40758b7f0f9e 0xc00a87d10946 0xacc00a81050f9a) (w 0xd40728081006a 0xfe0dc80350012 0x88c0d68ac71399 0xfe01a803f01ca)) (q (w 0x146c64c859d0085 0x2ee0018a708103 0x33e3f881f70fb1 0x19b2070c23d0f9d) (w 0xc6c3b784f7194e 0x1ccc1e489a704da 0x2a5c011808881e3 0xacc00884a301e2))) (q (q (w 0x29345bf80e106ce 0x9da078c7870176 0x14c411e812d08ee 0x1f0c01687cc820b) (w 0x7dc041402d83b2 0x20e2016c0f1005a 0x1f3a041c0030012 0x1f34040895f17ea)) (q (w 0x218c1ad80688103 0x1a622c82850262 0xa341dc8b391819 0x143c25183930722) (w 0x42c13e8159080e 0x7dc3f28069062a 0x128c2a3851b08b2 0x2ac2034c2b30022))))))) (q (q (q (q (q (q (w 0x1a400481050316 0x4404184a30102 0x210a034c5310566 0xb403480818012) (w 0xfc01a800701e2 0x1a61c58732805b 0xc3eb87d1037e 0x2a5c01187088107)) (q (w 0x6fc1c5822106ce 0x25a011c08301de 0xd41b38a97014e 0xd401f80830046) (w 0x2a5c0534023805a 0x1f6c110872906ce 0x8e01a802d0046 0x20e43fe819d0e7d))) (q (q (w 0x2dfc0018009052e 0xd401f802d0046 0xb601680230212 0xd40168009107d) (w 0xd401180810046 0x1446986d48047 0x412c83670536 0x95c54b80d4800b)) (q (w 0x140fb87f106ce 0x1615980110002 0x14016c24f0085 0x88406a87268103) (w 0x454b822310ca 0x8c002808106ce 0x1f6a002c035007e 0x5fc0df81fb00d2)))) (q (q (q (w 0x1f32011c8af0342 0xd400280230012 0x14656800503f6 0x88c00087d88047) (w 0x1401188af03f6 0x13340634001806a 0x163e2837d01d6 0x33c002800b0e65)) (q (w 0x1f1437787db151a 0x4cc072800703ee 0x3ac0008455099a 0x168c4b6400586fa) (w 0x9cc0c385c717be 0x1444dd80df19ce 0x28aa011c063025a 0x16000859b000a))) (q (q (w 0x166c11981110111 0x400281f70f9a 0x1c4c0498022800b 0x1cd201ac7eb0fba) (w 0x2e3f880c70016 0x1c3f3803503fe 0x1fac3ee8001099a 0x39400187e90fe6)) (q (w 0x143f086f107da 0x11545d9800a806b 0x42668007006a 0x3943f987eb0fba) (w 0x2e00287e10de2 0x74428a821304e1 0x9b409f831b0096 0xbc526808906e6))))) (q (q (q (q (w 0x10343f383670086 0x2c3f281271336 0x146c00180050fd2 0x1b52002c0e50002) (w 0x1f3a005c449098e 0xdf43e880eb0046 0x22c37787c50006 0x146c50881f711a2)) (q (w 0x4266813301ca 0x36c0f786e6806b 0x22c011403f8b0a 0x1f9c1b3804b86ea) (w 0x1f743f487eb186a 0x1401a87e10de2 0x16000800301ca 0x215201ac17102f9))) (q (q (w 0x32c06f40518446 0x1a619680630a4e 0x1a404780b50e91 0x3ac407886900d3) (w 0xaac111806306fa 0x11545d983670a36 0xd422a8bb30512 0x20622a8bb30212)) (q (w 0x20422a8bb31275 0x18c06482828103 0xa3c10380af19c6 0x146c00182010406) (w 0x1c0008035049e 0x1a2041c00507da 0x11ac11182ab101e 0x146c00380631222)))) (q (q (q (w 0xd4041828906ce 0x213a034c0050002 0x204c43088250096 0xc1b3806910ae) (w 0x1c00080350102 0x45c0c04035800a 0x4147871c8097 0x41008221005e)) (q (w 0xd40028109049e 0x1a60178108806b 0x93c00081ff0241 0x24ec1f68035000a) (w 0x1be2040c005006a 0x1401a808100d2 0x149c14440358002 0x20e43fe802280d3))) (q (q (w 0x22c03488371032 0x5ec09e83750772 0x10c005803f01d6 0x297c61a8185034e) (w 0x93c001837d06ce 0x401a8005000e 0x614005893a800f 0x1401a80070006)) (q (w 0x4cc05140058002 0x1e00084cd0566 0x2e17383970025 0x10c54b822f0e26) (w 0x133403f813306ce 0x400382b306fa 0x25943ec4007800a 0x1c9a01ac223002a)))))) (q (q (q (q (q (w 0xd9c54b82210016 0x4cc4b280430446 0x1c01a84cd0566 0x30a000c001000a) (w 0x4457836716c2 0xbd41788b508003 0x2f12002c5790cb2 0x1704478889d138a)) (q (w 0x224431f844f0b86 0xf040028093075e 0x3dc27a8c82800b 0xa541e880078232) (w 0xcdc55a86888017 0x21cc24c8240806b 0xf2c440889d079a 0x139c19a805a807f))) (q (q (w 0x16e29888e90482 0x1a6134833111cd 0x23a203fc7010bb1 0x6f410e81b1007e) (w 0x1745cf89bb0b82 0xfc04c83fa8103 0x58c2f085eb113a 0x20404a821d102a)) (q (w 0x4b402e88bf1112 0xfe298822d0782 0x33fa040c3c30c01 0x2c2468a88930902) (w 0x23c433788810ede 0x20e09685c30b82 0x196416d85db0a4d 0x21c32a40898666)))) (q (q (q (w 0x251c05980890906 0xa441e08c6b10f2 0x1dba043c0630042 0x19dc0af8bad14b2) (w 0x4b40b486550cd6 0xcec56e4097811e 0x32e43eb406180c2 0x28e00187d08133)) (q (w 0x1c843948b4f0e31 0x8bc38d40a78e4a 0x2ce11089d2815f 0x214c3a183390b61) (w 0x1d1a05ac0930006 0x2d45a7829100d6 0x2dc4c2406b8126 0xc05940c38e96))) (q (q (w 0x31e67688388167 0x32641f88191086 0x4057822f014d 0x2bc41940cb8006) (w 0x32c2c58864815f 0x32e00080af0006 0x8a443440db8ef2 0x32c06d80a70fe6)) (q (w 0x2be0018001015e 0xa45a780b503e1 0x1ac38140b58002 0x401483c1016a) (w 0xc0008029014e 0x1ac23980b280d7 0xc0008029014e 0x209459a80c280d7))))) (q (q (q (q (w 0x1ac383885710ce 0x32400080290006 0x2bc00180010052 0x209c00180c680d7) (w 0x1ac41f88191086 0x814059406b8002 0x29c03d80010422 0x1ee00082110006)) (q (w 0x26aa053c9d30fe5 0x1ae220806b00f6 0x1c743e682210055 0x1ee11788328057) (w 0x1ac14d40af8002 0xc11788548167 0xf40318242816b 0x30e19c82910126))) (q (q (w 0x30c110822f0fe1 0x219205ac0b5125e 0x1ac05780b5045e 0x95a057c0b303f6) (w 0x2bc39380b39626 0x8bc38c40af80d6 0xac03580af1046 0x4014807a80d7)) (q (w 0x2be1e087da80f7 0x2d606c80a50b81 0x155c29784750ca1 0x7a2061c14d0aa6) (w 0x1e432f8241033e 0x2d405b80c307e6 0x1d14034821b0456 0x24c3e287c30b22)))) (q (q (q (w 0xc3e884a30fa6 0x30e3ed87d90442 0x1bbc10282210f85 0x1ec05780c3018f) (w 0x8143f840af8fae 0x20439940c38e0a 0x1f0c296803d1916 0x32628b82b3115a)) (q (w 0x15f429680430359 0x32412785170fb2 0x1ac05780c701a2 0x13dc64840af80f6) (w 0x31e1f988b70cd6 0x102406383ab0009 0xf0403484a30126 0x16fc0d98c4e818f))) (q (q (w 0xcdc1d5814d0d36 0x2b945bc80790d86 0x16a453440c98946 0x5140f485c10cbe) (w 0x8ac06380c90482 0x2d403480b70436 0x1f743f487eb0782 0x540fb80930fe6)) (q (w 0x88415980030022 0x341428f89e48127 0x22743398cfd0742 0x10242ff860311f6) (w 0x8840498172818f 0x38404087348127 0x22b428e81f71932 0x2061108093002a)))))))) (q (q (q (q (q (q (w 0x2bc040822102e5 0x1ee117807b00d6 0x18a2040cb130e25 0x2abc2d680570256) (w 0xf0405a88910172 0x2c9401281f88127 0x25c38f84590502 0xb6419580930116)) (q (w 0x1c5415983c10946 0x5404081bf0e46 0x9600187210e22 0x15c452881519b1) (w 0x6fc314821f042a 0x22fc650812d0812 0x15f464c871f025a 0x1c9c00a80250e52))) (q (q (w 0xc39087230e2a 0x1c94388851d0102 0x2be33381fc804b 0x9604082230049) (w 0x1b8c040c1fb0e21 0x438d806b004a 0x271a012c02b00f6 0x43f1802b8002)) (q (w 0xf601e87c280d7 0x10c03dc0370aa9 0xfb40ec80d1007a 0x6d201ec22f004a) (w 0x14b400a80c999c2 0xfb400181d91152 0xf411780cb8a3a 0x84437b403d804a)))) (q (q (q (w 0xf410286ee81b3 0x88401e81730f86 0x36e0018caa807b 0x128c23a81c11961) (w 0x1f4464585570da2 0xc02187db0226 0x1afc4f240eb8b1e 0x3843f487f3192e)) (q (w 0x154c29780eb03ee 0xff407183b91176 0x6b4651815d080a 0x331c080808b08b2) (w 0x163c15980030022 0x38e01283ed03b2 0x38a075c1ad0201 0x14b201ec03d0442))) (q (q (w 0xacc64587cf02de 0xf6117803c81c7 0x10c28e80c919e9 0x326001858f01a2) (w 0x4b439484751999 0x326438f88bb0aae 0x1b8c02180c90a3a 0x163c05681bf0102)) (q (w 0xc39083ed03b2 0x943928b130e26 0x9601e80b3007a 0x1b5201ec0291065) (w 0x1d0a032ca0f00ca 0x2b619c8081822a 0xc41c881d01ce 0x2ce0728001007a))))) (q (q (q (q (w 0x1f243e68b4f001d 0x2e743a4400f83ee 0x3c0ec80c99046 0x2cc0728001007a) (w 0x2d3c2c189be801f 0x3c13586f50186 0x401e82050166 0x1fc422080a6801f)) (q (w 0xf4001800f0fca 0x52c368400f8002 0x1b540c680770f9a 0xb245a2808b1776) (w 0x404107847501f2 0x7dc2ab867d0ef6 0x942c88ca31632 0x2b7c072800f019e))) (q (q (w 0x1a245774077840a 0x19b434a876f0036 0xcc3ee82b30b82 0x75a053c12d0812) (w 0x279400284f7006a 0x23ec44e8a451a0a 0x2c0638103014e 0x1fac3ee84a30782)) (q (w 0x1fca002c12d0812 0x1f9401e80050882 0x35400080030fd2 0x3c58c820f0fce) (w 0x1dc01287f101ca 0x160e28077197a 0x244c58389d50b59 0x197c30d85cb1102)))) (q (q (q (w 0xf0463583f70cd6 0x543e8400f8672 0x2d3c06240358006 0x1f6a03bc0350376) (w 0x401e80770882 0x1f401a4077802a 0x7644118001007a 0x401e89b700ee)) (q (w 0x284c14f407780ee 0x1f4c4e580f5016a 0x2b1c00a87c504ca 0xd1c36a407d835a) (w 0xf403e87cc814f 0x543ec80150002 0xd6012803500ee 0xd403bc015020d))) (q (q (w 0x3c2208856806b 0x3e0018851100a 0x16b404a80570c51 0x110442b83c1155e) (w 0xcc422812d117e 0x207458c80d5041e 0xc4028851001e 0x1f61488bd6801f)) (q (w 0x287c52c821f02d9 0xcdc11c8235185a 0x17043368695011e 0x29405a82d9049a) (w 0x1f40df84a30782 0x2964408018811f 0x9b413a82e900c9 0x1b842d780b10c4a)))))) (q (q (q (w 0x22fc39c805d00ae 0x204c430884f025a 0x1104019807d037e 0x303c58c80d5041e) (w 0x176007807d011e 0x16944ec86c71a09 0x2e404980d30bb6 0x6fc1e084a305b2)) (q (w 0x98432980f680cb 0xf04660806504be 0x1742208c53037e 0x401e8025001e) (w 0x63a007c005006a 0x19bc44086970032 0x6c2d780b10cda 0x4b445f873900ae))) (q (w 0xcc107884d0812 0x203c0df80d51632 0x317c03e882310ba 0xf4012800310aa) (w 0x1b8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,231),(2,1080987064193253429),(3,38387564200851427920896070),(4,15101255881),(5,4685981958111746515023),(6,1085495067035598983),(7,626470203692279150354029256729),(8,131948912115776),(9,9798992004),(10,1499176),(11,76166901932702909828685849),(12,1540284404982276118),(13,41875549952573011873511204603549655062),(14,16913277052),(15,426024),(16,436896997912944648),(17,2150190464163240320445901328031764),(18,16107405365),(19,1728750012462785400515650242660890895220494952491670298652),(20,16980295766),(21,12952715317),(22,819738699427651625),(23,139104395993303),(24,9335137994712853946409),(26,8855446029874420424744),(27,16980418785),(28,15369724105),(30,14362312790),(31,95044101629425987673090377936272742363274458286989329),(32,38387896242242555669504073),(33,864791194214244393),(34,72544035688027798838632521),(35,15975700070798308220953),(36,4686035998008135917599),(37,9335088385292864331829),(40,1135033556780195893),(41,61579832393792),(42,140204712984791),(44,10330505473188882989061),(45,95044101707482679588515609991407710229822929621057566),(47,3800452665380647936007),(48,31133418946813199529615377),(51,16175112393),(52,4169428084752600719439),(53,5771886645),(54,131956026753228),(55,9445881515600766017681),(56,10537312308),(57,46691668930476235555224748054582263816),(58,4686022487209253806111),(59,327704),(60,4685968444013859799102),(61,139103322046657),(63,1724948482378883094),(64,569483249258735306950150791193),(65,3133424858692872222477284965758115050862854162),(66,139104396026071),(67,11602052036813190164409318060932028972446676910105),(68,92797499480925784956904158197163502211151017717997574),(70,423386195674996755),(75,95042366062777816504468863721067178478629280505077781),(76,8855468579759334482017),(77,117659958190103),(78,279805582297348167637781389332),(79,10000425012),(81,1491046),(82,1860039978525581334),(83,981899631423725713),(84,980480551374888635134881865794),(85,10000310324),(86,569486573989251727762041151513),(87,583971067151763882304153038522985480527897),(93,835648),(94,1657456611449118793),(95,1139543212178546888),(96,8412152194057900466201),(100,623982230666068844381634633753),(101,8855450575260187852864),(102,117659959230615),(107,13208440770560342483014),(108,14362001432),(109,835608),(112,15301640256),(113,1153060056562319460),(114,524328),(116,109958679560256),(117,140754468544552),(121,115154353777909426801123369),(125,38388006967749042118574128),(126,15385147569556372758569),(127,122408425186410819356295234),(128,17181941992),(132,138544908083253),(134,945894399795930544750801002504),(138,29319661219451688064376857),(139,1139537160098857056),(141,15369773271),(145,4685968444013859799131),(146,563009333559517271),(148,563003285842878534),(151,968373983831924788),(153,12952928328),(154,1585320401457242185),(155,1157557607599710261),(157,72544109497566629081940020),(164,140754468872366),(166,2150175606465101724096830399414301),(167,9408979020804385415351),(169,1031442522369163288),(171,1035927981531652137),(173,38388006967746293205286953),(174,123709689569481),(176,37783101264014817846616089),(179,132503634845841),(180,589390163151688957842891360368228628111378),(181,14429691956),(186,4169428075403597389832),(187,38085074311363110877102110),(192,1035913683047817269),(193,1724948480633724969),(196,140753999011880),(200,69122431909304874053482025743905136658),(201,138551350878261),(203,38387896287284599861264432),(205,139104328073328),(210,495214403278352959187070754857),(211,16175145000),(213,9408979014756802945224),(218,8855486620552901754921),(220,16107044904),(225,1499188),(227,131949784858677),(228,8389042216),(229,139104395731117),(231,14094147636),(233,1204276),(234,15033172020),(236,16912449632),(237,17113776224),(238,123153691705397),(239,900825486979563573),(243,140754468184116),(245,1842040974185340974),(246,123622995624126565484666905),(250,1139542662422175796),(254,479164098140114835557433659434000871399449),(260,1148549861475950740),(263,1031434824445239337),(283,53171655395067583412431608611286155295),(290,1711436586065436741),(293,1153061707440529568),(294,4685968442362645954608),(296,13422362688),(304,1540300898059345987),(307,963840145017544767),(309,15033171992),(316,99143871148959455724503044),(319,34156213124710336557293585),(324,1135017062092513333),(329,140204713058533),(336,1585335794821480539),(342,609131486839352852615627350041),(344,70126184003803232857030790),(364,4169459609949992255536),(365,15053020595190753755202),(375,1153045214564720797),(377,140754468872393),(380,76171182117838041390915780),(386,171523084387472046681721807486919905558536),(388,279800745708612464091370496008),(393,4685981958111276752969),(400,29319919473868719998050326),(407,4685981949314176983048),(420,2576175538225075449395465035399212),(452,1253406),(453,38387564200849226951163935),(464,13208377720165357707305),(465,124826092304153396034289690),(490,139104731668681),(520,140754468184217),(538,262463238002839705312934666246),(544,2089213),(551,983009019209995691254937231378),(569,13423353928),(577,12618144960200965808201),(579,17614360195767043623807584966459695122),(584,140754468388990),(588,1720444885033271343),(617,1819512527936405533),(631,12886155328),(633,1148549861475950752),(636,1382790498151249048521751127997607798269591556),(680,1153060609002873019),(682,1139536065151434945),(685,3948067158065498464297),(693,123709957873821),(721,3481897),(723,1787965337157812228),(731,38387564223370526038982704),(733,1585336894333083677),(740,3514649),(741,3547417),(743,3318043),(744,3350811),(757,3547433),(760,1783483730447679532),(761,484582695801235959953653036336204828999716),(763,1842030525603495980),(781,3547457),(784,3252549),(790,2576175536713622981926657091706926),(795,3514697),(797,14942340130748496445506),(799,14610298737421724516418),(819,3514721),(823,3416421),(830,17181941956),(831,108505778346419773397311553),(835,4685936919365754150934),(838,34155733401252737667211269),(840,16912687228),(845,3481969),(852,139098422493208),(874,14631420108),(907,32644723813277031559536645),(938,1153045213155139729),(944,17181941971),(952,17046683700),(958,1002816059322052934992117514246),(1014,33249260523574189116170278),(1069,436896997912944662),(1083,3468379737509561810964),(1084,3468379737509561810952),(1088,3383639),(1089,2810185),(1092,4612235513113774637133),(1098,1144052852273455157),(1101,1261048030589820950),(1102,3383679),(1111,1253440),(1112,1010196854899879905402200621122),(1113,17181958397),(1114,3579091739247999860758),(1115,4686022494356415168604),(1117,17114833121),(1119,391842307055493139),(1123,140754468765896),(1131,13758963860),(1136,8486011239493997764656),(1137,16980517093),(1140,262470492037476332793191841836),(1149,3383655),(1154,38388006967746290789105712),(1166,2951807853050911178760),(1168,426008),(1169,1253428),(1170,107599010140683813456879657),(1178,17046683672),(1181,1134990673343586328),(1183,10201071640),(1186,3579082725450735730696),(1194,13134536697924198768681),(1199,1080989267109322861),(1207,450644330033342736941573283865),(1213,279803768023161519357078847496),(1221,99136086609449551411879961),(1222,4169401060404648001544),(1226,1794196),(1227,140203907653857),(1236,3481929),(1239,1008859098927800343),(1243,1134975281656963095),(1246,100064081731671),(1249,34156213174254881670037540),(1252,14362001472),(1253,100061396803607),(1260,123314603042287727034376258),(1265,15237506057473788264470),(1276,314470321470415540720478142508),(1281,34156213174254881468710950),(1282,4685981949314176983088),(1283,140753999110373),(1287,1794244),(1296,1080943079768596521),(1302,100066028134465),(1303,138550680191041),(1310,4686035998008270356542),(1318,1761301),(1325,2150158273491347520844867620093956),(1333,210015244607582),(1349,17114833137),(1356,14130701413051953504329),(1360,74357129229057802105979026),(1379,17114833128),(1390,31133418946813199999639560),(1399,84627611602420354080899078),(1410,314470925933311839435676106760),(1411,1540282755445891091),(1413,563003285842878486),(1420,13490167941),(1423,1878056574447427625),(1426,125908175888532),(1430,17114734793),(1433,5192923290350586916079080717844497),(1442,1080994217999245484),(1451,140752588628049),(1469,140753999110345),(1471,15369691337),(1486,31133418915280303409061913),(1494,193520556818509),(1496,17114661057),(1503,16576921702),(1511,10920927384338698674184),(1514,279807395833728110513388732462),(1521,119688342114800850189107244),(1522,4685864846374794895368),(1524,38388006954235494054682697),(1533,255046176679795866753950859272),(1536,1013431975439212689),(1540,15089828501747556081668),(1542,14093884498193834369118),(1545,14905541226988472623148),(1551,10920688686960572833809),(1572,8301899612812734611484),(1579,16980590817),(1587,1080925489058750487),(1589,423386198627786759),(1594,115457101755155196991250463),(1605,128105319268424),(1610,1581108),(1611,126039962567257065372590100),(1615,12885426228),(1617,17181941979),(1623,16107044888),(1629,1581080),(1630,12885426200),(1632,572019282264440880),(1634,524312),(1635,16980385940),(1652,1585320400316342301),(1655,1603411766384828452),(1657,13209454080476500992079),(1658,139104731594977),(1660,9335160514362137641032),(1666,14093884491596093415511),(1668,99135717629532080812924953),(1669,124826276812123779788972063),(1676,10920981420936351916049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743075 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6a019cb19041d 0x401e800f136e 0x9e2007c005006a 0x18fc02c8bcf0c42) (w 0xcd42e085e10c5e 0x281458289e30796 0x18c14884a30626 0x6c22088428037)) (q (w 0xc41c883b0ffa 0x2f5403f8d048037 0x2c3f689c3028a 0x20dc251812d042a) (w 0x20640ed80331086 0xf43fe81bf0036 0x76400080031072 0xf4012800f135e))) (q (q (w 0x2e00280350002 0x6fc1c583890dc9 0x1401a80db04d6 0x110449a400f8016) (w 0x1c12007c00b001e 0x2c007801b8d22 0x17ca007c1b90017 0x19dc10f8019175a)) (q (w 0x1a1c0b486550cd6 0x212c204812d117e 0x21c1e088210066 0x214c42c880b01ea) (w 0x94432819b0006 0x20fc0028001007a 0x2c633800f0016 0x2c6578001007a)))) (q (q (q (w 0x32c03d87c2800b 0x444369400b803a 0x5742f184051a32 0x384651812d192e) (w 0x39400587550066 0x331c045858f004a 0x231a005c005003a 0x3e2c780eb006e)) (q (w 0x65c4278b330dc1 0x155c29784750882 0x5741fe83b918ae 0xdc0da8ca30eaa) (w 0x6fc021851d19ea 0xfb408b800b049e 0x22c068858f0006 0x1400e800f198e))) (q (q (w 0x288460f400b804a 0x325c3aa85e30dba 0xdc42581b5025a 0x14740fb8cf50fde) (w 0x22c007800b0fae 0x163c0128003198e 0x1aa2005c005003a 0x325c35f86e518ea)) (q (w 0x1c0c37880370df6 0x3c65d808b0142 0xc1f68117198e 0x14005801d0b1e) (w 0x160128001007a 0x12005c0b70e85 0x88c3f1400f8392 0x6600080050056))))) (q (q (q (q (w 0xae00180ad1039 0x199405e873703f9 0x18dc4d485cb0d3e 0xce408a898b0c72) (w 0x77c23980358522 0x64002802b006a 0x19840fe402b801e 0x88c05d40358b86)) (q (w 0x322c5d887da80af 0x2ba02cc1f70566 0x16439a405d8b92 0xf041e1803501fa) (w 0x1ee0fb87dc80cb 0x196032807d8f8a 0x303402c80330fcd 0xd402e80fd0d8a))) (q (q (w 0xac03e806500ae 0x94002800f0032 0x1fac0fb87d28033 0x77400282230032) (w 0xccc4a24019800a 0x2e743a3402b875a 0x15e0018853006b 0xc42980351041)) (q (w 0xb6a02cc0011062 0x198433d81ed19e6 0x88c008405d8b86 0x6441f80590566) (w 0x22bc49f8005001e 0x4411180048023 0x5d410e805a8023 0x1fac1ff832b045a)))) (q (q (q (w 0xf4c2b58c490fba 0xc4c19783b90796 0x6605d806301ea 0x7dc1dc89cb10f1) (w 0x1b4a02cc59d05de 0x161c03787350612 0xa4400c80590fe6 0x272412880bb00c6)) (q (w 0x4400280250002 0x660028223001e 0x1400c82231989 0xee40ad87da8033) (w 0xbbc0fb824b01c6 0x1662a381110b3a 0x13cc1dc815b0fe5 0x3464369810f1802))) (q (q (w 0x4b449286770bd6 0x1405d80590fce 0x4400c800f0066 0x33140028223004a) (w 0x21e2007c0050446 0x4605b891d16ae 0x1600781c70009 0x1aa007c3c50081)) (q (w 0x66000803d0446 0xf04000809b10ed 0x1f3400187d10522 0x5240ca84350032) (w 0x1f4c3e2800518d6 0x643e683c101ca 0x9417987c8804b 0x88c3ec8491000a)))))) (q (q (q (q (q (w 0x69c080402581ca 0x941f68109000a 0x1409b801501ca 0xc2012c01501ca) (w 0x2e7439940318396 0x6401280a30067 0x16609987c28083 0x1f0c3e680310aa9)) (q (w 0xc61598025000a 0xa4403189bd10f1 0x6401280010136 0x4cc021405b8146) (w 0x14266805b00cb 0xc1202dc02501a2 0x265c3e7806b8136 0x1f6c3e687c5099a))) (q (q (w 0x10401887d90146 0x16c00c80050002 0x344016802500c6 0x142668065004a) (w 0x1fa2016c0d1004a 0xc6001802d03ee 0xc842e080a50111 0x31ac110885b1136)) (q (w 0xc41e085470016 0x64012880510a2 0xc400180510006 0x10602580508017) (w 0x2e00180310016 0x20743f483d500a1 0x1334001800b0266 0x2e016851d000a)))) (q (q (q (w 0x12025c1f70059 0x2f9439a405b91c6 0x64025829100c6 0x21a032c00b004a) (w 0x220c684406f8442 0x29aa03ec25d04c2 0x1fe23384691532 0x1f403f822300dd)) (q (w 0x1474503406f8782 0x1d04002858d005a 0x2c031829117ca 0x2a203ec019004a) (w 0x169c684848301ae 0x25431c86550d06 0x8c45f8169028e 0x18c03e812d17f6))) (q (q (w 0x2c00c8291004a 0x194037810900ca 0x1f600c80250016 0x115433789551001) (w 0x34242cc852d0c62 0x1412e82630ffa 0xb428e80250032 0x211c2cc8a0680ff)) (q (w 0x1fc03e883b0ab6 0x14148806500de 0x64016851d004a 0x20c06e40658016) (w 0x172037c12d117e 0x19d433786670542 0x2bbc01f807280bb 0x13c03780b9016e))))) (q (q (q (q (w 0x105c136800d0562 0xc000888900ba 0x4b422e87dd00a6 0x19c3f38409004a) (w 0xf543f885310016 0x2dec2cc87e50782 0x4cc016851d0fc2 0x6400284cd00ca)) (q (w 0xf5402d881a801b 0xfe016851d000a 0x25c45f8c970321 0x142c6803f025a) (w 0x341e080650016 0x1d22005c019004a 0x1334111800b002e 0x3400c8065000a))) (q (q (w 0x193458f88008017 0x5e3fa826100ce 0x2c40f83d50325 0xb428e8025002e) (w 0x133403281330032 0x1154463400b800a 0x142c683d519f2 0x2c032802d0a3a)) (q (w 0x764111800c802f 0x1cd2005c00b002e 0xc45ce802d03ee 0xb2006c019004a) (w 0x265c3f3401780f6 0xc60fb87f30fca 0x76439a80b70609 0x1f942c2852d029e)))) (q (q (q (w 0x2ec018804b0fe6 0x13340318017001a 0x14740128019000a 0x2dea006c00b005a) (w 0x4cc3f087f30b0a 0x147400284cd001a 0x142006c00b005a 0x1400188571516)) (q (w 0x225200bc00d0016 0x34005884f00b6 0xfe02d87488063 0x1401f8a8b1099) (w 0x3400b8223173a 0xc60188019004a 0x156c01188bf090d 0x18c018812d17f6))) (q (q (w 0x5c1488025001a 0x5c5ce87370032 0x10200bc0250032 0x8e00b800d0006) (w 0xc60068a8b0211 0x210c2cc80110e95 0x4401880048023 0x5c031800b000a)) (q (w 0x640118291004a 0x20941ea88948023 0xb428e800b0022 0xa22005c00d000a) (w 0x14740088b7b1516 0x2c2c2800d005a 0x3603b800b800a 0x1d82008c00b1989))))))) (q (q (q (q (q (q (w 0x28442a83750b1a 0xc37e81810446 0x33ba00bc00b000a 0x19b437d8557025a) (w 0x24ec685858d00b6 0x2c06c80050dca 0x1c42000c0170002 0x16340fd82210822)) (q (w 0x2c00d4017800a 0x3400080170446 0x600589350022 0x6600584411275) (w 0x7ec11188b30fb1 0x400285850032 0x147402140018022 0x2c37a870507aa))) (q (q (w 0x4600284cd0266 0x34008801709dd 0x1400084cd0266 0x3400080110d22) (w 0x13340998cbc801b 0x4002800d0446 0x4d431d40018016 0x1667485bb01fe)) (q (w 0x2e5ea89d909b9 0x29a006c0091041 0xeb4458401186a2 0xe8c58380ec802f) (w 0x22041dd83630a66 0x1600284d28033 0x70a011c0011245 0x400f40258002)))) (q (q (q (w 0x40e187d8803f 0x2dfc00181aa805b 0x1bf41c586e48063 0x1c1c0a981bf0006) (w 0x1bc404287030062 0xfe00f802d0046 0x168c335810d0009 0x171c2e588fb113a)) (q (w 0x69440e40058b82 0xc41287e11042 0x106042803116fe 0x1fbc0028a4d01bd) (w 0x1c94433885910a6 0x10403182ad1016 0xc41b381cf0a36 0xc60008003010a))) (q (q (w 0xfc018811b03a9 0x3254000801f005a 0xec27c40318002 0x263448e83bb0122) (w 0xa4456e809d12f6 0xee03180210672 0x13c201fc0011241 0x2b74368832b02ce)) (q (w 0xf043e8806300c2 0x70c3e485510f9a 0x122c033858d08aa 0x10600080370006) (w 0xcac008827f0da1 0x1f5c140813b141e 0x70c00087c90132 0x322a008c0010782))))) (q (q (q (q (w 0x420780110386 0x46000803703aa 0xd61e083130069 0xc01a80ad10a5) (w 0x1040088045006b 0xf401f8003003e 0x4601680370062 0x10600082930ee1)) (q (w 0x11640e18ac70fb5 0x70c3e440438002 0x1f5a021c0010086 0x10400f81c312de) (w 0xfc00880430522 0x4018803d005a 0x4016803703aa 0xce40408188808b))) (q (q (w 0x2efc41c88530afa 0x104021804510ae 0xb401b803f0022 0x460188003007a) (w 0x20c2018c1eb002d 0x9c0f5400d801a 0xea400b82190ba2 0xf2411d8075075a)) (q (w 0x4bc00840278a62 0x1f0a01bc7cb0002 0x401b8041992a 0x10e00081ce806f) (w 0x116409d803902b9 0xb6a01cc0010502 0x4a401584af03d6 0xa440318be9001e)))) (q (q (q (w 0x2f94399400f8a62 0xae3e8829100c6 0xcc3e640458006 0x1f2402287db132e) (w 0x1f4400f803700ce 0x2c92019c03f0006 0x8a4287871100e2 0x322c140813b05f2)) (q (w 0x442a3840f0f92 0x5a022c0010066 0x2514346891d1812 0xa4404e83390042) (w 0x114010c1bf00c6 0x7c01b87c50022 0xfc00187d10fa6 0x18e2022c0330fae))) (q (q (w 0xdec1368d09008e 0x1f24114871100e2 0xcc02287cd0072 0x4400f87d1007e) (w 0x10400080370006 0x99c48240118002 0xce001882b106a 0x4600081c30021)) (q (w 0x1c201bc0011929 0x404f40398002 0x11600080aa8083 0x302023c00103a5) (w 0x40f3404b8002 0x1460008c9e809f 0x7d2029c00102d5 0xec401340018002)))))) (q (q (q (q (q (w 0x186c11b40278092 0x22d41c183ad0caa 0x4a024c0b71616 0xfa009c041008a) (w 0x10600f80110096 0x104022c0250f99 0x16e01287d68083 0x17603c821717c5)) (q (w 0x27e42f881af0499 0xf041d783ab042e 0x17611283c100ba 0xd241f980190cbd) (w 0x126200cc3c113f2 0x163417940618306 0x19602d80250fb2 0x19e00180c910a9))) (q (q (w 0x1df42278c1300b9 0x31ac0468225000a 0x1f4c3e8871100c6 0x941e087c50f92) (w 0x16001858d009e 0x19c00280351041 0x7c020803f00ca 0xc451e400580a2)) (q (w 0x5c00c88b68063 0x8d460985f70b9e 0x1b5418080270062 0x235c4ca8889044e) (w 0x1f4c3e880f50072 0x14c43e28a2d0f9e 0x9400883c100c2 0x1f4200bc0410006)))) (q (q (q (w 0x1f143e487d3001e 0xfc00b8025001f 0x14001801f0082 0x1f42002c03700a2) (w 0x943e74019804a 0x48c47440278022 0xc61e08225029a 0x8d401880250e21)) (q (w 0xb6412683370472 0x41e081bf1982 0x97c0288011099a 0x128c0348027000e) (w 0x7c00180190782 0x1e0028041005a 0x6fc3e8895f01f5 0xf0465e801f004a))) (q (q (w 0x660088003099a 0xc3e18017001d 0x140038019003e 0x11401b80250082) (w 0x1e00481b4800b 0x261b380471541 0x762006c2b30019 0xa400283ed005e)) (q (w 0x3e00283ed03b2 0x943e18053145d 0x1f2c0078547006e 0x14c418400f804a) (w 0x340da4017801e 0xc418851b19ea 0x8a400e400d8022 0x7c00b8725001a))))) (q (q (q (q (w 0x3c00280370fde 0x3e01186ee801b 0x14140218553145d 0x142cc8b7b0a02) (w 0x6600880be802f 0x3400b802b0f91 0x5e007801f0006 0x8e00b82b300b1)) (q (w 0x34011802b01d1 0x5c007801f0006 0x1f3a006c05b004a 0x1c67a40178022) (w 0x34266801d003e 0x44002851b0006 0x8ec48287d0800f 0x7c399800d037e))) (q (q (w 0x1e01280070006 0x1c3e54023807a 0xcc0114015802a 0x15640038015037e) (w 0xdc3e14007801a 0x1e0128007002b 0xc940ab80cd0099 0x1b416182c902f2)) (q (w 0x9ec0808b4507fa 0x231c2ab867d02ba 0x331c2c780131946 0xdf400684cd0006) (w 0x7c0088005000e 0x18b2007c00f01a2 0x56c07983a1048a 0x128c204867f0b6e)))) (q (q (q (w 0x1f1400187d30fa2 0x76400b84770a62 0x340df83ed001e 0x54002801f000e) (w 0x14840044005804a 0x1449a400787ba 0x3601287da8013 0x143ed400f800a)) (q (w 0x1f5c596800e8027 0x5601287c9004a 0x1f643e783050fa1 0x18c02589cb0006) (w 0x4400287c5002a 0x3c54587cd003e 0x12a00bc025007e 0x5c41f8caf00ae))) (q (q (w 0x5e008801f002a 0x8e06880070f95 0x6400e806b0fa1 0x1c01187cf0006) (w 0x1f1403180d10566 0x540088005003e 0x9400b800f007e 0x161c0da852c800f)) (q (w 0x7c00880030a2e 0x5c00388670033 0x1e00280150566 0x3e00784410059) (w 0x584024805f14b5 0x7c02581bf0786 0x7ac00540158022 0x23ec34d83a10432)))))))) (q (q (q (q (w 0x10240df86110c2e 0x67c501400b803e 0x82c11381770346 0xc0400a800b04a6) (w 0x235c20486d50e2e 0x1c443e88039132a 0x257c11481250006 0x133402587d30f9e)) (q (w 0x1c007803f037e 0x4400f80050f8a 0x943e480250f9a 0x7445d87da8017) (w 0x64412400f800a 0x2c012800e802b 0x82401c8a2c801f 0x3c00584cd0026))) (q (q (w 0x2c00a8025000e 0x2e0028007099a 0xc0da8ac70011 0xacc00384cd0036) (w 0x2600f80110016 0x12c41380551081 0x1c42007c01f0022 0x43e687d10076)) (q (w 0x4c00787d911c2 0x1f140048003036a 0xacc00381bf099a 0x94008801f0016) (w 0x238401087d08003 0x7c3e281bf0096 0x9400187cd0022 0x2c0038001007e)))) (w 0x1400c800c8003 0x133400582b30002 0xdc01287c3000e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743075 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u124 (R u92 Z1436 92) 124),(R (R Z2484 u108 108) u110 110),Z3564⟩,⟨(R u1 Z417 1),(R u106 Z1752 106),Z2770,Z3791⟩,⟨(R (R Z723 u94 94) u110 110),Z1958,(R u121 Z2935 121),Z3935⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3293,Z4013⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4110,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1512 30),(R Z2591 u122 122),Z3635⟩,⟨(R u106 Z498 106),Z1798,Z2806,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1997 101),(R u121 Z3037 121),Z3954⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3317,Z4030⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1574 u27 27),Z2645,Z3666⟩,⟨(R Z538 u27 27),Z1845,Z2849,Z3883⟩,⟨Z933,Z2033,(R u121 Z3144 121),(R Z3973 u79 79)⟩,⟨Z1201,Z2388,Z3432,Z4049⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,(R u37 (R u1 Z1677 1) 37),(R u124 Z2693 124),Z3759⟩,⟨(R u92 Z597 92),(R u101 Z1891 101),Z2887,Z3917⟩,⟨(R (R Z1011 u28 28) u52 52),Z2064,(R (R Z3233 u59 59) u64 64),Z3992⟩,⟨(R u30 Z1305 30),Z2420,Z3508,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1441 92),(R u57 Z2490 57),Z3608⟩,⟨(R u65 Z441 65),(R u106 Z1758 106),Z2778,Z3817⟩,⟨Z814,(R u37 Z1969 37),(R u121 Z2939 121),(R Z3940 u79 79)⟩,⟨(R u21 Z1080 21),Z2207,(R u124 Z3297 124),Z4017⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1516 30),Z2613,Z3645⟩,⟨(R u106 Z504 106),Z1808,Z2814,Z3861⟩,⟨Z896,Z2009,(R u121 Z3041 121),Z3960⟩,⟨(R u85 Z1168 85),Z2332,Z3322,Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1588,Z2676,Z3694⟩,⟨Z558,Z1860,Z2855,Z3895⟩,⟨(R Z957 u27 27),Z2045,(R u30 Z3178 30),(R Z3979 u79 79)⟩,⟨Z1218,Z2392,Z3437,(R Z4053 u27 27)⟩⟩,⟨⟨⟨Z180,Z4167,Z180,Z180⟩,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3763⟩,⟨Z621,Z1905,Z2907,Z3921⟩,⟨(R u92 Z1017 92),(R u121 (R u106 Z2096 106) 121),Z3242,Z3998⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z2432 u79 79),Z3514,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1458 21),Z2560,Z3614⟩,⟨Z470,Z1773,Z2793,Z3824⟩,⟨Z819,(R u37 Z1974 37),(R u121 Z2943 121),(R Z3945 u27 27)⟩,⟨(R u85 Z1109 85),(R Z2219 u108 108),(R u124 Z3303 124),Z4021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1553,Z2626,Z3653⟩,⟨Z513,Z1817,Z2829,Z3874⟩,⟨Z901,Z2019,(R u57 Z3106 57),(R Z3964 u79 79)⟩,⟨Z1188,Z2345,Z3328,Z4040⟩⟩,⟨⟨⟨Z149,Z4148,Z149,Z149⟩,(R u30 Z1608 30),(R u124 Z2681 124),Z3721⟩,⟨Z565,(R Z1869 u108 108),Z2863,(R Z3902 u27 27)⟩,⟨Z980,Z2050,(R (R Z3206 u94 94) u122 122),Z3983⟩,⟨Z1235,Z2399,Z3449,(R Z4058 u27 27)⟩⟩,⟨⟨Z287,Z1725,(R u101 (R u85 Z2745 85) 101),Z3778⟩,⟨Z651,(R u37 Z1910 37),Z2911,Z3925⟩,⟨(R u21 Z1044 21),(R u121 Z2109 121),Z3258,Z4002⟩,⟨(R u92 Z1375 92),(R (R Z2456 u44 44) u64 64),Z3521,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1504 30),(R (R Z2567 u52 52) u58 58),Z3618⟩,⟨(R Z484 u42 42),Z1787,Z2798,Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1987 101),(R u124 (R u121 Z3027 121) 124),Z3949⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),(R u124 Z3307 124),Z4026⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1562,Z2641,Z3660⟩,⟨Z521,(R (R Z1839 u44 44) u52 52),Z2838,Z3879⟩,⟨Z925,Z2028,(R u121 Z3132 121),(R Z3968 u79 79)⟩,⟨Z1195,Z2382,Z3412,Z4044⟩⟩,⟨⟨⟨Z156,Z4154,Z156,Z156⟩,(R u92 Z1651 92),(R u124 Z2687 124),Z3746⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1882 37),(R (R Z2881 u52 52) u64 64),Z3910⟩,⟨Z989,Z2054,Z3211,Z3987⟩,⟨(R u121 Z1274 121),Z2411,Z3500,(R Z4063 u27 27)⟩⟩,⟨⟨Z403,(R Z1737 u42 42),Z2765,Z3784⟩,⟨(R u30 Z690 30),(R u101 Z1934 101),(R u57 Z2926 57),Z3931⟩,⟨(R u85 Z1060 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3262,Z4007⟩,⟨(R u124 (R u92 Z1429 92) 124),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3545,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u124 (R u92 Z1438 92) 124),(R Z2486 u108 108),Z3568⟩,⟨(R u65 Z434 65),(R u106 Z1753 106),Z2771,Z3792⟩,⟨(R Z747 u16 16),(R u37 Z1959 37),(R u121 Z2936 121),Z3936⟩,⟨(R u85 Z1068 85),(R (R Z2193 u44 44) u59 59),Z3294,Z4014⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1513 30),(R Z2592 u122 122),Z3639⟩,⟨(R u106 Z500 106),Z1799,Z2811,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1998 101),(R u121 Z3038 121),Z3955⟩,⟨(R u21 Z1144 21),Z2299,Z3318,Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1579 u27 27),Z2646,Z3668⟩,⟨Z547,Z1847,Z2850,Z3884⟩,⟨Z936,Z2042,(R u121 Z3150 121),(R Z3974 u79 79)⟩,⟨Z1202,Z2389,Z3433,(R Z4050 u27 27)⟩⟩,⟨⟨⟨Z161,Z4161,Z161,Z161⟩,(R u37 (R u1 Z1678 1) 37),Z2696,Z3760⟩,⟨(R u92 Z603 92),(R u101 Z1895 101),Z2892,Z3918⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),Z3993⟩,⟨(R (R Z1312 u28 28) u58 58),Z2425,Z3509,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u30 (R u21 Z1449 21) 30),(R u121 Z2516 121),Z3610⟩,⟨Z459,Z1761,Z2790,Z3820⟩,⟨Z816,(R u37 Z1970 37),(R u121 Z2940 121),Z3942⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2211,Z3299,(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1517 30),(R (R Z2615 u52 52) u59 59),Z3649⟩,⟨(R u106 Z505 106),Z1811,Z2815,Z3866⟩,⟨Z897,Z2011,(R u124 (R u92 Z3096 92) 124),(R Z3961 u79 79)⟩,⟨(R u85 Z1170 85),Z2333,Z3323,Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1592,Z2677,Z3716⟩,⟨(R Z559 u79 79),(R Z1865 u108 108),Z2856,Z3899⟩,⟨(R Z962 u27 27),Z2046,(R (R Z3179 u58 58) u64 64),(R Z3980 u79 79)⟩,⟨Z1223,Z2394,Z3439,(R Z4055 u27 27)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3764⟩,⟨Z625,(R u37 Z1906 37),Z2908,Z3922⟩,⟨(R u92 Z1020 92),(R u121 (R u106 Z2100 106) 121),Z3245,Z3999⟩,⟨(R u92 Z1369 92),(R Z2433 u79 79),Z3515,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1488 85),(R (R Z2562 u52 52) u58 58),Z3615⟩,⟨Z471,Z1774,Z2794,Z3825⟩,⟨Z823,Z1983,(R u121 Z2944 121),Z3946⟩,⟨(R u85 Z1112 85),(R Z2220 u108 108),Z3304,Z4022⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1556,Z2630,Z3654⟩,⟨Z516,Z1818,Z2830,Z3875⟩,⟨Z903,Z2022,(R u57 Z3111 57),(R (R Z3965 u27 27) u79 79)⟩,⟨Z1189,(R Z2352 u42 42),Z3339,Z4041⟩⟩,⟨⟨⟨Z150,Z4150,Z150,Z150⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u124 Z2682 124),Z3722⟩,⟨Z567,(R Z1870 u108 108),Z2869,Z3903⟩,⟨Z982,Z2051,(R (R (R Z3207 u94 94) u110 110) u122 122),Z3984⟩,⟨(R u57 Z1242 57),Z2401,Z3460,(R Z4059 u27 27)⟩⟩,⟨⟨Z288,Z1728,(R u101 (R u85 Z2746 85) 101),Z3780⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1911 37),(R u57 Z2923 57),Z3926⟩,⟨(R u21 Z1045 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3259,Z4003⟩,⟨Z1393,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3522,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1506 30),Z2579,Z3619⟩,⟨(R u106 Z489 106),Z1788,Z2802,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1988 101),(R u124 (R u121 Z3028 121) 124),Z3951⟩,⟨(R u21 Z1132 21),(R u37 Z2281 37),(R u124 Z3308 124),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1563,Z2642,Z3661⟩,⟨Z525,(R (R Z1842 u44 44) u52 52),Z2839,Z3880⟩,⟨Z929,Z2029,(R u121 Z3137 121),(R Z3969 u79 79)⟩,⟨Z1197,Z2383,Z3417,Z4045⟩⟩,⟨⟨⟨Z157,Z4155,Z157,Z157⟩,Z1659,(R u124 Z2688 124),Z3747⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u52 52) u64 64),Z3911⟩,⟨Z990,Z2055,Z3226,Z3988⟩,⟨(R u121 Z1277 121),Z2413,Z3501,(R Z4064 u27 27)⟩⟩,⟨⟨Z404,(R u106 Z1749 106),Z2766,Z3786⟩,⟨(R (R Z720 u94 94) u110 110),(R u101 Z1937 101),(R u57 Z2927 57),Z3932⟩,⟨(R u85 Z1061 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3263,Z4008⟩,⟨(R u124 (R u92 Z1430 92) 124),Z2471,Z3557,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u124 (R u92 Z1439 92) 124),(R (R Z2487 u108 108) u110 110),Z3569⟩,⟨(R u65 Z437 65),Z1754,Z2776,Z3810⟩,⟨(R Z748 u16 16),(R u37 Z1960 37),(R u121 Z2937 121),Z3938⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2194 u44 44) u59 59),(R u124 Z3295 124),Z4015⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1514 30),(R Z2593 u122 122),Z3641⟩,⟨(R u106 Z501 106),Z1800,Z2812,Z3835⟩,⟨Z883,(R u101 Z1999 101),(R u121 Z3039 121),Z3957⟩,⟨(R u85 Z1156 85),(R u101 Z2316 101),Z3319,Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1583,Z2674,Z3670⟩,⟨Z548,Z1848,Z2851,Z3885⟩,⟨Z943,Z2043,Z3155,(R Z3975 u79 79)⟩,⟨Z1206,Z2390,Z3434,(R Z4051 u27 27)⟩⟩,⟨⟨⟨Z174,Z4163,Z174,Z174⟩,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3761⟩,⟨Z618,(R u101 Z1898 101),Z2893,(R Z3919 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64),Z3994⟩,⟨(R u92 Z1317 92),Z2429,Z3510,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4096,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 (R u21 Z1452 21) 30),Z2537,Z3611⟩,⟨Z460,Z1765,Z2791,Z3821⟩,⟨Z817,(R u37 Z1971 37),(R u121 Z2941 121),Z3943⟩,⟨(R u85 Z1106 85),(R Z2217 u108 108),(R u124 Z3301 124),Z4019⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4127,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1518 30),(R (R Z2616 u52 52) u59 59),Z3651⟩,⟨Z506,Z1813,Z2823,Z3868⟩,⟨Z898,Z2016,(R u124 (R (R Z3099 u108 108) u122 122) 124),(R Z3962 u79 79)⟩,⟨Z1182,Z2343,Z3325,Z4037⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,Z1597,(R u124 Z2678 124),Z3718⟩,⟨(R Z561 u79 79),(R Z1866 u108 108),Z2859,Z3900⟩,⟨Z971,Z2048,Z3186,Z3981⟩,⟨Z1224,Z2395,Z3445,(R Z4056 u27 27)⟩⟩,⟨⟨Z188,Z1712,(R u101 (R u85 Z2736 85) 101),Z3775⟩,⟨(R Z639 u5 5),(R u37 Z1907 37),Z2909,Z3923⟩,⟨(R u92 Z1023 92),(R u121 Z2102 121),Z3251,Z4000⟩,⟨(R u92 Z1372 92),Z2435,Z3517,Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R u30 Z1501 30),(R (R Z2563 u52 52) u58 58),Z3616⟩,⟨Z473,Z1782,Z2796,Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122),Z3947⟩,⟨Z1129,(R Z2221 u108 108),Z3305,Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1557,Z2636,Z3656⟩,⟨Z517,Z1819,Z2832,Z3876⟩,⟨Z904,Z2023,(R u57 Z3117 57),(R Z3966 u79 79)⟩,⟨Z1191,(R Z2354 u42 42),Z3341,Z4042⟩⟩,⟨⟨⟨Z151,Z4152,Z151,Z151⟩,(R u92 Z1638 92),(R u124 Z2684 124),Z3724⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1874 37),Z2875,Z3905⟩,⟨Z983,Z2052,(R (R (R Z3209 u94 94) u110 110) u122 122),(R Z3985 u27 27)⟩,⟨(R u57 Z1245 57),Z2402,Z3467,(R Z4060 u27 27)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1734 u42 42),Z2753,Z3782⟩,⟨Z671,(R u37 Z1913 37),(R u57 Z2924 57),Z3928⟩,⟨(R u21 Z1057 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3260,Z4004⟩,⟨(R u124 (R u92 Z1424 92) 124),(R (R Z2459 u16 16) u64 64),Z3524,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 Z1507 30),(R Z2588 u122 122),Z3620⟩,⟨(R u106 Z492 106),Z1796,Z2803,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),(R u124 (R u121 Z3029 121) 124),Z3952⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),(R u124 Z3309 124),Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1569,Z2643,Z3663⟩,⟨Z530,(R (R Z1843 u44 44) u52 52),Z2840,Z3881⟩,⟨Z930,Z2030,(R u121 Z3138 121),(R Z3971 u79 79)⟩,⟨Z1199,Z2385,Z3424,Z4046⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,(R u37 (R u1 Z1666 1) 37),(R u124 Z2690 124),Z3756⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64),Z3914⟩,⟨Z992,Z2056,Z3231,Z3989⟩,⟨Z1282,Z2414,Z3505,Z4065⟩⟩,⟨⟨Z405,Z1750,Z2767,Z3787⟩,⟨(R (R Z721 u94 94) u110 110),(R u101 Z1938 101),(R u57 Z2928 57),Z3933⟩,⟨(R u85 Z1062 85),Z2170,(R u124 Z3291 124),Z4009⟩,⟨(R u124 (R u92 Z1433 92) 124),(R (R Z2482 u108 108) u110 110),Z3560,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u124 (R u92 Z1440 92) 124),Z2488,Z3570⟩,⟨(R u65 Z440 65),(R u106 Z1755 106),Z2777,Z3816⟩,⟨(R Z749 u16 16),(R u37 Z1961 37),(R u121 Z2938 121),Z3939⟩,⟨(R u30 (R u21 Z1078 21) 30),(R (R Z2195 u44 44) u59 59),(R u124 Z3296 124),Z4016⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1515 30),Z2594,Z3644⟩,⟨(R u106 Z503 106),Z1801,Z2813,Z3854⟩,⟨Z894,(R u101 Z2000 101),(R u121 Z3040 121),Z3959⟩,⟨(R u85 Z1167 85),(R Z2325 u110 110),Z3321,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1586,(R u124 Z2675 124),Z3680⟩,⟨Z554,Z1850,Z2853,Z3886⟩,⟨Z946,Z2044,Z3158,(R Z3977 u79 79)⟩,⟨Z1217,Z2391,Z3436,(R Z4052 u27 27)⟩⟩,⟨⟨⟨Z177,Z4164,Z177,Z177⟩,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3762⟩,⟨Z619,(R u101 (R Z1904 u69 69) 101),Z2896,Z3920⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 (R u106 Z2093 106) 121),Z3239,Z3997⟩,⟨(R u92 Z1328 92),(R Z2431 u79 79),Z3512,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u30 (R u21 Z1455 21) 30),Z2541,Z3613⟩,⟨Z462,Z1770,Z2792,Z3823⟩,⟨Z818,(R u37 Z1972 37),(R u121 Z2942 121),Z3944⟩,⟨(R u85 Z1108 85),(R Z2218 u108 108),(R u124 Z3302 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u30 Z1519 30),(R (R Z2618 u52 52) u59 59),Z3652⟩,⟨Z512,Z1814,Z2824,Z3873⟩,⟨Z899,Z2017,Z3105,(R Z3963 u79 79)⟩,⟨Z1187,Z2344,Z3327,Z4038⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1606,Z2679,Z3719⟩,⟨(R Z563 u79 79),(R Z1868 u108 108),Z2862,Z3901⟩,⟨Z972,Z2049,(R (R Z3205 u110 110) u122 122),Z3982⟩,⟨Z1228,Z2398,Z3447,(R Z4057 u27 27)⟩⟩,⟨⟨Z284,Z1724,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨(R Z643 u5 5),(R u37 Z1908 37),Z2910,(R Z3924 u27 27)⟩,⟨Z1038,(R u121 Z2106 121),Z3253,Z4001⟩,⟨(R u92 Z1373 92),Z2437,Z3519,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1503 30),(R (R Z2565 u52 52) u58 58),Z3617⟩,⟨(R Z481 u42 42),Z1785,Z2797,Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R u124 (R u121 Z3026 121) 124),Z3948⟩,⟨(R u21 Z1130 21),Z2276,Z3306,Z4025⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1561,Z2639,Z3658⟩,⟨Z519,Z1822,Z2837,Z3877⟩,⟨Z922,Z2025,(R u57 Z3118 57),(R Z3967 u79 79)⟩,⟨Z1193,(R Z2355 u42 42),Z3388,Z4043⟩⟩,⟨⟨⟨Z155,Z4153,Z155,Z155⟩,(R u92 Z1650 92),Z2685,Z3733⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1875 37),(R (R Z2880 u52 52) u64 64),Z3906⟩,⟨Z984,Z2053,(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z3986 u27 27)⟩,⟨(R Z1256 u27 27),Z2409,Z3491,(R Z4061 u27 27)⟩⟩,⟨⟨Z400,(R Z1736 u42 42),Z2764,Z3783⟩,⟨Z678,(R u101 Z1932 101),(R u57 Z2925 57),Z3930⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3261,Z4005⟩,⟨(R u124 (R u92 Z1427 92) 124),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3525,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4108,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 Z1511 30),(R Z2589 u122 122),Z3632⟩,⟨(R u106 Z495 106),Z1797,Z2804,Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),(R u121 Z3036 121),Z3953⟩,⟨(R u21 Z1140 21),(R u37 Z2285 37),Z3314,Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4137,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1573,Z2644,Z3665⟩,⟨(R Z533 u27 27),(R (R Z1844 u44 44) u52 52),Z2841,Z3882⟩,⟨Z932,Z2031,(R u121 Z3143 121),(R Z3972 u79 79)⟩,⟨Z1200,Z2387,Z3427,Z4048⟩⟩,⟨⟨⟨Z159,Z4159,Z159,Z159⟩,(R u37 (R u1 Z1672 1) 37),(R u124 Z2691 124),Z3758⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1890 101),Z2886,Z3916⟩,⟨(R Z1010 u28 28),Z2057,(R (R Z3232 u59 59) u64 64),Z3991⟩,⟨Z1288,Z2416,Z3506,Z4066⟩⟩,⟨⟨(R u1 Z408 1),Z1751,Z2768,Z3789⟩,⟨(R (R Z722 u94 94) u110 110),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3934⟩,⟨(R u85 Z1065 85),Z2188,Z3292,Z4010⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R Z2483 u108 108) u110 110),Z3563,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
