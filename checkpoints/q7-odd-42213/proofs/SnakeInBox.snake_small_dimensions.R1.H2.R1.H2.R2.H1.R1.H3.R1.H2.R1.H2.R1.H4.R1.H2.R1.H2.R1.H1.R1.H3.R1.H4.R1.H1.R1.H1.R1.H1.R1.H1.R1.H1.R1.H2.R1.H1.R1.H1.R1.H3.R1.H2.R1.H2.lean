import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 483373) (lf 114912455614601) (lf 57731273498697)) (node (node (lf 110512261177481) (lf 14228414548) (lf 110512261177481) (lf 110512261177481)) (lf 12953460911) (lf 44535388905489) (lf 8389615675)) (node (node (lf 18790662152) (lf 2031683) (lf 18790662152) (lf 18790662152)) (lf 68723570860061) (lf 1117015867454554312) (lf 3375389)) (node (lf 29140078370853) (lf 869299194036617376) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 3288702989) (lf 1925325) (lf 13429720636300764741676)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (lf 483379) (lf 14027432081) (lf 139104060407996)) (node (node (lf 14698111123) (lf 117661971955796) (lf 14698111123) (lf 14698111123)) (lf 103916399665309) (lf 68725718605909) (lf 3162411)) (node (lf 125906229469349) (lf 97926090784102505085681668) (lf 1585320401457348688) (lf 3211601))) (node (node (node (lf 2617319431) (lf 13087408144) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 100344827939109294114897932) (lf 17114718439)) (node (node (lf 7674566190327676371080) (lf 123157382692916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163456660) (lf 1531274456545771588) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 139652339056726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1564735) (lf 123709890978005) (lf 3473717)) (node (lf 88859811084653856798556166) (lf 56630151028807) (lf 106993846205060452603936802) (lf 3342685))) (node (node (node (lf 2751537159) (lf 13087506460) (lf 2751537159) (lf 2751537159)) (lf 12819226767) (lf 7449731143) (lf 1007699)) (node (node (lf 117108525670533) (lf 12885778496) (lf 117108525670533) (lf 117108525670533)) (lf 136352328261800) (lf 12617996332616565440534) (lf 3326221)) (node (node (lf 15100813469) (lf 16644882534) (lf 15100813469) (lf 15100813469)) (lf 1144019871287689390) (lf 9298167940976811344076) (lf 3211583)) (node (lf 10920688686960707141640) (lf 118211393151111) (lf 15369535652) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 972891882211819716) (lf 1621353597059760168)) (node (node (lf 15944059559941) (lf 15302156388) (lf 15944059559941) (lf 15944059559941)) (lf 11879686313) (lf 12396644407632502292496) (lf 2072701)) (node (node (lf 18790662152) (lf 17046683715) (lf 18790662152) (lf 18790662152)) (lf 35738221912093) (lf 6241869851) (lf 3178789)) (node (lf 55528088969221) (lf 680003) (lf 140202833862871) (lf 3424585))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 1794243) (lf 15906676909)) (node (node (lf 11745239183) (lf 125355600674856) (lf 11745239183) (lf 11745239183)) (lf 1387141674136125476) (lf 15101206673) (lf 69826438225983)) (node (node (lf 1279072873654468620) (lf 14227955796) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 106115557138589) (lf 68725987057749) (lf 3309867)) (node (lf 6641602578041397330052) (lf 112713432342661) (lf 193520556802128) (lf 3424597))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 14832738501) (lf 17114718383)) (node (node (lf 1812127763) (lf 15772057652) (lf 1812127763) (lf 1812127763)) (lf 4228177943) (lf 119311307415701) (lf 3416479)) (node (node (lf 12819112091) (lf 15772418144) (lf 12819112091) (lf 12819112091)) (lf 8523358271) (lf 121510733455517) (lf 3408183)) (node (lf 127005338427527) (lf 56630687948871) (lf 59930430971973) (lf 3318163))) (node (node (node (lf 2751537157) (lf 123155772080156) (lf 2751537157) (lf 2751537157)) (lf 35737416622121) (lf 16040730831) (lf 679987)) (node (node (lf 954848892909928580) (lf 139650862661696) (lf 954848892909928580) (lf 954848892909928580)) (lf 4094124059) (lf 136903762043093) (lf 3358995)) (node (node (lf 106113677893777) (lf 2031851) (lf 106113677893777) (lf 106113677893777)) (lf 175926223028284) (lf 9298167940976408625308) (lf 3408193)) (node (lf 10920940892388331913224) (lf 44535120453701) (lf 57731273482279) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 972891882211819656) (lf 909419)) (node (node (lf 9887797121271134814221) (lf 2031651) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751733905) (lf 15101206735) (lf 1711436586065690684)) (node (node (lf 1270064576834273307) (lf 123158724870216) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723570810925) (lf 8255135771) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 17114603743) (lf 3162443))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 5436448837) (lf 139104127590573)) (node (node (lf 13892968591) (lf 16644374568) (lf 13892968591) (lf 13892968591)) (lf 169328817643556) (lf 5704933395) (lf 1720444884026638398)) (node (node (lf 121506572230797) (lf 139652204838996) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472861) (lf 68725987057693) (lf 3457327)) (node (lf 3154452519) (lf 125908377247941) (lf 123709890896033) (lf 3359063))) (node (node (node (lf 10134610055) (lf 15771762704) (lf 10134610055) (lf 10134610055)) (lf 7449600047) (lf 14832738445) (lf 16040960177)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 170428463366166) (lf 118761551593620) (lf 3490053)) (node (node (lf 855771900466610318) (lf 126459138850916) (lf 855771900466610318) (lf 855771900466610318)) (lf 11732696719620923932718) (lf 123709890928797) (lf 3522871)) (node (lf 26940786663461) (lf 98531217821735768159698950) (lf 13134568226422340206660) (lf 3473761))) (node (node (node (lf 4899086345) (lf 16644276252) (lf 4899086345) (lf 4899086345)) (lf 35737416605713) (lf 13893165199) (lf 2040023)) (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 12819325083) (lf 123709622493385) (lf 3473689)) (node (node (lf 1008911880453062800) (lf 16913465468) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115691421881) (lf 53332690001999) (lf 3522881)) (node (lf 101716168319113) (lf 57729259986953) (lf 61029808365607) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 112710479093893) (lf 98967321215016) (lf 112710479093893) (lf 112710479093893)) (lf 7084346957107568115856) (lf 14027432137) (lf 139104127525053)) (node (node (lf 14698127515) (lf 15772221512) (lf 14698127515) (lf 14698127515)) (lf 95509714816837451367415836) (lf 1810525) (lf 3424553)) (node (lf 99517413531813) (lf 46734143692805) (lf 17114587343) (lf 3293515))) (node (node (node (lf 13221798021) (lf 10939924496) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 6241755205) (lf 69826438291503)) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 103366442524836) (lf 1744981) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 14362173526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905906333) (lf 68725718491165) (lf 3326257)) (node (lf 56627600613383) (lf 8412670170696942895236) (lf 1013431976714698912) (lf 3490135))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 5436465223) (lf 130857723101360)) (node (node (lf 99516339626131) (lf 117660629778496) (lf 99516339626131) (lf 99516339626131)) (lf 136901614280873) (lf 1540282755446358086) (lf 3383707)) (node (node (lf 999903581619536014) (lf 138553766936676) (lf 999903581619536014) (lf 999903581619536014)) (lf 140200686117039) (lf 139103053717709) (lf 3178813)) (node (lf 57727649128487) (lf 127008023060679) (lf 13134568226422339960868) (lf 3228003))) (node (node (node (lf 110512261111943) (lf 12080930868) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783081) (lf 1712209) (lf 16711884985)) (node (node (lf 5838659591) (lf 15301640259) (lf 5838659591) (lf 5838659591)) (lf 35738222026781) (lf 1008925627905638600) (lf 3244315)) (node (lf 811043) (lf 7121298999747529801888) (lf 69825364418639) (lf 3260741)) (node (lf 828755251310133384) (lf 12101424440460528091144) (lf 13208337187768711561254) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (lf 483375) (lf 119311039013061) (lf 57731273498665)) (node (node (lf 756683911430455428) (lf 14362001443) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702673) (lf 53331750395921) (lf 8523833435)) (node (node (lf 18790662152) (lf 2031811) (lf 18790662152) (lf 18790662152)) (lf 35738221977645) (lf 1794139) (lf 3391773)) (node (lf 55528357437477) (lf 869298094524989600) (lf 140202833862875) (lf 3342663))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 1695939) (lf 13429788191944845393964)) (node (node (lf 1216014781417381894) (lf 116559507521576) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 417811) (lf 15101206729) (lf 139104060407996)) (node (node (lf 14698373275) (lf 123159530176596) (lf 14698373275) (lf 14698373275)) (lf 139100906021045) (lf 51133398294557) (lf 3195179)) (node (lf 125905424130181) (lf 97926681079912863791333380) (lf 1585320401457348688) (lf 3342673))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 14027432133) (lf 16040911055)) (node (node (lf 7674638256168252850316) (lf 125356405981236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228276263) (lf 186923151433796) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 125359358771296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592315) (lf 139103322218715) (lf 3506485)) (node (lf 96218610196615) (lf 56630687899719) (lf 1876069) (lf 3211615))) (node (node (node (lf 4899020807) (lf 109961632350236) (lf 4899020807) (lf 4899020807)) (lf 16040583343) (lf 7449862223) (lf 1007667)) (node (node (lf 117110136348821) (lf 15772155968) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 999917878962077846) (lf 3326223)) (node (node (lf 12953329809) (lf 138553901154406) (lf 12953329809) (lf 12953329809)) (lf 1581121) (lf 8265136760400524181660) (lf 3277119)) (node (lf 10920940892388331929636) (lf 127007486173319) (lf 129757741613220) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 7969930299079227113608) (lf 1621353597059530792)) (node (node (lf 24740957921293) (lf 15436374118) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 123709085573321) (lf 68727731888189)) (node (node (lf 2293768) (lf 17047249022) (lf 2293768) (lf 2293768)) (lf 68723839311917) (lf 6376087635) (lf 3227941)) (node (lf 55528894341157) (lf 811075) (lf 15101321431) (lf 3457353))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1925339) (lf 16980484301)) (node (node (lf 13892722831) (lf 126455112319016) (lf 13892722831) (lf 13892722831)) (lf 169328817643570) (lf 8265082710607389065360) (lf 1720444884832075870)) (node (node (lf 1279072875734867994) (lf 15772319828) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 139101174472885) (lf 53332555767837) (lf 3326251)) (node (lf 8412490009117514285188) (lf 125908377215173) (lf 123710025212065) (lf 3473749))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 15906480325) (lf 16040714415)) (node (node (lf 3422740499) (lf 16644472884) (lf 3422740499) (lf 3422740499)) (lf 170428463464486) (lf 121510330671253) (lf 3449251)) (node (node (lf 10805764239) (lf 16644833376) (lf 10805764239) (lf 10805764239)) (lf 69823350956079) (lf 139103053766813) (lf 3424567)) (node (lf 1035920284480454790) (lf 56630687883271) (lf 59930430971941) (lf 3375457))) (node (node (node (lf 4899020805) (lf 125354795368476) (lf 4899020805) (lf 4899020805)) (lf 35737416622097) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 8254873627) (lf 123709622509769) (lf 3375385)) (node (node (lf 123705863938193) (lf 16912449643) (lf 123705863938193) (lf 123705863938193)) (lf 1441187619047702576) (lf 1826911) (lf 3440961)) (node (lf 92919941079177) (lf 57729259987013) (lf 61029942616135) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 972891882211803272) (lf 876643)) (node (node (lf 86321394720901) (lf 2031779) (lf 86321394720901) (lf 86321394720901)) (lf 12953460905) (lf 123709085573265) (lf 1711436586065559612)) (node (node (lf 1270064576834265106) (lf 125357748158536) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723570810909) (lf 14967087323) (lf 3326247)) (node (lf 88255274414894044227608610) (lf 46734412161093) (lf 14967070935) (lf 3195211))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 44531361882121) (lf 138549740404776) (lf 44531361882121) (lf 44531361882121)) (lf 103916265447589) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 103914654638229) (lf 123159664394326) (lf 103914654638229) (lf 103914654638229)) (lf 103915996946589) (lf 68725718556749) (lf 3178801)) (node (lf 56628003282983) (lf 125908377182341) (lf 1013431976714764496) (lf 3408215))) (node (node (node (lf 13355835527) (lf 16644177936) (lf 13355835527) (lf 13355835527)) (lf 91277957943850287122137102) (lf 15906480269) (lf 15973843152)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 1396149972701069334) (lf 120960574849172) (lf 3514795)) (node (node (lf 999887088542466190) (lf 15301697636) (lf 999887088542466190) (lf 999887088542466190)) (lf 12953575611) (lf 139103322218701) (lf 3359035)) (node (lf 22542605918217) (lf 118211393167559) (lf 13134568226422340206628) (lf 3490145))) (node (node (node (lf 4899282953) (lf 138548935098396) (lf 4899282953) (lf 4899282953)) (lf 35737416572945) (lf 16040845519) (lf 2089191)) (node (node (lf 5838659591) (lf 14362894422) (lf 5838659591) (lf 5838659591)) (lf 104466222637210) (lf 136904298930389) (lf 3490073)) (node (node (lf 303139) (lf 17047683198) (lf 303139) (lf 303139)) (lf 106115691389105) (lf 69825498701911) (lf 3547567)) (node (lf 101716705222793) (lf 44535120437257) (lf 61029808136231) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 1695949) (lf 1941613)) (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 434227) (lf 114912724066449) (lf 16980476124)) (node (node (lf 120407060603027) (lf 16644636744) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 53332555817045) (lf 3457321)) (node (lf 95119098552453) (lf 55530236715013) (lf 9371954918371161194702) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 92368640737296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 7315497029) (lf 69826438094895)) (node (node (lf 10035389090457605734408) (lf 109963242962996) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103366442524820) (lf 1531274456545771588) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 15772336214) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3375413)) (node (lf 3154436103) (lf 8412670172895966150788) (lf 1013431976446263456) (lf 3539287))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 6376005711) (lf 15973613744)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184553) (lf 1540282755446358038) (lf 3178765)) (node (node (lf 999903581216882830) (lf 139653278580836) (lf 999903581216882830) (lf 999903581216882830)) (lf 17114341567) (lf 121510330736797) (lf 3244349)) (node (lf 57727112241161) (lf 118210990497927) (lf 130307497435301) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 12886237248) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 53331750412361) (lf 16711876792)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 68723839311931) (lf 1117015867454570708) (lf 3277083)) (node (lf 1351843) (lf 869299194305118384) (lf 12913153249393756520526) (lf 3293509)) (node (lf 828759099802173576) (lf 12101532526851584983048) (lf 13208364209916567142438) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876591) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 900799099506311300) (lf 14362632278) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751766697) (lf 53331750363153) (lf 8523833403)) (node (node (lf 2293782) (lf 16912449603) (lf 2293782) (lf 2293782)) (lf 35738221977629) (lf 6376104027) (lf 3440925)) (node (lf 29139809902597) (lf 565315) (lf 15101321435) (lf 3375433))) (node (node (node (lf 9592613182895642705925) (lf 3473789) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 4094009381) (lf 1794255) (lf 16980484325)) (node (node (lf 1216014783430647814) (lf 117659019165736) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1482805) (lf 123709085524113) (lf 2089087)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 68725718605853) (lf 3244331)) (node (lf 125906229502117) (lf 117111747322053) (lf 193520556818524) (lf 3375445))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 14832771277) (lf 16040911023)) (node (node (lf 7674638256168252850312) (lf 126455917625396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228276247) (lf 121510599237829) (lf 3326211)) (node (node (lf 10805797015) (lf 126458870415456) (lf 10805797015) (lf 10805797015)) (lf 69823350956091) (lf 123709890977949) (lf 3522869)) (node (lf 127005338443943) (lf 47833655336967) (lf 59930162520101) (lf 3277151))) (node (node (node (lf 40134925950983) (lf 116558702215196) (lf 40134925950983) (lf 40134925950983)) (lf 8781505959783715618958) (lf 14027448519) (lf 811091)) (node (node (lf 117110136283269) (lf 16644571200) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 123709622509781) (lf 3457297)) (node (node (lf 15100813457) (lf 139653412798566) (lf 15100813457) (lf 15100813457)) (lf 1441187619047702576) (lf 9298167940976811344028) (lf 3350935)) (node (lf 10920940888539839889416) (lf 8486466157489704943750) (lf 129757741613220) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 936859236700815496) (lf 1925227)) (node (node (lf 42333143965709) (lf 1335403) (lf 42333143965709) (lf 42333143965709)) (lf 12953460909) (lf 14027448521) (lf 68726792364093)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 8255168603) (lf 3309861)) (node (lf 55528357404677) (lf 1614019) (lf 140202833862863) (lf 3490121))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307602444) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 11745222791) (lf 11275165736) (lf 11745222791) (lf 11745222791)) (lf 169328347856932) (lf 5839167571) (lf 1720444884832075838)) (node (node (lf 1279072875734867980) (lf 16644735060) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 106115557073053) (lf 68725987057741) (lf 3391789)) (node (lf 8412526040113556504708) (lf 117111478853765) (lf 123710025113761) (lf 3490133))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 13758931085) (lf 131407143362735)) (node (node (lf 5570224147) (lf 138550545711156) (lf 5570224147) (lf 5570224147)) (lf 170428463464470) (lf 120960776315076) (lf 3457285)) (node (node (lf 12819112087) (lf 138553498501216) (lf 12819112087) (lf 12819112087)) (lf 8523341883) (lf 123709890928845) (lf 3473719)) (node (lf 1035923583015338118) (lf 98530627489893313900199942) (lf 57731139018789) (lf 3408225))) (node (node (node (lf 40134925950981) (lf 126454307012636) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 14966972615) (lf 2089209)) (node (node (lf 188435) (lf 13423370312) (lf 188435) (lf 188435)) (lf 94905178124558541550665754) (lf 136904298930391) (lf 3408153)) (node (node (lf 123708011454621) (lf 17046683755) (lf 123708011454621) (lf 123708011454621)) (lf 175926223028272) (lf 53332690034775) (lf 3473729)) (node (lf 101716705222821) (lf 40136939708425) (lf 61029942616103) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 745549) (lf 1007723)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 11879653521) (lf 14027448465) (lf 14020088513050138345532)) (node (node (lf 10537361555) (lf 126457259802696) (lf 10537361555) (lf 10537361555)) (lf 68723570745373) (lf 14967070875) (lf 3375401)) (node (lf 88255274378863047984037892) (lf 55530505183301) (lf 17114587355) (lf 3244363))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 7315529805) (lf 1957999)) (node (node (lf 44533509398537) (lf 139649252048936) (lf 44533509398537) (lf 44533509398537)) (lf 103916265447573) (lf 5839151123) (lf 140203706269886)) (node (node (lf 121506572181645) (lf 125358687682646) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971885) (lf 51132995575837) (lf 3211569)) (node (lf 2751782919) (lf 7822338331541218279556) (lf 8302034753247350751392) (lf 3424599))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 8707854109071898083468) (lf 15973843120)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 106115288703145) (lf 990910679573102740) (lf 3522821)) (node (node (lf 999903581619568790) (lf 15772450916) (lf 999903581619568790) (lf 999903581619568790)) (lf 140200686117051) (lf 123709890863261) (lf 3391803)) (node (lf 57727112241189) (lf 127007486189767) (lf 13134550210374361710628) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 139648446742556) (lf 92918464454791) (lf 92918464454791)) (lf 11215841098488869093392) (lf 14966972559) (lf 2089175)) (node (node (lf 712727) (lf 15033172035) (lf 712727) (lf 712727)) (lf 1548349) (lf 136903762026697) (lf 3522841)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (lf 106115557171377) (lf 69825498701903) (lf 3178821)) (node (lf 828759099802173604) (lf 57729259970569) (lf 13208364209916567371846) (lf 3228009)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 3288703013) (lf 1679555) (lf 68726792429645)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 15101206733) (lf 16980476092)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 68725987057755) (lf 3506473)) (node (lf 125905692598437) (lf 55531042086981) (lf 1843297) (lf 3391821))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 97317584773257) (lf 116560312827956) (lf 97317584773257) (lf 97317584773257)) (lf 101167217803412) (lf 186923151433810) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 16644751446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3391797)) (node (lf 6912598055) (lf 1630279) (lf 1013430876934635680) (lf 3178845))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 7449747535) (lf 15839396016)) (node (node (lf 117110136283283) (lf 125357211287616) (lf 117110136283283) (lf 117110136283283)) (lf 105565532881064) (lf 1540278906820018198) (lf 3244301)) (node (node (lf 10805813393) (lf 15435915366) (lf 10805813393) (lf 10805813393)) (lf 17114325179) (lf 139103053717661) (lf 3277117)) (node (lf 26940786647049) (lf 127007083520135) (lf 15839568068) (lf 3375461))) (node (node (node (lf 110510650499205) (lf 1597603) (lf 110510650499205) (lf 110510650499205)) (lf 11879702697) (lf 53331750412305) (lf 8523849851)) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 1117012018962530504) (lf 3293467)) (node (lf 1368227) (lf 869299194305118368) (lf 12913288357932669026382) (lf 3342661)) (node (lf 828759099802157192) (lf 12101532530700077023240) (lf 13208364209366475784230) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 119311039013001) (lf 57731139051561)) (node (node (lf 900812293645844612) (lf 15033720928) (lf 900812293645844612) (lf 900812293645844612)) (lf 97318390276241) (lf 12396576851988690042896) (lf 8255135803)) (node (node (lf 18790662152) (lf 16913031292) (lf 18790662152) (lf 18790662152)) (lf 68723839311925) (lf 6241869907) (lf 3522845)) (node (lf 55528894308389) (lf 581699) (lf 123710025162959) (lf 3408201))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (lf 3020201997) (lf 1925327) (lf 15906676941)) (node (node (lf 9731956871) (lf 123156577386536) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125476) (lf 14027399313) (lf 69827243532351)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 106115557138605) (lf 53332555767885) (lf 3260715)) (node (lf 125906229436549) (lf 125907840344261) (lf 193520556818512) (lf 3391829))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 15906513101) (lf 17114718415)) (node (node (lf 7674638256168252833928) (lf 12080472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3422871575) (lf 121510599237781) (lf 3350935)) (node (node (lf 10805797007) (lf 15033262176) (lf 10805797007) (lf 10805797007)) (lf 4362592303) (lf 139103053766869) (lf 3359031)) (node (lf 127004935774343) (lf 56629748359175) (lf 55531981545509) (lf 3293535))) (node (node (node (lf 1140924421) (lf 117658213859356) (lf 1140924421) (lf 1140924421)) (lf 1450033) (lf 14966989007) (lf 811059)) (node (node (lf 810733704834072708) (lf 138551351017536) (lf 810733704834072708) (lf 810733704834072708)) (lf 4094124083) (lf 119311441764553) (lf 3522833)) (node (node (lf 15101075617) (lf 2031723) (lf 15101075617) (lf 15101075617)) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3375425)) (node (lf 10920940892388331929608) (lf 1646665) (lf 1892455) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 972888033719779464) (lf 893035)) (node (node (lf 9887797121270329483268) (lf 1925283) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 114912858284177) (lf 1711436586065690716)) (node (node (lf 1270064574820999186) (lf 117661166649416) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 33538661785629) (lf 6376087579) (lf 3211559)) (node (lf 55528894275589) (lf 1630403) (lf 15101321423) (lf 3539273))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 1679437) (lf 15906480301)) (node (node (lf 13892706439) (lf 15771959336) (lf 13892706439) (lf 13892706439)) (lf 1387141674136125476) (lf 6107603027) (lf 1720444884831944766)) (node (node (lf 88521223397525) (lf 138552693194836) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472877) (lf 53332555702301) (lf 3359023)) (node (lf 1368103) (lf 125907571875973) (lf 123709890961569) (lf 3539285))) (node (node (node (lf 13355786375) (lf 9664552976) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 10109185075051814371347) (lf 139650057355316) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 170427658059798) (lf 120960776315028) (lf 3482023)) (node (node (lf 12819112079) (lf 139653010145376) (lf 12819112079) (lf 12819112079)) (lf 8523341871) (lf 139103322218709) (lf 3506487)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3440993))) (node (node (node (lf 2751602697) (lf 10469859356) (lf 2751602697) (lf 2751602697)) (lf 26941055115281) (lf 16040714439) (lf 2040039)) (node (node (lf 5838659603) (lf 14228676692) (lf 5838659603) (lf 5838659603)) (lf 12819341499) (lf 136903762043081) (lf 3424537)) (node (node (lf 123708011454609) (lf 17047576702) (lf 123708011454609) (lf 123708011454609)) (lf 175926223011888) (lf 69825498701915) (lf 3506497)) (node (lf 97318121808009) (lf 44535120453641) (lf 57731273252903) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 745551) (lf 1941739)) (node (node (lf 112710479126669) (lf 17046986878) (lf 112710479126669) (lf 112710479126669)) (lf 12953460881) (lf 123709085556937) (lf 1711436585126035516)) (node (node (lf 12550643867) (lf 13422649416) (lf 12550643867) (lf 12550643867)) (lf 95507501207548606221221916) (lf 122060556427418) (lf 3408169)) (node (lf 88255274414894044026257412) (lf 55531042054213) (lf 14967038159) (lf 3260747))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 5436448781) (lf 69826438291535)) (node (node (lf 10035389090457605750796) (lf 105565196386356) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101716973625493) (lf 6107586579) (lf 3162371)) (node (node (lf 121508719730829) (lf 126458199326806) (lf 121508719730829) (lf 121508719730829)) (lf 139100905971869) (lf 68725718556701) (lf 3309873)) (node (lf 6912548903) (lf 8412634141899923931268) (lf 1013431976714764448) (lf 3473751))) (node (node (node (lf 13355901063) (lf 139647641436176) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1695823) (lf 130857723101360)) (node (node (lf 84672462880915) (lf 116561118134336) (lf 84672462880915) (lf 84672462880915)) (lf 136902151184565) (lf 1761367) (lf 3547567)) (node (node (lf 999903581619568782) (lf 16644866148) (lf 999903581619568782) (lf 999903581619568782)) (lf 12953575599) (lf 139103322218653) (lf 3440955)) (node (lf 26940786663433) (lf 113812943986823) (lf 13134568224772871192612) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 11275624488) (lf 110510650499207) (lf 110510650499207)) (lf 11215908654132681342992) (lf 8781650092566125265038) (lf 1892567)) (node (node (lf 5838659603) (lf 15033983072) (lf 5838659603) (lf 5838659603)) (lf 35738222026805) (lf 136904298930377) (lf 3162395)) (node (lf 417827) (lf 106115557171361) (lf 69825364451415) (lf 3227973)) (node (lf 792726454291169416) (lf 12101532530700077023300) (lf 13208364209916567371814) (lf 3309929)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 4094042157) (lf 1794253) (lf 68726792429613)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 123709085556881) (lf 16980345020)) (node (node (lf 12550627475) (lf 139651399532616) (lf 12550627475) (lf 12550627475)) (lf 139101174472891) (lf 53332555816989) (lf 3522857)) (node (lf 99517145063557) (lf 55531042021381) (lf 53332690051153) (lf 3178833))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 8707709976289488437388) (lf 7315628109) (lf 13503584176538449985582)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241058964) (lf 186922681647172) (lf 3252619)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298010295745849426076) (lf 105181121517887267174711324) (lf 3424565)) (node (lf 6912532487) (lf 47834058006599) (lf 6913040483) (lf 3277149))) (node (node (node (lf 1140924423) (lf 105563585773596) (lf 1140924423) (lf 1140924423)) (lf 16040452263) (lf 6375989319) (lf 1007715)) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (lf 136351858458792) (lf 1540282755446259734) (lf 3293453)) (node (node (lf 12953329821) (lf 15772467302) (lf 12953329821) (lf 12953329821)) (lf 17114325167) (lf 139103053652125) (lf 3309885)) (node (lf 57727649128457) (lf 127008023109831) (lf 15839568036) (lf 3391845))) (node (node (node (lf 110512261111941) (lf 13423108168) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783057) (lf 53331750395977) (lf 8389615707)) (node (node (lf 117657878806662) (lf 1925187) (lf 117657878806662) (lf 117657878806662)) (lf 68723570860085) (lf 1117015867454570696) (lf 3326235)) (node (lf 1351717) (lf 869299194305052832) (lf 12913288357382577635406) (lf 3211591)) (node (lf 385069) (lf 12101532530700077006856) (lf 130857387475110) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13624bbc3c309b1 0x21c24bcc3c90ae2 0xbd418286a10aba 0x1bbc40b87ce92f7) (w 0x4144bfc5a512fb 0x67c16049818a52 0x19f4357498381be 0x261e25684da930b)) (q (w 0x262634786610975 0xd561aa83590435 0x1f7a4c5c6610d5d 0x1ec426f498d9042) (w 0x4244c7c6eb0db2 0x264e14d82aa9323 0x1e144cac82d0f61 0x26664168746932f))) (q (q (w 0x414166899b8dd6 0x208440f499d8536 0x1a3c4d0c7cd133f 0x14b44d2c5a51347) (w 0x1a400249a78c3a 0x6c416549a980c2 0x1c940ca8207069e 0x1af435c86bf0e12)) (q (w 0x4124d5c0050d6e 0xdc1db49ad81ea 0x1a6c26684cf0c4a 0x26c64ca86ea935f) (w 0x1c408489b389b6 0x1abc33182cc936b 0x1b4c418874f136f 0x26e63da87b90d96)))) (q (q (q (w 0x26ee2c785850859 0x12f24dec66909b5 0x20b441549bf895a 0x138a4e1c81d1383) (w 0x13424e2c58707a6 0x272607289c7875a 0x19a44e5c3050555 0x233431288c2939b)) (q (w 0x24bc3128924939f 0x274e0b388e693a3 0xd5c10d49d5929a 0x16fc2fa49d786a6) (w 0x22ec27a88bc93b3 0x13d446b49db9196 0x1c0a4eec8e511aa 0x20b43d247039042))) (q (q (w 0x23924f0c7b113bf 0x1c124f1c94b02ce 0x4b44f2c73f102e 0x279e18782a7854e) (w 0x9924f4c8210ed1 0x206c3c949eb8c92 0x27be25185b293db 0x1f2a4f8c32b0d3d)) (q (w 0x27d641589f3905a 0x278425f49f78b4e 0x1b64406866a93f3 0x27ee40b873e901b) (w 0x16a4fec2d90cf5 0x202c3db405b87b6 0x266439d49ff8fde 0x280e41087a69403))))) (q (q (q (q (w 0x18942ee4a058f9a 0x27ce4f987b0940f 0x1dbc3e9c7d50fa5 0x282e4f4873c9413) (w 0xbac0894a0d86ca 0x1cf415642eb8a22 0x205c3d445118d92 0x4b42608705141f)) (q (w 0x284e33086aa9423 0x133250aca050b45 0x255410d4a17874a 0x28660bd81990342) (w 0x1aba50dc3db09c5 0x20b43b34a1d8692 0x28862518410943f 0x168a511c9990ecd))) (q (q (w 0x86a284c50f0a12 0x92c1654a25850a 0xe9426a424b849e 0x28a61498382944f) (w 0xab2515c7470595 0x19c44a04a2d8536 0x1a8a518c66d145f 0x288c1b64a338c4a)) (q (w 0x1ca43e48798946b 0x243a51bc2070832 0x28ee48d8a398ce2 0xdea51ec0dd0575) (w 0xf6c00c4a3f8526 0x1b2c3d484c29483 0x290e29581290e0a 0x1464522c2f50d3d)))) (q (q (q (w 0x81c363872a948f 0x29264c584d88e57 0x1042525c3370d3d 0x1cf2526c40f0886) (w 0x240c00c4a4f9042 0x18ac35149039126 0x1d0a529c55f14a3 0x295e3d68a558faa)) (q (w 0x296e25f8a59855a 0x29763f1880b0f55 0x16a252fc5d5097e 0x287c4154a61940a) (w 0x130a531c36d143f 0x1f543d64a6194c2 0x29061c78a4094cb 0x7e2533c29303f9))) (q (q (w 0x1a8a534c17b02fa 0x20b43f44a6b8c36 0x1aba537c7dd14db 0x18943294a718d06) (w 0x29be53785f894e7 0x12fa53ac5530b65 0x1ca41034a778cd2 0x29e62a7869e8e53)) (q (w 0x292a53dc1c703f5 0x11bc3274a7d8aae 0x2a06225865294ff 0x11b428984490859) (w 0x145a541c5bb0b7a 0x6640fe411b8236 0x262c26d4a85850a 0x2a2614981fa950f)))))) (q (q (q (q (q (w 0x2a2e1ef83d5121d 0xb3a546ca2306d1 0x208a547c6d90e8e 0x1a4c1558a9193f6) (w 0x208a549c5310626 0x2a443494a95902e 0x2a662988692952f 0xdba54dc55b144d)) (q (w 0xd241654a9d84ce 0xd2454682ca953f 0x2a8e4f4881e9543 0x205c3b54aa586d2) (w 0x14542cd4aa78e32 0x2aa61d585e08b37 0x2aae34986d71051 0x2ab61d284990825))) (q (q (w 0x2002557c6690555 0x2ac631e841913da 0x1ee45244ab38696 0x1d3c36586d31062) (w 0xd242b982cb0e96 0x1ed640b87b49493 0x2ade26c8ab59062 0x29243318669143a)) (q (w 0x205c3c44a498ae6 0xff455cc7cf0f13 0x1d2a55ec5a71577 0x2afe418874b902e) (w 0x1af2560c6af0596 0x143928ac3902a 0x2b1e19a821a958b 0x2b1a38cc8170e31)))) (q (q (q (w 0x2b0c3ca4ac78646 0x1682561c419000a 0x26843494ac99346 0xaa2566c5a91597) (w 0x207c3484acf8536 0x2b4e40a879495a3 0x1e1a56ac57309b1 0x145a56bc7a71042)) (q (w 0xdb256cc1190a96 0xa6c1654adb8692 0xc9419c821a95bb 0x2b7e0c385d48673) (w 0xd82570c9f50d5d 0xbc60ac815305e2 0x17421b0c6c70d89 0x1f7c25d86c58cca))) (q (q (w 0x1ee2363c6c90f4e 0x2b8e3a787df8faa 0x78a572c0d90575 0x1f2c2d24ae7830e) (w 0x2bae3d886d915d3 0xd2456e4aed89b2 0x2bc629584bc95df 0x196a579c61b0ca5)) (q (w 0x19f43494af588f2 0x26864d085a895ef 0x11e45794af98d1e 0x2bee504836895e7) (w 0x235257ec74f05a1 0x177257fc8dd072e 0xbd41bf4b018c4e 0x2c1625684d89607))))) (q (q (q (q (w 0xda2552caa50d25 0x1692505c2ab1416 0x8cc3294acb9596 0x2c1e32986330cb6) (w 0x2a82584caa30d21 0xb3a585c29b060e 0xa6c26f8b0d95c6 0x1b245684b0f81ea)) (q (w 0x1e363ea878c95a3 0x2c4636486ed0215 0x42c37ac6d70de9 0x1b2c377810a9627) (w 0x2c5e1b78b158ed6 0xe0c1c0832d13ad 0x3ac0844b1982be 0x2c761cb84ba9637))) (q (q (w 0x208a58fc4790b51 0x1a3c2618b21941e 0x177c2f0861b0722 0x1a4c33084bc9647) (w 0x1b4c41187ad164b 0x1b4e39f87430d96 0x1cfe35f86bd0009 0x12f23d6c6d91455)) (q (w 0x208c33486cb0f52 0x1b2e36986930556 0x1ea612d825506f5 0x12f2515c4ab0ca5) (w 0x25fc0854b278cd2 0x2cae23c86529653 0x111c3194b2d87ee 0x42a597c6550cb6)))) (q (q (q (w 0x19f45914b3180e6 0x2cd630383fa9667 0x42259bc11702a9 0x1cc59a4b3980de) (w 0x22ec1cb88c2966b 0x2cf618386ca9677 0x195a59fc43b0d1d 0x1b5c38f4b4188f2)) (q (w 0x1d4636b87508e3f 0x28b436bc6d70e89 0x2b1656282068e8b 0x17745a1c61b0d1d) (w 0x2d163648391103e 0xaaa5a3cab90b51 0x2d2633186d38da6 0x81a59ecb3d060e))) (q (q (w 0x199c16547258e4a 0x2d3659084bc9697 0x19843474b4f8d1e 0x2d463d2881d097a) (w 0x10625a9c65f0ba1 0xc6c10d47958f2a 0xccc190821a96ab 0x2d66242885696af)) (q (w 0x42a5adc6610d25 0x1b3e3c586cf0de2 0x16545aec1190a2d 0x2d8602e810a96bf) (w 0x1bb25b1c6250bbd 0x1e1a5b2c73d1042 0x1c7c0f24b67931a 0x2dae4c6871696d3))))))) (q (q (q (q (q (q (w 0x2a7a5b6c2350575 0x1e2a51ac349146a 0x2dbe378878b9016 0x2a7c5b8c6631439) (w 0x1f2c36c87471056 0x1dac1b647478b4e 0x1cc038883a96e7 0x2dde4be85a896eb)) (q (w 0x1af44d44b798216 0x198c3574b7b8d7e 0x2dfe4cd810896fb 0x125c0ca030dd9) (w 0x12f235bc6b90d6e 0x41235cc6c90f4e 0x1ec436c8b838dd6 0x2e1e07a84dd170b))) (q (q (w 0x1b645c4c6eb0211 0x265439d46d98f62 0x1c6e405871a9717 0x12b45c34b8d8de2) (w 0x2e4658684dc971f 0x4125c9c6d70559 0x2e5e25e8b959702 0xda25cccb810979)) (q (w 0x3c40844b9b861a 0x1af44d48005173b 0x205c37746bd8d7e 0x414377c76b0d7f) (w 0x2e5a5cfc36d1353 0x12b456a4ba1895a 0x27a64f487a69747 0x42c5d2cb650559)))) (q (q (q (w 0x2ea6035810a974f 0xb3a5d5c29b059d 0x17825d6c4dd0cd2 0x1bbc0844baf8766) (w 0x1cc08446ef86de 0x2aae55587709763 0x2ece33e83491549 0x7925dac53115d1)) (q (w 0x2b725dbc1870c0e 0x45409e4bb9951a 0xaac33186929777 0x1b2439e881f177b) (w 0x1bde40c86f68d93 0x1cf63798a550555 0x207e26f89f30b4d 0x30a52acb6f0211))) (q (q (w 0x1cc5db4b6f851e 0x22942b988b4977f 0x2f0e58987d69783 0x2ef641387431779) (w 0x2f161b68a090b51 0x4f25e3c82d0e29 0xc4c3694bc98232 0x174c52e84bc8da7)) (q (w 0x10644f687c29797 0xdba2bfc57f13db 0x2b8c26e4bcd84e6 0x2d525e7c2d315c7) (w 0x27a41b64b55864e 0x2f4650082aa93d3 0x288e1b68a2305a1 0x16d23d3cb110f4d))))) (q (q (q (q (w 0x112c2ef4b118b16 0x1c7c0f14bd38bc2 0x2f5e4d4836e97ab 0x1b4a5ecc30d06dd) (w 0x20b43ee46d38a6e 0xab433385d297b7 0x26fc590869297bb 0x196c223865497bf)) (q (w 0x2f8e5c6810a97c3 0x17d25f2c07303cd 0x2d525f3c4dd0cca 0x2fa61c0837d04fe) (w 0x1a725f5c537137d 0xa041c04bed8466 0x2fc605480c497df 0x40a5f9c5370979))) (q (q (w 0x205c4184bf59702 0x2b5e56b83fe97ef 0x12f254aca950fc1 0x210a5fcc98713c2) (w 0x86a5fdc07300de 0xe0a5fec31d065a 0x2e640814bff851a 0x300657f84be9733)) (q (w 0x2d3629b8b4d0d25 0x300e10681ab0571 0x28da602c16d0705 0x104a603c6370c72) (w 0x13dc33d4c098946 0x30364cb83fa9817 0xf0c4df89e109b9 0x1fc42fc49e1895a)))) (q (q (q (w 0x2f3c3dc86670faa 0xc9c5ff47b989ba 0x2ffe24b85bc979f 0x2c8434a4c0f8aa6) (w 0x1f82260c4c11823 0x1f543f247e1902e 0x305652e85d09827 0x1fb260bc61b0d39)) (q (w 0x277c4154bf797ee 0x22e446489ba9057 0xe0c14689d69377 0x202c3f749df86fa) (w 0x12b459d84be8fdf 0x12442dd4c1987ce 0x30762c585ba9837 0x307e24885870b75))) (q (q (w 0x1fa2610c5550b79 0x202c3f147e9978e 0x275c12a83808fc7 0x275a5e3c32716aa) (w 0x308e1be83830516 0x275c13f80a904c9 0x308c1938b55178e 0x30961de85f8978f)) (q (w 0x4f2613c11705e5 0x189434e4c29822e 0x17545ed87b09857 0x16fc1e1839709ba) (w 0x2f6e590868e8f63 0x16f25f7c35517dd 0x128c32d4447888e 0xd861b08004985b)))))) (q (q (q (q (q (w 0xdf2617c1b712c1 0x312618c2f50682 0x84c19e4c33814e 0x30de0d382bc986b) (w 0xaf261cc5bf0bed 0x18942f14b6d96da 0x1dc63b987708bc7 0x50a61dc4a9018d)) (q (w 0x16fc2fc4c3d8062 0x2ac23b4c3f8786 0x13441d581aa9883 0x304c3794c43857a) (w 0x59c4eb83809827 0x1fb640b87ec988b 0x177240bc54f099d 0x86a623c627074e))) (q (q (w 0xcfa624c32f063e 0x2fe219fc2090426 0x19f43564bf9895a 0x258c186886c9897) (w 0x24741868862989b 0x10645698776989f 0xcac15d4ad38746 0x24741cb895898a3)) (q (w 0x72e0be81ca98a7 0xf92327c6190c9d 0xe341dd43e5871e 0xed61c683b48777) (w 0xee21dbc38d076d 0x13ac4e243b9871a 0x7360be81cc938b 0x6aa319c6170c65)))) (q (q (q (w 0x5ec0d441ab82f6 0x6b60bd81ac8353 0x188a53fc61914fd 0x183c31046238c1e) (w 0x7060ba81c08c43 0xf321d1c3850745 0xe1c1e843cd870e 0xf3e1c383ce87a3)) (q (w 0x18fa0c8c1730321 0xe141d0463f8c22 0x18f6308863c8743 0x6522e0c6130b81) (w 0x5cc0cb419582e6 0x64e0b98192832f 0x2a1253dc07914f5 0x180461f4a8585aa))) (q (q (w 0x2fb619a8bec987f 0x300a541c38d1505 0x58c6114c03842e 0x26be21489ae9847) (w 0x2f1a603c611180d 0x5cc4d54bc782c6 0x1b0e36180049357 0x1235dc6bb0009)) (q (w 0x1b4401240058d82 0x1b3636680248d83 0x33a012c6d50049 0x1c8410340cf8dd2) (w 0x1b5639182068da3 0x8b2103c727040d 0x1cbc129422d8e5a 0x94e39882528dd3))))) (q (q (q (q (w 0xbb2390c75305d9 0x1d5c17647238eaa 0x1c9e3c8841885db 0x1062396c7930831) (w 0x1e6420c472f8f2e 0x10663cd84188e63 0x1702220c79d0881 0x1f6c2e047538fb2)) (q (w 0x1d56407866a8b83 0x19aa3abc8130cd5 0x20b4067466b9022 0x1ba641686e8819f) (w 0x8b2390c82d0e41 0x2084391422d9042 0x110641084408e47 0x1b923aac8210ea9))) (q (q (w 0x202c36646e59016 0x94e40582528d9b 0x1b02379c7d50de5 0x1dcc38346c18faa) (w 0x1b9e3b986e68e0f 0x1b42012c7730049 0x206439346d19032 0x1aee40d86ba8e4f)) (q (w 0x1cb236ac81b0da9 0x2054385472d9036 0x1dce40a87768e17 0x1fd23bbc8150f01) (w 0x20543a94781902a 0x1de640287788ea7 0x81a002c8050009 0x20143974207900a)))) (q (q (q (w 0x1b7e3e486de8e5f 0x1dea37ec7c90df9 0x1f243e3477b8f92 0x1b0e3e486c28f23) (w 0x1b8a398c7c90e61 0x1d9437f46e38eca 0x1c4e3b287128dff 0x1ce2370c7650dc1)) (q (w 0x108c00c47398eca 0xe361c680188847 0x621c7c38f0031 0x10a400c441d883a) (w 0x1d9644f80188853 0x623c9c8fb0031 0x23bc00c479791da 0x1e6e46980188f33))) (q (q (w 0x623cec9070031 0x23cc00c47c79216 0x1f5647e80188f93 0x623ecc8f70031) (w 0x210400c47db9172 0x6643080188feb 0x10b200bc0170859 0x34216480590fa)) (q (w 0x4e009842c801b 0x1702216c88f1009 0x5e43a945c182f2 0x1d9643b87648ea7) (w 0x1e5a3c9c8890f25 0x22043cc479790fe 0x1e6e43d879a8f33 0x1f1a3cec8950f39)))))))) (q (q (q (q (q (q (q (w 0x22143e447c7912e 0x1f5644587d48f93 0x1f6a3ecc8870fb1 0x20e43fa47db90f2) (w 0x6642c80188feb 0x1ec2402c41f135d 0x61c5ee47b18c02 0xa7c14e8ac49017)) (q (w 0xac41558185101f 0x128c1d584129023 0x4c00b89029027 0xb3240ac969001a) (w 0x4a40cc8370ea2 0xaf240dc5830b1a 0x10ec51b48218342 0x174c2ea860f0446))) (q (q (w 0x22ec1e188c4905b 0x12d41e2873e9073 0x1102420c4db09be 0x14e41ca808d0902) (w 0xc3442e44418c3a 0x12442d94861860e 0x22264dc898690fb 0xae2447c55d0d45)) (q (w 0x22e6601889f806a 0xdf45f682570436 0xe82469cc510706 0x12bc56148ed8eea) (w 0x14ac53048ef8962 0x23de5c084c291e7 0x23f629588fb8216 0x130a483cb4707fd)))) (q (q (q (w 0x29dc155490b9406 0x1b2a4d7ca4f1406 0x6e456246cb9692 0xcac4694a618366) (w 0x22e645c82ba91a7 0xa2e145827f0435 0x29c25a3c0ed0e7d 0x3240874a718ade)) (q (w 0x2d260db8c38821f 0x2f7608482c903cd 0x624562c2a11589 0x78a601c1e50596) (w 0x2b62628c17502e6 0x3ec06b4ad98b26 0x214a62ac0d9022a 0x315e44989690516))) (q (q (w 0x2f7638f86f517b9 0xd8262cc0ed0209 0x42c62dc06900c2 0x27d42d24c5d98b2) (w 0x146c2b78a7118bf 0xa8407682cc98c3 0x6d40d8872b06c2 0x7a40f381890306)) (q (w 0x319615182cc98c7 0x316c6314c6781da 0x15bc2d24c5b98ce 0x29aa634c51b18c7) (w 0x171c3aa4c6b8a32 0x4240f481e7058e 0x27044c584bc98db 0x16943e687cb1406))))) (q (q (q (q (w 0x31c633482cc98df 0x1d72639c0d91205 0x318a3aec319040e 0x2dec3924c638a3e) (w 0xdb41a1834717ba 0x31443b8836f0612 0x2dee37a8c590e3e 0x1062628c1b70bf1)) (q (w 0x1c7c62d4c7598b6 0x38c2674c778ea2 0x285a63dc55d18f3 0x164c40a4c7d8ab2) (w 0x5c3cd4c7f8b2e 0xb2a640c00d0026 0xe5c1ff4c838cc6 0x6d41674c8580e6))) (q (q (w 0x3400987c6990f 0x1f40634c8992de 0x1dc6194c8b8126 0x323e1ad837e991b) (w 0x286a5a3c0f1168d 0x32464818a1b81fa 0x133426783ad01ba 0x27043754c9389ce)) (q (w 0x1d444e089b6992b 0x16a24dbc7d70f96 0x1a444b54c978a52 0xc5a64cc60f0c2a) (w 0x81c3b143178eb2 0xeda103c2e506a2 0x50c269844d0066 0x1854347475981c6)))) (q (q (q (w 0x326e27384ce8ec7 0x1a043494c9d81c6 0x240a650c301193f 0x240a651cc8b191a) (w 0x1ab2652c0fb01fa 0x12ea653c245048e 0x323a654c389070a 0x1fec3114cab82be)) (q (w 0x88c21a8cad8e4e 0x183c6564caf8c1e 0x90c6418ca6995b 0x1b443994c83848a) (w 0x1c9c3cf4cb184ee 0x188a659c4870f3f 0x1ce420c4cb58446 0x91412182d0996f))) (q (q (w 0x32ee0c481e49973 0x7923b1c60f0ec5 0x1a5a65ec17502e6 0xe743634cbf843e) (w 0xbec64f4cc18c3a 0x330e163880c993f 0x17e2662c163191d 0x90c61c4cc7808e)) (q (w 0x1a40854cc9848e 0x130c1ce88ee9997 0x17d2654cca9097a 0x333e22f8ccd88c6) (w 0x21ca0eec1dd0215 0x331a668c32b0652 0x10d465a4045808a 0x334e2df85d0998f)))))) (q (q (q (q (q (w 0xae266ac47b0f29 0x18b44eb4cd78656 0x185430886aa99b3 0xd1434286ae99b7) (w 0x337e21f85d099bb 0x1aaa670c07307f9 0x338e2ba85a708ba 0x1a42672c34506d1)) (q (w 0xe41c64b5396a6 0x33a624283fe99cf 0x1d62675c62d0355 0xcdc63d815d09ce) (w 0x2e760308b9c98f7 0x12f263dc55d18f5 0x4c3c940cd819a 0x32fa676c00d002e))) (q (q (w 0x1a40f44cbf8446 0x1bcc0824cef8312 0x33ce072879c99e3 0x33d60858b8d03d1) (w 0x33de206844d0775 0x338a619c1631865 0x38c2694cf98cbe 0x339e0bd8ce699f7)) (q (w 0x1b1a640c8e31901 0x18f2363c431086a 0x15d435748039006 0x33fe14b885699fb) (w 0x340630786130ba1 0x159a681c6850d59 0x1a72682c4d10892 0xcd619a8d078c5a)))) (q (q (q (w 0x30a684cc8b0775 0xe3a685c0ab092a 0x1ffc3104d0d802e 0x202431e4d0f8e62) (w 0x254316823e9013 0x1a3c30d865c9a23 0x16a421a8a369a27 0x14a41858ce30d1e)) (q (w 0x42268acc690cfa 0x336432e4d1792fa 0xbec6724cd986fe 0x9a4136872899cb) (w 0x346e52588669a33 0x5c00680130f91 0x5744294d1d9276 0x347e36783ff090a))) (q (q (w 0x2ae62d38ab907fd 0x34863b389c10d5d 0x3154651c15d1945 0x214c13384a71a47) (w 0x2cc448d4d2584e6 0x34a60398b129a4f 0x2a8c6724d2b9236 0x2a9c0f34d2d993e)) (q (w 0x1b3c1ff4d2f86da 0x1c9465d873e9a63 0x19d44b94cbb8592 0x34ba69ac93d1a67) (w 0x42269bc1b1068e 0x1dac39086bf021e 0xd0c15083690ece 0x31da390c2fb0d02))))) (q (q (q (q (w 0x1bfc3c787211a32 0x167c398841907fe 0x14b429883490aea 0x20da390c0730a3a) (w 0x34ee50e8d399626 0xe4448d80730e42 0x38c26784d309ce 0x14a4298892d10e2)) (q (w 0x24044b388910a32 0x1a43664d3d8cfa 0x1cfc21884370312 0x1f4c6338b9d0b52) (w 0x209441387510dea 0x28dc30e868f1052 0x1b36134826d0e4a 0x316c412c61d0831))) (q (q (w 0x26644cf87190d1e 0xdb43b387690ed6 0x19f42ba856f0d9a 0x2872366cd2d0692) (w 0x34f469fc6cd18be 0x259c4488d350cfa 0x239449e89571202 0x24b464e88709a7b)) (q (w 0x327628c85290a62 0x180c6a0c67712c1 0x2bca6a2c9571a87 0x351469e4af38c6a) (w 0x2db46214d3d927a 0xb8464889c901ba 0x310e4e488930ad6 0x12fa648c77106d1)))) (q (q (q (w 0x2aec2d44d459406 0x6e60dc85f89577 0xbe46a3cb1506d1 0xd2c18487289a93) (w 0x2c541b6836f068a 0x348669083689a97 0x169a6a6cc7b10e1 0x352c29f4d4f9786)) (q (w 0x1cc39387310f7a 0x35460398b289a97 0x12ea66eccdd146d 0x1dac1b44d53895e) (w 0x352451b4d558d7e 0x32126acc52f1aaf 0x21c463d892d0d9e 0x9a413688531ab2))) (q (q (w 0x24044b3889104e6 0x1cc4ab860711ca 0xffc21c8d4a9ab3 0x3564589878f190a) (w 0x24044b388910b3e 0x1cc4ab860712e2 0x15bc2ba88e50692 0x1e5463386bc9ab3)) (q (w 0xe6c1ca87510dea 0x181c2d489070fae 0x1bb462e46bd80e6 0x31ec49683971216) (w 0x214c51b8d4910e2 0x2244139826904da 0x259c20c807312ae 0x1c6462d4c7b9202))))))) (q (q (q (q (q (q (w 0xdb43b3876b1332 0x1af423f841918f6 0x22442ba856f1ab2 0x181c4b8890112ce) (w 0x31ee472834912ae 0x106441b86f518b9 0x3526136826919ba 0x146c28f8d4d1259)) (q (w 0x224413988531a92 0x25cc4b8890112ce 0x1c6463a4d4d8cea 0x1dac5388c759332) (w 0x2c4c1b688370ece 0x353c219847b1a9a 0x181c48089671122 0x23941a4807312ae))) (q (q (w 0x2ca433a897318f6 0x1cc33a897318f6 0x2c4e69e893d1236 0x1ac2594c4370251) (w 0x21c263dc36d143e 0x139c6214d4d9a4a 0x1dac692836c9887 0x10644388c5d0d7e)) (q (w 0x259c44885270a56 0x1b0c68c4d259202 0x1d441b48c6705f2 0x18465487af0ee2) (w 0xe746ab4d5980d2 0x348c4388d5911fa 0x9a41368853094e 0x259c448826704e6)))) (q (q (q (w 0x32a2691cd251202 0x280c35f8b9d1996 0x348c1b687690ed6 0x15bc621892d1a4a) (w 0x259c44881cf0aea 0x324a621c8e50692 0x2a7a649c51918fe 0x28743318677185e)) (q (w 0x1f5c3e587511382 0x139c63e8c930b4a 0x24b42958d4c985f 0x1062649c971185e) (w 0x1f4c62e85a708ba 0x31ec3b5876f0d7e 0x22442938c9306da 0x24b4630890112ce))) (q (q (w 0x31bc1a48971185e 0xd246218c2f125a 0x25cc4b889571626 0x239449e8d3d0cea) (w 0x329463f84e29627 0x27045b882cc985f 0x1fa40f34b719332 0x324e1ad86b49887)) (q (w 0xffa691c6751279 0x1a52692c6f10f16 0x87410f85d30cbe 0x34f64cf898d0446) (w 0x3536194815f0eb1 0x14a4298892d10e2 0x34f43954d578a32 0x1f341a6834f0832))))) (q (q (q (q (w 0x241c2d486bd072a 0x9da6adc0730c0e 0x1d4469e89c11906 0x35763c787870f0a) (w 0x9da6afc39b07f5 0x1bac69e89991972 0x7926b0c1090dda 0x16fc0db85d516d6)) (q (w 0x35961fd83d11ac7 0x3c439f81890736 0x1ce46ae8d6101da 0x11fc3ca84190eee) (w 0x1cc3038d5b090a 0x1af45ee87d68e73 0x2f7603986070b52 0x187c1a6834f0e55))) (q (q (w 0x266438d868f18b6 0x1bb437586f1133e 0x10640858c5b8cfa 0x355c39c8bdd08fe) (w 0x259c44885750ade 0x181c58983631202 0x34d448d807312ae 0x12140b488528e73)) (q (w 0x21c46a783290eb2 0x14642948531125a 0xd3465d4d579236 0x2614076861f04a2) (w 0x2e74084868f0d56 0x1bd438f899f1382 0x16943eb87cd0f96 0x224433e87391aae)))) (q (q (q (w 0x181c589890112ce 0x34d448d807312ae 0x32ee28c869e8e73 0x2d243bb8b9d07a1) (w 0x1aa43ca86f514da 0x1af41ca87d70f96 0x181c55d89070b52 0x1af62b7857500e6)) (q (w 0x1af23f4c7e903c9 0x32ec48089671122 0x1ce44b8832b1a6a 0x2aee4ab8b131236) (w 0x214c66cc16319b1 0x99c55d8479090a 0xcac48d89691126 0x2aee589873912e2))) (q (q (w 0x24044b3889117b9 0x15bc2ba891b12ae 0xdfc68389d697bb 0x214c14b81631a0f) (w 0x2aec5ee8d57890a 0x246c4b488931976 0x1ce44b8832b1a6a 0x6dc0f24abb9626)) (q (w 0x1cc5e185a297bb 0xcac55d8cbb1aae 0x224c48d873912e2 0xb4239ccb1312d2) (w 0xd844124abb96fe 0x1bd44cf8c590d1e 0x25c2412c7d70f9a 0xa5c4b488931a0e)))))) (q (q (q (q (q (w 0x2a542e84b7f82c6 0x16fc54ac4310d1e 0x16a44b08cb3086a 0x259c44888250cee) (w 0x18403483e71202 0x350c64e867d00de 0x3140548b5516fe 0x214c14b84a702c6)) (q (w 0x25a4449805d00de 0x187454a482592ae 0x6243f485f8952b 0x3b40788361079a) (w 0x1ca23f4c1b70b7e 0x34f465c82d1069a 0x1bb43758c5b1332 0x1cc43bb87e90212))) (q (q (w 0x2dfe0db87950832 0x2dfc30e8a9515f1 0x327433b89610b7e 0x24044b388910cfa) (w 0x2d2257cc3e7127a 0x266453682d10d52 0x2dfe0db81090dd6 0x1e5420c87770fd1)) (q (w 0xa5c0b1837e8fd3 0x2de4241885318b7 0x18b44eb8b7f0fd2 0x146433b869d12c2) (w 0x2be44b8832b0d3e 0x25a44b388911126 0x15bc2ba83e71202 0x25c257ccd35127a)))) (q (q (q (w 0x327628c8c9d13e2 0x336614b84a719b1 0x15bc4128d4315f1 0x24f44ab8d350aea) (w 0x17e2412c7391626 0x16fc3018b4908c2 0x18d43554af9836e 0x1e0c1e64d078cb6)) (q (w 0x29b462e8af90bf2 0x16fc3eb87cb0dea 0x1bd45ce4783836e 0x169469ec7d70f06) (w 0x224433b8961193a 0x350c1f3893d1202 0x1ce4589893d12ae 0x18d43594739904a))) (q (q (w 0x123424c8814904b 0x30965368c249627 0x133c2688449076d 0x2600480dd193b) (w 0x12ec2e4c5c90d1d 0x1da43348a03133e 0x77c0ed836d146a 0x26120edc67d0692)) (q (w 0x76c3668c5f98be 0x16920edc5290692 0x266c6334d4388b6 0x106439f8c5d1aaf) (w 0x27a46544c5d8f2a 0x27a603080691ab2 0x42a6acc6710e71 0x35540844d5b9826))))) (q (q (q (q (w 0x2c5658a836c9abb 0x23ea6b0cb8d03c9 0x14645254d678a52 0x35ae33e8aca9ad3) (w 0x1fca6b6c00d076d 0x35c61658d6f8ea2 0x2a96298830d1549 0x1cc2584cb0906d1)) (q (w 0x1b326b9c5750ade 0x792366c6070e42 0x1bd438f8c7703ba 0x1c861348d3683bb) (w 0x34de2ba856f0f29 0x1bd438f8d1918d9 0x20dc41786690542 0x1e543418a711582))) (q (q (w 0x1b0c69b874708f6 0x181c1cd8395168e 0xd2455d80f101da 0x34c623f8d3098db) (w 0x35926bacc6d0c0e 0x2d1c0ee81890f1e 0x35d469b84190eee 0x3c430385750ade)) (q (w 0x77663683491576 0x26342ea81831805 0x20bc33387510e3e 0x300e3578ac1106e) (w 0x2a8451a821f146d 0x300c33186850d06 0x7743a3847b08fe 0x2aec07680f118da)))) (q (q (q (w 0x77630387210692 0x2d1c39f8d570211 0x118423d8abc8d07 0x34e453886b10f2a) (w 0xe6c1ca86831a6e 0x34623a3c3490c0e 0x1e1463b89c11a06 0x18f41e88b350f1e)) (q (w 0x34dc20c88070eee 0x15d41a486071ae6 0x1c846988c038ade 0x6d43a381b70c0e) (w 0x318c3ae4c7783ba 0x20d417187d3146e 0x18d432286b10436 0x99c32e865b0c5a))) (q (q (w 0x34c61b4836d043e 0x1c9434282a11581 0xe7c1ce86831a6e 0x317269ccabb01e2) (w 0x359c62ec39f073a 0x355e6308abb01e2 0x359a6b2c52b18dd 0x331c6424d67872e)) (q (w 0x1d344c6878b0ba2 0x1c9415082cb0e92 0x358c0c486830ffa 0x3c41cb86070b7e) (w 0x1eb438a4cc79576 0x1c940f382a11aeb 0x6243418183198e 0x3c41cb86071ac6))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c1b24cc79576 0x80c134831903ce 0x60c341875b198e 0xe5c3038d630312) (w 0x1752341cabb01e2 0x5cc0bc8cbd16d6 0x2ae423d8d4882e7 0xe5c0b985271806)) (q (w 0x11ec63a41798c0e 0xdb455c87670ed6 0x23ec29381791806 0x181c1cb817318c2) (w 0x25bc00b8c8882e7 0x1d6e1cc88fa82f3 0x31ba5b5c8370d61 0x310c2fc4c038a52))) (q (q (w 0x310e30185bf036e 0x2e360f38b8d0211 0x359c0b981b70d05 0x5ce1a4839711fa) (w 0x5cc07881b51575 0x1a0e15a869e82e7 0x2f1c5f4826316a9 0x16925e3c1631846)) (q (w 0x120c2d44be98a52 0x1e0c644c52718eb 0x15bc5bf80f10fd2 0x1e0e69e85a50aea) (w 0x86a3f4c5310b49 0xae25bfc28d0502 0xcd41aa4cbd82f6 0x19f435e8ac8998f)))) (q (q (q (w 0x38c07280189593 0x24645e388429a7b 0x2f1c4224d4990fe 0xe0a6b3c8811256) (w 0x19f469f4d77852e 0xf4c1ed8d0c9a7f 0x1d9c4cc82cc9a1b 0x2a941b486631af3)) (q (w 0x3741c74d7b861a 0x2a8e551836e9afb 0x35fe52683bb081d 0x2dc269ec0dd1a79) (w 0x1afc5b94b718692 0x1dc253841096e7 0x104401684089b03 0x36161dd84089b07))) (q (q (w 0xd245b8876706d9 0x36264cc82d09b0f 0x12f26c5c0dd09a1 0x36362d28a05940a) (w 0x30e244fc89f0575 0xbd460b4d8f8c6a 0x16944fa86aa982f 0x364633e86aa93eb)) (q (w 0x2c1a6c9c0731a9d 0x25c0a14d958c8e 0x18ac2ac869a9b2f 0x366e33687389b33) (w 0x367614180a90185 0x367e0718b570575 0x19f403986cd1a75 0x31b40da87468d9b))))) (q (q (q (q (w 0x24e447888830d9a 0x250449a890f00e6 0x1b366ac88d91b36 0x33742d2826d1a95) (w 0x1dbc4e087d314e2 0x11ec23f8d310ece 0x24dc3a38ab908f2 0x31dc0ee81b7036a)) (q (w 0x23c444188851276 0x1cc390893f1272 0x5cc1a489350c0e 0xa9436687210692) (w 0x1cc49c88f11106 0x250449a890f0c0e 0x5ce6ac88d91b36 0x24da0eec519099d))) (q (q (w 0x34fc68e86031516 0xe9426785190a92 0x211c25384130822 0x23c4441805d00de) (w 0x2a9443383e71272 0x27d2366c3490cfa 0x2ac31e84770ad6 0x347422b8a8b0c86)) (q (w 0x200463c855b0a92 0x9b442386d5094e 0x24e4441827304d2 0x19f4552886707ce) (w 0x180c49b8d2d0692 0x6c40f04721926a 0xc2c30e85cb146e 0x29c467e8af70d1e)))) (q (q (q (w 0x1dac4e0899f0e32 0x1c841b687670ed2 0x1b340ee8d2d1a7e 0x220c39c84f501c6) (w 0x219c0b9893911e2 0xd2449a867d154a 0x23ea0eecd5911b2 0x9a413681d91a72)) (q (w 0x6c46ab41e18692 0x1f4c67e8af71a2a 0x1da43b789c1133e 0x34fc0f0836d0ece) (w 0x19f429481db1a5a 0x77449041db8692 0x220c6cd894103b6 0x24fc46c893911e2))) (q (q (w 0x133a0edcd59126a 0x13d433d869f056a 0x24842958d1a83bb 0xafa0f0c51903ba) (w 0x11bc0d584090996 0x197432d862d0d32 0x123427a89c903ba 0x17e41de84108b97)) (q (w 0x2dec69787f300ba 0x16fc0db85cb04ce 0xd2449b848d0c06 0x25043378d1d10ce) (w 0x19b42ac85470aba 0x23c40e784f503ba 0xafa0eec9351272 0x32343e445cb866e)))))) (q (q (q (q (q (w 0x322c0d585cb01b2 0x172e31684a702ba 0x23f469c81b518b9 0x219c6b2857513d2) (w 0x211c253865d0b96 0x99c139826904da 0x24e44788883039e 0x24841a48c61126a)) (q (w 0x784336894103ba 0x236439c817303b6 0x7542eb45cb9ab2 0x12ec3348665146a) (w 0x34dc62e86c7086a 0x16942d4873f0aea 0x1f4c6338ccb173a 0x2664501898d0d7e))) (q (q (w 0x1d9c3b4876b0ede 0xd2463085cb06da 0x774490866d1282 0x23c4441873903c2) (w 0x356446c89351272 0x1f5a0b9c1db02e6 0x169456485cf16d2 0x219a0edc6bd120e)) (q (w 0x76c28c85311a9a 0x167448784f9090a 0x24d449c88f11106 0x76e0378d5902e6) (w 0x13d449085290f05 0x211c03781db07ce 0x24dc30181b7178e 0x24ec33d866f1462)))) (q (q (q (w 0x24e44788883110a 0x5cc16b8d59126a 0x33ac15c41db8e72 0xcac0eec69d113e) (w 0x73c0ed893f03c3 0x1ce40b982d71ab2 0x76e0388ce882e7 0x33322e5c3ef0211)) (q (w 0x18742e845cf8782 0x112c1db46bd872a 0x1c8666785a68d9b 0x19843f28a650975) (w 0x10c430e8a950ba2 0x18741ce89888e73 0x16a23a3c99f1406 0x6f416547839a86))) (q (q (w 0x6fc1674989868e 0x1ca439286c3168e 0x117422c85f493d3 0x1e6a390c7211517) (w 0x18fa55cc07500f6 0x9c061463f9002 0x9c41b74801818a 0x2da61cf84c29593)) (q (w 0x15925bdc3070d21 0x18822b2c569083e 0x6aa2b4c6d10ff6 0x13d433d4c5d8756) (w 0x31de24285a698db 0x30c0628027013d 0x27e24585ba804f 0x1d544174ccd8b1e))))) (q (q (q (q (w 0x33a623683e4999f 0x1a6a675c54f09a9 0xe40d54d158c4a 0x197c33284c09a37) (w 0x1f7c41a86ac8983 0x34c6313865c9a5b 0x136a55ec3c31579 0x27cc26d4d398cc2)) (q (w 0x18b435149f38b4a 0x2f3c1aa837c9a77 0x350e33089f29a7f 0xeb462e4d4b9596) (w 0x1adc3ba83a298bb 0x26864d086968eeb 0x177a6a6c095018d 0x2d026abc629034a))) (q (q (w 0xe5c2614b418c36 0x366e1e184de9ab3 0xcc46d0c55d0d3d 0x2b8657085a49b47) (w 0x210407780f306c1 0x17d26d2c7950832 0x17e26d3c4df13fe 0x242c3c34da993fe)) (q (w 0x436086812a9b57 0x13c46d6c3ab0999 0x36c627284ce9b5f 0x2f9e4ca8a6d17cd) (w 0x19726d9c54f0d45 0x2fdc3564db58946 0x36de60a84be97ef 0x30da6dcc56b130d)))) (q (q (q (w 0x12cc4f94dbb81be 0x36fe28e856d1b7b 0xc2c65fccbf06dd 0x319c0de8ac49b83) (w 0x16ea562c2d1059a 0x37162758dc38946 0x371e282850b0979 0x28a26e4c0f509b9)) (q (w 0x33c43a14a2985aa 0xc146e6c2ab1b97 0x374633e87549b9f 0x133a6e9c6f50209) (w 0x4126eac4cd006e 0x37662958dd791ee 0x26b26edc5371765 0x377e3dd8ddd8dea))) (q (q (w 0x23c41c38389170d 0x378629584c2970f 0x378e2b983491371 0x1ad26f2ca570555) (w 0x13ac2d94de78c92 0xeb426a4de98946 0x12a42dc4deb81c2 0x37be05881589bdb)) (q (w 0x1ad26e8c29b1ba1 0x5626f8c6470b1a 0x6a26f9c5bb08d6 0xcc434f4df5846e) (w 0x37e61d584d09bef 0x1ad26f7c58f1bdd 0x166435a4dfb8b22 0x360c6c24dfd8c8e))))))) (q (q (q (q (q (q (w 0x128c275862b1b0b 0x2f543f34dff9b6a 0x380636b87e697ab 0x1cec1554e03855a) (w 0xb5c15d4e05901a 0x38263aa87489c0f 0xda43b48a031bc1 0x13cc40b4e0b8692)) (q (w 0x383e14a81fa9c1b 0x195a682cd05099d 0x35e41b44e118c8a 0x384e33e8a1c9af3) (w 0x2cd270ac78b07f5 0x1d5270bc7f10f1a 0xc345d94e198536 0x38760b685b89c37))) (q (q (w 0x16ea701c1871c05 0xf842714e1f82ca 0xc1c4c943e181fa 0x388e24e85bc9c43) (w 0x12fa712c1610b6d 0x205a713c3850712 0x153c33d869f056a 0x1a7415985de9c53)) (q (w 0x189431583b68567 0x38b603881089c57 0x38be3f98751153d 0x196a524c1b71491) (w 0x3d40844e31852a 0x2e1e3388b869c67 0x31f271ac73304e9 0xc4c1554e3789ce)))) (q (q (q (w 0x2be05781589c73 0x286a223c4470d45 0x125c2da4e3b8b16 0x2e1e5c389009c7b) (w 0x38fe0b683290279 0x28a2720c5910b71 0x163c2dd4e438656 0x391e2c785b49c8b)) (q (w 0x12fa724c5810a2d 0x160c28b4e4b9bca 0x393e22184cc9c9b 0x387a728c3490599) (w 0xd040aa4e1f8b22 0x2dae3a88b6a9ca7 0xaea72ac9f70d61 0x25c0634e578cf2))) (q (q (w 0x30aa72dc4a11cb3 0x123432d4e5d866e 0x39861d584089cbf 0x1952731c3d3091a) (w 0x191c32d4e658c96 0x17846fa85dc9ccf 0x39a62a784cc9beb 0xda2264c4c90bc1)) (q (w 0x1f42054e6b860e 0x360c22583ba9cdb 0x12446ca4e6f8812 0x26f41674d958836) (w 0x3400b87989ce3 0x309a739c92b0026 0x86c5ab8e7586ba 0x4ea73bc28f0506))))) (q (q (q (q (w 0xae209dc555012e 0x9e45124e798342 0x11bc02783e4944b 0xeea73dc4090826) (w 0xfea73ec0370996 0x39fe61f83c303a6 0x3a0621f85050831 0x3a0e1a6834f146d)) (q (w 0x3a16294867d1349 0x8d4743c0390351 0x38b2744c5df0bba 0xcdc42f4e8b81ea) (w 0x7f412a81f89d1b 0x3a462478c409d1f 0x3a4e294867d13e9 0x35a74ac3390d41))) (q (q (w 0x150c72440d781ba 0x3d44de82cc9c93 0xaaa74bc9951332 0xc4c54c480f901e) (w 0x1cac4044a998cfa 0x285e2a68a169d33 0x3a6e1a48573150d 0xb3c74eccf10e9d)) (q (w 0x1682750c0f51d3f 0x14a44f94ea38f96 0x1ec625687b09d4b 0xf0c61f89ff09bd) (w 0x3aa628c8bf89d4f 0x3aae298830d1595 0x2c526aacd550209 0x272258ac06f04e6)))) (q (q (q (w 0xe5c2ea4ead89ce 0x284e50984da9d5f 0xb3a758c06f0215 0x19c44414eb381ea) (w 0x2c3658684da9107 0x137a75ac1a116c5 0x5d47504eb781ea 0x5d6448888302ee)) (q (w 0x5de31a856b0d69 0xed2441cabf0d59 0x1ecc6e448918896 0x19f42b986aa9d43) (w 0x3aee29489be9d73 0x2cba75ec4850b51 0xc6c73c4ebf8c82 0x2fbc5aa4ec185aa))) (q (q (w 0x134a5f7cd3f179e 0xb6c33d4d3f8756 0x397e3238e5e9d87 0x2c3a762c2f514d5) (w 0x3a72763c5730786 0x13142ee4ec981ea 0x3b2e23385bc898b 0x3b3625184f10b79)) (q (w 0x338c22c866115a9 0x3b4652b84bc9d9f 0x1b2a54eca9d1b69 0x11a43274ed38a52) (w 0xed276ac6550cba 0x127432e40398072 0x154c2234ed78c56 0x3b662728816888f)))))) (q (q (q (q (q (w 0x1d4a76dc33114a5 0xe2c2e047538716 0x17062248e7c8717 0x204a71dc4eb1c75) (w 0xa5c662481389e2 0x393e2228e4e998b 0x398a09dc16b0275 0x183c7404e6389ce)) (q (w 0x20162a388049cfb 0x1d1a740c4f1102d 0x109c6ca47478a66 0x32163038c849b2b) (w 0x358a54ac4331529 0x14cc39c4d638c06 0x2d263018b488e73 0x3302714c4f31c51))) (q (q (w 0x10cc3634cc18a66 0x22c404088528d8f 0x22c403c89029dbb 0x1124226813e9dbf) (w 0x146c29384189dc3 0x2b7e2df8ade9dc7 0x78a6d0c3371b41 0x180c66482511aea)) (q (w 0x1c5a664cb49036e 0x35d60c3829b0a22 0xe8433f84b10ead 0xfb421d8cb50d86) (w 0x17542e9882d0042 0x78c02187450fce 0x1dec3fd8d7503ca 0x2be45c387290da2)))) (q (q (q (w 0x16fc0db86030bf2 0x18440c3829b1992 0x1d5a664c1751692 0x1d5a25bc687096e) (w 0x1dcc34083a111de 0x5d421d8795195a 0x1adc25788ec9aeb 0x35d434384b70eae)) (q (w 0xfb421d82231992 0x1d143f385d50ba6 0x2d243088af9170e 0x17e40f2804303c6) (w 0x5d42df81b70c06 0xb941a785688877 0x1d8c34789850456 0x1ecc3ef899f106a))) (q (q (w 0xe4c1cb80f5130e 0xe2c40644b782ea 0x3dc16283610717 0x136c4c283c50786) (w 0x2e1c4ca89c109b2 0x12dc34942c582ea 0xe5c1cc82c5103a 0x8ac74c42c5895a)) (q (w 0xefc1e182e5069e 0x1aac66d868f0d26 0x270441384d9130a 0x12ec3d28a65132a) (w 0xb160ba84ad058a 0x12ea25bc18f0559 0x15a6256839715ae 0x1972343c1750ee9))))) (q (q (q (q (w 0xac23a2c62d051e 0x146417a84bd14ae 0x23a23bac69b0d3a 0x2b5e2b988ed8cda) (w 0x2fe26bac1b7059d 0x2e144c34e9981ea 0x13dc46d8ad7170b 0x277427788d901ea)) (q (w 0x152c52549dd87ce 0x3b9e61581729dcb 0x1752774c67111b1 0x29b43c587e31cfe) (w 0x12b458e87a50f56 0x19bc46f4e7f8b7e 0x26644ca8e709dd7 0x6dc777cb831ddb))) (q (q (w 0x2b5c44d866f11be 0x236407a8e2911b6 0x30fc46e4ef18ce2 0x7ec0fe81af0342) (w 0xff431a8af49de7 0x23742df86011b4e 0x17455c80dd1042 0x3a2c41f82951de6)) (q (w 0x1edc37a878b0fde 0x237c1e184df0f76 0xb64636866f11aa 0x236456b80f51de2) (w 0x2ae6714867111b6 0x1ecc5018eb51801 0x23541e184ad1b92 0x19c44ee88df11b2)))) (q (q (q (w 0x235c16c867b0cde 0x26c46e44af59572 0x1cc4d8c3c3020e 0xe4447d4e2981ea) (w 0x1044204851900ba 0x2b5c46d84a30b66 0x37244c383bd0ad6 0x38a446a89dd1bbe)) (q (w 0x3d42568af51136 0x3ba47758ab911ae 0x177c224803893bb 0x2ae63128d150bba) (w 0x2b5e1568e010ba9 0x16dc2dc84a309f9 0x377e07a89e095eb 0x19a43498b2117e5))) (q (q (w 0xb9c1654e018cc6 0x2d2c2fb4e8b85ca 0x3ba612382451697 0x16fc2fac3c30be9) (w 0x33b64aa8cec9de3 0x3bce25184f10b65 0x16f277ac0ef09b5 0x128c278855102da)) (q (w 0x3bc1e48ac29def 0x2b0e0ba898709b2 0x1f0e39687c30af9 0x137277cc90912da) (w 0x265c6e44efb8786 0x30fc6b782ce932f 0x35f60728d7c9dfb 0x3bfe07b82a3059d)))))))) (q (q (q (q (q (q (q (w 0x280c2998b3f0975 0x8740cb4b3f933e 0x3400b87f4832f 0x16da780c8510026) (w 0x15542dc4ecb9d96 0x142c2d04f03893a 0x139473445078a0e 0x12c02784e29e0b)) (q (w 0x39b61d68e6c9e0f 0x28da784c16502a5 0x3c2e0ba85770af2 0x1692786c29d0555) (w 0x301a787c5a70866 0x5d44084c0782ea 0x29860ba8a609023 0x1ada416c1751059))) (q (q (w 0x5d400246b782ea 0x1aee0ba86ba800b 0xd82477c17511dd 0x5d439f436182ea) (w 0x1b0e0ba86c28e7f 0x1caa394c1750e51 0x5d4392472b82ea 0x1b460ba86d08e4b)) (q (w 0x210236ac1750da9 0x5d4654484182ea 0x33760ba8cdc9953 0x346251bc175146d) (w 0x5d46584d1982ea 0x1d760ba875c9963 0x2d1a103c175040d 0x5d44f44b4782ea)))) (q (q (q (w 0x2b160ba8ac493d3 0x3a0a6d2c1751b49 0x5d44074e8382ea 0x203e23c865c82eb) (w 0x1c4636187110381 0x1ca2788c72f0f7d 0x9c451b4f138d86 0x61c4524f159966)) (q (w 0x121442a4f17926a 0x193c32b4f19923a 0x3c7664888369e37 0x3c7e11b822f0cad) (w 0x3c862b6851b1b19 0x19b4791c66f12c9 0x3c9e07a8b849e4b 0x5c00680130fb1))) (q (q (w 0x12643294f299292 0xd8420c4f2b8c56 0xdbc1a18d189e5b 0x2ff46024f2f86d2) (w 0xabc2e284c0980b 0x5a41bf42af8cce 0xb3c33385f68983 0x3cc63a885c594da)) (q (w 0x18e41a7888315b9 0x189432e4883837a 0x3cd60c382ac9e67 0xae0fd802b03e9) (w 0x14ee39387bd0a75 0xcee10482130675 0x3cde2b8856d0f29 0xb3279cc3931e59))))) (q (q (q (q (w 0x177a79dc29b01ea 0x185c21085dd0072 0x1e543bb83ce8073 0x3cfe126863c9e7b) (w 0xb127a0c66f12d1 0x2b72162c67d0ae6 0x301c3564f43836e 0x186414b8a2a9e8b)) (q (w 0x28ae30b84270842 0x100c51584f30071 0x194c74382d70cf6 0x186410785dd0bbe) (w 0xe442614a2b8c2e 0x255451589689e8f 0x3d2633689689457 0xaa41a6822b1991))) (q (q (w 0x2664527829b1e86 0x26342e9871514da 0x180c2df81870e2e 0x2f565ea85d29e97) (w 0x109c21586711a39 0x3d3e4b48f4d8842 0x3bb416886a91871 0x79c38a899914da)) (q (w 0x6dc30180f500de 0x108413382971e02 0x28ac457842b084e 0x10867a78f4912de) (w 0x1cfa213cf4b03c5 0x141451b442b8092 0x108614984209457 0x1086210866f12bd)))) (q (q (q (w 0x2022780c0f51dd9 0x10844b448098e56 0x3d3e25a87548843 0x3d464a484a90ca5) (w 0xbc602b805305e1 0x3d4e01b80d3071d 0x361e2b980f51b0d 0x3d562b98de309bd)) (q (w 0x21427abc5510b71 0x28642ef4851852a 0x185c10c821512aa 0x28666388dc88433) (w 0x174a638c54f1ba9 0x26727acc2250456 0x94451b4f5b81ea 0x18041cb8b2c9ebb))) (q (q (w 0x1e2c79d88c90432 0x37243dd87b70ea2 0x246425683c30692 0x13b427b892b1276) (w 0x238c30b861909e6 0x3d244b789690842 0x214210ccf4112be 0x2464300839703b6)) (q (w 0x24ec3b584ef0f12 0x257c1338d8706da 0x108447183491e82 0x2554277803890a3) (w 0x99c6c388511276 0x24ac21088e31292 0xbdc181872a8073 0x25bc10c803890a3)))))) (q (q (q (q (q (w 0x24ea01cc9691e92 0x252401c84e91b0e 0x108447182670432 0xe67a4896f12d2) (w 0x293c10cc4b713d1 0xc0c07681bd1332 0x28d43b3876905ee 0x18341b68a0b133a)) (q (w 0x3d044af826711fe 0x255414d842111c6 0x7b416c85df1192 0x238c1a486170cf6) (w 0x25a47a4896f0072 0x61c21340398842 0x29820f6c603036e 0x2cf2213c29d053e))) (q (q (w 0x1cfc69b460d8a52 0x3d342b98abc9193 0x1cc7a0895f0c0a 0x185c30c8b2b1232) (w 0x194a457c039115e 0x185c30c88af094e 0x854210820f0532 0x185c30c8f510072)) (q (w 0x108410780390532 0xc2c51b4039842a 0xe44b4420f85f6 0xe47a4896e8073) (w 0x19fc290868e8073 0x10860db82ca842b 0x3452457c3411bf5 0x13c451048e38a9e)))) (q (q (q (w 0x24663028e7e91ff 0x1952495ca8d1e75 0xe601c86170c32 0x378c4de88190d61) (w 0x185e2b980f50692 0x2b0230cc17f03f9 0x378c7aa89bd0be6 0x3d41a486170ae6)) (q (w 0x25dc33285f49277 0x3ae441887b50fda 0x2d9c1fb49498ae6 0x2e7436149558ba2) (w 0x25a65f386ea92bf 0x20664dc89bd1031 0x25be1a480f51c26 0xaa24bbcb211639))) (q (q (w 0x2a9c0f44a35830e 0x35bc2fd4a6186de 0x2b061cb84be957b 0x1c92590c06b168d) (w 0xbd41554b2d968e 0x39fe2b98eb696cf 0xffc2ea805d0c31 0x3ade1a08a708c33)) (q (w 0xb2a7a0c29d0551 0x18dc3554f498542 0xe5c4d74f4d8aea 0x162c27285b49ea3) (w 0x14846a94f5f8aa2 0x1b443fd4d53872e 0x60c13681e89ec3 0x1e7e3cf84889ec7))))) (q (q (q (q (w 0x3d960c4839f0ba9 0x16a27b3c5790831 0x3da623f83ff0872 0x1cd27b5cb470209) (w 0x9d403580630d76 0x2c462758b108d77 0xffa7b6c5330d1d 0x6d439f4f6f80e6)) (q (w 0x3cc1b04f718e4a 0x149c51b4f7381de 0x3dde29385a89eeb 0x3d402180411759) (w 0x16dc25284fc8083 0x1b5438744a58b72 0xd14394470f8382 0x12b459f4bad8696))) (q (q (w 0xac40c088109ef3 0x3df632f85f69ef7 0x2b7263ac52d18e9 0x17da7bfc36703a2) (w 0x17427c0c24904a2 0x3cc0834f83995e 0x3643c94f8580c2 0xf2c26e4f8781be)) (q (w 0x12ea7c4cf7306c2 0x14f266fc39d19be 0xf927c5c72f0f7e 0x10340628471014e) (w 0x103425184fa88e3 0xef45b08f8d881e 0x16446f64b6189ae 0x3e4630f86909f1f)))) (q (q (q (w 0x3cb27c9c39d0975 0x6dc5a48eff0c22 0x3a361958e8c9f2b 0x3e5e2a285551901) (w 0xd427cccf731dc5 0x1a0434843518ec2 0x3e6e1a486ac8ec3 0x65e0f2819703cd)) (q (w 0x117c01083ed15a5 0x261c6e384dd020e 0x12b425e84bf0872 0x2b4e2c88af487db) (w 0x15e433e8f790831 0xefc20c4f9d8aee 0x3cc0778f730d0e 0x62c1584f9f870e))) (q (q (w 0xc2c7c84fa18606 0x2b4e0b08ad29f23 0x1d827d1c2a10e51 0xefc796476185f6) (w 0x184c4064fa58732 0xc0c1584fa78c2a 0x6044d54fa98302 0x1aba7d5c1870536)) (q (w 0x169a7d6c68505ca 0xefc1d14faf88b2 0x1ef43df87270ef2 0x1e5229ec4390a7a) (w 0x21aa393c5330a42 0x3d023bcc9430aae 0x10e434347bd85fe 0xdfa3dfc4bd097e))))))) (q (q (q (q (q (q (w 0x93c0524f418662 0x93e331868e814b 0x3e927d8c32b1855 0x2bd27d2c393078a) (w 0x1740f34fb382c2 0x60418782b09f6b 0x6dc353838a9f6f 0xfea1c5c2cf059a)) (q (w 0x7a2032c3c500ca 0x11bc3294fb98452 0x3ef6353880c9f77 0x3ef4632c0f718c9) (w 0x19cc4624fbd8546 0xe41aa4fbf919e 0x86e01c821a86ab 0x275a541c0391505))) (q (q (w 0xe458c49d78072 0x2cbe01c8b2e9633 0x2d5a19cc0390671 0xe45aa4b578072) (w 0x2ff601c8bfc96ab 0x277a583c039160d 0xe461149df8072 0x311601c8c449847)) (q (w 0x2b1a624c0391891 0xe40064ac78072 0x234e01c88d2801b 0x4a145c0390515) (w 0xe400b40138072 0x206e01c881a802f 0x35b266cc03919b1 0xe46cf4d6d8072)))) (q (q (q (w 0x2f1e01c8bc69b3f 0x2fba5bfc03916fd 0xe46634bef8072 0x343601c8d0c998f) (w 0x39da512c0391449 0xe474a4e778072 0x3afe01c8ebe9d2b 0x203201cc0391809)) (q (w 0x8ac3104c058542 0x3f0e1158e829f83 0x1f6a602c6811809 0xd1c39447db801a) (w 0xc5e36883169f8b 0x117c7e3ce830f85 0x3f2e6668c809f93 0x37b27e6c34f1e15))) (q (q (w 0x5c3ce4fcf82ca 0x5c00987d49fa3 0x19245aa4fd3801a 0xca40b68a289fab) (w 0x3f5e5018b1c9453 0x3f6622f845b07ed 0x3f6e1498bcf1889 0x21a27eacfd506f5)) (q (w 0x2ff27eec15f02ce 0xa4c35a8cab0c92 0x18a41aa4fdf86b6 0x5c00987da9fc3) (w 0x32f46638a3e8fb7 0x5c3b24a3f8656 0xd7c6f34765801a 0x174a7f2cac71fc7))))) (q (q (q (q (w 0xd7c10d4fe78b7e 0xee049803a9fd3 0x3f427f5c3070d2d 0x1ca27e8c00d0026) (w 0x216a7f6c2f70606 0xf1426e4fef861a 0x3fce0bd82bc9fe3 0x1ad22eac5bf0ba9)) (q (w 0x3e47f84ff586be 0x3f967f2869e9fe3 0x141429485330f85 0x3fe619c869e9fef) (w 0x86a7fdc05f0211 0x86a7fec27d0512 0x4f404a8fff822e 0x397a800c3390286))) (q (q (w 0x96456350039ffa 0x1264795869d0cba 0x1e42064f2b8c56 0x401e1cf873ea00b) (w 0x1efa804c5911fc9 0x62c154500b8046 0x4c3b2500d8606 0xa4c73d8c2c8ecb)) (q (w 0x146430d8bcaa01f 0x3b0451281fc9797 0xa144eb4ec18342 0xc7c5128c44a023) (w 0x9340e04a25865e 0x3ce61cc8f388383 0xfb2809c61f0321 0x337a80ac4bf072e)))) (q (q (q (w 0x405e4c68a030b7e 0x16e280cc2290551 0x329c1b3501b8922 0x407e1498b18a03b) (w 0x193a810c16110bd 0x8940ca5023891a 0x40960b38fda844b 0x2fcc29b83131821)) (q (w 0x3bec4ff8c3e9823 0x409e60588ba93ff 0xc5a814c66d119d 0x10e47c5502b8456) (w 0x19f41868b4ca05b 0xe740468a10969b 0x3ce425f502f8a6a 0x3f6e4f18fdaa063))) (q (q (w 0x15a4249807110a5 0x15142aa8479102a 0x15ac2db85bb0a32 0x12e40b084fd12de) (w 0x2bda819c91b09ae 0x40d6186853712ee 0x7e4068804b01fd 0x35143a450378582)) (q (w 0x3c2a81cc4ad1a8b 0x3b7c0fd503b8542 0x45c06a903d9ffa 0x383a81fc893039e) (w 0x4f4228809d0102 0x55a228d03f0272 0x21c2820c25d04b6 0x3f6c4725043969a)))))) (q (q (q (q (q (w 0x12b42b98ea49fb7 0xae40bf8a5e9d4b 0x40d48198870a08b 0x3572819c4ad1236) (w 0x2d5c13e81fb00ba 0xeea6aec89305ea 0x15c2068ee19dc2 0x114406880ff1dbe)) (q (w 0x260c81b903f0332 0x3ac0e784a31aba 0x170c26b84b902c2 0x41045ab40578692) (w 0x3fc06880d50576 0x25bc2b5805700aa 0x135c819889302c2 0x252c7ed84ad2086))) (q (q (w 0x15644980eb1d4a 0x124402bc5451029 0x3562dd85b71e06 0x35207fcbf5097d) (w 0x12e427e896f0ad6 0x562228c16109ae 0x2d5c6ae825d04b6 0x45481e4fdb9126)) (q (w 0x40ce44981cf022e 0xb040fc80d91dbd 0x3e3281ac983039e 0x3b7c48182f11dc2) (w 0x55413082bb01b2 0x5840e7903302a6 0x170c26b84b91306 0x15ac7ed83630d4a)))) (q (q (q (w 0xd240b080f512de 0xa8c80384be84c3 0x12b42df83cb0eaa 0x2b9448142f19406) (w 0x13741788961038e 0x1d3c66087df0f2a 0x9840d782d10e92 0x15dc2bc8fdb1306)) (q (w 0x114407a896f0ad6 0x19f45c384ad02c2 0x3d475242618692 0x984228c94b05e3) (w 0x156256904300aa 0x239422888932049 0x13f406a405580aa 0x135c25c81610b22))) (q (q (w 0x3c0c6ca805684c3 0x39d410d445195ea 0x5842c884509ceb 0x170c26b84b91dc3) (w 0x3f6e02a89730d12 0x12fc803cb811359 0xe447c65025895a 0x7348128edf00b2)) (q (w 0x12e4160903501b2 0x1664c181cf09ae 0x3d46e485cb0b51 0x242c37687b30f9a) (w 0x14a4256891b072e 0x370451b45cb9296 0xd0c4cf8cc10ede 0x2aec7c6c6ed0de6))))) (q (q (q (q (w 0x7d402e81af0212 0x3a3e13e82411d1e 0xef46d4cda91b91 0x35fe0fd8d7f035e) (w 0x7ac0848f8d1ab9 0x3a3c0cf8d7f00ba 0x170c25684b904fa 0x16fc4498b570482)) (q (w 0x15c46df867312c2 0x7ae29484ad13e6 0xde414282791ce9 0x2394194835b02be) (w 0x16453d8c729abb 0x39d40cc82890582 0x7ea02cc9831126 0x3b7c02c827d0386))) (q (q (w 0x7ac4c18ae51206 0x73c25c84fb01ea 0x172c4a584d7170e 0x25cc4498fdb1aba) (w 0x2e545f9405580aa 0x7ae8038bf280b3 0x29ee43885cb895a 0x9ac1b5405580aa)) (q (w 0xa4c7ea86b486d7 0x31ce25485bc972b 0x25c26aec58f1029 0xe747c54d7f94fa) (w 0x3e366bf894a9d1f 0xb427eac58f2035 0x26641a48c650856 0xe7c37587c30f2a)))) (q (q (q (w 0x3c9c812810508be 0x21c429a8523171e 0x10ae5c380f51f1a 0x2e5a7c6c64b0cb1) (w 0x10ae256842b01ea 0x261a7edc5951029 0x21c2819c5731bc6 0x292e28c852b1496)) (q (w 0x3d481ac4ad172e 0x3552215c9710856 0x278c721503785ea 0x292c4f9503d91ca) (w 0x12b451f89730ae6 0x410625689f2a07f 0x25c481e903f11c9 0x154215903d81ea))) (q (q (w 0x10ae02e8aba80ab 0x10ac1a48dfb12e5 0x7d40d7825f04b6 0x224c5ab827d03fa) (w 0x40fe02689028857 0x10ae0d0842b1cf1 0x280c37987df07d9 0x29ea821c7490e9e)) (q (w 0x3d44a589570856 0x3d42948ba08857 0x10ae02a842b208f 0x41265cc805d1d81) (w 0x12b451488710a6e 0x2e52825c9571126 0x41044b9856b06b6 0x412c4a585291d4a)))))))))) (q (q (q (q (q (q (w 0x10ac47280551126 0xcdc15c442b81ea 0x40de81b82b8972b 0x1f1481b83490af9) (w 0x117c29a85230e5e 0x12b45c78b971e4e 0x335c472457d90e2 0x2e1c2ce8b950afa)) (q (w 0x15f64b889570342 0x21c43e2c52b172d 0x255c2568e5d172b 0x3d42be894b12e2) (w 0x39e202ac0550856 0x7e40fe8255158e 0x15f61a48d548857 0x39e617a832b11ca))) (q (q (w 0x258281bc3c3171d 0x25dc34950418ce6 0xb1629482c492ef 0x247a825c66d129d) (w 0x3d477d504d8cda 0x41463368974a09f 0xb14829c66d12b5 0x29a421550559286)) (q (w 0xbc4488442b8342 0xfdc31a8b2a94d3 0x18f2595c3c31de2 0x201c3568b570482) (w 0x14843988e8310da 0x37244bb83bf0a6e 0x2cac792888b0cfa 0x2d4c30d861f0c3a)))) (q (q (q (w 0xbd43378b87095a 0x413c4b14977872e 0x1e2c3f1882712ee 0x29944ca8a6d1382) (w 0xe5c25f87a50f56 0x15f24bbc66f095a 0x416607a905785ea 0xc9c0fa817d1889)) (q (w 0x247c82c88d50526 0x15415c866d12ee 0xd9c1118ac492ef 0xe6457f803d0692) (w 0x12fc34883291f0e 0x1d44501899f10d6 0x1eec3d985370ee2 0x19f407a8efb1bbe))) (q (q (w 0x244c4ac895b12a2 0x2b1617a8b87095a 0x3c927c3d04f1289 0x413e16285291bbe) (w 0x25d44b183c31745 0x1e944ca8f87209e 0x19b42568397097e 0x29a448f4ba38cde)) (q (w 0x2b144bb8ba3123a 0x19b433782b9057a 0x1d24166497780aa 0x2b1607a8cf094d3) (w 0x1c4c35681c105a5 0x187c30e84191d06 0x261c2ec83bf0aee 0x27043f18ff11b92))))) (q (q (q (q (w 0x1eac3338751132a 0x12fc52f87af0f4a 0x3d43d88f250cfa 0xe5c0bf8b87095a) (w 0x258c07a87b08383 0x706337817f0382 0xa8c389cac50cd5 0xf242bb84191f12)) (q (w 0x3d42568dc9130e 0x3e6c46a4ba38cfa 0x148430f8a29180e 0x12f42e982a110c6) (w 0x26343aa883517e6 0x2e8c3d987df1406 0x16fc52f839d073e 0x247448f89150cfa))) (q (q (w 0x2e1c0e784ad0382 0x19bc336897702fe 0x6fc8184ba380aa 0x319c16885790aee) (w 0x28a446e8349143a 0x280c41a8beb10d6 0x1eec3d987df0ea2 0x254407a867d1df6)) (q (w 0x2e8c489895912b6 0x2e1c256866d0cde 0x73c0e04a1d80aa 0x41320e0c97700aa) (w 0x247448880f51d4a 0x70650e80550382 0x704489905512b1 0x19ea0e0c055143a)))) (q (q (q (w 0xe5c812497789f2 0x28a64fc8dc8943b 0x10644cc8fbd06c1 0x14142bc86eb0796) (w 0x3c9c4d68b8f172e 0x2e8e1cf80f5095a 0x19b448f9025073a 0x33c633789150b7e)) (q (w 0x2e5c1e485230f85 0x3d42568f27171e 0x28745c38cf09f0f 0x415c46e4cf180aa) (w 0x3fc607a89f10d3e 0x3fc453e8f8710d5 0x377c25f85190872 0x3bec3d98a030b3a))) (q (q (w 0x12b407a866f12a2 0x704678891312ee 0x1545c384d70972 0x177c01b88908383) (w 0x68441080378bc2 0xaf2678c4b91123 0x33c40e04f87806e 0xf2c0df87b88383)) (q (w 0xa846678d028f73 0x302c0e04ccf8d0a 0x12348024cf180aa 0x28145f44ff187ae) (w 0x3c2a502c529095a 0x2e5c17d830b0a66 0x401625682411aaa 0xd84562874f18cd)))))) (q (q (q (w 0x40c41cf9044a063 0x2e5c25685330832 0x16fc3dc900516ae 0x15e4443866f128a) (w 0x21a41a488890aee 0x3d481984ad169a 0x3d4819894d1286 0x30147418f44a00b)) (q (w 0x15dc30f861d1382 0x2fe45a787a50af2 0x21a42df853717e6 0xa4c3378b19128a) (w 0x236c33e8887095a 0x401407a894d1286 0x6bc6c78962a08b 0xa4c544866f165e))) (q (w 0x1e7403c8a8512b2 0x3344439898315ca 0x3a944738bf90a56 0x15cc4c387b70fde) (w 0x2e1c07a9005208a 0x2a1667880550382 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,8412688192242479177875),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,15975186632399147565061),(19,515044718053547161499015979150),(21,828759099802173573),(27,1031440876323504277),(28,68009198625294443101831325),(29,59243416400319521383055493),(32,1540401502701559815),(34,13208337187768711176199),(42,614073876751733410592981704789),(43,9150598491985956929693),(44,562996688168656918),(45,64987179143083960426365063),(50,99135754523020228232028167),(79,8302034751047723458720),(82,1216014784571498502),(87,8191286718314249896071),(102,1531274456545288211),(103,15237379927543069720595),(106,9150598492536383471773),(107,959366236768223379),(127,382851052866813960),(134,1279107512498880541),(135,1270064574820999191),(141,999920078253432979),(157,8301958157414907936913),(185,1026920227353051177),(186,6247244621162532862840330510188548),(187,140200484135007),(188,1144034165945630846),(200,10773132750418941878276),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(220,108202698242201285109817351),(224,495231632980336904202665779285),(229,126455112851590),(230,126455515504774),(237,12101532540045925842961),(238,9335079425378516115624),(240,9335079428127295185064),(245,562997787882045469),(246,4685936921012739637289),(259,38085074315869460290191404),(263,2535563670948496279326200072478766),(266,1711436585126027349),(268,3457034751262653465548171999537449819902935058),(269,102266259734690),(274,10773348932546904498180),(278,126034501461787381667758092),(293,170427658133519),(295,1711436585126035507),(297,128452426897000134244352014),(304,77078171598913047683063893),(325,869296994543485073),(339,27807507699143586621923340),(343,6247291673463565650618358855860277),(345,1139540463466258613),(354,4686035998007800537161),(373,155039394127890),(374,126941712344346214680379418),(376,572025878663061589),(395,262462633392378466706752110620),(410,16980025517),(412,1139514621251829917),(413,864795044384989340),(415,1135011022027219100),(424,14462814842529937571886),(426,1148524020670759074),(432,1842008532686258180),(437,11806208975238779494417),(453,68629671273075783261677246669094461462),(454,887298196832829572),(455,896305396087570564),(464,11953868503918762827780),(465,11953940561512800755716),(474,954875284611965060),(475,1026932878649892996),(476,1026937276696404100),(477,1026937276964839556),(486,12027664488512367419398),(487,12027736546106405347334),(488,12027736550504854511622),(496,999917878962151559),(498,1035945575865442438),(502,6937425968304303876752357196316694),(524,15053020595190753755202),(526,923326993851793540),(528,1396172513494843433),(529,932334193106534532),(531,2150190453584401461496005454520324),(532,986377388634980484),(533,9335083926778918805640),(534,119860593524899),(541,7261835529744121292993717613133828),(544,126035128835749417312296977),(547,9335065929974206136480),(552,42374254146951490229057084915230965917),(568,4665484110048257434146167671890056),(594,614086269754247217548077826193),(603,1387164214124494853),(608,7121298999746992775313),(610,1062975420973654229),(612,1031443625974988949),(643,1585320401255948368),(644,1585320401255923739),(648,229251731570724),(669,2150173130585465956269840052797468),(670,1382790498649770401601173323471359296974061572),(690,1135030266232471708),(692,257522056942897136030431387656),(702,69823350931478),(703,311992929939422362203222278210),(717,9371954918370892693659),(736,125359158239381),(738,124833028351989302738337814),(740,114852565098905084663398469),(741,68725315903517),(743,108202698242201286787850313),(746,13134550211474074664996),(753,139103590449316),(762,108202919607636519910301769),(774,563003285440045109),(779,572017632325853249),(780,484616592575642726569323565338226177155140),(784,1639370194458083372),(785,1639378441399271468),(793,1135037413527748780),(798,1648378493358686254),(799,1765480330611507246),(807,1144045712428351662),(821,1927607717301207090),(833,1139531664420413589),(835,247610980104290664207699984388),(859,1751936540138848260),(860,229254349103186),(861,1480779323962796200058799742124041),(862,107599010100150317097787465),(863,3449113),(864,15827612679809471152133),(865,1823994134176776196),(866,13134568226422340083780),(867,15385052987366054699085),(868,1878069770264739893),(869,563000536660934709),(870,1067478469435760772),(871,2695176),(872,1751958533056086060),(873,562996686222671901),(874,1769972931565568044),(875,3547445),(876,23018520584),(879,3318029),(880,3350797),(881,3350799),(882,3481873),(883,3547409),(884,124825649438156246720233486),(887,292766964349321224),(889,3514649),(890,3547417),(891,3186971),(894,3318043),(895,3350811),(897,3416349),(899,3547421),(901,3252517),(903,262474118076930293647676858374),(904,252559716987521837668862312452),(905,549493036448104498),(908,3449129),(909,3481897),(911,3547433),(912,108211847831768195333365839),(913,126035017979635242799349786),(914,1783483730447679532),(915,119688268305299409180672066),(916,1819512527466643500),(917,1842030525603495980),(918,14499618272979467206722),(919,14794766178158820032578),(920,14942340130748496445506),(924,37782769240641937435402317),(926,154485410668594),(927,1787965337157812228),(930,139102180974737),(931,1878069770868924493),(933,3449143),(936,3547447),(937,218259904036963),(938,1878068121400131634),(939,1945622115810689074),(940,564567156693426008650593599645),(941,414377899861278725),(942,307041168527758110209454997532),(944,1711436585125814331),(945,208915598762076),(946,981897982156013608),(952,3547457),(953,3252549),(954,9335115397543840096292),(955,3252551),(956,9335079443514820132892),(957,3318085),(960,3252585),(961,193520556802127),(964,3449161),(965,3481929),(966,3514697),(968,3318111),(969,1026900988382969956),(970,14610298737421724516418),(971,900800198816596040),(972,954843394345042004),(973,864771401797632064),(974,1134987379439861884),(975,262472305868950137102397882384),(979,2793480),(980,869298094524981415),(982,227053312294950),(984,31133566489239492302766102),(986,3449175),(988,31435871731117794428895239),(990,1387177408666705956),(991,6896266878942124277331461853462532),(993,311992929976338370547801489474),(994,436895898602283030),(995,1143994578694602878),(996,963850593599782998),(1001,3514721),(1002,1035908187637710950),(1004,1008886589873487968),(1005,981897982156111924),(1007,3514711),(1008,3449189),(1009,3481957),(1012,1585335794821480477),(1014,3449191),(1015,3481959),(1018,657604719426961424),(1024,7674638256168252850309),(1025,1783486482179801134),(1026,1139531116745236680),(1028,33551602663459632861003820),(1029,107605761626497342771732521),(1030,1860053722890649650),(1031,15839133777),(1032,6247244621162532862840330510475270),(1033,1031448024021803144),(1034,136354073264332),(1035,1139534415280119956),(1036,14130777969297078075414),(1037,1148541615004549255),(1039,3579091736498750930966),(1040,1031425481885687956),(1042,14094388902452215398462),(1045,3137877),(1046,484579372508127609298420768501293839138852),(1052,8486403092793753395252),(1056,983027757818548728225922727940),(1064,15089914069593136472110),(1072,810733703222796349),(1086,1013431976714764495),(1089,572024229797994543),(1092,4685896380921659506710),(1095,1139540462392541341),(1096,8449563658843489476777),(1103,103366442524805),(1111,140203706294335),(1116,8412562077158187901096),(1124,2576128492272046993798198600974340),(1129,626466575771392427262316134560),(1137,139103590686933),(1142,136902083592256),(1143,262468981064678267941168398340),(1145,436895898468384797),(1147,154487558414404),(1149,50583239688200),(1150,436895897662758920),(1151,1013427027637223560),(1153,136349240836228),(1155,31435650392705809278074888),(1157,229254349103172),(1164,255046176864326375480163336233),(1173,391848905870377013),(1181,4686022490508124414017),(1188,314474552969101674194794111049),(1194,267426484283635819374929559620),(1199,14943123743887035875332),(1204,84931097580054907558871062),(1207,572025878461734977),(1211,9187487472685860585656),(1212,12618036870511105556559),(1213,76473708738652469648138293),(1214,2892057),(1215,154487894032476),(1216,563003286044188694),(1217,6936804533563372576901),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1396172513696170031),(1221,1720444882952806462),(1222,3416421),(1223,1265563178176659478),(1224,423386198426435592),(1225,20670021685),(1226,3383639),(1227,180875501912134),(1228,3383607),(1229,2547993),(1230,4161183766),(1231,3416445),(1232,4612172460519632535612),(1233,1589839396126687324),(1234,4612235516962065334364),(1235,4612235513113774637133),(1236,2629654),(1237,3456788386828941772213592664506104151971774468),(1238,2293847),(1239,1878047778421571637),(1240,3800421137436624732168),(1241,1265563178176757782),(1242,3468379744109852803089),(1243,1589840493758890006),(1244,1544804497485185046),(1245,1013432525396541492),(1246,1540282755446104086),(1247,186923151450197),(1248,3383679),(1249,3137917),(1250,1013428127551529110),(1251,972894630990479493),(1252,972894630990749829),(1253,1387144422915194909),(1254,1387154319325175837),(1255,1067452076055625780),(1256,1067469668241670228),(1257,1135030811961032768),(1258,1134995625105686592),(1259,106115691282594),(1260,13208364209916567396422),(1261,977380080823631924),(1262,1139547607808778304),(1263,869298094524874912),(1264,3800443658184346378262),(1265,136350247157824),(1266,2531613),(1267,27807249431213007027019788),(1268,51509735027119074660946957828498800644),(1269,9408695258289840373902),(1270,12950091770787864870978),(1271,1013431976714764489),(1272,139102986444981),(1273,3579091739247999860758),(1274,4686022494356415168604),(1275,210562987049040),(1276,188571949088836),(1277,3449141),(1278,136903694655657),(1279,31133566489237843035340822),(1280,2548021),(1281,3416405),(1282,563003286044205141),(1283,16980418756),(1284,2892097),(1285,292768064666509362),(1286,1391648023146627120),(1287,3449173),(1288,27808430166961558508511244),(1289,115465033918161135642271766),(1290,1535780805556273232),(1291,1013428677710029001),(1292,12618969110135272095766),(1293,999917878962102407),(1294,55531176370249),(1295,3137857),(1296,1013428676904665224),(1297,292768063861080086),(1298,76472859994757108879138978),(1299,8117540287063462060180),(1300,391859902328913988),(1301,2150170654704944627616125928456236),(1302,20669964324),(1303,139654687866966),(1304,16711139414),(1305,139103590645948),(1306,11363649245956354228265),(1307,262470492037476332793191841836),(1308,136902620135496),(1309,13422477384),(1310,959370087072440467),(1311,9408978994412817653929),(1312,7933005284632488460420),(1313,3579051193653321220108),(1314,16980344893),(1315,16979304509),(1316,38387195238940657773453353),(1317,9335169493516933636181),(1318,972890232944377992),(1319,3416373),(1320,139102986543292),(1321,139101979771037),(1322,22078996488),(1323,2793781),(1324,187470289715236),(1325,3136315825087020679204),(1326,2924885),(1327,31435797993682746101760036),(1328,31434469656952309457125384),(1329,210560839303216),(1330,3514709),(1331,869295894495002760),(1332,228702579736598),(1333,139102986403949),(1334,3383655),(1335,13171443699621292458022),(1336,1720444883154198590),(1337,139104194699472),(1338,9335065933273479381197),(1339,186922681532467),(1340,139103322153148),(1341,1116978477884170325),(1342,139103321890973),(1343,1144045712428294318),(1344,130855844028613),(1345,8302007725051375820960),(1346,41875306712231127163255597852758040661),(1347,115465033918152339079282710),(1348,869295894495019144),(1349,13208337187768711651407),(1350,170978420703292),(1351,227052506890262),(1352,3121461),(1353,4612235510911798231069),(1354,37783433336941040001228877),(1355,1391681012522254396),(1356,14020097521897922011165),(1357,7969952819276588228756),(1358,11806979180394720010300),(1359,1396185707835703334),(1360,571992890830897190),(1361,209461327659056),(1362,4612235510912603635741),(1363,2629929),(1364,125908377215140),(1365,1445724208050700348),(1366,972894631259349128),(1367,169330361204789),(1368,274854729019115366590001463342),(1369,21103746043025664075431042373938323519),(1370,3137879),(1371,1724930340168548422),(1372,139103590580424),(1373,34087410778120),(1374,11474370266987869290534),(1375,3137847),(1376,1531279404348096585),(1377,3813571725788028250200155760373684982306095108),(1378,3514455),(1379,1139514621721690274),(1380,1441187618913361937),(1381,4612235510914550038588),(1382,4612235510914415722556),(1383,169328817643556),(1384,1878069772278399036),(1385,77078171598924046625570973),(1386,12618144956902162448454),(1387,31435797993673398306619428),(1388,139102919516317),(1389,175930383802416),(1390,170428463489062),(1391,107598235332395619655786537),(1392,4686022487209388245054),(1393,1400667318371532822),(1394,846777897163399315),(1395,89464348029142593159110694),(1396,226505905651804),(1397,188572754493532),(1398,3579091739247999860806),(1399,1396185707835727910),(1400,1531277205324840989),(1401,7449976913),(1402,74961702850860256048349344),(1403,1711437685778513980),(1404,1612345298226110505),(1405,194068164886588),(1406,235299649404950),(1407,8412616123095850721344),(1408,15369609412),(1409,869299193499615293),(1410,1540282755446382662),(1411,1135037963283595468),(1412,4612235516959917588540),(1413,572025876515299366),(1414,3468379744108309430294),(1415,423386198426689574),(1416,8302025743298780012704),(1417,136354073288905),(1418,35738288988177),(1419,35738154827784),(1420,869295894964748445),(1421,18791718920),(1422,12544240884268099321929),(1423,193528073035868),(1424,1787969188669874185),(1425,8449347444825528172629),(1426,14021056788618216644668),(1427,186923151433779),(1428,10478165009568131948570),(1429,7261914798103529965190195475718212),(1430,32038969451239472898433028),(1431,1135037963283333292),(1432,18791079977),(1433,8449347445925241126997),(1434,12101519016052702871593),(1435,8191210155471317213334),(1436,153934379532305),(1437,8412616116498780954676),(1438,563000536660975669),(1439,15385147574503101579341),(1440,130853695758417),(1441,1711498158918287452),(1442,15385615950516098662469),(1443,218257487486980),(1444,1612349146651205673),(1445,108210298332288151586324518),(1446,4686035991410395062301),(1447,4612235516961729716306),(1448,1855551773201891413),(1449,940942028867007175288410374204),(1450,869298644079460514),(1451,851279847053607069),(1452,9371594577066536345673),(1453,1711436584052219964),(1454,122060556427421),(1455,140202498285725),(1456,84633957912958237242220615),(1457,16980418724),(1458,2531609),(1459,169337474687026),(1460,1531279404817883141),(1461,1400689310483333182),(1462,101167217877140),(1463,7674624745369370738828),(1464,1860056471401144342),(1465,154485746286640),(1466,92368641007625),(1467,154487894016080),(1468,53332488617992),(1469,14020088513050138124341),(1470,1720444882952634419),(1471,106115355779234),(1472,2793753),(1473,3375126),(1474,51682885672982),(1475,67),(1476,27649032200),(1477,2810165),(1478,3837138962656239206408),(1479,5839167558),(1480,3210102802481169088534),(1481,238047824592932),(1482,9150287675433826271254),(1483,50583239802902),(1484,414377900465373192),(1485,1441220604597878813),(1486,18790817799),(1487,35738289045526),(1488,50583374045206),(1489,21103644623549703645100179855466078274),(1490,154484940881956),(1491,29140413874184),(1492,18791079941),(1493,170427859386390),(1494,14905541226988472623148),(1495,125908376912005),(1496,153936527171606),(1497,572025878327337020),(1498,1855551772463710237),(1499,89464237222577360865640456),(1500,292768064666509350),(1501,8117414157133615890579),(1502,1927609366165815349),(1503,10920927395334150496294),(1504,9371909852130196578344),(1505,2891784),(1506,3579082725450198794288),(1507,869295895300292753),(1508,8117553784115428565140),(1509,586850375610181643339813240868),(1510,1441187618913329169),(1511,869295895300382880),(1512,170978085085234),(1513,15369609380),(1514,267426484283635801780595769380),(1515,35738154827798),(1516,1441220604597764125),(1517,1535796200598241372),(1518,10920940922624901677064),(1519,4612235508165301149756),(1520,15973589168),(1521,2433032),(1522,10920940906132697063462),(1523,124825649627337670324174870),(1524,1585335794821480533),(1525,1531292598621872157),(1526,139100369068205),(1527,9408708773487171616928),(1528,7674638264415596716168),(1529,1531292598487629853),(1530,22884302856),(1531,1616862093402554430),(1532,423388948346871830),(1533,109960826789897),(1534,869298643609600157),(1535,8302025743848334500000),(1536,102767107283366575700852800),(1537,4686035998008270299198),(1538,1860055372158091323),(1539,314470321470415540720478142508),(1540,1013428676904648840),(1541,136904298799288),(1542,12654934849062871531528),(1543,9335065929974206242976),(1544,37783433354946641343717405),(1545,2924825),(1546,12581165904211053658180),(1547,16979435581),(1548,102767107193236858792910900),(1549,1013431976446255264),(1550,1013428677844271264),(1551,1013428677844263072),(1552,8302007725051778171037),(1553,869298094524874897),(1554,15237906878391454023718),(1555,104466222637213),(1556,8117414171977224265876),(1557,16980418748),(1558,130856984846512),(1559,9150557956290641444996),(1560,869295893890195517),(1561,7674714826158011121799),(1562,9298023808193663434908),(1563,1031425481885515909),(1564,13208364209916567396390),(1565,8301827554674377588872),(1566,66497856797758229383905413),(1567,13208332683068834390054),(1568,8781650092566125265041),(1569,3800484181232660586504),(1570,8301904129064263057570),(1571,15369609417),(1572,1139516821281816738),(1573,1720444885033402430),(1574,9298194926832661831741),(1575,9298059818841827450941),(1576,13208337187768711561257),(1577,9298185943824139460677),(1578,118209647976595),(1579,1116998822943662096),(1580,2293779),(1581,106115624304785),(1582,7859218307238809895077),(1583,4686035998008270356542),(1584,572010485097603134),(1585,1585336894333083677),(1586,170430141284371),(1587,20804255763),(1588,1585336894333083733),(1589,139100838273117),(1590,136903493492920),(1591,4685909895569302265918),(1592,1139534415280119941),(1593,1013430876934242449),(1594,1585335794821341201),(1595,1585320401457192977),(1596,990910679572979869),(1597,4685968442362645954608),(1598,1139529467276402889),(1599,136354408882380),(1600,981897982156210240),(1601,1720545490481061935),(1602,12101519022650443767849),(1603,1396143375027191815),(1604,1585320400853245969),(1605,62871559003799854209179781),(1606,7674750854956036792455),(1607,1148524020469465248),(1608,238048629997628),(1609,140203706269889),(1610,3137817),(1611,1585335794821406800),(1612,208924121587772),(1613,990910129817329812),(1614,8412688192242478907524),(1615,1711436584052072507),(1616,1711436584052023325),(1617,74961075566961964667256977),(1618,136353871487108),(1619,1720444884831576111),(1620,841831266974935055394060419076),(1621,1148524020469465245),(1622,37480722203628425615786028),(1623,37480722203630075017445425),(1624,32038895664264827462058000),(1625,262470492148165809933201719312),(1626,1639378441399271473),(1627,11252991316006586122306),(1628,170427591024662),(1629,16980082781),(1630,103366442524835),(1631,114859759342597481028878381),(1632,15385147564608570695757),(1633,15237560097920201842711),(1634,140200686092433),(1635,9408978994413287415970),(1636,108202661339683947062591529),(1637,18790817797),(1638,1013428677307343008),(1639,4685968444562810060859),(1640,869298644079050780),(1641,13134568226422474448964),(1642,980480551227314684194674253890),(1643,1139516820946329764),(1644,9334957830937624461457),(1645,210015244607582),(1646,519972560299795235629690440237428496515116),(1647,881516070503235683983752314957),(1648,12101532530700077023273),(1649,14094897809210108289103),(1650,1441221708136063035),(1651,108312969494662),(1652,1035950524204638342),(1653,9335065929974743072916),(1654,1026940575633997924),(1655,10920940921525859852293),(1656,557128634944605917947621990485),(1657,76170185763930494244798588),(1658,468400752277356552),(1659,564564738657323847749649629316),(1660,14094897809208564785231),(1661,990909029164687517),(1662,14093884496543492988990),(1663,1144020420103487504),(1664,1603340298196131908),(1665,1720444884026376251),(1666,76170591758970140203647124),(1667,14094249317802137567326),(1668,37887298265750795507885342006801834129),(1669,932341890627543180),(1670,65894390187793823386845316),(1671,269902968788186869195566759980),(1672,76471494859125663271723153),(1673,14020462341507165143132),(1674,16980418780),(1675,23689609224),(1676,14905446628855839596585),(1677,1026929028479910053),(1678,981902380337037398),(1679,614066924542534172011506728968),(1680,4686022485558174400572),(1681,17114792022),(1682,10367538587771379154952),(1683,153948272525353),(1684,29058736169),(1685,238060912050217),(1686,1544804499364626494),(1687,31434469665959508711882760),(1688,125908041703600),(1689,16644759678),(1690,16644030550),(1691,119688342092277903713206338),(1692,1540298698834763798),(1693,139102986404013),(1694,959366236432547868),(1695,1031445275242733716),(1696,16644759654),(1697,4538335942979625869334),(1698,170979763044420),(1699,35738289143816),(1700,7379566925379120201744),(1701,37782510954696409709248534),(1702,62870636653085369849487496),(1703,53332622835720),(1704,436900847076057129),(1705,12544348975607361216585),(1706,35738289143830),(1707,15369412781),(1708,1531279404817883209),(1709,2924552),(1710,1117016417613070540),(1711,99135754586070623149162501),(1712,10367538566328553340936),(1713,3800484180132679155720),(1714,4685909895568832315421),(1715,7822288783148149538832),(1716,139100368904285),(1717,4686035998008270356540),(1718,8412697195593711812805),(1719,2941239),(1720,197366498344998),(1721,122408425186410819356295234),(1722,1396172512689463318),(1723,869298094524858513),(1724,292768064666484758),(1725,4612122903329531731990),(1726,7859209291242790887558),(1727,1117016414793998460),(1728,972888033719361671),(1729,972891882211819653),(1730,68916741666351189388239046),(1731,572010484829003824),(1732,227053312196630),(1733,972894630655205523),(1734,436900847076155474),(1736,1720444885033402462),(1737,436900846270750761),(1738,1148556458747240655),(1739,66498484090639526938181777),(1740,16980287693),(1741,12618036868861838041110),(1742,936844940499099788),(1743,7859141737249185743005),(1744,139102516584605),(1745,139102516682909),(1746,56826646987983072070380302455825514500),(1747,272378244514564324466885181462),(1748,31435871780660140451610662),(1749,180875837481028),(1750,1031445275444158665),(1751,1031448024491663561),(1752,1013430876867567764),(1753,1139540463198052540),(1754,129757473218736),(1755,32644834507279763442909252),(1756,1540353673946374166),(1757,1031425481885589637),(1758,3579091739248268337174),(1759,563003285842878486),(1760,14020966716625669070893),(1761,1013431976446206112),(1762,1013431976379097248),(1763,186923352809557),(1764,188022327492678),(1765,2531350),(1766,32988906012694),(1767,292763116192899094),(1768,15385156583352496177205),(1769,3547158),(1770,120960776315013),(1771,50583239688214),(1772,436895897662758934),(1773,4686035991409254170653),(1774,3547223),(1775,463921344993206345),(1776,1531277205324726301),(1777,12655038445049581412374),(1778,187470759501874),(1779,140202632265903),(1780,1013431976714756297),(1781,8117540287063193264261),(1782,1013431976714305681),(1783,8301967182757513920662),(1784,140202833731774),(1785,68010268680582949835636886),(1786,1031432078888337540),(1787,139102986444957),(1788,1031443076219478164),(1789,140203706294462),(1790,17114456254),(1791,626466576952123676612821041328),(1792,4612100396326377119773),(1793,1607840595865649193),(1794,4501446951832616607794),(1795,1121502422705283220),(1796,1400686560898859058),(1797,38386973823958132034338845),(1798,1139547610023633044),(1799,828755251309977736),(1800,1062976519612530863),(1801,1720444885033271361),(1802,15680200877151237996552),(1803,13245217148622695071785),(1804,1878068121400131637),(1805,572025878327336989),(1806,8302034753246813757597),(1807,1148541614534819985),(1808,169333179818037),(1809,1013430876934611104),(1810,1013431976714764445),(1811,22817710147),(1812,463918595878494249),(1813,1139541011276013700),(1814,153936527015953),(1815,1616862089576857638),(1816,130855843733649),(1817,18791194632),(1818,14314894102872073764880),(1819,1139528917520589001),(1820,1387177408264028189),(1821,123709488177287),(1822,68010268698602297154412704),(1823,68010194790009567702106260),(1824,1148541614803255456),(1825,1139516820744904864),(1826,1013428677374501024),(1827,8302025743848535875744),(1828,1139534415481462938),(1829,3136315825087490465842),(1830,1148541614803345562),(1831,118761551700173),(1832,1396185707835703318),(1833,999887088542466111),(1834,4685968444013859700798),(1835,1121515616844816532),(1836,62871706577752443885592712),(1837,7563957791726800871560),(1838,139103590326429),(1839,140201625723056),(1840,8449581680390435315910),(1841,1031442526463713481),(1842,129756265054383),(1843,140201692881072),(1844,1139534415280120004),(1845,1441220604597878837),(1846,65289853509024612403519621),(1847,71637267500358471861739718),(1848,12618969113984703447062),(1849,981901280825409620),(1850,9408686249990872645789),(1851,9408654726442077364369),(1852,9335169497920617570326),(1853,72241804197143180798927044),(1854,15053034108739421585474),(1855,1540300898059345990),(1856,1139534415078695060),(1857,314468809833471633322033012780),(1858,4686036004055785652309),(1859,887308094182588581),(1860,1062975418825867432),(1861,170428396429350),(1862,1139514621720789020),(1863,168797668312490710580357389383408701423644),(1864,8781650092015966797969),(1865,4686036005155297280085),(1866,9335115471767049879709),(1867,227055460081726),(1868,51683221233749),(1869,115465033918153988346748950),(1870,2547734),(1871,3355754518),(1872,228704257720390),(1873,1855536379099578448),(1874,4686035998007800537110),(1875,31133566520765789206003734),(1876,995347200534552598),(1877,4612235510914549817373),(1878,968391031363379333),(1879,107598235323386772274618404),(1880,18790817809),(1881,170430141186086),(1882,139103590326441),(1883,1720480069539602523),(1884,14093884498193632993367),(1885,1531292599292977237),(1886,1585320401322975249),(1887,9408974511706863960236),(1888,69218124444911820720062600),(1889,136903694753961),(1890,139102985756733),(1891,38387195238940657974681638),(1892,2547799),(1893,1013430876934627488),(1894,1013430876733251744),(1895,945892588104301574292467490895),(1896,169880721203282),(1897,563003285440004149),(1898,1144044063160664238),(1899,139103322087600),(1900,1139534415213011092),(1901,139101979811997),(1902,1117003217700716560),(1903,9150490364358582894632),(1904,631425591512791666820959076509),(1905,123314344747336099095494722),(1906,139102919237789),(1907,9334899277539291349033),(1908,108210298305266000442286118),(1909,136902083395648),(1910,1860038328989302806),(1911,51682885287958),(1912,108202919607636520111628361),(1913,1013431976714739913),(1914,1540282755446358035),(1915,1013427027637182621),(1916,76771438557433324471173196),(1917,12618036865013211799574),(1918,31133566489232893689511958),(1919,170430141087763),(1920,227055460081702),(1921,1013431975707672733),(1922,1139534415213011140),(1923,999917878961578119),(1924,8302034716959037333646),(1925,2576128491667288936085707345477676),(1926,169328817692725),(1927,193520556818509),(1928,12876304794493026664514),(1929,262463237744553761983627837444),(1930,144294679032498808326202026140991415001134),(1931,8412679160296561352741),(1932,9298059812248247607377),(1933,76775497444674020832575662),(1934,210560839303228),(1935,130855843766437),(1936,436899197473169490),(1937,139654687866982),(1938,16711139430),(1939,6308946005),(1940,1008926177124515936),(1941,1139523419156947106),(1942,262470492037476332790507159556),(1943,14906410421716555104297),(1944,130881457479341632779501590),(1945,139103590547632),(1946,1387164214124494889),(1947,119687567288493311217205314),(1948,2150158272886700121074969509773318),(1949,170430141284405),(1950,2150187984958800258232302042628102),(1951,1648378493358686247),(1952,9334921800490532733085),(1953,1396172513494868009),(1954,63473212966837899439544735333379162156),(1955,186930197921877),(1956,170428463538214),(1957,10957937993567776972841),(1958,14093884496543895789647),(1959,15385134050510213890067),(1960,15385039467770274086965),(1961,7342691439533838475398),(1962,4685909891719535009814),(1963,8302034749398522790045),(1964,13134550210374361653293),(1965,5838979125),(1966,2251609936497372893390938420232236),(1967,8302003224201131196573),(1968,1643872141999194156),(1969,89464348029149190027550728),(1970,107598235323386772274356229),(1971,1010197459362780703868869771330),(1972,106397573658627413568462856),(1973,218271849136132),(1974,14020088513050138288205),(1975,12101532530700077006889),(1976,2150098843603384418182525842767876),(1977,1842020080779714564),(1978,17614238568165740802326436309092384812),(1979,1585320400853270605),(1980,15385147574503235821645),(1981,762603103169254499858438758406),(1982,13208422760010325221414),(1983,792375319292019495444523851813),(1984,13208337187768711503919),(1985,484582695638971730457588180224453869322289),(1986,153937466695687),(1987,8449563658843489476772),(1988,1012738319093439253098075930628),(1989,2515281263158786803703400460992540),(1990,1062963875161702575),(1991,1148541614802862225),(1992,14020088513049668362285),(1993,12544240884268099321933),(1994,3992255357787822697985852923646059699039682564),(1995,8302030241949530955840),(1996,2150175606465433851069546549665796),(1997,1720444884832075841),(1998,8458775002182810373307018299220034),(1999,2150183033198975158103979327676420),(2000,1387164214929825837),(2001,1819512526996881452),(2002,2150158273491421285300415744196626),(2003,227056332455986),(2004,1387144422915153961),(2005,421971238626495623837709520239032994414596),(2006,1720444882952626235),(2007,1585320401457242183),(2008,139103590424757),(2009,74961702850860256048349341),(2010,10921089541962830520358),(2011,1387137825308483613),(2012,89464532510091380156342280),(2013,129756332417223),(2014,1022632168886658640546066219027),(2015,98964503052340),(2016,1639370194458083389),(2017,2576135922632181341784726577864765),(2018,14905446628856175214636),(2019,2150173131189928839054456693186604),(2020,2150173131189928830044508659376172),(2021,557138912105502405674942070848),(2022,2576128491667288936085707681120300),(2023,123709958094993),(2024,1135026966690889852),(2025,1035947774888738918),(2026,123709823770784),(2027,15385039471619370270793),(2028,12101532538946816909380),(2029,1148554259388285132),(2030,106113677393948),(2031,9408839382823362379933),(2032,9408906956610593087650),(2033,17114579119),(2034,9408979010358152175778),(2035,13134568226422474448932),(2036,1148522920823586978),(2037,14020088505352482988085),(2038,14905446628856040955950),(2039,6198808639032118452264),(2040,932355636939006087),(2041,101167217795220),(2042,140203706269871),(2043,311998672742916423160309596226),(2044,1139531663682060445),(2045,153933104422919),(2046,102266461036706),(2047,783720904035377307),(2048,626464157218677832465591206033),(2049,9408771833228139241634),(2051,2793559),(2052,9408979012007419617442),(2053,56494218272293882079912872692806729734),(2054,11363649248705133297709),(2055,4665511347147453021144332090482857),(2056,869299743322611874),(2057,722994765896370137923831767044),(2058,56831393532348856878730955387725955094),(2059,126034354081518715711144013),(2060,11363685274753373192237),(2061,1013431976714690720),(2062,945882908765622169971961856047),(2063,869295894494986397),(2064,1013415480079679516),(2065,9372022476213258363054),(2066,5839167556),(2067,9187491959790665007156),(2068,136901278285876),(2069,269902967459890680502558244892),(2070,2515281263158786803703399991230492),(2071,30528513261099421953925137),(2072,15089828501750038970372),(2073,4685909891720541642774),(2074,76473708490890719944941590),(2075,56630687998025),(2076,170979897286724),(2077,2576128491667288936085706875715628),(2078,614073876751733420487445487680),(2079,1116984526607818884),(2080,17114792038),(2081,93997893635188841955999766),(2083,68725987008597),(2084,38053066340013366220349932689758502934),(2085,136904231075936),(2086,136902620463176),(2088,138555176239228),(2089,136904499511396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5a6c7c3c9103d 0x7c80950058a52 0xe443858a5f1b6e 0x11e439c840d0f2a) (w 0x16fc5cc85a900ba 0x15c40e7895b1e4a 0x1f3407a8bf90ada 0x26546e483bd1406)) (q (w 0x412c29484bd0f4a 0x1540e08a8519e2 0x15433684ad170e 0x2a1602a8a8520a2) (w 0x2512809c0f52065 0x10fc6db50458cde 0x2e8c812504f873a 0x12b482285bf209e))) (q (q (w 0x12b407a8b971286 0x15cc7934ba3970e 0x4425d1cba3209f 0x40c415180cf0686) (w 0x2b943e3803d0e7e 0x3cdc37f83371306 0x149c1cf8ee310ea 0x3c842b886eb0a56)) (q (w 0x3c9c0828b97204a 0x2e8c4ad894f01ea 0x33e3368b87095a 0x1a744f8817f1795) (w 0xcac4a282b90b7e 0x4464a188db0cde 0x2fe428c89f113b9 0xdea5d1c57301ea)))) (q (q (q (w 0xae4149819913ae 0x2e8c44b88e90656 0x2a1433680cf0222 0x33e02a84ad19e2) (w 0x7e40e18b570571 0x36406f87d900f2 0x221c07a805910d2 0x4142088c4ad129a)) (q (w 0x44407a9033200a 0x208460581a1095a 0x21a429b8b988223 0x1e403f87d901b2) (w 0x236c07a8ec100ba 0x2a16256894d110e 0x260c57280790f39 0x239c66888731d82))) (q (q (w 0x2e8e294852b112a 0x2f2e256857313e5 0x41244744cd181ea 0x3d4668866d112e) (w 0x20840888a851746 0x1540e084ad1816 0x15f446d4111819e 0x3d415c82f50656)) (q (w 0x21d22bec1a1129e 0x3d481987c701b2 0x35542b58e52950b 0xae417a80f513e6) (w 0x3a40b880d301a2 0xd8c54281270a56 0x1e6a069c4ad0972 0x27c4746885f15ca))))) (q (q (q (q (w 0x23a20b8c5190a56 0x3d44f9857319ae 0x15f441080d302e2 0x1e403f80811816) (w 0x684088842b0cda 0x15425681c1019e 0x311411a838280ab 0x187c785408182ce)) (q (w 0x20e46068efa819f 0x2312069c8bb118a 0xd847ce41118cde 0x3bec3dc806b0f66) (w 0x3d425688c501a6 0x25bc45d903918ca 0x2e1c0b8c66f0692 0x154465866d119e))) (q (q (w 0x3ce43a88c668383 0x12b477d87b90f76 0x15dc0e0811101ea 0x2e1c1a4896f0af2) (w 0x19b446788bb119a 0x21720e0c0551196 0x1ecc5018beb203e 0x19bc4628efb0857)) (q (w 0x21e425681c1116e 0x3d446588bb119a 0x305425d41c180aa 0x70460588ca8afb) (w 0x3a9481441c180aa 0x230446680f51196 0x7e20e0c0550382 0x7e60bf81af00ba)))) (q (q (q (w 0x2cec3d889ff01a6 0x231445d84ad1186 0x12b441c8a2881a7 0xe444e785dc8f63) (w 0x3d406987b10b86 0x7043448c0b0cde 0x22da069c0551196 0x233a0e0c0f52066)) (q (w 0x232c33687b1a09e 0x15602a80d31182 0x297c25f801f17e9 0x14cc20c9031073e) (w 0x12b407a87b90b7e 0x27046028f4481a7 0x15f43d2861f0c3a 0x12ee33e85bf0976))) (q (q (w 0xe741cf90310831 0x15dc2bc80d30976 0xd2407a87b91112 0x14645cb44bb895a) (w 0x25c473c869f0afb 0x3d45c384ad0976 0x15416c82d511ca 0x1ee612686ac8977)) (q (w 0x20d41688f3f0d59 0x1cc44038ac50e9e 0x15dc2bc867d0a66 0x208607a83491112) (w 0x20844b88e790d3d 0x239425d80f50a32 0x2e1c02a82d905aa 0x12ee07a84ad172e)))))) (q (q (q (q (q (w 0x2b14818804915f9 0xe741cf8419171e 0x12ec4ab4a2981ea 0x252a25dc05505b2) (w 0x98653d897304c2 0x12e43448ee114f5 0xb644b9894b09ae 0x30b41cb891a950b)) (q (w 0x2b1c7fe8649204a 0x2a144b8869f0646 0x252c4ab88930a32 0x12b45cb82d912e6) (w 0x12ee02a84bb01ea 0x1241684a85a08e 0x2a1481a8970958b 0x15416c80f50976))) (q (q (w 0x135c25c8fb28977 0xb642b5851914f6 0xefc4cb8fd8950b 0xb64542894a932f) (w 0x12b44cb87c2950b 0x2bf62ff8960932f 0x25bc4b984d715a5 0x29ec25c8519150a)) (q (w 0xb644a582d511ca 0x2a165b9810894f7 0x205259dc0f51741 0x3c0c35a85450c8e) (w 0x29ec59d4b7395ea 0x29ee07a84ad200a 0x12ec53d8eb512e1 0x1f0a25dc05505b2)))) (q (q (q (w 0x3c9c22f80d31042 0x2e1c2998521171e 0x15446582db116e 0x16ea069c4bb1186) (w 0x208627b84a302c2 0x3d425680d3172d 0x29ee692810881a7 0x36da5d1c16b1bd9)) (q (w 0x15e42bb85bf1452 0x233c462861b1112 0x1464336866f0d36 0x230c07a8b87095a) (w 0x12ec46580d3119a 0x34e07a84ad172e 0x34c5fac3492051 0x15446582db116e))) (q (q (w 0x5c44cb40d38976 0x3efa0b8c3e71196 0x18c79c85790b9e 0x1edc37a87ef020e) (w 0x5c47d28dc90f76 0x199c79380f5095a 0x3d48218c67059a 0x5c629085330b86)) (q (w 0x14dc42e85191c49 0x233c4b7856b09ee 0x23040b888bb0cda 0x5c64658bf51196) (w 0x23342e7c5191a29 0xb6c45b80d302e2 0x12ec4658b8700aa 0x5c62ab8e2481a7))))) (q (q (q (q (w 0x40a2069c0d31675 0x3d445b80d32066 0x15425d88cb05b6 0x148c2bc8a2880ab) (w 0x35fc4388f27204a 0x2e5c1a4894b170e 0x15a069c0f5095a 0xd7480140578aaa)) (q (w 0x58457a8b7300ae 0x179225dc8930b22 0x20524cbc627074e 0x3f6a5b9c5830b1a) (w 0x15dc5144bf58b32 0x224616c88909453 0x32f4602c62d13ad 0xa4c195837b0d3a))) (q (q (w 0x2cba606c2d913ba 0x30565fe832d0c92 0x1772678c7c510b9 0x1f6a201c65d0806) (w 0x275a692c5430aa6 0x18c634e837d0c62 0x27e625689f91df5 0x35141664d7f872e)) (q (w 0x2c126a2c29b0692 0x15e41df8e13156a 0x15e40218f3c956b 0x1ecc083898709ba) (w 0x3512021c4ad0dda 0xd2c80e4b05895a 0xac47d0818f02ea 0x1da441787af0dae)))) (q (q (q (w 0x41a0bac4bf135e 0x1bb40798d4580c6 0x12b41cb8f5102ea 0x261c7c48f6682eb) (w 0x3cea729c4ad0086 0xf9273cc9931402 0x3a36207841308ca 0x369a752c6350bfd)) (q (w 0x1d4a760c5790792 0x1d543ef87951df6 0x1d3c1c985790aee 0xb3458288890e92) (w 0xd2433e829b095a 0x22262bc8f388ea7 0x3ce2582c6d70555 0x20a425f8af70a42))) (q (q (w 0x3dc55a8b050f5e 0xc1c256875301f2 0x2f4416647538536 0x2ad614d83070692) (w 0x26543798a6507d9 0x264c1f6c73b0e86 0x28241b74b0581ea 0x2fdc61c4a098b52)) (q (w 0x3b8622f8ff697a3 0x28da790ca571395 0xd0c1a38a4f1f42 0x14cc2908a369e6f) (w 0x28b42e384be9e7f 0x3d1612482068b8f 0x18827b3cf3b059e 0x3c845f94f619ec2))))))) (q (q (q (q (q (q (w 0x124440a4f898536 0x2bd42b5896e9f3b 0x14645a6887102c2 0x1544b984ad167a) (w 0x9825a6c4b909ae 0x252c5a686a507ce 0x16425d887084c3 0x252c25684d70972)) (q (w 0x2d3413080f51236 0x183447289711296 0x1664b8805511ca 0x388a130ca150979) (w 0x16142c7881500ae 0xc4c6f240d581aa 0x3544388a1597e6 0x13f425681670536))) (q (q (w 0x2d3625c84d707ce 0x1a3c2d086351681 0x2d0633e85731d72 0x323c6f2c2f51325) (w 0x3e7c1fe4fbf8526 0x22428481030ad2 0x1c424281db011a 0x214c189812d0256)) (q (w 0x3efc0af816310e2 0x1ebc38386d70dea 0x2d044b987ab0f16 0x280c3e68a65104e) (w 0x12b425e87a51382 0xa4c5a6894b0a52 0x171c4ab408d80aa 0x189c36b8a030eaa)))) (q (q (q (w 0x261c40a87bb0f66 0x12b42b585850b1e 0x2d3a2b4c0f50536 0x12e42b48af50a32) (w 0x3044438816d09ae 0x12b430d89730cfa 0x1d0c5328bf28ad3 0x59c25d8fbf10e2)) (q (w 0x15a425684d70972 0x197225dc2931b6a 0x411c4a545698932 0x23448d89710976) (w 0x16602a805912e2 0xc4479d8fcd130d 0x392c3a8899505fe 0x300457f87af0f4a))) (q (q (w 0x23607a829b095a 0x1d4a25dcddf1dd5 0x19f45c3830702ea 0x3c2c5c2417580aa) (w 0x3cec17f8311069e 0x170c1f690431326 0x12ec1f38533011a 0x1645c3817501ea)) (q (w 0x3d455a408d80aa 0x16f42b58ea882eb 0x13dc25180f50b76 0x154046817511aa) (w 0x371c77c408d80b2 0x29946e4898708be 0x1d0c1f6839d132a 0x3d44c98e4b0e76))))) (q (q (q (q (w 0x23447483070536 0x167402a84ad170e 0x392c1cb83ec811b 0x19b402c44bb9326) (w 0x1d4e27b8dc28b8f 0x37244c38ee10979 0x1cec3a1899514ca 0xa6c25684ba95ff)) (q (w 0x171c04644bb81ea 0x3e240ba8874811b 0x2340b08055095a 0x171c0f5885e8b8f) (w 0x23604684ad02c2 0x26b40f5cb651325 0x164336808c8b8f 0x2cac30d8db6811b))) (q (q (w 0xd244ce4b2b8b7e 0x2d3602a897501ea 0xd1c1c983bf1455 0x40945c78f27172e) (w 0x12ec18182f7133a 0x24142568753123a 0x293c4e54a2b81ea 0x58408288730dda)) (q (w 0x164414d80f51456 0x15404688e7169a 0x1644712408d80b2 0x3d42568afe9457) (w 0xc1c0ba899315ff 0x3d125a6cb8700aa 0x3cec600c2cf0622 0x29942b98751177a)))) (q (q (q (w 0x3d425e8bf90f5e 0x2d3446d829b0a52 0x2d360468055095a 0xe7422f856d1e6d) (w 0x2e3c793899d0dda 0x241407a89ad204a 0x2d344a688e700aa 0xd1c7ba4bbd811a)) (q (w 0x117c2b6830305ee 0x3c9c582899d172e 0x239c5de80f5171e 0x2345a6894d120a) (w 0x2cba046c055095a 0x186c4074b4d84c6 0xc4c60882af0c32 0x1e2c3d786d70a6e))) (q (q (w 0xe5c25f87ab0fc6 0xe041048b4c855f 0x21b201cc16d0072 0x5f40fa46198cde) (w 0xabc30c480f82f6 0xb6c14984ad0cfa 0x203c01c8b2b1e4a 0x12e4149867b09f2)) (q (w 0xf9c2e182db09ae 0x1eac3c587a514da 0xabe2568397097e 0x264a30cc02b0359) (w 0x3d4595cf3b1802 0x1ebc36b87510536 0x164157808c969b 0x1b5c4c942af80aa)))))) (q (q (q (q (q (w 0x2fcc18987af177b 0x12b4488803910c6 0xe616d8293101e 0x1c4a600c6eb1359) (w 0x12f2389c29b095a 0x2bfc5a689930d16 0x25142df87130cfa 0xe460588f50cde)) (q (w 0x23416d8363095a 0xabc02a85c300b2 0xa4c5a08b4c8073 0x1e944e0808d06c6) (w 0x29944138a030f9a 0x12b401c8529097a 0x3f741be403980aa 0xbd41898f3b0682))) (q (q (w 0x302c48942afa086 0xabc582468b9286 0x23416d8b8701ea 0xe602a803900b2) (w 0xabe4a78c0b123d 0x1e944e082931681 0x29944138a030f9a 0x2d342568529097a)) (q (w 0x12b401c8529097a 0xe6046836300aa 0x3d40bf83ed0559 0x314c1cb85e10536) (w 0x247480384bf0722 0x23416d84ad1816 0x15401c890500b2 0x234827894c811b)))) (q (q (q (w 0xe402c90510072 0xf2c1e48f2c8073 0x2361de8ea480b3 0x12f257fc0ab0189) (w 0x3a3c25e4b418a46 0x293c50189cb097e 0x1374011853c969b 0x272c15684bf097a)) (q (w 0x1d3c5278a030fbe 0xa6c25682cd0e92 0x30460c78f128a7b 0x12fc25e839f1f31) (w 0x2d345344c53895a 0x12b42bc85770692 0x154c40a4a698536 0x11a440a4b4d8a86))) (q (q (w 0x370e14d8e509b6f 0x14f2747c3431f89 0x272a29ec5770692 0x14642ab88711da2) (w 0xce47fe8e649d4b 0x18946158339864a 0x2eb41b5872a9ccb 0x293c3b78fa11e1a)) (q (w 0xdae18286ed0de6 0x41408580671ee5 0x40bc20c873106d6 0x15dc2bc8305095a) (w 0x1c1c0868f0886d7 0x205407587af0156 0x150c2a98b97097a 0x214c0b284a50a32))))) (q (q (q (q (w 0x135c25c856b06d6 0x21c41828901095a 0x1296315869a86d7 0x280c4d7900b0561) (w 0x34544ab4ea9949e 0x140c22f902c9da3 0x20548128b8f172e 0x16e427e84970916)) (q (w 0x135c25c856b02e2 0x3d44808689095a 0x3b864a58161024e 0x272c775cb651359) (w 0x3a947704ef98536 0x3c9c14d84ad1296 0x264a752cef910e2 0xd1c527872b0606))) (q (q (w 0x2e5c3768ee30686 0x3b860828571133a 0x12b407a8f271d4a 0x3c2602a89010072) (w 0x1f0c741830f1325 0x1bb421c845f149e 0x40945c7899d172e 0x140c6fb8871135a)) (q (w 0x13f424b848b102a 0x135c25c85b70b72 0x15ac07a8901095a 0x2c0a789c94b02ce) (w 0x15f47894b038682 0x3c9c789c0f5095a 0x3c2447280550072 0x15cc7ef89729e6f)))) (q (q (q (w 0x3c9c7bac8930ad6 0x3cdc07a87c510e2 0x3c262568f0911ca 0x3d429eca690a79) (w 0xe45c3868900aa 0x3b5c1dd4a699e4e 0x10240f881f316c6 0x3cde2518a211b06)) (q (w 0xaaa534d04f14d1 0x291425d4a47948e 0x155c0b884f7123e 0x21d4793856b170e) (w 0x12b477044bb9df2 0x3b8607a8f27170e 0x12ee77084bb129d 0xe402a8a690cda))) (q (q (w 0x5ec5b140399e12 0x3e264eb837c94d3 0xb3c08381f91459 0x1eec3a886f50dae) (w 0x3d414d84ad09b6 0x3e66336887483f3 0x2c647cfd01106f9 0x19b444b8fa182be)) (q (w 0x15cc7cc88ed0662 0x12b407a87c503f2 0x1b5c522899283f3 0x2fe426d85190f76) (w 0x3ef47294fbf895a 0x394e1cf8999132a 0x392c39d8a4f0b7e 0x1a7c17a8993160a)))))))) (q (q (q (q (q (q (q (w 0x21a45cb85190a6a 0x2e1c07a829b095a 0x3e7c1c14fbd8aee 0x21fc512c167144a) (w 0xcc47d04f9f89ee 0x19ec7cf88871f7a 0x293c1ce8e529f3f 0x12b44c98e4b0e76)) (q (w 0x171a725c5770536 0x3e8634f8e5385ea 0x3d47dec4ad0afa 0x10ea7e6c0551f8b) (w 0x2b5c39d839f14da 0x61c2df8f4b055a 0x6147d54fd98536 0x278652389e09f57))) (q (q (w 0x291e0c3839714b5 0x4e252cca590979 0x14646c640318062 0x3f7e17a8c2a9fb7) (w 0x1a7a0eecc2b03b9 0x234e19588d30b5e 0x3efa7fbc9dd116d 0x199c52f500381ea)) (q (w 0xe7425f5007948e 0x1d0c5278a650086 0x61c5164043945a 0x402e3a49043149e) (w 0x10a808c0f51e76 0x3d42568187148e 0x74c08340438536 0x2c343dd8a2d0dea)))) (q (q (q (w 0x3d414d898707da 0x1b644c34a47895a 0x41c1c586ea8db3 0x28b40c081d30e56) (w 0xfb41a6834f059e 0x3d414d90112086 0xe5c803438b895a 0xe2c5235007830e)) (q (w 0x291e7ec80428717 0x3ce27ecc5430ec9 0x3d44ff4f39870a 0x27fe46288bb036e) (w 0x40764628e291175 0x17742ef832f1d0d 0xcac0ee4e879856 0x15dc52341dd85ae))) (q (q (w 0x291e5c3838b2006 0x303c6668fd90d3d 0x392c45082f509ee 0x3d47df85bf1afe) (w 0x19e466687649c97 0x18c445085530a86 0xfb417a89e10d3e 0x59c72588a9160a)) (q (w 0x229c45580f50536 0x19bc7e68a4710ee 0x7824f0d04f170e 0x34942db41e185ae) (w 0x13dc60789bb199a 0x230c4ff8a4782ce 0x19bc25681e11182 0x1bc6b089ac93ff))))) (q (q (q (q (w 0xae40bf8bc71092 0x23040db82d70656 0x291a443c887128a 0x4072692cc0b05ae) (w 0x221c6928fb1095a 0x18c2443c66f13fe 0x27c40f0867b0b5e 0x221a0f0c2d70656)) (q (w 0x18c64f0904f1f9a 0x226443b81e1114d 0x3f3482789e10c62 0x18c67758a2c83c3) (w 0x19b44ad8887830e 0x1b5c3f1880a93c3 0x81a4ffc7af0f56 0x2c1451681b10302))) (q (q (w 0x410c1f682cf059a 0x81e07a829b170e 0x1b5c408cfb71021 0x81a692c0f30f5e) (w 0x233a103c9e10b86 0x19b445a820703ba 0xb3a0f0c1e11f9a 0x81e07a829b2016)) (q (w 0x202a6b0c66d1169 0x1a8c36b898d0c36 0x136c28c87bb0f66 0x3dea725c4ad17f2) (w 0x3dee36c83ed00c2 0x1eec7dbc6d70561 0x61c725898705ea 0xac4762880a9c97)))) (q (q (q (w 0x6dc1038ff69d8b 0x3f66468866f11be 0x7867e681e11136 0x136c2fb82c90d65) (w 0xb263d987eb105e 0x3f36336904f12d9 0x146427b81670b6d 0x17d42b584bd122e)) (q (w 0x3e9c3f582c90f4a 0x1854256829b1c32 0x3e22164c6130c22 0xae434e823702ce) (w 0x231c16b85f58656 0x25747e689470592 0x2384336866f12da 0x17fa0f0c1e1111a))) (q (q (w 0x3eac15642c98c86 0x28b42e684be911b 0x1eec3d986d71406 0x173625680f5130e) (w 0x10e2e685770085 0x265408383f11b91 0x12fc3d787a50dea 0x13dc4504f89872e)) (q (w 0x3f363018601114e 0x28b2805cb65020d 0x3d410383ed03aa 0xfb619781ac83ab) (w 0x301634e8c0506f5 0x100a608c18b1821 0x3c92201c6250526 0x10c455501da09e)))))) (q (q (q (q (q (w 0x10e16b82db118a 0x19ec27b8f891229 0x3d480e89450086 0x19bc0f084ad1e4a) (w 0x59c3a94043970e 0x413c2b588a71f13 0x22d444c88a10b9a 0x407e33682d705b6)) (q (w 0x40b6336904f1169 0x12b467888791631 0x7e4606829301ea 0x1804301901f205a) (w 0xaba678c1e10086 0x3f3430085cd1f3e 0x409c46042af8cf6 0x3f341578c0d1f3f))) (q (q (w 0x180c80f867b19e2 0x19b40f080430c02 0x23141c588aa8087 0x2ae2157c2d705b6) (w 0x25141578cf19816 0x12e47928951203a 0x3a1a157cb870cde 0x1a240ea88c3139e)) (q (w 0x273e16d82d7170e 0x17bc2f48e191d41 0x410c79d82cf0d4e 0x226407a829b1f7e) (w 0xb5c16d89cf116a 0xabc5c3866d095a 0x7565c381d48bd3 0x77433687b11f3d)))) (q (q (q (w 0xabc30281d5039e 0x17bc5c741d58bd2 0x3d414d9043059e 0x19ec2018ab883bb) (w 0xabc5c381dc8807 0x22620eec1e10086 0x230a157c8a91f62 0x12e41578403181a)) (q (w 0x10c2f481d503ba 0x3ef445b404383c2 0x73c4ee82dc83ab 0x226c16c81d483bb) (w 0x75602180f503ba 0x22da0eec0431fb1 0x302c4ee88db03f2 0x237c0f0860111aa))) (q (q (w 0x77444d81d50cde 0x17408141dd8086 0x302c82788da83f3 0x7540ee88dd1572) (w 0x12e4336804311d2 0x303438988c68087 0x184c30a8603115a 0xb3c2f78dc883ab)) (q (w 0xa6c70c87490f66 0x231a0eec0f5095a 0x7544a981dd1f62 0x184c470866f12ba) (w 0x10e0f080430c2a 0x86a0eac6430cb5 0x69c2f041dd815a 0xcbc4eb41e1875e))))) (q (q (q (q (w 0x100e6158956855f 0x224c4eb45e98c06 0x1c4e0378cf48d4f 0x263425e8c6b1015) (w 0xb7a3d8ca4f1406 0x273e0e7880b854a 0x30363d786f51d61 0x278c0b18af110a6)) (q (w 0x31ae256815f10e2 0x31ac1be83412021 0x25ca70cc90112ce 0x15cc7894e878ce6) (w 0x3ec67938ea192ce 0x3dd45ca4fbd8086 0x3ef47434b959e26 0x39ba789c04312c2))) (q (q (w 0x1a7453e83d509f6 0x3b9476d8b13102a 0x3b9628c8af489f7 0x1bc36c8b970ad6) (w 0x252c4f18cd910a6 0x12e427d88710f8a 0x3d444984ad09ae 0x100a27dc0430b86)) (q (w 0x258448d84fb0086 0x13ee0218f131196 0xb5402186892079 0x232c27d88b11eeb) (w 0xb7a27dc0431e26 0x42a789c32b039e 0xe0462b806f03d6 0xbd463589d71e26)))) (q (q (q (w 0x232c449831f065e 0x315e02184fb0656 0x240475085cd1609 0x315c45889671e12) (w 0xcac465867312e6 0x10c4b084fb05ea 0x232c16f8e1889f7 0x81a16fc043039e)) (q (w 0x32ec74c4207836e 0xb4435485f68b9b 0x1ebc3d2875114da 0x2c1477284bc960b) (w 0x12b426b84b90b7e 0x252c2b581b701ea 0x15cc4f184030ae6 0x100e02185e90b9a))) (q (q (w 0x2c164f885191d31 0x12f43d78f310f49 0x315c31a8c9298af 0x17a42568b050ad6) (w 0x6dc07a89f10a32 0x10c16f840312e6 0x10c75085cc85bf 0x232c16a903c8807)) (q (w 0xb7c45886890806 0x2e5480144038086 0x173607a8967095a 0x232c2f4c2d5147d) (w 0x22c420189730b9a 0xb7e27d804305be 0x12b43e28d2515e1 0x28fe7258f7a8807))))))) (q (q (q (q (q (q (w 0x26545328b411585 0xe7c1ce873b0e86 0x16fc0c38a5f0562 0x128c7994ac3895a) (w 0x299466587be960b 0x3aa437688110e86 0x28fc07980ef1586 0x224c6248241095a)) (q (w 0x259c48082f51196 0x1efe195833110e2 0x180c4ab8b7f1609 0x61c3ba48119126) (w 0x2c1457a89570d32 0x12b426b84b916fe 0xcac465831f1126 0x204463587bf0ad6))) (q (q (w 0x312412084031296 0xcc443888cb1126 0x259c48082f50656 0x246c27d82df063e) (w 0x173446544038086 0x100c45880430656 0x1e5a16fc04305be 0x100e00b800d0026)) (q (w 0x8944c944fb8922 0x1efe3848225945a 0x401a408cb650561 0x163c6f94a3f8c0e) (w 0x10c7d888ca9587 0x12b41cb80fe9683 0x1b625cac0f500e6 0x3e7262bc0f500e6)))) (q (q (q (w 0x111c2db85bb0a86 0x15ac2b9894b13c6 0x12e41f384fd18ae 0x10c5a0832b09ae) (w 0x3dd45a0444785be 0x111e02184471162 0x19cc5a0c20712c1 0x315e465890112ce)) (q (w 0x232c62b85cd1161 0x19cc4d889608b9b 0x26c603984ad01ea 0x17344d885e91161) (w 0x111c16f804312e6 0xb261ea82c885bf 0x2392223c2950cb9 0x752021c2df0086))) (q (q (w 0x18ac32e41d5891a 0x15cc7ed869e85bf 0x232c75285cd895a 0x17a6021866f12ce) (w 0x17a62f4866f1d0d 0x246a4d8c35d0435 0x19bc4ab4c578cde 0x389c7d78c5298d7)) (q (w 0x29943e98ad519b6 0x1cec3a189951382 0x12b40c382b1170a 0x3ecc1b54b858ae6) (w 0x252c5b084d90ad6 0x14643398973170a 0x299425f84bd0722 0x1cec3a189950de6))))) (q (q (q (q (w 0x12b426b84b90562 0xdae0c3804312ce 0x232a5b0c28317e1 0x31ac17a866f06d6) (w 0x20521b5cc570bd2 0x4f40a181190136 0x95612a86548bd3 0x1064243856d0b45)) (q (w 0x25e47b987a31dc6 0xe7c1ce8eb1020a 0x297c37687b30f9a 0x61c30185bf0f62) (w 0x25b4484895b12ca 0x253a3d8c66d095a 0x302a5c2c91f09ee 0x247c4a78c5385ba))) (q (q (w 0x10c3d8866d06c6 0x29623d8d02906d6 0x1a7c28c81870536 0x28065008f4294b3) (w 0x1de414d83491396 0x173434f8a5912a2 0x1ec41b58043095a 0x1de62568d8c8b9b)) (q (w 0x70602183630381 0x7060e082dd1f3d 0x10c1b187b10b9a 0x1ec67db87e68b9b) (w 0x1f8c52cc6031fcd 0xac43ba87410c36 0x192c3294775830e 0x95612f825498af)))) (q (q (q (w 0x81e4a88953040d 0x10c4ae83492021 0x81c2568775170e 0xbd41b58b8713c2) (w 0x287c5be42078b9a 0xd2455083690b9b 0x19b40e088ce8eeb 0x7060218363040e)) (q (w 0x259c4808b411195 0x30aa0e0c36b0382 0x704103c6251d12 0x2360d7808c8383) (w 0x22b444c8ee10085 0x10c1b18c5286d7 0x27841b588a693c3 0x7060e088b11142))) (q (q (w 0x28fa1b5c35d1fd1 0xf0c52449e1895a 0x13640798888943f 0x3ce7d284ad09ba) (w 0x256a26ec9e10381 0x13744a9866d0716 0x1e9c60c438b970e 0x81c0e0838b00e6)) (q (w 0x287410388a88717 0x255a1c5c1c10716 0x232c45889e1040e 0x34520e0c1c10716) (w 0x5fc2ef438b8aae 0x22260b085bc89bb 0x169a4f0c58f0b65 0x1bb47584a1d88fa)))))) (q (q (q (q (q (w 0x29262ca8764947f 0x2c5a5a0c71f1f69 0xa6c4e54b1780e6 0xaa60c082a89397) (w 0x31c22e6c5cd1415 0x180c56f4b7d89ca 0x30660b28f8e95bf 0x23ba629c1611ebd)) (q (w 0xe1434348ef8712 0x1a1e5ab8e74870b 0x3802040c17b0101 0xe1c79e4c6b8a6e) (w 0x324e1c38fa498e3 0x37fa02cc38700b1 0x6f47744387960a 0x333e1a68cce9977))) (q (q (w 0x3e5221dc1870875 0xcdc5724d2595f2 0xcdc07182ba9be7 0x3806279867a9bff) (w 0x302a70cc6011de1 0xe5c48c4e2785b2 0x30561988c149233 0x1bd4719c0731c65)) (q (w 0xe7c6924e4b8f5e 0x405c4cc8a6d0796 0x1bb43758b8f204a 0x12b479381050ada) (w 0x1022692c0f50c06 0x40945c78391077a 0x34944a78b850946 0x2e5a5c2c95b123e)))) (q (q (q (w 0x2e1425680f50b9e 0x12b44b288b51c52 0x173e337866d170e 0x302c159c6250565) (w 0x26645628c70970b 0x117c1ce86eb0aee 0x2e3c81289ad1e4e 0x25744a880f50692)) (q (w 0x6dc76482d0958b 0x10c1a48ac51a4b 0x34944a24ac581ea 0x10c07a90330692) (w 0x2b163378ac5170a 0x6dc0da843918e1 0x26641689025172e 0x3c9c22f86eb0aee))) (q (q (w 0x2b1448b8b8f135a 0x10c1a484ad01ea 0x16142a185b2958b 0x70456285ce970b) (w 0xacc1de8d84958b 0x302c2518b8f1e56 0x3d481988a709ee 0x228402188770972)) (q (w 0x7062e781c1158a 0x12fc649866f12b9 0x26644ca8c651b92 0x1bb437585771406) (w 0x3d47198e290db2 0x10c25680730692 0x19bc81b88aa8567 0x7062e781c10566))))) (q (q (q (q (w 0x10c4b684bb119d 0x192c32d42b38cda 0x184c3ab44bb891a 0x3cec29e87510c2a) (w 0xd24256829b1e4e 0x14f607a9033170e 0x2e3c37585ef1b11 0x19bc02a88c5135a)) (q (w 0x1a2407a853d118e 0x70415980430692 0x2e5c6b48f988567 0x247c605894f0f8a) (w 0x12b407a866d05b2 0x28a229ec1c10566 0x40945c78f2708be 0xd245c385cf8d16))) (q (q (w 0x40cc16c8c0b128e 0x1a2e75a80f50086 0x1a2c48b88910b9d 0xb6425c80f52066) (w 0x14f40218349170e 0xe229ec1c10566 0x1f8c6e483f11a02 0x3fc3d287ab132a)) (q (w 0x3d425683971582 0xfc6038810a81ff 0x10a223c4a9088d 0x40dc4a840ff81fe) (w 0xacc448866f01fe 0x12e40e0853d07ce 0x29b438d843a81ff 0xace2c28d5c8383)))) (q (q (q (w 0x232a21dc3f110a5 0x3fe229ec0ff1f8a 0x2b1c61545cf9fc6 0x2c14312865304b2) (w 0x259c34480d28d17 0x10c07a90330a7a 0x1a2a069c0ff12e6 0x252c29e88930946)) (q (w 0x10c4b980f52066 0x34e07f80d312ae 0x265463380f32049 0x15dc4d686eb1332) (w 0xd2448089671e4e 0x34c48d89730086 0x35bc2fc404381fe 0x14f4525877881a7))) (q (q (w 0x146480440f381fe 0x3d44a5889317f2 0x3cc07f853d0086 0x224c2be8fe481e7) (w 0x12b4079856b01ea 0x10e07f853d0086 0x1382079ca8f0dd5 0x17341b440ff8796)) (q (w 0x36a43338b908a7b 0x1bc542457d81ea 0x42402e840c8b9b 0x1a1c5fa8ff48d17) (w 0x144c35a47579126 0x3cac32a856304ae 0x192472e8d150c4a 0x16e22b1cc2b158e))))))))) (q (q (q (q (q (q (q (q (w 0x2afc168477982c2 0x124e24985b88f8b 0x28a60b082b30b71 0x2622020c0410211) (w 0x292e1a4863916d6 0x128c56386490ca5 0x158e31285631856 0x145a542c48b1c8d)) (q (w 0x2b1c34f4a8f8246 0x1aac6718ab2958b 0x20dc7878cdb1316 0xe261c486610fae) (w 0x2ace0398187174d 0x61c527898d1d89 0x26ce4d9810496d7 0x26ca5c7cdcb0559))) (q (q (w 0x412077c4b501de 0x2eb41b4498f931e 0x151c2ac87649367 0x324e33788ca974f) (w 0x312266dc97d0209 0x3d72680c1590152 0x154c7394d2588c2 0x119c0624d5d8a86)) (q (w 0x6b2233c0ab02b2 0x35a60fa802b046e 0x35be2a385591029 0x219212bc2570435) (w 0x86a6c4c54f0aae 0xc243944da9846a 0xc3c3944e2985f2 0x9ac1b64e4785fa)))) (q (q (q (w 0x1c4625a87109cbb 0x3bb473ac08d1425 0x36c5dd4e899cfe 0x3a6633788e49777) (w 0x3bb426d834f0e21 0x3d45c389951d2e 0xac410e836e8e23 0x27047444ea18606)) (q (w 0x3a262b980f5132a 0x19bc496854f1f41 0x3a243754ea58086 0x3a1c752894b135a) (w 0x324e6498ea58cde 0x2232754c31f16fd 0x15cc1a684db096a 0xa6c16781b5170e))) (q (q (w 0x3ad602484de911b 0x10b400980170719 0x134a216c3b30762 0x11844014d6d9ada) (w 0x118626f8a131082 0x262a373c6e70fad 0x118450984db04a2 0x200e2ae8b5c88c3)) (q (w 0x39fa420cf9d1451 0x265477687110092 0x1c42024c57301ea 0x265407a8eed1d6a) (w 0x262e2b98ae88e23 0x370c6f18abf150d 0x1182574c5730692 0x11865c489951382))))) (q (q (q (q (w 0xdbc1b483451a31 0x3b163b8836c9d6b 0x30208dc11b002d 0x3061db8033005a) (w 0x3b262bb84b309b5 0x3352770c15d2001 0x335678785a718c6 0x3b961a781b115b9)) (q (w 0x28d207cc0f9190d 0x293c79a4c87941a 0xe0c12d8c489dd3 0x29b46644ef18702) (w 0x3c262a384cc9993 0x3d414d81b71d3d 0x3cae0f581049e27 0xaaa4f5c0a913d5))) (q (q (w 0x1bac5278995137a 0x2b9a798c1050dda 0x166c0ac4ae784ce 0x119e054846702a2) (w 0x166e14982d506f5 0xae279ec0f51671 0x30127aec2d50332 0x3016195829305aa)) (q (w 0x246a1aec35d1bf9 0x27c27afc85300e2 0xd7410d4f759ade 0x2fd47f28fe31ade) (w 0xd764498d99066a 0x168c7bdc51913e1 0x2fec08486f50fae 0x3d423c848d092a)))) (q (q (q (w 0x375436684cc9f1f 0x380c52c4f958d36 0x12252cc29b030e 0x3a5c25b824913d2) (w 0x1bac52789991dda 0x3d407781050dda 0x22a42e3830f05fa 0x22d45e088ad10b6)) (q (w 0x1265c3829b09ae 0x25446e5cdcb1e69 0x26544468e969c07 0x1bb43758a4f1332) (w 0x254c2b98105111b 0x12407a8dcb12b6 0x1261038da30536 0xa6c52c8c171469))) (q (q (w 0x2046408810a982f 0xfb434e4f99860a 0xfb66b481f50056 0x247c14d80f51df9) (w 0x244c763895a9dfb 0x18942628d149d8f 0x3e7607a898e898b 0x19e47ca4fa18786)) (q (w 0x295652a83fc9f2b 0x34a6e7c29b1b9d 0x34e5c882cf0cca 0x3d42b9888d1c65) (w 0x15f433480d2911b 0x15f616b867a81a7 0x15f434f84c71c0d 0x39a4eec9dd0656)))))) (q (q (q (q (q (w 0x12746b6800d002e 0x3b342de8ecb100a 0x3e962a7833106ee 0xc7c6248b7f1f19) (w 0x3ec60db8c3e9f5f 0x20b27d9c5991fc5 0x199c15081d903a2 0xb442bc857706ca)) (q (w 0x266474b876f059a 0x1bb437586f3131a 0x7461a480f5020a 0x37f20eccc490d3d) (w 0x1564794482d86b6 0x18ac6b64f298a8e 0x34a6b6c8050d36 0x3ed60db80d381ea))) (q (q (w 0x3ede0db83c301a5 0x39a796c4b31e59 0x3edc48d4fbd81a2 0x13c424b85b29f7f) (w 0x2e965d28e32892f 0x25127ccc1871f31 0x3e9434f4fc58786 0x153c7ca4fa58a9e)) (q (w 0x12444f04fcd9c02 0x35b62a78d6d13c3 0x39a2341c54f0d05 0x12447224fd9885a) (w 0x26541de8a189c8b 0x6bc37585ff1332 0x3f6e07a8abb0212 0xfb616d829307d9)))) (q (q (q (w 0x3eba7f3c6051f6d 0x280460b4faf8922 0x37f47d989b09403 0x5de1a081769363) (w 0x2b1479782411c51 0x11ec28c851f0e62 0x37f62d385a51e1e 0x16a2797ce291e5d)) (q (w 0xdb27d9c47f0a5e 0x3cbc1a38fe984d2 0xffc65781e89e5f 0x1b0c0c4806d0bb2) (w 0x196398839500ca 0x9a036c34b1fd1 0x86a013c0c30472 0x32f443c42398506))) (q (q (w 0x32be788853e8bb3 0x27044ca8ecf0b4d 0x38461418e109d9f 0x3c46184826d06dd) (w 0x3fa63088e1912b9 0x30fc396824d0c7d 0x2bfa70ccfe91c32 0x2c41324aff891e)) (q (w 0x2a227fac64b1fd3 0x17bc26f500184aa 0x226a801c9951dda 0x13c463e500782ce) (w 0x407607a8dc2a023 0x407e209804f0811 0x32812c1671d99 0x357a813c48d0932))))) (q (q (q (q (w 0x12d477a4d5f80d6 0x2f9c35484de9deb 0x16147e946a9932a 0x2ea65d486c2a05b) (w 0x85e10b82131589 0x3ec43f986d7182d 0x255c45889611196 0xd245004c179236)) (q (w 0x244c45088bb123e 0x19b44584a01922a 0x229c44d8049205f 0x3f9c07a8e028093) (w 0x3c4c48a4e038536 0x2262024c0491c06 0x380e46288bb1fce 0x19b44a540498092))) (q (q (w 0x305e3368c169e27 0x135c4558bc11f41 0x287c77e8ec6a063 0x3d45744a1f836e) (w 0x40c450f896515d3 0x25147f388a6943f 0x12460b8a01143e 0x1b4439940499c06)) (q (w 0x157434d4a0184ea 0x3f9c7e688b0943f 0x3f344b04c178092 0x246a60bc049182e) (w 0x1260248c171f9a 0x255c45886031f69 0x3d47aa4c178786 0x27741e188a71ac2)))) (q (q (q (w 0x380c3028fb49c07 0x305e1e18049182e 0x1bac6f189c11d35 0x3d4336810912ca) (w 0x1cc4a289dd12c2 0x305c02488ab12c2 0x24ec6f18d38982f 0x28da49dc57301ea)) (q (w 0x24ec48f4d39868a 0x244448d89dd0cda 0x277660b89150092 0x22c44ab86031f7d) (w 0x1a0c6b64c1792c2 0x12460b84f31c02 0x1a0e649804993ba 0x196c0c4826719e9))) (q (q (w 0x1cc07a8f8f08c2 0x3dd44b986430ae6 0x181c48085e70ce6 0xda2230c8b112ae) (w 0xd243eb8771148a 0x33741f78f6293bb 0x26544e0871915aa 0x1dac3b8838908f6)) (q (w 0x318c2d38f0f0ece 0x2b1412089dd1bfa 0x1921c4c5730c0e 0x1e2407b8f2f14e2) (w 0x1dc438f898d1382 0x1f343e587cf136e 0x35bc2d284570fae 0x1a241a483890a32))))))) (q (q (q (q (q (q (w 0x181c44989671202 0x25cc2b98da110e2 0x179c23088e506ba 0x12434188b112ae) (w 0x122032c94b1236 0x19603280f78cde 0x7421c4c3491169 0x90445889571202)) (q (w 0x23942a78893158a 0x2914649835d12e6 0x1942a780f70092 0x153c0248c9313e2) (w 0xd34357404980ca 0x19a452f40658d0a 0x61c303839715ae 0x7460b685b681ef))) (q (q (w 0x2b2a1aecaaf0979 0x3dc2230c5310626 0x204c48e46838362 0x1abe4a6892f12b2) (w 0x1c661a781bd17a1 0x14dc1558a910d29 0xc6c5bf47cf8626 0x2f3c4ef8c4513bb)) (q (w 0x29943ef9014948b 0x2012548c4ad0de6 0x150c4f74ad58946 0x2b5656a892c93df) (w 0x18042df861b12a9 0x255c34d8961072e 0x138c68a8677077a 0x39244f781451236)))) (q (q (q (w 0x11e456a8043127a 0x5162a185b70b66 0x18046698c1307e1 0x211c49b8935072e) (w 0x19bc68a8671121e 0x25562a1869b0c36 0x255433888051241 0x3d452a49558946)) (q (w 0x274449386010786 0x2434337884500e2 0x128c23c8689100a 0x51434d89550086) (w 0x150c2db81650b66 0x25561978d3a828b 0x274645e8043117d 0x27be61586251f5d))) (q (q (w 0x7a256ac6711259 0x61c0398bb70486 0x2ede1cb8cd283d3 0x2c9a5e8c46f0cb1) (w 0x280c5b58f350a32 0x1b12609c6ed149e 0x263435184bf0c36 0xbc04e46c59406)) (q (w 0x27a017c13f027a 0x220204fc4eb0b0e 0x39ca09fc8850086 0x1f6a60bcd1d0086) (w 0x16040a247db893a 0x162c0b38dc499eb 0x345e0398d169a77 0x1bd408580210985))))) (q (q (q (q (w 0x35b63e68a030fae 0x174a5afc54916bd 0xc2c530418d831a 0xbec7854a6184da) (w 0x2d42d34dc58616 0x3a5c37587cb0212 0x336c63a4dfd81ea 0x1cac6fe85710832)) (q (w 0xdb418582fb04d6 0x26a407a8dbf06d2 0xfc65449a981ea 0x37f65b481050216) (w 0x100c216854d0999 0xaa618882a89c07 0x10625d7c1a7175d 0x844774e498a3a))) (q (q (w 0x42c26184bd007e 0x9ac6594e9b820a 0x36c60718db09d8f 0x386277ec66d1261) (w 0x29b435e8efb0a16 0x1bac22d898d132a 0x26440848a550dda 0xf0c30085bf0bce)) (q (w 0x5b45fe837c8a17 0x18d42b58d909eab 0x3dd60d78ea69ee3 0x3c6e20d84431e35) (w 0x293c4ca89cd1df5 0x3e3e08286ed0dd6 0x2b027d7c5371741 0x4fa7dfc0f70cca)))) (q (q (q (w 0x3a209fce010ce2 0xa4c40740e98652 0x14ee21f853aa02b 0x177a4f6c9ed0af5) (w 0xf041fb503182f6 0x5ec2f143f79516 0x40ce31b89ec9517 0x28da71ec5551c79)) (q (w 0x12c425e503588be 0x40f60bd8aa8a073 0x17625ffc54d17fd 0x2f4a2ecc8790656) (w 0x35cc5d64bd382f6 0x2c86590810aa093 0xefc26f5055820a 0x21e469e82bea0af))) (q (q (w 0x340e1a68d029a7b 0xa6c39d81c10e81 0x416616d8c0a8383 0x16da5c5cb8b1b91) (w 0x58442c505b888a 0x34f242cc36f061a 0x4417a8307061a 0x15042db4d3d82f6)) (q (w 0x36c62a88db0a0bb 0x1342535ca6b0ba1 0x25409c505f89d2 0x418e2a884cca0c3) (w 0xbbc10483590679 0x9bc7dc8690867b 0x3a3c1b64359862a 0xf1c4774fb99a32)))))) (q (q (q (q (q (w 0xe5c1ff83fb0d8e 0x12b45c589928d8f 0x1da44cf86969717 0x28c47db8f24a0cb) (w 0x16fc30187209f6f 0x15b45368e18a0cf 0x264423d847f0dd6 0x18042f38a550212)) (q (w 0x383c42b50698786 0x6bc834805d00e2 0xb6448480f501a6 0x1804279894f119e) (w 0x13a44a083c312b6 0x3c8c49884f5123e 0x25cc46781a113fa 0x3c8e33789729c1f))) (q (q (w 0x13d448f86051f6d 0x14b42d44fb7916a 0x3edc792506988fe 0x41ae02e84109f6f) (w 0x82411782371da9 0x41b67f3891e845f 0x3c94268822f18ba 0xadc51888b50cde)) (q (w 0x317649888cf1f6e 0x31747db867b12e5 0x317649889731c1e 0x2f560db85bf17a9) (w 0x383e5188fe71e49 0x3ede3a4829b0a21 0x2e925d5c1b71755 0xecc2694ba58536)))) (q (q (q (w 0x31c23580bea0df 0x402c56740bf82d2 0xec4580446b81ea 0x409e8138412a0e3) (w 0x2e3a839c6ed0209 0xa6c338894101ea 0x11ec40f4b8f82fe 0x3cc08450758ae2)) (q (w 0x41e603181bf20ef 0xa441c0823513ad 0x25ca11ac1631846 0x3a525c7cc5d171e) (w 0x1cc5ee4c5d8c4a 0x41ee2df8ad697bb 0xac2711c54d1c45 0x117c638507d8626))) (q (q (w 0x169422d848688bf 0x13c42da44878b52 0x41fe45c8b7e98e3 0x29aa83dc18720f5) (w 0x26bc25f82f50cca 0x133a535ca03131a 0x6dc53750818a92 0x29be30185bf15be)) (q (w 0x28d4537839b0381 0x12d47964a6f8536 0x31c62a88c709e5b 0x282a841c0dd099d) (w 0xc34842c3490536 0x42262c5893ea10f 0x159a2b4c62f0ad1 0x35aa845c41b084a))))) (q (q (q (q (w 0x350c4fa4d6b8ae6 0x34341e9800c9a87 0x345e68b85a69a1b 0x16dc2de849d1375) (w 0x2fde5fb8b48a11b 0x3822847d06517b1 0x12d61518eff096a 0x424646085731ddd)) (q (w 0x1f92131c2630435 0x19c44e850938fa6 0x424284ac8cd0972 0x6dc33688cf148e) (w 0x226445d866f118a 0x19c445f80f5119a 0x22f445d8c6d05ba 0x26ec7794a47a12a))) (q (q (w 0x22f4466854f18fa 0x424645d909513b6 0x425e16d893b116d 0x276c33688cf0cf6) (w 0x19c445f8c93118a 0x230484a8a47119a 0x24ec4624a47a122 0x233433688cf1926)) (q (w 0x230c7ba83eca123 0x231433d80f5098a 0x233c2b98a471926 0x22dc26b89d10cda) (w 0x1221f6c8cd2122 0x291c1f383ed040e 0xfb646684d713a2 0x15cc68a85191aa1)))) (q (q (q (w 0x12444c866d119e 0xf9c46684d713a2 0x425c4624f75948e 0x23341f68f751926) (w 0xfc21f6c66d119e 0x193a7bac78f0dea 0x128416f50919a16 0x425600380e685bf)) (q (w 0x2d2e3a887ed1695 0x22fa6bbc1691aed 0xfb61f690978ce2 0x38023edc4910fb5) (w 0x3f344e850999f2a 0x291c1f385c30ce2 0x291e1f688c1119a 0x230446688e313a1))) (q (q (w 0x19c452388c307da 0x59c224908c87db 0x3ed41de84091b0a 0x226430184f70946) (w 0x3f9c45d48c39186 0x3722461c8991186 0x13cc45e84ad0856 0x416416d88390cf6)) (q (w 0x19c445f83ed10f2 0x1d4c62389ba8857 0x22647f388bb02ce 0x10ac33888bf118a) (w 0x230e46188be9073 0x230c50b89bb1f11 0x3f9c45d84f71072 0x19c445f842b1132)))))))) (q (q (q (q (q (q (q (w 0x8ec131442b918a 0x98e177865d0cb6 0x193a41cc3c707f5 0xe02461c6530502) (w 0x2ff41bf49bb82c6 0x291e150868293a3 0x2e7407881b501e5 0x19b44654f898cd2)) (q (w 0x1d443da8e70a11b 0x18d475c88371062 0x20f414b84a70cb6 0x6dc78086eb1672) (w 0x22641f6866f118a 0x4234467857305b6 0x44241ec8cb01ea 0x20f445d8e719fce))) (q (q (w 0x20f646582db1132 0xc5e1a6834f062d 0x20f6465883d212d 0x197257ccaf911dd) (w 0x2d2c41848c39186 0x232a5a5c6ad106e 0x3a8a41ec83d0cf6 0x196c4ca853108f2)) (q (w 0x2c6431a8e7f10ba 0x1544ed89490786 0x19c446288bf0ae6 0x233c43c88c70cde) (w 0xb6c41e83ed211a 0x22fa751c8cb0526 0x22ec4ed84ef05e2 0xfb484688cf13b7)))) (q (q (q (w 0xfb284dc83d1196 0x42344679097058a 0x426e465909b213b 0x2c643e587e910b9) (w 0x231407a85732006 0x22f4274866f117e 0xb6c1498ea32136 0xfb484688cf10f2)) (q (w 0x226242ec8cb107a 0x13a445f885d1ce2 0x2cba42ec8cb107a 0x21e65fe832d0c8a) (w 0x353a40cc8191309 0x12145bc48c5890a 0x277c1408bfc96f3 0x426e58c815f1d47))) (q (q (w 0x217445e909d1195 0x4234467883d13b6 0x206241ec8cb07da 0x2faa42ec57301ea) (w 0x2e044df49db9c96 0x19bc21549bf9c66 0x10ae465883d1182 0x20f61408c491855)) (q (w 0x168209cc1170271 0x10b45804beb88fa 0x336e66d85a89603 0x38ce03580630e7d) (w 0x2f7a18bc349062d 0x15042a288bd10c2 0x22dc33e85190fb6 0x1f6e46583ed0856))))) (q (q (q (q (w 0x425a5efcdd31051 0x230481488cb0fb6 0x19c446547db9196 0x42762b9896e9c97) (w 0x22dc3ed8e4b117e 0xfb484688cf0856 0x25e451b47db9196 0x392e224840c92f3)) (q (w 0x9fc0b180a9004d 0xea404c8454804f 0x9fe2538e308133 0x16821d4c2970981) (w 0x16da260c57508f6 0x1a6a3edc5bb0fb6 0x5942da46cd8d9a 0x42362a48b5c9c63))) (q (q (w 0x145a84ac00f2129 0x33527a9c4cd1ea6 0x29c061509f9a6e 0x16d60b585b48187) (w 0x2bc2850c67d08c1 0x1f5c36b8aaf955e 0x2d4a851c7cd1406 0xed25a9c98d133e)) (q (w 0x3b3a019c033089a 0x8c412b444d8ae6 0x179c70c423185de 0xe8601083a084af) (w 0x39841eb8d7d1bf1 0xd2435a89749afb 0x3d423b82d1029e 0x19c45a4893f0c6a)))) (q (q (q (w 0x1c541de899914da 0x6dc13981e71886 0x310e42a806f0c06 0x310c47382d718d9) (w 0x16bc4fe88b302ca 0x15047e885b10b56 0x16be33789630a9a 0x25d449f83491cf1)) (q (w 0x274c182866d0ce2 0x154443985af119a 0x12f421c83848b5f 0x199456b45b1897e) (w 0x310e2b98e9293a7 0x386645180431149 0x1772635cc6b0da5 0x1b4c4334ecf885a))) (q (q (w 0x429649088bf127e 0x228c45986d310b5 0x429e2568a148da7 0x42a649680431279) (w 0x42ae2a0854d0ec9 0x28da5ecc27317b1 0xda434b8245086a 0x42b66e08c9f06de)) (q (w 0x1cfa815c2e52055 0x2e8a857cccb1f0a 0x41a451b50b18a32 0xd9c1118690a167) (w 0x9446c850b58616 0x153440a4251930a 0x2b8c16850b78a82 0x55a571c4ad01ea)))))) (q (q (q (q (q (w 0x153c6ae50b9822e 0x3ca62a78f289abb 0x125a7aec3271eb9 0x155c5d144978a9a) (w 0x285e2788a16a177 0x418a533c2db14cd 0x13d4730506389e6 0x29a65348e649cc3)) (q (w 0x8d20bec17d1de1 0x8c4131417b82f6 0x8d61898c6a8463 0x2022131c60f2055) (w 0x18dc76048098c22 0x39962258f1a98d7 0x2f72760c3bf20e9 0x180c83d4bdd8c0a))) (q (q (w 0x1c4e13987129de3 0x3bba2e6c2730b99 0x8147634eef81ea 0x2f563018bd4840b) (w 0x41e2763c30d211d 0x81478a4f1b81e2 0x3c563b190ac840b 0xb3a815c0db144d)) (q (w 0x16e283ac29b2086 0x1de283cc59d1fba 0x2b223bcc5450b0a 0x2a045834ac98616) (w 0x41ee24884769503 0x249261ac2091869 0x42a847c9350086 0x11fc7bb50ad9c66)))) (q (q (q (w 0x18c62c83609eef 0x115285ec10b00d6 0x174a04dc09b0c5e 0x4340aa4455843a) (w 0xebe1d785e0821b 0xb9e17382e50599 0x18be2a884f31455 0x7940e0802115ad)) (q (w 0xa6c0db8f4b159e 0x3e6a515c1870b7e 0x133a78ec3491e3a 0x3f2426d50bf81b6) (w 0x26644ca8dc91e76 0x6dc22f4fc981ea 0x372426d85330a42 0x265425e80f9059e))) (q (q (w 0x1bb43758a031332 0x3e614d80f5095a 0xb3c0db866f1229 0x430607a829b1332) (w 0x16c40e990431dfd 0x1cec3d28a2d1e6a 0x3e1408380692182 0x23ac48b829b01f2)) (q (w 0x10c48e80f5095a 0x372422f84da8b63 0x34b46e4445f81ea 0x41a696c5ef0bda) (w 0x42d43414f8580d2 0xa8c15086630586 0x21fc0b38a448d07 0x22842d888bb05ae))))) (q (q (q (q (w 0x307245dc91b11aa 0x31ca82dc58b20b6 0x162c85d4c7382d6 0x3b2c81685b6a177) (w 0x249c4b084f30aae 0x3f4a816c9370086 0x40b42d681450922 0x249c4b084f31c9e)) (q (w 0x155c44489370086 0x10c493896109e6 0x161c43e45ad926e 0x127480d8fd290fb) (w 0x16e42d68ad90aae 0x16b40b0858b0aae 0xb3434182d08b5b 0xaaa341cb870692))) (q (q (w 0x222614d82cd1862 0x4222618c58520b9 0x824327502da03a 0x2c1c6da84730c66) (w 0x19bc47f8e6103e6 0x2a0282eca170946 0x30244098661104a 0xef4674804f09c2)) (q (w 0x15ac35284a320ba 0x1d4441b874f0fbe 0x1386279866f09ae 0x258c2708d9b1239) (w 0x24bc1a48e010cde 0x1f7c2b580f5130e 0xb7433d44e18e9e 0x24bc4b884f309c2)))) (q (q (q (w 0x15ac1b180f5130e 0x2334816874f0fbe 0x23bc719883889c3 0x12bc25883f70f2a) (w 0x20e62568ac0904b 0x40b63a984e112e9 0x41a82ec0f5127d 0x1eec37a89f907ea)) (q (w 0x247449784ad1df6 0x239c4ea888887eb 0x1b5c1fa803900aa 0x258c77d87bb0ea2) (w 0x12b4605891d0cde 0x22cc2ce896b125e 0x19c4700905d127e 0x21cc2a88e24a0bb))) (q (q (w 0x7c45544e259f1e 0x3bcc2d789590d5e 0x1384712891d0ea6 0x19b4337897512c6) (w 0xb6c473892f09e6 0x24fc07a82d9119a 0x22cc2ce905d0ce2 0x584336902c89c3)) (q (w 0x19c449f8ef910e6 0xb6c47382d9119a 0x25d22d7c8b320ba 0x258c3a7901d0ce6) (w 0x16bc48e83f51522 0x3d427084b90072 0x239c4668671127e 0x22cc82e82db05b2))))))) (q (q (q (q (q (w 0x258a1fac90512d6 0x3a5c5c444e18cde 0xd2407a80730b5f 0x38967f384e090e7) (w 0xfd2816c5510b6d 0x19c449f4e259c4a 0x2c1a712ce2520bb 0x42262e18b490c6a)) (q (w 0x35f46d785411fa1 0x1d343f7908912b2 0xd240db8a1705a2 0x19bc251897512c6) (w 0x13cc44a80f50cda 0x389448e8c0b05ba 0x41741fa81cf06c6 0x10242248d849afb))) (q (q (w 0x42260378b8c9fa3 0xef437981f90821 0x3d41688ae30e9e 0x258c49f8349036e) (w 0x19bc33884a312ea 0x24bc1fa84f70cda 0x389448e41f99afa 0x3f9c82e41f983f2)) (q (w 0x3ba43a44d7d87ea 0x2912774c2cf1c4b 0x275414d83ed05ae 0x7e44738895059e) (w 0x27561fa81b70b3a 0x43066be8c0b1239 0x37e41d580291be9 0x256448e892f0d5e)))) (q (q (q (w 0x233414d8e252086 0x24fc4ea90c105ae 0x1674482896b0ce2 0x7e447383f5039e) (w 0x7e66be891d09ee 0x13840fc80f520b9 0x1ebc3338b9283f3 0x3de0c38fbf01ee)) (q (w 0x145a1fac5511bd5 0x36ba270c1190a8a 0x17cc50946af8a82 0x1d443b88f7e93ab) (w 0x1bd43eb844c9727 0x7e44b8444d8dd6 0x36be33789709afb 0x41d27bfc66d12e1))) (q (q (w 0x21527dfc0f5036e 0x28b242acf3d178e 0x1bd436b810703a6 0x3d44c38b0d0f76) (w 0x70282ec29b095a 0x25ac7df41c1873e 0x23344598187120a 0x24147db88cc920b)) (q (w 0xa6c45981b71d66 0x36bc4b148cd919a 0x2152466c8cd120b 0x3bb447386eb05ae) (w 0x3dfc4ba85732026 0x25c46be894d112a 0x22cc07a81b7119a 0x60c5ea4855920a))))) (w 0x24161398d2e919b 0x35f44a6857320a1 0x4b5cf2712e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(4,8412688192242479177875),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,15975186632399147565061),(19,62871669760841434258440337),(21,828759099802173573),(23,544755279439118145865691381904),(24,56825601668094157741260933),(25,116561655931021),(27,1031440876323504277),(28,6235476935654773530689),(29,59243416400319521383055493),(32,12618969216239284699143),(33,16979255381),(34,13208337187768711176199),(36,9335079439123485098071),(42,6235476935654773530676),(43,1117016417478754461),(44,262474421489161483201370275844),(45,64987179143083960426365063),(50,210015244501051),(54,1441221704109383721),(64,1013416031379914917),(70,127001042673703),(76,71334740861516989435453573),(77,8117504253867792375965),(79,1013428127551529120),(82,1216014784571498502),(87,8191286718314249896071),(95,62569032400989367489888392),(96,564563529583925776382690467982),(97,7674638256168252833927),(102,1531274456545288211),(103,172884213794315999365151217887529065201710),(105,468430991934406694),(106,1117016417142833309),(107,959366236768223379),(116,64080189734067643522105476),(119,6308945939),(121,154484739457046),(123,454910296507981865),(124,695760084921348275183100010537),(127,103366958029716177836752903),(134,703217044707568014481454235677),(135,1270064574820999191),(136,136901278089268),(141,8191345273908451582099),(156,6936818032816577216652),(157,8301958157414907936913),(159,1139547610023395491),(162,1139534415682822360),(184,1139534415682797725),(185,1026920227353051177),(186,572025877991792693),(187,140195182403647),(188,1144034165945630846),(189,869295894495010961),(190,9334921797191997907104),(198,107598382910851810972770309),(200,10773132750418941878276),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(220,108202698242201285109817351),(224,93393320049419584153231401),(229,126455112851590),(230,126455515504774),(232,8302034753247350628509),(234,127007486189744),(236,1139531664957227170),(237,12101532540045925842961),(238,837764099563708551),(240,125907571744901),(244,89464348029153588610981929),(245,18858082357),(246,4685936921012739637289),(252,138555177050236),(258,17614096561584327188257083269163991089),(259,139103590318248),(263,2535563670948496279326200072478766),(266,1711436585126027349),(267,139102986395829),(268,3457034751262653465548171999537449819902935058),(269,102266259734690),(274,11364509455475414466564),(278,126034501461787381667758092),(279,139653413183653),(280,114362028630178),(282,68725181423645),(284,837766849014022289),(293,170427658133519),(295,1711436585126035507),(296,1720444885033271343),(297,128452426897000134244352014),(298,15839125671),(299,59485508650031222213458178638443257922),(304,3579091739247865643088),(305,32945590051500394952376348),(319,130855373971601),(325,869296994543485073),(339,27807507699143586621923340),(340,11363757328498919055401),(343,1139516821416157346),(345,136354543165644),(354,4686035998007800537161),(356,127007486189734),(367,139101979672721),(371,170428396429334),(373,155039394127890),(374,126941712344346214680379418),(376,572025878663061589),(395,38387305766268417840873500),(410,16980025517),(412,76473265886177124265771165),(413,864795044384989340),(414,9408974489714014150812),(415,1135011022027219100),(424,14462814842529937571886),(426,1148524020670759074),(428,63144333702548070753345090521059696648),(430,12545173129390964834357),(432,1842008532686258180),(437,140200551743650),(450,30225949719762040749342724),(451,76472860093848946206097584),(452,1144006668691431464),(453,139103590686877),(454,887298196832829572),(455,896305396087570564),(464,11953868503918762827785),(465,11953940561512800755716),(468,869299194304897169),(471,125907571605637),(474,954875284611965060),(475,1026932878649892996),(476,1026937276696404100),(477,1026937276964839556),(486,12027664488512367419398),(487,12027736546106405347334),(488,12027736550504854511622),(496,999917878962151559),(498,1035945575865442438),(502,136901278269492),(504,18791079953),(506,8302007727800288780421),(507,886464203882927368394676707396),(513,981897982156275784),(524,15053020595190753755202),(526,923326993851793540),(528,1396172513494843433),(529,932334193106534532),(531,2150190453584401461496005454520324),(532,986377388634980484),(533,12953485364),(534,1031444175731146949),(541,153948272066633),(544,126035128835749417312296977),(547,129757472956561),(550,1265581320789745743),(552,42374254146951490229057084915230965917),(554,107598382910851810972803117),(559,6936846558568128991572802887286790),(560,4612235510914549719069),(563,42207532655818064223487422742362464392),(565,391846156487131144),(568,4665484110048257434146167671890056),(579,106397868775004646683508752),(585,8302034753246746378385),(587,1013431976244912329),(594,16980345037),(602,549493036447744019),(603,1387164214124494853),(605,113812943798447),(608,12987079838376689000521),(610,139103590621397),(612,1031443625974988949),(622,15839567909),(624,123709958086813),(637,8302016732800721944648),(643,1585320401255948368),(644,1585320401255923739),(645,2555893126203498307718973206216712),(648,229251731570724),(669,2211045119104011747347490360803356),(670,4685896368825488080949),(689,77078356084374783311388834),(690,1135030266232471708),(692,112713432170669),(702,136903694753973),(703,311992929939422362203222278210),(717,869299194305093801),(726,1139537164662710374),(727,423386197889564680),(728,75263011360500051603791913),(730,68010268698602297355378833),(736,125359158239381),(738,124833028351989302738337814),(739,5838962741),(740,114852565098905084663398469),(741,68725315903517),(742,292768063391186961),(743,9408979010358152020125),(746,13134550211474074664996),(748,1139516820946182196),(753,139103590449316),(756,614084758006532751171349880980),(762,9335065917328413073570),(774,563003285440045109),(779,572017632325853249),(780,564556275143456272935235666085),(784,1639370194458083372),(785,1639378441399271468),(791,1148554809278374045),(792,5838905380),(793,1135037413527748780),(798,1648378493358686254),(799,1765480330611507246),(807,1144045712428351662),(821,1927607717301207090),(833,63144820938417884861338469122250555396),(835,9408654724793481052317),(837,10331113540514049720342),(851,136352395419820),(852,1022576859681883557469633372182),(855,1031448024424554697),(859,1751936540138848260),(860,229254349103186),(861,1480779323962796200058799742124041),(862,107599010100150317097787465),(863,3449113),(864,15827612679809471152133),(865,1823994134176776196),(866,1032518465439511900904701468740),(867,4650151841973415766069352903085608118167601156),(868,1878069770264739893),(869,563000536660934709),(870,9335079442971776032900),(871,2695176),(872,1751958533056086060),(873,76170148811899393718763560),(874,1769972931565568044),(875,3547445),(876,423386199433068552),(879,3318029),(880,3350797),(881,3350799),(882,3481873),(883,2892049),(884,124825649438156246720233486),(887,292766964349321224),(889,3514649),(890,3547417),(891,3186971),(894,3318043),(895,3350811),(897,3416349),(899,3547421),(901,3252517),(903,262474118076930293647676858374),(904,124826276807624029391618052),(905,468410098126192657),(908,38387896273771601955954735),(909,3481897),(911,3547433),(912,108211847831768195333365839),(913,126035017979635242799349786),(914,1783483730447679532),(915,119688268305299409180672066),(916,1819512527466643500),(917,1842030525603495980),(918,14499618272979467206722),(919,14794766178158820032578),(920,14942340130748496445506),(924,37782769240641937435402317),(926,154485410668594),(927,1787965337157812228),(930,139102180974737),(931,1878069770868924493),(933,3449143),(936,3547447),(937,1121520017173192864),(938,1878068121400131634),(939,77078171657462043473445021),(940,564567156693426008650593599645),(941,414377899861278725),(942,307041168527758110209454997532),(944,1711436585125814331),(945,208915598762076),(946,981897982156013608),(952,3547457),(953,3252549),(954,572008834085126182),(955,3252551),(956,123709756670109),(957,3318085),(960,3252585),(961,193520556802127),(964,3449161),(965,3481929),(966,3514697),(968,3318111),(969,1026900988382969956),(970,14610298737421724516418),(971,900800198816596040),(972,954843394345042004),(973,864771401797632064),(974,1134987379439861884),(975,262472305868950137102397882384),(979,2793480),(980,869298094524981415),(982,227053312294950),(984,196266852524068),(986,3449175),(988,14093884496541143916583),(990,1387177408666705956),(991,14316060564862980653060),(993,311992929976338370547801489474),(994,210560637779990),(995,1143994578694602878),(996,963850593599782998),(999,37783433354946639397535773),(1001,3514721),(1002,1035908187637710950),(1004,1008886589873487968),(1005,8302034751045911183412),(1007,3514711),(1008,3449189),(1009,3481957),(1012,1585335794821480477),(1014,3449191),(1015,3481959),(1018,657604719426961424),(1024,7674638256168252850309),(1025,1139532766214004893),(1026,1139531116745236680),(1028,4095636594410358423596),(1029,136351858360373),(1030,1860053722890649650),(1031,101166882300067),(1032,32988905897992),(1033,1031448024021803144),(1034,136354073264332),(1035,1139534415280119956),(1036,4686035996358532907030),(1037,1148541615004549255),(1039,3579091736498750930966),(1040,1121520017173192861),(1042,32704756601788517444756623521200286780203114971140),(1045,3137877),(1046,17114456257),(1052,1531279404482338889),(1054,1139536612759576738),(1056,9150598491437006422173),(1064,15089914069593136472110),(1066,1134999473396310101),(1068,96722367338178761611288624),(1070,572025878663061566),(1072,810733703222796349),(1081,4685896380920854224937),(1084,623991603678498999639297245341),(1086,1013430876934693071),(1089,572024229797994543),(1091,55531176108073),(1092,93703115083779060013637654),(1094,38387305919405100231991337),(1095,1139540462392541341),(1096,9187509989583680348329),(1103,103366442524805),(1111,140203706294335),(1116,8412562077158187901096),(1117,68009456807604946756763712),(1121,9372008965414309183681),(1122,436900845800529928),(1124,2576128492272046993798198600974340),(1126,3984960646211441106985),(1129,5132014198391870860210784898973858),(1137,139103590686933),(1142,136902083592256),(1143,32039670540121858879045636),(1145,436895898468384797),(1147,154487558414404),(1149,50583239688200),(1150,436895897662758920),(1151,1013427027637223560),(1153,136349240836228),(1154,31434469665955660219686920),(1155,31435650392705809278074888),(1157,229254349103172),(1164,31133566511758590756855849),(1173,391848905870377013),(1181,572013784035156033),(1188,314474552969101674194794111049),(1194,139102986444973),(1199,14943123743887035875332),(1204,84931097580054907558871062),(1205,138546787311701),(1207,572025878461734977),(1211,9187487472685860585656),(1212,3813571725788089097428966604677465285943738412),(1213,76473708738652469648138293),(1214,2892057),(1215,154487894032476),(1216,563003286044188694),(1217,6936804533563372576901),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1396172513696170031),(1221,1855552871975321687),(1222,3416421),(1223,51682885550102),(1224,423386198426435592),(1225,20670021685),(1226,3383639),(1227,125907840344228),(1228,3383607),(1229,2547993),(1230,4161183766),(1231,3416445),(1232,4612172460519632535612),(1233,1589839396126687324),(1234,4612235516962065334364),(1235,4612235513113774637133),(1236,309517049934625056153391317009),(1237,3456788386828941772213592664506104151971774468),(1238,2293847),(1239,1878047778421571637),(1240,140201625485474),(1241,122113314269300151913250860),(1242,3468379744109852803089),(1243,1589840493758890006),(1244,1544804497485185046),(1245,869299194036617361),(1246,1540282755446104086),(1247,414379000178745385),(1248,3383679),(1249,3137917),(1250,1013428127551529110),(1251,972894630990479493),(1252,972894630990749829),(1253,169329153187869),(1254,1387154319325175837),(1255,136351857418281),(1256,58337681351883070110957725),(1257,31435797926119403896061988),(1258,7748727257969004527485739950465046),(1259,106115691282594),(1260,13208364209916567396422),(1261,4612077878329112600605),(1262,869298644079485090),(1263,869298094524874912),(1264,123709823844559),(1265,136350247157824),(1266,2531613),(1267,27807249431213007027019788),(1268,51509735027119074660946957828498800644),(1269,9408695258289840373905),(1270,262472306053458114634320543810),(1271,9335083949320652202146),(1272,139102986444981),(1273,3579091739247999860758),(1274,4686022494356415168604),(1275,210562987049040),(1276,3800421139085892550678),(1277,3449141),(1278,136903694655657),(1279,12581165904211053289513),(1280,32038674262801896899411984),(1281,3416405),(1282,563003286044205141),(1283,16980418756),(1284,3579082725450198777904),(1285,292768064666509362),(1286,1391648023146627120),(1287,3449173),(1288,27808430166961558508511244),(1289,115465033918161135642271766),(1290,4612068869479248314397),(1291,123709353992393),(1292,12618969110135272095766),(1293,999917878962102407),(1294,1585320401457242129),(1295,139104060350621),(1296,1013428676904665224),(1297,292768063861080086),(1298,9335065917328412975266),(1299,8117540287063462060180),(1300,9150598491436335333533),(1301,38387232159458098866987049),(1302,20669964324),(1303,139654687866966),(1304,16711139414),(1305,139103590645948),(1306,11363649245956354228265),(1307,262470492037476332793191841836),(1308,136902620135496),(1309,13422477384),(1310,959370087072440467),(1311,27917623313),(1312,7933005284632488460420),(1313,3579051193653321220108),(1314,8301904129064598519968),(1315,262463237486290336104581316612),(1316,9408843893572164190248),(1317,4685936917165254262831),(1318,972890232944377992),(1319,3416373),(1320,139102986543292),(1321,139101979771037),(1322,3837283095438648590344),(1323,2793781),(1324,486445391383273513),(1325,3136315825087020679204),(1326,2924885),(1327,31435797993682746101760036),(1328,37782769078483210838769672),(1329,210560839303216),(1330,3514709),(1331,1121502421430075528),(1332,1139536613699035293),(1333,1032518465439133596885661024309),(1334,3383655),(1335,31133566426180850310094889),(1336,1720444883154198590),(1337,139104194699472),(1338,9335065933273479381197),(1339,186922681532467),(1340,139103322153148),(1341,3837283095438514372616),(1342,139103321890973),(1343,1144045712428294318),(1344,1135037963283595461),(1345,8302007725051375820960),(1346,8302025743848468717728),(1347,115465033918152339079282710),(1348,869295894495019144),(1349,139103590449315),(1350,170978420703292),(1351,122060556427451),(1352,129661205255272507137081366),(1353,4612235510911798231069),(1354,37783433336941040001228877),(1355,1391681012522254396),(1356,14020097521897922011165),(1357,7969952819276588228756),(1358,11806979180394720010300),(1359,1396185707835703334),(1360,571992890830897190),(1361,209461327659056),(1362,4612235510912603635741),(1363,2629929),(1364,125908377215140),(1365,1445724208050700348),(1366,972894631259349128),(1367,102770058298488782059905053),(1368,274854729019115366590001463342),(1369,454903698096013353),(1370,572025876515299350),(1371,1724930340168548422),(1372,139103590580424),(1373,34087410778120),(1374,11474370266987869290534),(1375,3137847),(1376,1531279404348096585),(1377,8302007724501015724182),(1378,1139531664151920802),(1379,1139514621721690274),(1380,1441220604597739537),(1381,4612235510914550038588),(1382,4612235510914415722556),(1383,169328817643556),(1384,1878069772278399036),(1385,77078171598924046625570973),(1386,14430142548),(1387,31435797993673398306619428),(1388,139102919516317),(1389,175930383802416),(1390,170428463489062),(1391,13134545706772720951337),(1392,4686022487209388245054),(1393,391859901523542054),(1394,846777897163399315),(1395,89467041267314542250369062),(1396,572010484829003829),(1397,188572754493532),(1398,3579091739247999860806),(1399,1396185707835727910),(1400,1531277205324840989),(1401,7449976913),(1402,74961702850860256048349344),(1403,1711437685778513980),(1404,59485103001839148995564243455951552516),(1405,194068164886588),(1406,1117023562760503398),(1407,7637857366808617689224),(1408,1031444175731146957),(1409,869291495843684413),(1410,1139536614907257008),(1411,1135037963283595468),(1412,4612235516959917588540),(1413,572025876515299366),(1414,3468379744108309430294),(1415,423386198426689574),(1416,8302025743298780012704),(1417,136354073288905),(1418,35738288988177),(1419,328798510952874025),(1420,869295894964748445),(1421,18791718920),(1422,12544240884268099321929),(1423,193528073035868),(1424,1788082988593463319),(1425,8449347444825528172629),(1426,14021056788618216644668),(1427,186923151433779),(1428,10478165009568131948570),(1429,51513832130822087532393477757483761686),(1430,32038969451239472898433028),(1431,1135037963283333292),(1432,18791079977),(1433,8449347445925241126997),(1434,12101519016052702871593),(1435,8191210155471317213334),(1436,153934379532305),(1437,6174728277),(1438,563000536660975669),(1439,15385147574503101579341),(1440,15975497418159247663142),(1441,1711498158918287452),(1442,15385615950516098662469),(1443,218257487486980),(1444,1612349146651205673),(1445,38387896273771601955635238),(1446,1139547060267884750),(1447,4612235516961729716306),(1448,1855551773201891413),(1449,126035128867289459990233148),(1450,869298644079460514),(1451,851279847053607069),(1452,9371594577066536345673),(1453,1711436584052219964),(1454,122060556427421),(1455,140202431127709),(1456,936844940499099784),(1457,16980418724),(1458,2531609),(1459,169337474687026),(1460,1531279404817883141),(1461,126039851738175487900819497),(1462,101167217877140),(1463,7674624745369370738828),(1464,1860056471401144342),(1465,1148554259522642124),(1466,92368641007625),(1467,154487894016080),(1468,436899746288902152),(1469,14020088513050138124341),(1470,1139534415213011077),(1471,106115355779234),(1472,2793753),(1473,3375126),(1474,1139534415481471184),(1475,67),(1476,27649032200),(1477,391859901523525685),(1478,3837138962656239206408),(1479,139649050722388),(1480,3210102802481169088534),(1481,130868618329269356206563365),(1482,454911396825079849),(1483,50583239802902),(1484,414377900465373192),(1485,1441220604597878813),(1486,18790817799),(1487,35738289045526),(1488,50583374045206),(1489,1013431976714281105),(1490,391853303312752676),(1491,9335047913926496157736),(1492,14943123747737004294150),(1493,1396172512890789910),(1494,14905541226988472623148),(1495,125908377051269),(1496,153936527171606),(1497,572025878327337020),(1498,1855551772463710237),(1499,107598382910852910686052425),(1500,292768064666509350),(1501,8117526762517664342163),(1502,29058629685),(1503,10920927395334150496294),(1504,9371909852130196578344),(1505,2891784),(1506,3579082725450198794288),(1507,869295895300292753),(1508,8117553784115428565140),(1509,4685909894469455093782),(1510,1441187618913329169),(1511,869295895300382880),(1512,1062963875161890992),(1513,15369609379),(1515,35738154827798),(1516,11806479192864413949969),(1517,1535796200598241372),(1518,1333122119449780260),(1519,3121174),(1520,15973589168),(1521,2433032),(1522,10920940906132697063462),(1523,124825649627337670324174870),(1524,1585335794821480533),(1525,12986944728738600443921),(1526,139100369068205),(1527,9408708773487171616928),(1528,7674638264415596716168),(1529,1531292598487629853),(1530,140204377366732),(1531,38387896273771052065603625),(1532,423388948346871830),(1533,109960826789897),(1534,869298643609600157),(1535,8302007727800557576352),(1536,3375191),(1537,4686035998008270299198),(1538,1139516820744904866),(1539,314470321470415540720478142508),(1540,1013428676904648840),(1541,136904298799288),(1542,22884458513),(1543,9335065929974206242976),(1544,2150185501824428796423941451300870),(1545,84936373348858888844648489),(1546,77077433585028865186873501),(1547,9335034403677772824780),(1548,140202833838225),(1549,1013431976446255264),(1550,1013428677844271264),(1551,1013428677844263072),(1552,8302007725051778171037),(1553,869298094524874897),(1554,15237906878391454023718),(1555,104466222637213),(1556,8117414171977224265876),(1557,16980418748),(1558,130856984846512),(1559,9150557956290641444996),(1560,1013430327178862752),(1561,7674714826158011121799),(1562,1135012671898640540),(1563,1031425481885515909),(1564,13208364209916567396390),(1565,8301827554674377588872),(1566,66497856797758229383905413),(1567,13208332683068834390054),(1568,8781650092566125265041),(1569,4686036005155297222741),(1570,8301904129064263057570),(1571,15369609417),(1572,1139516821281816738),(1573,1720444885033402430),(1574,9298194926832661831741),(1575,9298059818841827450941),(1576,13208337187768711561257),(1577,1013428127954239645),(1578,118209647976595),(1579,129756332417199),(1580,2293779),(1581,106115624304785),(1582,9335083946569658286237),(1583,4686035998008270356542),(1584,572010485097603134),(1585,1585336894333083677),(1586,170430141284371),(1587,20804255763),(1588,1585336894333083733),(1589,38387232159456451411697686),(1590,136903493492920),(1591,4685909895569302265918),(1592,68010268667072701447536797),(1593,1013430876934217873),(1594,1585335794821341201),(1595,1585320401457192977),(1596,990910679572979869),(1597,4685968442362645954608),(1598,1139529467276402889),(1599,136354408882380),(1600,981897982156210240),(1601,1720545490481061935),(1602,12101519022650443767849),(1603,250083535267882063511752671273),(1604,1585320400853245969),(1605,62871559003799854209179781),(1606,7674750854956036792455),(1607,1148524020469465248),(1608,238048629997628),(1609,139103724535895),(1610,3137817),(1611,1585335794821406800),(1612,208924121587772),(1613,990910129817329812),(1614,8412688192242478907524),(1615,1711436584052072507),(1616,1711436584052023325),(1617,74961075566961964667256977),(1618,136353871487108),(1619,1720444884831576111),(1620,841831266974935055394060419076),(1621,1148524020469465245),(1622,37480722203628425615786028),(1623,2515281262251981731506388558430236),(1624,32038895664264827462058000),(1625,262470492148165809933201719312),(1626,1639378441399271473),(1627,11252991316006586122306),(1628,170427591024662),(1629,13209264929842041069615),(1630,103366442524835),(1631,114859759342597481028878381),(1632,15385147564608570695757),(1633,15237560097920201842711),(1634,140200686092433),(1635,9408978994413287415970),(1636,124825391359385098214801449),(1637,18790817797),(1638,1013428677307343008),(1639,572017632392921147),(1640,572010485164728405),(1641,13134568226422474448964),(1642,8032705751221024315005589015511069),(1643,1139516820946329764),(1644,9334957830937624461457),(1645,53332488618006),(1646,519972560299795235629690440237428496515116),(1647,881516070503235683983752314957),(1648,12101532530700077023273),(1649,14094897809210108289103),(1650,1441221708136063035),(1651,108312969494662),(1652,1035950524204638342),(1653,9335065929974743072916),(1654,1026940575633997924),(1655,10920940921525859852293),(1656,9335174023513430982840),(1657,76170185763930494244798588),(1658,1139534415481471191),(1659,564564738657323847749649629316),(1660,14094897809208564785231),(1661,990909029164687517),(1662,14093884496543492988990),(1663,1144020420103487504),(1664,5131999333438996736523977849225361),(1665,210015244632123),(1666,76170591758970140203647124),(1667,14094249317802137567326),(1668,37887298265750795507885342006801834129),(1669,932341890627543180),(1670,8043748802220925706402),(1671,269902968788186869195566759980),(1672,76471494859125663271723153),(1673,14020462341507165143132),(1674,16980418780),(1675,3579091732649990234134),(1676,14905446628855839596585),(1677,1026929028479910053),(1678,981902380337037398),(1679,614066924542534172011506728968),(1680,4686022485558174400572),(1681,17114792022),(1682,2251609936497299083896645445173292),(1683,153948272525353),(1684,29058736169),(1685,238060912050217),(1686,314473646090265010089090334759),(1687,31434469665959508711882760),(1688,125908041703600),(1689,16644759678),(1690,16644030550),(1691,119688342092277903713206338),(1692,21103644591356310488466182758950354988),(1693,123709488177345),(1694,959356339216719933),(1695,1031445275242733716),(1696,16644759654),(1697,38387453493361539474448406),(1698,153936527015943),(1699,35738289143816),(1700,7379566925379120201744),(1701,37782510954696409709248534),(1702,62870636653085369849487496),(1703,53332622835720),(1704,436900847076057129),(1705,12544348975607361216585),(1706,35738289143830),(1707,15369412781),(1708,1531279404817883209),(1709,2924552),(1710,1139534415615606868),(1711,12101532542244949114885),(1712,136900472979496),(1713,3800484180132679155720),(1714,4685909895568832315421),(1715,7822288783148149538832),(1716,71637267356225689452093606),(1717,4686035998008136097852),(1718,194069977014277),(1719,1139547059999383758),(1720,197366498344998),(1721,122408425186410819356295234),(1722,1396172512689463318),(1723,869298094524833937),(1724,292768064666484758),(1725,4612122903329531731990),(1726,16913277052),(1727,3800484190580992712726),(1728,972888033719361671),(1729,972891882211819653),(1730,68916741666351189388239046),(1731,572010484829003824),(1732,1139534415614607388),(1733,972894630655205523),(1734,436900847076155474),(1735,31133418946813199999688726),(1736,1720444885033402462),(1737,436900846270750761),(1738,1148556458747240655),(1739,66498484090639526938181777),(1740,16980287693),(1741,12618036868861838041110),(1742,936844940499099788),(1743,7859141737249185743005),(1744,139102516584605),(1745,139102516682909),(1746,56826646987983072070380302455825514500),(1747,272378244514564324466885181462),(1748,851282595832701090),(1749,180875837481028),(1750,1031445275444158665),(1752,1013428127954018461),(1753,1139540463198052540),(1754,129757473218736),(1755,1117024113858846924),(1756,1540353673946374166),(1757,1031425481885589637),(1758,3579091739248268337174),(1759,563003285842878486),(1760,14020966716625669070893),(1761,1396185707835727894),(1762,21104029996757999467943174895263260718),(1763,186923352809557),(1764,188022327492678),(1765,454892702778335254),(1766,32988906012694),(1767,35737684910102),(1768,15385156583352496177205),(1769,3547158),(1770,120960776315013),(1771,50583239688214),(1772,436895897662758934),(1773,4686035991409254170653),(1774,3547223),(1775,463921344993206345),(1776,1531277205324726301),(1777,12655038445049581412374),(1778,20671078453),(1779,140202632265903),(1780,1013431976714756297),(1781,8117540287063193264261),(1782,1013431976714305681),(1783,8301967182757513920662),(1784,140202833731774),(1785,1139511872942481555),(1786,1031432078888337540),(1787,139102986444957),(1788,1031443076219478164),(1789,140203706294462),(1790,102769025321361849212117070),(1791,1139527816062607517),(1792,136904298897592),(1793,567044548113810799563567071304),(1794,4501446951832616607794),(1795,1121502422705283220),(1796,1400686560898859058),(1797,38386973823958132034338845),(1798,1139547610023633044),(1799,136897653973033),(1800,1062976519612522641),(1801,1720444885033271361),(1802,15680200877151237996552),(1803,13245217148622695071785),(1804,1139528367697362984),(1805,572025878327336989),(1806,8302034753246813757597),(1807,1148541614534819985),(1808,169333179818037),(1809,1013428677710028960),(1810,1400675013006606377),(1811,1121520015763742889),(1812,14905446628856040898589),(1813,1139541011276013700),(1814,153936527015953),(1815,1616862089576857638),(1816,8302034753247350751377),(1817,1787969188669833225),(1818,14314894102872073764880),(1819,1139528917520589001),(1820,1387177408264028189),(1821,123709488177287),(1822,68010268680581851062206621),(1823,68010194790009567702106260),(1824,1148541614803255456),(1825,1139516820744904864),(1826,123709555335328),(1827,14905446626656480772125),(1828,1010196854899879905402200621122),(1829,8154397742015547228296),(1830,1148541614803345562),(1831,118761551700173),(1832,1396185707835703318),(1833,12684288053),(1834,4685968444013859700798),(1835,1121515616844816532),(1836,62871706577752443885592712),(1837,7563957791726800871560),(1838,1441187619047596049),(1839,140201625723056),(1840,9187509990133973196998),(1841,1031442526463713481),(1842,9371981930071911170222),(1843,140201692881072),(1844,1139534415280120004),(1845,1441220604597878837),(1846,65289853509024612403519621),(1847,71637267500358471861739718),(1848,9187289244473938575401),(1849,981901280825409620),(1850,7748727289401961281181636551303190),(1851,9408654726442077364369),(1852,47832917049397),(1853,72241804197143180798927044),(1854,15053034108739421585474),(1855,1540300898059345990),(1856,1139534415078695060),(1857,314468809833471633322033012780),(1858,4686036004055785652309),(1859,16644890750),(1860,1860113648220643415),(1861,170428396429350),(1862,69521204585161854402232454),(1863,1819512527936544812),(1864,8781650092015966797969),(1865,4686036005155297280085),(1866,9335115471767049879709),(1867,227055460081726),(1868,15503720512),(1869,102769025321356900939972684),(1870,2547734),(1871,3355754518),(1872,1441321209911746605),(1873,7121271972100975100061),(1874,139103723774005),(1875,31133566520765789206003734),(1876,1139516821281841314),(1877,4612235510914549817373),(1878,968391031363379333),(1879,107598235323386772274618404),(1880,18790817809),(1882,122113314269300151913250857),(1883,1720480069539602523),(1884,14093884498193632993367),(1885,1531292599292977237),(1886,1585320401322975249),(1887,9408974511706863960236),(1888,436896997912944662),(1889,136903694753961),(1890,238048629997616),(1891,4612172457769041264669),(1892,1540300897656692758),(1893,1013430876934627488),(1894,1013430876733251744),(1895,1062975420772294862),(1896,139104865714276),(1897,563003285440004149),(1898,1144044063160664238),(1899,139103322087600),(1900,1139534415213011092),(1901,139101979811997),(1902,1117003217700716560),(1903,9150490364358582894632),(1904,76472675441733133644497041),(1905,123314344747336099095494722),(1906,1396185707030372393),(1907,9334899277539291349033),(1908,3726481021160122531862),(1909,2531415),(1910,1860038328989302806),(1911,6308945958),(1912,3800484180133484576809),(1913,1013431976714739913),(1914,188022797295635),(1915,1013427027637182621),(1916,47833118318621),(1917,12618036865013211799574),(1918,136903425769556),(1919,170430141087763),(1920,227055460081702),(1921,1013431975707672733),(1922,1139534415213011140),(1923,999917878961578119),(1924,1139531116745236676),(1925,2576128491667288936085707345477676),(1926,169328817692725),(1927,193520556818509),(1928,1441187617906696221),(1929,17114595424),(1930,63144820480369490933441471402446692412),(1931,8412679160296561352741),(1932,9298059812248247607377),(1933,56629748187143),(1934,572024230267854908),(1935,130855843766437),(1936,1535763210618421277),(1937,17047543934),(1938,16711139430),(1940,1139532216055480416),(1941,4026966038),(1942,262469585527588075255755751428),(1943,14906410421716554948637),(1944,423386197755600918),(1945,139103590547632),(1946,1387164214124494889),(1947,626465669925704055467770585257),(1948,262470492295739760873408970758),(1949,170430141284405),(1950,153937466695697),(1951,2535563671855448907461402672087084),(1952,9334921800490532733085),(1953,1396172513494868009),(1954,38085074315869460290175015),(1955,186930197921877),(1956,170428463538214),(1957,10957937993567776972841),(1958,14093884496543895789647),(1959,15385134050510213890067),(1960,15385039467770274086965),(1961,4503239691824614978154168151351430),(1962,68009198652320438912565405),(1963,8302034749398522790045),(1964,13134550210374361653293),(1965,5838979125),(1966,106115020202153),(1967,136352864796681),(1968,32947139744644019507281964),(1969,89464348029149190027550728),(1970,107598235323386772274356229),(1971,51510140682745135012031167555195731990),(1972,106397573658627413568462856),(1973,218271849136132),(1974,14020088513050138288205),(1975,12101532530700077006889),(1976,1720506464261365885),(1977,1842020080779714564),(1978,22079414289),(1979,1585320400853246025),(1980,15385147574503235821645),(1981,139101174407261),(1982,13208422760010325221414),(1984,13208337187768711503919),(1985,484582695638971730457588180224453869322289),(1986,153934379532293),(1987,8449563658843489476772),(1988,5570371591),(1989,2515281263158786803703400460992540),(1990,1062963875161702575),(1991,31133049917344037193621526),(1992,14020088513049668362285),(1993,12544240884268099321933),(1994,76473745596115678272225465),(1995,8302030241949530955840),(1996,3726535066004918345736),(1997,1720444884832075841),(1998,6308945990),(1999,9187307310001282416692),(2000,56631157776457),(2001,1819512526996881452),(2002,626466576952128180761667248308),(2003,227056332455986),(2004,1387144422915153961),(2005,51510160965148391581751650419803832326),(2006,1720444882952626235),(2007,562997787881611286),(2008,13208332683068834390057),(2009,1585320400316342301),(2010,468430991934406697),(2012,122113314174702019280207913),(2013,129756332417223),(2014,810733704968315012),(2015,262474421858096369623028375593),(2016,1639370194458083389),(2017,2576135922632181341784726577864765),(2018,8486511133005321936967),(2019,2150173131189928839054456693186604),(2020,68623545455525960599561125613449682988),(2021,557138912105502405674942070848),(2022,9335174022963675177160),(2023,123709958094993),(2024,68916926151808524284928198),(2025,1035947774888738918),(2026,123709823770784),(2027,15385039471619370270793),(2028,76473007712840831697854670),(2029,1071983710746165256),(2030,106113677393948),(2031,16980418621),(2032,9408906956610593087650),(2033,17114579119),(2034,9408979010358152175778),(2035,56630687899689),(2036,8781582528674029494438),(2037,14020088505352482988085),(2038,14905446628856040955950),(2039,6198808639032118452264),(2040,932355636939006087),(2041,101167217795220),(2042,932349588282925222),(2043,1139547607807819828),(2044,1139531663682060445),(2045,153933104422919),(2046,102266461036706),(2047,783720904035377307),(2048,8707732498685806059656),(2049,15237483539476121313302),(2050,563003285440184342),(2051,1013402285940146216),(2052,9408979012007419617442),(2053,20736819208),(2054,11363649248705133297709),(2055,4665511347147453021144332090482857),(2056,1139534415078727881),(2057,572010484829167681),(2058,106115221495971),(2059,126034354081518715711144013),(2060,11363685274753373192237),(2061,1013431976714690720),(2062,1396185709312221237),(2063,972891882211803271),(2064,1013415480079679516),(2065,9372022476213258363054),(2066,1013430876733251777),(2067,8043753304170949574789),(2068,136901278285876),(2069,66498890031623881197068435),(2070,8302034751048125776029),(2071,17114136616),(2072,15839568035),(2073,21103746043025966528323443807335579714),(2074,2150170653798176453410861072367660),(2075,56630687998025),(2076,186923151433747),(2077,2576128491667288936085706875715628),(2078,125908377215139),(2079,1116984526607818884),(2080,17114792038),(2081,93997893635188841955999766),(2082,136904230879328),(2083,68725987008597),(2084,2576128492272046993798201755557932),(2085,136904231075936),(2086,136902620463176),(2087,69825498636373),(2088,138555176239228),(2089,136904499511396),(2090,218271849193538),(2091,12617996332616364138518),(2092,1121520015763841193),(2093,1013428677844246688),(2094,423386199433322537),(2095,1121514519011033236),(2096,56825896815999337094086801),(2097,1121520016569172125),(2098,1445724207111176252),(2099,108211847827263496127111209),(2100,1585335794821341257),(2101,972891882211819529),(2102,9371846778646071795753),(2103,1031445275242299525),(2104,15369674957),(2105,3407894),(2107,27490341011464),(2108,8302034753246813757468),(2109,8781663611061588770958),(2110,1387177408263913501),(2111,564558995521734344775589757090),(2112,986407079945412756),(2113,990910679572979859),(2114,69823350931509),(2115,572025876515299357),(2116,3837138962656239206417),(2117,1135030266232430748),(2118,122060489269405),(2119,1139536064413335652),(2120,628945781760990156851004973196),(2121,2924897),(2122,98966516703367),(2123,136901277958196),(2124,76473745596118427521163464),(2125,106115221438621),(2126,572025878663061569),(2127,8032705751221024314995693410861085),(2128,4686035998008270037021),(2129,13023838211936069525533),(2130,76170222797047273213313074),(2131,4612077878327770497053),(2132,139104865665236),(2133,8302030245798761267240),(2134,1788082988593463314),(2135,14647975850254233051154),(2136,1013431972486324317),(2137,479138343962291101425352960164701283926060),(2138,114859759342613973703311405),(2139,1117016417478811854),(2140,8191210155471317213326),(2141,1139534415212552337),(2142,224868918960194),(2143,990910679572783251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7242ff805304c9 0x7266be894c80a7 0x3ce2132c6690841 0x130c25e84af0962) (w 0x2f562ae8cfa8843 0x130c56084331049 0x29b43c68a65190a 0xe5c2df87dd0fca)) (q (w 0x2b0421f88ee99f7 0x2bda6bec3970986 0xae439f82f50e4e 0x203441381070196) (w 0x1ebc3d28a650dea 0x24e44788d7d11de 0x2762065c67d0b7e 0x181c31b83c11c2e))) (q (q (w 0x2edc35e80ca8e4f 0x181c49c88f119f6 0x16fc07b88bf00e6 0x1742065c3970e4e) (w 0x2cd43328459195a 0x1e2c5608f63190a 0x148c501898d0e36 0x23ec37686f10a6a)) (q (w 0x24fc46988d90216 0x181c2e1888511e2 0x3dc45f8073072e 0x73c25c83e709f2) (w 0x234e29b88fa8e4f 0x1c9e03983970e4e 0xca445c8b7f0705 0x22e62e1888502da)))) (q (q (q (w 0x32c656c66d1281 0x181c2ea8f6502fe 0x16fc1f384b909fa 0x32e1cb8b35078e) (w 0x1c4c11086e10121 0x14cc20c871f19de 0x6242618d53004a 0x1f9c3f28cfb14ca)) (q (w 0x321459a84590196 0x49c03983970c0e 0x23c449c866f126e 0x961f384b909fa) (w 0x2b047b2804515f1 0x26346608a6d020e 0x1e1c3c286f51406 0x24dc2df80250f1e))) (q (q (w 0x1cc30389390cde 0x961f384b909fa 0x22fc01288b911b1 0x12e40e784f901ee) (w 0x29f449f402587ce 0x13e407b88bf004a 0x219a012c4b907ce 0x23ba012c0250e4e)) (q (w 0x19947c484591eca 0x1e2c5608c85166a 0x1bc429a8a03131a 0x181c08588fb0dda) (w 0x92022c073072e 0xf9c25c84fd0cf2 0x1484299879e804b 0x11642408f8a8197))))) (q (q (q (q (w 0x2b046428b35095e 0x1bb43788a030f16 0x1cc1cb810b11f6 0x49c49c88f10b3a) (w 0x88463988468443 0x9649f80250aae 0x24cc012804510cd 0x22fc2e1893902e6)) (q (w 0x11c5eb402581ee 0x17441b082730d1a 0x12c420c80cb1eca 0x354c22c84330cca) (w 0x321459a8ac10986 0x34a43c787af0fce 0xe5c303893911e2 0x22fc2e18173004a))) (q (q (w 0xb5c45c404581ee 0x130c29b8867127a 0x24cc0128397039e 0x3dc45f85c302e6) (w 0x1cc3d3804511b2 0x1161398b8c804b 0xdba023d0291195 0x9b4185861f20ca)) (q (w 0x8f422986328197 0x8f62b982508443 0x3e7a128c273162d 0x73c16e88b7213a) (w 0x11c1f68e710856 0xbec1508d78808f 0x26644ca8a188867 0x5844308d5488a7)))) (q (q (q (w 0xd244b7856b0fb6 0x13cc33688cf01ea 0x120621588b707da 0x1d442f588371f35) (w 0x12b469682d115c6 0x44433cc34901ea 0x231c02a83ed0cfa 0x120445e842b116e)) (q (w 0x7cc6da4055a052 0x8e614782388223 0x11e02a80471131 0x2c1a02ac1611841) (w 0x444604448188de 0x425a088c449089e 0xfdc3634047808e 0x106c21285608d1b))) (q (q (w 0xfb484e90288d8f 0x11c460842b116e 0x3e42023c671117e 0xfb6185826d1546) (w 0x10ae3928ccb0e7d 0x1b8618685311411 0x3dda389c34906d1 0x42f420c47278f9a)) (q (w 0x1c9e3a387268f0b 0x1e9e2b684b315d9 0x2dba131c2630d25 0x14c42d447db812a) (w 0x22de23d85a69133 0x14c41868f150b51 0x90c12385fa9173 0x168421a868e8bf7)))))) (q (q (q (q (q (w 0x129c64645a18a5a 0x11c46548bd852e 0x22fe02681cc808f 0x3512460c06b07fd) (w 0x27741c048c781e2 0x20f483f48cb86fa 0x406a467c2930656 0x2d5402349dd8b1a)) (q (w 0x28661958ee69413 0x403a551c54f13e1 0x22c1164af98946 0x187c7ac818304de) (w 0x2834155422d931a 0x3472137c29b060a 0x11a506c5430aa6 0x944904b178656))) (q (q (w 0x2d5606e8cf2966b 0x1a14150834d0e45 0x132626482c08e47 0x378c2b989bd1af1) (w 0x2dbe1db84d2937b 0x410a5c6c5491791 0x2b3a5e4cf3b01ea 0x2ff2567c6d71726)) (q (w 0x10cc0894b9386ae 0x10644f686ff01ea 0x384c2878e1b0a72 0x1d9c4cc89c118ce) (w 0x2f5e1a4830d06d2 0x2c62523c2a3148d 0x25ac4974c219d46 0x275c4654c8d927e)))) (q (q (q (w 0x3a2465c2d7179e 0x32f47f9867b09ea 0x232c00a800b10fe 0x17cc73f40e985ae) (w 0x3a607480469197 0xa6c79a81c11de1 0x2f3e0378cb08383 0x32a2444c0f51111)) (q (w 0x14a425e4cb196d2 0x299c12d8da8997b 0xbbc11884071512 0x405433d83810706) (w 0x4292177c2db0526 0xa9472a85730536 0x39e44a04a898682 0x18d4544834106b6))) (q (q (w 0xcb4197823b0caa 0xbd4118847913ae 0x13bc63683810706 0x15cc85042318cf6) (w 0x8ee769892110ca 0x33fc45a8c0d1d75 0x8ec77e866d1282 0xbd418f831d191a)) (q (w 0x8c45bf835306fa 0x19ec2778c6d05de 0x1d4436b88888463 0x10c4b58ebb0f5e) (w 0x13bc1188881110a 0x3d12118cc6d0cf6 0xc445e582cf1f4e 0xa6c4c980f51e76))))) (q (q (q (q (w 0x1b5c3a884ad0a52 0x8ee75d87a50f5e 0x3f8432e488986c6 0x2a2614b84a706fe) (w 0x1bc47d83910bc1 0x22944428a89108e 0x2ccc4a04a8985de 0xbd40bf8f171512)) (q (w 0xbbc2948993145a 0xa5c2538d129513 0x3ac425e88470cc2 0x1b5c3798a651052) (w 0x22244528a890e86 0x211a544c2ef0a52 0x1d0c3798eb119b2 0x22146158f17145a))) (q (q (w 0x119c4234bcb8086 0x42c75880eb00ba 0xaac3a186f3020a 0xbd41ba83711892) (w 0x221451886a51796 0x32340218e190536 0xdc6177859d1512 0x3bb474481b7124d)) (q (w 0x2482233c57301ea 0x2ce44224a899ca6 0x119c1a086eb18b6 0x119e2b980f51032) (w 0x2494422c1b71dd1 0x32346498c2b124e 0xa6c1528a8908ce 0x3bf4544c92101ea)))) (q (q (q (w 0x8c417783711146 0xb3c712895a8463 0xa6c07a81b71552 0x25044b288b5171e) (w 0x129c68343718972 0x212e2b9884b052e 0x37e46fa8029081d 0x212a5e5c4f50756)) (q (w 0xef43308bcb1e6a 0x20dc59c8e7f09b6 0x1d4452786f30fbe 0x15cc15287490e9e) (w 0x37d226dc0f50536 0xeac6fc8aa9006a 0x136c6ba484b89ea 0x19bc4a880f50536))) (q (q (w 0x137a26dc2a51096 0x2f2e3dd883713aa 0x19b41b8888709b5 0x3a417782310cde) (w 0x63c07789e8910f 0x2f2c36b8a2d0316 0x3cec167834f069a 0x3d414d88ad0ae6)) (q (w 0xd3c6088a2c9797 0x20dc77a8a8700ca 0x1d3c3a88a4f0fbe 0x22b42b98bcb0e92) (w 0x6fc5874a8781ea 0x22a44558a870796 0xdc45c38573110e 0x8c4425866f0cda))))))) (q (q (q (q (q (q (w 0xf2e07482a505de 0x2b741338b031455 0x6dc0f686031c4a 0x24d445289370536) (w 0x19b41b8884b0796 0xbbc15282310cde 0x3a2c5e7423181d2 0x79430782231dca)) (q (w 0x7b47a58e251456 0xa6c0c3860314b2 0x7044ad41ed836e 0x38947a143cb9262) (w 0x19c411848878536 0xd5c3148ed48463 0x3cf2543c37313ae 0x15cc07a8eed0dd6))) (q (q (w 0x228462d88431472 0xaa42d08d0e9797 0x1f2c1e484b30d22 0x2c3c586881d0e76) (w 0x243c2b980f51dda 0xa6c48b88eb0ce2 0x2f2a475c1b70cfa 0x23ac17a89df150e)) (q (w 0x24540db81ed1226 0x2284074887f06c6 0x21e2475c6a50462 0x2174487487986ea) (w 0x23aa587c3410ce2 0x26b451c48eb8cde 0x42a5e5c7430de6 0x41325e7ce3916ca)))) (q (q (q (w 0x247a475c23111d6 0xa4c3368381161e 0x23ae11888eb05b6 0x19c417a85c7121d) (w 0x2c3e16d82930706 0x195432e84690805 0x20f431285470ab2 0x16c448680491a2a)) (q (w 0x28e4201c8a110fe 0x30365a38d368b63 0x23ac48e8b0f0b61 0x2292118c23101d2) (w 0x13c60448eb8ce2 0x2a0e2518a8319d2 0x24c445a896d1f7d 0x170c3368f251462))) (q (q (w 0x41744a04b0f970e 0x15ac3368931116a 0xf2c4b24c118ea6 0x30441ec8589116a) (w 0x1d4c2de8b0f1fa2 0xf2e177904b0946 0x41341e584f72095 0x19b433883708797)) (q (w 0xf2c82682ef0cde 0x3f4a1e5c0e90462 0x11cc3b28ced03da 0x2a0c2048e611502) (w 0x16f4289866f0a9e 0xf663a984f70946 0x15ac5fc8ccd1ce5 0x128c2de85130a32))))) (q (q (q (q (w 0xf6407a875309ee 0x38e21ecc2ef06c6 0x2fe44328b0fa016 0x11240fc8c0900ba) (w 0xf64607854d0aaa 0x1d4c2b5829b01ea 0x13dc25185bd0a32 0x113c33788c287b3)) (q (w 0x13dc25185bd0836 0x230c6668d1c9187 0x16f428986a507b2 0x19c43a984f70946) (w 0x212c7df892287b3 0x6dc1678e251286 0x229c4a3829b054a 0x19c4499904501ea))) (q (q (w 0xbbc1ec88c3970e 0xbbe1e580e90462 0x285416d8c2110c5 0x10c25688bb123a) (w 0x13cc276890d121e 0xf6614d887f06c6 0x74476585851c05 0x293c71c88630aa2)) (q (w 0xb3c0f687491226 0x100c48a891d036e 0x3d445d890d0cde 0xf6476188a10536) (w 0x8c417783cb1222 0xbbc51c836301d2 0x13412d81cc81d3 0xbd453381f506f6)))) (q (q (q (w 0xa6c15682ab02fe 0x2f2c14982db0cde 0x218c0b48bfa83a3 0x293c3798e390212) (w 0x6dc16787490e9e 0x243c48a829b01ea 0x74445086710cde 0x16c448e423181d2)) (q (w 0x2e5a0e8c1d10462 0x19bc49b42318cd2 0x10c70c89350382 0x249a12dc6710972) (w 0xa6c64980f5108a 0xa944518921124a 0x24dc07a8dca85df 0xf2e338829b14b2))) (q (q (w 0xf2c4a184db1269 0x19c4337866d06e2 0x2f044bf89ac8797 0x153c1e588a711d6) (w 0x1a7434f861b0a32 0xbbc636866d06ee 0xa94103867104b6 0x229411d88a284b7)) (q (w 0x57c43343cb914e 0x1bb45278e3907b3 0x58c42344038536 0x19c4201c4031d62) (w 0x2e5c29b8fdc8b63 0x248a45dc0f5095a 0x24c24bfc8bb02ce 0x16c44bf888908ce)))))) (q (q (q (q (q (w 0x401c1e544678cda 0x19c44258c8d08ce 0x119e152836306ee 0x25fc4448a891261) (w 0xf2c20185b181d2 0x302c3368671191a 0x96c1b1846718da 0x24ca1e5c0e903a2)) (q (w 0x57c0b388671532 0x100c33989408807 0x1b5c0e08829126e 0x24d4490829b055a) (w 0x3e9c07c41c19e2e 0x1bac14d84ad135a 0x1a942d840f9935a 0x32340e080f91dfa))) (q (q (w 0x3a41e581d104b6 0x57c36940f98ce2 0x74412d80f90536 0x19a428840f981d2) (w 0x70608290050dda 0x2022201c15f10c9 0x57c4364467980e 0xd8c26d81ed0a23)) (q (w 0x57c42d45b18cde 0x7b443645b18b62 0x57c369c86b10b6 0x19b41b883630626) (w 0x258a425c6710cde 0x2226459895903da 0x144454c81671185 0x7b451a86d71052)))) (q (q (q (w 0x38e2288c29b06c6 0x5b43a4886b149e 0x136c0db88c3059e 0x144449a80f512a2) (w 0x19bc33683710536 0x230a26dc84b0ce2 0xd8c36985b102da 0x2294337866d06e2)) (q (w 0x38e2288c4db0ce2 0x229414d85111dd6 0x19c41b8888909b6 0xf2c07c866f0cda) (w 0x744074836304b6 0x3d47d7892281f3 0x2ef4414425b9266 0xc4c12d8a9906e3))) (q (q (w 0xd8c11d8fdc84b7 0x96e12d83d90806 0xf2e32e90230ca9 0x19c4636905904b5) (w 0x6b4533425b85b6 0x279a201c00700f2 0x211c392852b0116 0x2d1c49c89211266)) (q (w 0xb2c16789ad069a 0x1cec3a189990de6 0x219226dc29b0562 0x6c26d83d90086) (w 0x101c533817f035a 0xbd4198827f0cb6 0x73412087a904be 0x35a431681af0806))))) (q (q (q (q (w 0x19ec1499059054a 0xb6c63686710cde 0xf2c203900084ff 0x9fa1ecc2930cba) (w 0x2e1c33783d90c4a 0x3a4352825b191a 0xb6c33d867118da 0x24c212dc1d101f2)) (q (w 0x9fe3368a310086 0x25044989047129d 0x31b413f8c8d20b2 0x96c336867105b6) (w 0x22ea07cc1d101f2 0xb5c6368c8d05e2 0x3cf445141d189ae 0x186c37a83d91ace))) (q (q (w 0x14c43f489a50fae 0x248c2b9815f10ca 0x19b4605867d03a2 0x31b4646866f0cf6) (w 0x21d20e8c4d705ae 0x24c40af80f51f5e 0x31b426b8c8d03a2 0x2b820e8c2d70cda)) (q (w 0x96e2b989f30cc2 0x3d449889230682 0x27c4021837b0a32 0x7442ec832b119e) (w 0xb5c6368c0b0cda 0x3dec12d41d1808e 0xcac467837b0682 0x166c45042f185ae)))) (q (q (q (w 0x2b2c6a48f3d05ea 0x2b843eb83410dea 0x57c43185310fd2 0x3d4178891d0cfa) (w 0x24442b982d710fe 0x59c27c42f189e6 0xbc626b857d05e2 0x4132195c1b71ddd)) (q (w 0x3e402381d105e2 0x2d1437641d181d2 0x211c0378eb111f6 0x323433e8529178e) (w 0xb5c4428a1902e6 0xbc633689411242 0x18d437d8d030225 0x1c1c32d872f0256))) (q (q (w 0x20a425884790906 0x15bc2ba8acd1382 0xbd45a8868f169e 0x166c295867d1d0a) (w 0x275c4338c8d108e 0x22140af8c05178e 0xa4c49088f11272 0x22941ec8f5d0c36)) (q (w 0x19b4499894105e2 0x19c4636867b1816 0xb5c33781d11476 0x3a607480f9008e) (w 0x138207cc29b1089 0x32ec12941d18b0a 0xd3c1258639037a 0x6f4641825285e3)))))))) (q (q (q (q (q (q (q (w 0x92e1a7824b0c72 0x289a129c16d2059 0xf5c20443d98a9a 0x101e3c18dfc8807) (w 0x11d60aa847502a1 0x18ca26dc29f1e9d 0x161c23b44e1889e 0xa342b4451187a6)) (q (w 0x16ec28985bc8ad3 0xf6627883d88afb 0xa045bf8bfd1851 0xa4211428182be) (w 0x16c623d8d928b37 0x3ad2369c2f71e19 0x2dea397c06d1fda 0x7e44a647838cc6))) (q (q (w 0x211602189328f53 0x42ba425caeb09bd 0x127c2de487f9dea 0x22ee2ab86a29113) (w 0x23ec37685190d89 0xc2c39546c58216 0x1e0e3c182aa9187 0x11a0b8c58b02e1)) (q (w 0x186c54e417382e6 0x1b5c3b4882916f6 0x233e183867d149e 0x23624bfc0711a9d) (w 0x279e30688e91886 0x279c1308af31d09 0x1a9426b8529095a 0xf7c2ff42618ae6)))) (q (q (q (w 0x183411d43df8c86 0x279e021896b0477 0x2654379804108bd 0x1d0c29985211332) (w 0x3d44c98b3d0e76 0x10c4b58307095a 0x14cc2908fc88083 0x2e944df86eb0302)) (q (w 0x25ac2568b871762 0xafa22fc0f50086 0x61c56b49f381ba 0x9e40fa4a158536) (w 0x415c6d24a19838a 0x1d3c3a18b2a944f 0x32fa51ac29b01ea 0x1bb4379899f0ede))) (q (q (w 0xd0c2194a598616 0x2a264e08f9a8867 0x248a54ec16302b1 0x291c1684845908a) (w 0x1882523cb87059a 0x1ffc0ff8269190e 0x10fc23187311562 0x1a4470986ad0a0a)) (q (w 0x20a441b8af71932 0xa6c5c3867d159e 0x7fe3448349060e 0x2b3e02180491249) (w 0x2bae45083971145 0x55a579c55d10cd 0x41821afc0a906be 0x4541af868716ae))))) (q (q (q (q (w 0x14dc5a7435f81b2 0x1d447c286829657 0x1eec3b3881d0dd6 0xd2407a8dc908a6) (w 0x3e145234683895a 0x2d161a4825a948f 0x262a5a7cfef1165 0x2d3c44d498b9d12)) (q (w 0x23641868866969f 0x2d1607a8b4496a3 0x222259acb351269 0x127c2da488982d6) (w 0x16d623c8c84893f 0x23625d2c46313d9 0x10aa5dec8d70086 0x33940368c67173a))) (q (q (w 0x2e1c3b887510dea 0x329c56d442b8692 0x2fe61338a229797 0x2fee2b6851f1b79) (w 0x2482607c67d1549 0x13a44874c11a13a 0x332c7b544e989ea 0x13bc4904c21970e)) (q (w 0x101a277c4e9121a 0x2d9425b44078a56 0x296a5b2c06b0216 0x18ec72a49d393a6) (w 0xbdc5054c2988f6 0xb3c4cd8bb09887 0x324e3068920990f 0x12b430a86131c09)))) (q (q (q (w 0x2292309c29b0082 0x235264cc8a31716 0xa6c5594cbb81d2 0x9e430c8a189567) (w 0x28da30cc209038a 0xc1c84245078a0e 0xdc61b886909433 0x266416782490e1d)) (q (w 0xc4ce81050dd6 0xc4c1b840038536 0xc4480c86908493 0xb3c2f78038997f) (w 0x1cec4cc8fa70c26 0xa6c18389931716 0x12b4021896b01ea 0x33b616c80468c27))) (q (q (w 0x19c44868043121d 0x163c3274cef9c02 0x33a447f81f3185a 0x3b3409990950676) (w 0xcee2a784cf0d3e 0x3454604862b0775 0x16ac00380790d36 0x3cdc2368a8307ca)) (q (w 0x302c33786710676 0x4a19dc4f713fa 0x96453f45ab8b0a 0xe9c2258a810cba) (w 0x1e46048a210b56 0xcec25184f70cde 0x5a19dc66d01d2 0x112c108838d0b0a)))))) (q (q (q (q (q (w 0x7cc6168db50c9e 0x33a451084091b06 0x128c336866f0676 0xcee27b86711816) (w 0x11cc51081f31859 0x13dc605833b08da 0x8243198db483e7 0x36145838a7f04b2)) (q (w 0x238c7ca433b8946 0x20dc70987a90a9e 0x3d40238dc30ea2 0x19c433d890f05b2) (w 0x247c2b5859d09e6 0x3a40f988d50cda 0x184c2c5890e88db 0x235433d82d9008e))) (q (q (w 0x7cc236890d01d2 0x10c4b781f888e7 0x243423984ed121e 0x7cc48f88d508da) (w 0x7ce336856b01d2 0x3a446a86790071 0x19f43378915122e 0x13b4487804303f2)) (q (w 0x19b448f84f3121a 0x11c30988d48073 0xe433d82d905b6 0x243a236ca39121a) (w 0x11c18386711cf2 0xb6c46a834905b2 0x13ea239c66d123e 0x153c0a285b31c9e)))) (q (q (q (w 0x7cc2ce84730f52 0xe433d846d0072 0xe427b8c088073 0x11ce4fe804688db) (w 0x13ee33889410c26 0x416447484f71262 0x5e22d5c66d0072 0x3bcc2a0854f0902)) (q (w 0xeac27b84a31442 0x7cc23685ab074a 0x13ea1d2c66d0072 0xe482c88e909ee) (w 0x37415e446d8cda 0x154485f42d985b2 0x13ee07a8a2e8903 0xc1427d873d0201))) (q (q (w 0x11c14d848110ea 0x11b44988b8f05b2 0x17403f80790f8e 0x416447484f7074a) (w 0x16ca16cc66d0072 0x19ec251833b0222 0x2c8a088c4f70cde 0x16cc158851902fe)) (q (w 0xc1c25188cf0222 0x7cc33681f90cfa 0x44616c803909ee 0x219c32d826704dd) (w 0x16cc60b855708de 0x302c2518a751e6e 0xd2427b8671028a 0xe40f981110086))))) (q (q (q (q (w 0x2cec46c411185b2 0x128c2d986710a32 0x13dc82c81f30222 0xe427b84730072) (w 0x3624182892a8223 0xd2407a8ab50f52 0x389c02384a30b66 0x416446b84f70b3a)) (q (w 0x5143388920828b 0xb6401c81f30222 0x5164308bb28223 0x17430d8fbb1441) (w 0x1bcc41481010d2a 0xc4c71c87430dae 0x217c07a8c810536 0x1504023814511b2))) (q (q (w 0x27f424b85190aa2 0x416433e84a31de6 0x44433884f705b2 0x3bca080c1f30072) (w 0x4043d481458a9e 0xe40f9859d0222 0x4062aa88888073 0x133a088c55d1bd5)) (q (w 0x20020f9c5471ea6 0x164c54742d98472 0x11b61948046874b 0xe643a186d10f7d) (w 0x27e454881bd15d6 0x25ac17f83111722 0x228c70c8c99095a 0xa6c1f388ad113a)))) (q (q (q (w 0x11ce45283c301ea 0x203417886850e49 0x1eac5a3875114da 0x62c0c787af0f4a) (w 0x18045758a5f1582 0xf9c456889d0b7e 0x22ca24bc8a30536 0x308c54c8381055e)) (q (w 0x2dd4413829702c6 0x14ac6ac88fd14ca 0x3a443b909b10b6 0x2b0227dc66d116a) (w 0x280c536878b0d1a 0x16fc37686eb0de2 0x11fc47745ab8c02 0x184e1fd83ff0782))) (q (q (w 0x2edc29485270c45 0x1e1c501898d1ab2 0x3c45a387fd0c26 0x22742d58107092e) (w 0x2b5c0c7818b115a 0xf9c57585bf0536 0x11a24bc6011146 0x14c456645ab85ae)) (q (w 0x20ec42d84850c27 0x21dc5bf8297063a 0x22d417a867d01d2 0x3d4425431d8cda) (w 0x23ac5e086238786 0x3a433788ab0ce2 0x216c45385310cda 0x13ec66b80468c67))))))) (q (q (q (q (q (q (w 0x2ea41788e468cf3 0x11c076829b1326 0x3abc0bf867905ae 0x1bd436b8a6d0fc6) (w 0x1ebc3d287ab0ea2 0x23f46ac8dd900c6 0x22744518aeb0a56 0x19b445a83e7115a)) (q (w 0x19bc45586010b7e 0x124475406381d2 0x3a42e188b307ce 0x316c68889d685e3) (w 0x274c5ba817f052e 0xb5c023829b092e 0x180433688b510ee 0xf9c575866f1156))) (q (q (w 0x216c19880e91146 0x14646d5449780c6 0x11c41d89f103b6 0xcc424b84fb1aee) (w 0x228c575806310b6 0x19bc455860105e2 0x22cc45380e907ce 0x11a45d38ab880c7)) (q (w 0x189441e865d0caa 0x22cc03188a91a2a 0x18e07483e710ee 0x20ec14d8b6718b5) (w 0x1b5c16b8e2d008e 0x1eec84d8a870dea 0x23ac1e18e7f01ea 0x19bc45588771152)))) (q (q (q (w 0x229c33688b501d2 0x2522178c0630c66 0x22ac59788eb0c6a 0xc7419686890cde) (w 0x170c07488ab0c02 0x22d4453866f05e2 0xc7603186330cda 0x125e1a0885d11d5)) (q (w 0x32fc28344fb916a 0x293c4cf87550fae 0x1bb437a83950782 0x38b453d82e314aa) (w 0x20ec5ba8b7f090a 0x3ac27d83a906fe 0x16fc43b88ad113a 0xa6c07482f10c02))) (q (q (w 0x19f433788ab1106 0x229c16b804702be 0x18c319866d116a 0x1b9c63b42f1863a) (w 0x1214050856b0172 0x20ec5ba815102aa 0x2dfc14b8373022e 0x2860af887704ce)) (q (w 0xbc4050849706fd 0x22d4074815f063a 0x18c31988a70cda 0x18c31988772136) (w 0x153c68a8fa480c7 0x11ca050c2d709e6 0x19bc45584b90ce2 0x2e616b804701d2))))) (q (q (q (q (w 0x30c47118e450ec9 0x5462798363200e 0x2e603180b91146 0x19ea0a8c15100c5) (w 0x14dc6ef42d78172 0x22ac43b909b10b6 0x215405c80e90cde 0xb5c2768e19114a)) (q (w 0x18e0a888a300c6 0x309a05cc42d0999 0x2b720a8c32906a6 0x63c56b42d78ea2) (w 0x3d46a1418f873e 0xa5c72c42f18ae6 0x139c815431d82d2 0x45423a43298ab6))) (q (q (w 0x11ce2cc8a4886a7 0x32aa24bc89f008d 0x6f416844fb96fe 0xe04754837c8a0f) (w 0x18ce07d84e28b33 0x226c42d8b4f1bb5 0x36c402346798d12 0x38e07180468d0b)) (q (w 0x1e9a346c49d14e9 0x42b43ca46958a3a 0xa7412289788dcf 0x1474735836f0cd2) (w 0x26543b782ab1d42 0x1bac3798a4f0d92 0x562122c3070dda 0x1b22097c15b025e)))) (q (q (q (w 0x56e37682450a5a 0x226c45a8bc112dd 0x19c433688a500c6 0x120c4d042459166) (w 0x114c3b3473d8c3a 0x20a4592476586d2 0x1c1c09647a78f5e 0x11a3d3c5370f4e)) (q (w 0x66402343338666 0xae615c80468333 0x11a15ec2bd008d 0xc6c02342bb8576) (w 0xc9e19380468637 0x11a15fc2bf008d 0x260c02342c18582 0x39e15280e68f7f))) (q (q (w 0x11a06fc0df008d 0x37402340d981b2 0xad615a804681bb 0x11a072c0e5008d) (w 0xb5402342b7856e 0x67e0cf804685ab 0x11a190c321008d 0x68402343238646)) (q (w 0x6960d280468343 0xb720d3c1a7008d 0xa940d442dd854a 0x6b615281ac8353) (w 0x11a19bc337008d 0x2fb4023480196ae 0x21865b6804690ab 0x11a43bcac7008d)))))) (q (q (q (q (q (w 0xa9419f4889986e 0x227e62a8046867f 0x11a19ac335008d 0x2402347598eb2) (w 0x22a64e480468013 0x11a475cd9f008d 0x2f1c02348ff94fa 0x25e65f780469257)) (q (w 0x11a4c1ccc7008d 0x38fc02349c99c0e 0x27c64f8804693f3 0x11a4fecdbb008d) (w 0x3ab402340d781ae 0x28e672b80469443 0x11a524ce77008d 0x3f940234a559b42))) (q (q (w 0x1a1e343804694bf 0x11a53acae5008d 0x3e1c0234a7b9c86 0x2246448804694fb) (w 0x11a53fcdff008d 0x37cc0234a83a012 0x1d5e3ab8046951f 0x11a103c2a5040d)) (q (w 0x158c02341e183c2 0x2a6660280468ac7 0x11a10bc217008d 0x2ebc0234ab5958a) (w 0x29165228046958b 0x11a563c2a51f79 0x362c0234acda106 0x28f651e804695cb)))) (q (q (q (w 0x11a2fac5f5008d 0xa9484a4aeb9aae 0x2d5e5ea8046964b 0x11a264c4c9008d) (w 0x2d5402349f393e6 0x2a8e551804696ab 0x18621afc35f008d 0x31e402342a5854a)) (q (w 0x11e0a880468c33 0x5461cf8a77096d 0x29de496866f124d 0x26125b6c747146d) (w 0x2e4633e86ad174a 0x16aa5d2c5851a39 0x3b945964ba79bca 0x24d25d7c29b059e))) (q (q (w 0xa6c79a8bc19856 0x2e9c16d88a50b56 0x2f1e5ee80e8974f 0x2f563a48a4f174d) (w 0x2f1e3a0871b178d 0x24dc16d88a5174e 0xd347d54ba78cde 0x2e9c5f7ca3117db)) (q (w 0x2b7416780ed01e2 0xa6c478893917aa 0xb6c45281b70b56 0x22925d3c66f126e) (w 0x19bc49b82db178e 0x197422185e4978f 0x3c45f78bc697ab 0x266456e82cf01da))))) (q (q (q (q (w 0xa6c47889390e76 0xb6c45281b70b56 0x2f525e3c66f126e 0x2fb41564bd58c4e) (w 0x3b40db829b15ba 0x2d9c1bf4bed81e2 0x1d3438d81e704ce 0x19b45188a8717da)) (q (w 0x6dc47888851272 0x1cc33789370c0a 0x57c16d88a501d2 0x24fc5e38e3910ce) (w 0x2fb62d5829b174e 0x2efc3de8cc90e29 0xaa40db89351e2e 0x321a3dec8a50536))) (q (q (w 0x1ef45f681b70536 0x24dc5d3893f178e 0x229407485ab0cde 0xd345d747bd85b6) (w 0x6160c2818115ba 0x3cd449f82071269 0x221484d88671c72 0x81e0e7829b0f7a)) (q (w 0x14645db8a5d1ab1 0x297634e869f0c36 0x266438d818517b9 0x81c3a0c73b0e82) (w 0x23c449c8ba7836e 0x211a5d7c66f126e 0xa4c1c0816307e2 0x22943de8add0682)))) (q (q (q (w 0x1d0c379890f175e 0x2efe518873b1332 0xfc40fa817b108d 0x1d0c5df86f3035e) (w 0x2ebc45287bd0526 0x6b20bdc90f1462 0x5fc11788111fbe 0x7ec0fa802b00ba)) (q (w 0xd045b3837a8057 0xfc4375899915ba 0x6bc0be8163108e 0x5ec71c893f0056) (w 0xa4c336829b0cde 0x28c45d788a50f7a 0xf9c84d8867121e 0xae3de888501d2))) (q (q (w 0x24da0bdc67d1525 0xafa0beca770086 0x139405c41ad8642 0x8be0138a088173) (w 0x5ea461c2fb1185 0x15145d14a938536 0x1afc43f4baf8b06 0x21fe3b3876b132a)) (q (w 0x1f5c6318f0f19b9 0x1bac37a844d1382 0x41025dfc06d1e22 0xf9c5e68cb320ce) (w 0x1a7c4ab804905ea 0x73c48089671a2a 0x146428f84d72152 0x25c42d285a71e1e))))))))) (q (q (q (q (q (q (q (q (w 0x29b43eb89730fd2 0x42bc37586f5177e 0x3bc480896710fe 0x21fe3308eaa81df) (w 0x1e0e527899f0f05 0x138c00a8f53002d 0x375456380e7138a 0x240a5dfca1709d6)) (q (w 0x16045df4bc78ce2 0x2b3406889c5002e 0x3e50b84eb001e 0x13ac3388dd51205) (w 0x314a007c00f1c76 0x13ac267800f0946 0x5c07d89c4801f 0x346007854d0a82))) (q (q (w 0x132c2058f070b35 0x102c4e384228817 0x13ac71d889307a6 0x19c425180d1001e) (w 0x3c33890b70b0e 0x150c2a98d0c801f 0x14e428289ec81a3 0x102e292903287a7)) (q (w 0x137a265c1611e05 0x27044ca8eed1cea 0xb2c3338c508a4b 0x88c22a459b94da) (w 0x271e4408a9888ab 0x2eca4f6cb171855 0x3c1254cc2f50a32 0x3c6d98b7d1c56)))) (q (q (q (w 0x25ae021896a977f 0xd765278a0306b9 0x14bc0898b290b51 0x15d47148a370dfa) (w 0x26645b88cb918ce 0xbe437686eb0e06 0x24e46aa81050612 0x20dc53887d711e2)) (q (w 0x2e7c1a488671ba6 0x32f43ae46fd8692 0xb3465c82e70cd2 0x1bb43758a031332) (w 0x35540828b9f043e 0x49c49c80e31242 0x19b4842894085cf 0xd411b81a88ebb))) (q (q (w 0x2ca62f085dd09a2 0xc1c1828af3127d 0x13bc6fc892095e7 0x13bc33d4b9f87ce) (w 0xadc2f04bed87ce 0x24841d58b9f17da 0x2dec21f8620973f 0x2c2a5bdc3070d26)) (q (w 0x19bc49e4b0b836e 0xabc4ef4bed926e 0x22ec49f42af8b32 0xbd4182830710ce) (w 0x198c7178f7c8b33 0x2d2a45dc3491696 0x2ee24efc1b70692 0x3c4469c4bb9860e))))) (q (q (q (q (w 0x24f25f7c36900da 0x59c5224c058cda 0x2bce57988d8948b 0x1b2618985310d91) (w 0x30b62b386251d9d 0x21c449e831308d5 0x5fc0f88c6d12e2 0x2b1c271805d1552)) (q (w 0x151c6fc80290106 0x129c2468c2d0a26 0x103c20484450946 0x3c2461644458756) (w 0x11ae73183ab1c6e 0x5bc6fc80290105 0xeac6748af90b76 0x196a289c8130946))) (q (q (w 0x37e2409c5bb017a 0x7bc0d44ac78052 0x21c4549897295f3 0x19c433a89711296) (w 0x11ae007846b001e 0x195c414861b1fd5 0x6a483e81ef0dae 0x11bc2898f1f11ca)) (q (w 0xf942008ac72116 0x111428c83ab1d1a 0x25c40bf887108d6 0x35ac3398b8e83df) (w 0x7bc1ea90b71296 0x146425c89710626 0x11ac49e8871088a 0x3c7c57c865683df)))) (q (q (q (w 0x2c4c01a846f1d1a 0x37e43128d6f1d4a 0x11141d581ef1e12 0xeac2f0846b127a) (w 0xf9c01c8b28806b 0x29cc84541ef8756 0xf94200846f03de 0x11ac01a866f1d1a)) (q (w 0x37e201ac3ab088a 0xeac2668035164a 0x4c2468402806b 0x7c4636890283df) (w 0x102455484a70106 0x37e406d838f081e 0x156c2a481ef207a 0x7c61d580351b5a))) (q (q (w 0x15240f88ac7204d 0xd61d580351b5a 0x7c601a80e31bf1 0x102426684a31859) (w 0x40f41c7841d0846 0x7c41d5803515ca 0x7bc24c901e83e3 0xd40f083ab03e2)) (q (w 0x22c45bb8eb083df 0xadc636894b10a6 0x11e42538aa90342 0x37e42668519203e) (w 0x7840f786af0852 0xeac81e803515ca 0x18a40d285e4806b 0x39fc4ea871083c3)))))) (q (q (q (q (q (w 0x26542b980f51e02 0x48c2b341ef9382 0x28243438c4705e6 0x13c481e8fe30436) (w 0x7c61d581e1006a 0xade15b865106f5 0xe3e84e836b12e5 0xe3e1c789d711c9)) (q (w 0x14c443880e31a7d 0x13c44a583d58a32 0x1d5a200c03509ea 0x40f43438649188e) (w 0x42744b983ab03c2 0x13c44a584e7127a 0x1a5a201c03509ea 0xc342ee861b17be))) (q (q (w 0x3d4200840310e2 0x13d4273893d0756 0x282415b4401806a 0x3f8c35a85dd1a7e) (w 0x15ac2b9897303e2 0x784554838f0d12 0x252c273893d0756 0x40f401a84f509e2)) (q (w 0xef437a868a83c3 0x7c62d2884b0fae 0x7c215bc1b72081 0xe3e49e80f50a62) (w 0x3d40f885191a7d 0x7841c7887101c6 0x24f41d5840111ca 0x13d4278894b09ce)))) (q (q (q (w 0x6dc57e41e1806a 0x1f5c58f41f1835e 0x129c4298b390dea 0x2aa40d088b103c2) (w 0x252c273893d01ea 0xf5401a84f109ea 0xd427884f51296 0xe3e62b887683c3)) (q (w 0xeac0f08a0712e1 0x171a0f0c03509ea 0x171c49e43ab8626 0x139c318893c87ab) (w 0x78401a84f502fe 0x15cc50940359552 0xab20f0c9c1132a 0x11ca0e9c1d3084e))) (q (q (w 0x128c63844019b32 0x103e0d282be8807 0x2ba213c55b1b2d 0x19c445840af81fa) (w 0xe447ba83f8888b 0x20ec5ba83c3099a 0x3bcc0b284791142 0x19bc45585b70b66)) (q (w 0x22c42798445114a 0x1c0c5eb812a88d7 0x18c44d889d115a 0x1da41c4836888e7) (w 0x1674031889b08e6 0x115c42d88b10d4a 0x11ac28c90ab0aa2 0x2d3c2a8846a8713))))) (q (q (q (q (w 0x1a2445880630712 0xe246b088b08713 0x7e42a7846a8713 0x22aa1c4c8b10712) (w 0x226c452866f1276 0x40bc45a88b100c6 0xe24453846b888a 0x24ec20088b48713)) (q (w 0x18c44d866f1156 0xe2422288a51162 0x1a7c15a8e0c8803 0x229c700854f05ba) (w 0x100645880630802 0x18c44d896f1169 0x229445883890ad6 0x164420088b3088a))) (q (q (w 0x100412288a70712 0xaac19b42459162 0x1aac350866305ea 0x329c1218f7c8713) (w 0x19c481b88a48803 0x22ac45082451146 0xc1484244738cde 0x11ce23988b08933)) (q (w 0x3a6a222c4451149 0x1ae2289c4c30862 0x58433c4567895a 0x35844b7856b0ea6) (w 0x25ac45880631136 0x229c23982451146 0x1a8a031c44508d6 0x172c4b54245866e)))) (q (q (q (w 0x34ec07490a8888b 0x153c812446b87ce 0x153c7ea446b88d6 0x163c249447382ce) (w 0x246c6cd893c8927 0x3f9c51280628b97 0x11ac677813f0056 0x18c67f3890c827f)) (q (w 0x1ef416d804300c6 0x11cc23590a9027e 0x19c444989ee827f 0x19c44ab413f827e) (w 0x11cc09f908f0ca3 0x19bc3388936827f 0x42a2345c0430cf3 0x4fc53b868b1a82))) (q (q (w 0x146480d413f88e6 0xe5c3a48a030986 0xb2c0d783de8d17 0xa6c624837f0682) (w 0xd8c2ce89e30d16 0x3dc03188930526 0x11ac48d892d0b0e 0xf7e09f84732152)) (q (w 0x19340e283571fd1 0x3dc031829307be 0x246c09f8473125a 0x3ec09243df88d6) (w 0x31240588def02ae 0x10941bf8f41063e 0x278c85482930b0e 0x18c44983630b3a))))))) (q (q (q (q (q (q (w 0x4fc239892d01ee 0x340a092c46b1236 0x108431a87a51382 0x406c31685190cb2) (w 0x6fc4f484570922 0xdcc1658c67037a 0x62c092834113ae 0x16fc3008ad7031e)) (q (w 0x25cc34583df12c2 0x2e1c4f18675144a 0x224c14d83630b3a 0xe5c854858712ce) (w 0x11cc49680f700c6 0x496235891b027e 0x55e02186710055 0x13b407583411585))) (q (q (w 0x18c17780f9110e 0xb6c51242ef8b86 0x220453b816705de 0x11cc09f812502ae) (w 0x11ac0218a3a824b 0x246c0508e00827f 0x28409f890c8143 0x3f6436640a188d6)) (q (w 0x3c145be84e519ea 0x19bc7e9413f8a9e 0x3d7c0854157902a 0xddc7a88ded0dda) (w 0x76434f82a505ea 0x160433889611126 0x180453b81570a86 0x11ac09280a1027e)))) (q (q (q (w 0x181c03182931dae 0x1a6a09fc0a10ca2 0x4fc3388625169a 0x238c55c413f824a) (w 0xb6c4078a24854b 0x3a944b042ef8526 0xbbc49e89570c02 0x11ac050813f054a)) (q (w 0x181c567893486ef 0x4fc152837700c6 0x29da050c46b0142 0x4fe021890d1fce) (w 0x357409f8d150091 0x24f209fc0630086 0x11ac09f82a58056 0x2dcc6f3413f824a))) (q (q (w 0xd5644983551b32 0x39e415586a90e75 0x278c4eb837f05ea 0x7641e1835512e6) (w 0x42a448d889312c2 0xd8c2ce80f505de 0xa4c050829b08d6 0x10c6ae8955027e)) (q (w 0x2861528ea5024a 0x214c17a81eb07e1 0x162c4eb8fcf06fe 0x4945a689551126) (w 0x496050846b1236 0x49415782931015 0x224c1b1859d13c6 0x18a050c0a10ce2))))) (q (q (q (q (w 0x248453b8fe7138e 0x2b54235890d0142 0x4940508aa2824b 0x246c1cb86c4824b) (w 0x59c53d413f92ae 0x2c5c09f41eb8142 0x18c338891b00e6 0x28409281eb13da)) (q (w 0x18146a0413f88d6 0x7ac09f891b00c6 0x17d209fc46b0ce2 0x4fc44290a90b56) (w 0x28409284b90086 0x3d42298c00824b 0x4fc1a48efc827f 0x28c20f5c0430786))) (q (q (w 0x180452e42a58692 0x7ac490866f02fa 0x38040be8125177a 0x3804847866f19da) (w 0x29e485442ef99da 0x3bf485442ef85de 0xdde6768e0086ab 0xddc4498a8312e5)) (q (w 0xda41a483550a9e 0x1dac35f89ac86ab 0xbbc02182f506aa 0x235c1bb88e486ab) (w 0xd56092804306aa 0x2b0403585351049 0x1e34532810b1ab2 0x1f743f286f514da)))) (q (q (q (w 0xe5c2df86010fce 0x3ff412a81f487bf 0x2edc757861b02fe 0x248430085bf07be) (w 0x19bc6768377126e 0x24f44428939170e 0x221449a886710ee 0xbbc19b832306aa)) (q (w 0x2ef47e688e484ab 0xf9c84c42ef87ce 0x2dcc7f143558a9e 0x15ac7e743779b32) (w 0x1f7c71684df10a6 0x4074229874f0dd6 0x3fe41bb89730692 0x3d47c783c310e2))) (q (q (w 0xd544498ea512c2 0x426449e43558a9e 0x9541f3854f06aa 0x2e921aac12505de) (w 0x5947e782df1faa 0xfc417188471ffa 0x1bb44c48c6713d2 0x24e45c38a6b0e92)) (q (w 0x62c2df818f110a 0x180414d839713a6 0x130c7908866831f 0xa940c785190aae) (w 0x5f40f58921072e 0xd5484790a90cde 0x95414d812505de 0x112c4f08d1c831f)))))) (q (q (q (q (q (w 0xad44028ceb0d36 0x38042798a7905ba 0x7ae2a78049127a 0x2cd43378fe702f9) (w 0xf9c09281eb2152 0x2b720f5c18f00c6 0xd3c4cc89c10f72 0xa96162896a84ab)) (q (w 0xb1666586c30e5d 0x18c03d80751205 0xb8e3008bb685bf 0xbbe07680f10d6d) (w 0xd5649880431281 0x180c49e866f02f9 0x1ae43b44377a11e 0xbd455083690cd2))) (q (q (w 0x33c484743df8692 0x73c1b1888705ba 0x2834248838e884b 0x22143128c2b1a2a) (w 0x1a641c78a0c88d7 0xeec80f4473910a 0x18ac7378ce9000e 0x128c337869b0b66)) (q (w 0x2d04209400789ee 0x196c2e087f304ce 0xef423782bf0bf2 0x1c5068fd108e6) (w 0x16fc48784f70946 0x11ac84781eb06ee 0xdde3378937084a 0x128c3a28d1b1811)))) (q (q (q (w 0x243c42384f7160a 0x2f74133827300ba 0x19bc49b81e303ca 0x1c520f1c17f039e) (w 0x1c0f18fd1184a 0x6dc09288d906ee 0x24dc49a86030b7e 0x243c25184f70cde)) (q (w 0xad434f400783d6 0x13dc00388170a9e 0x24d448788871816 0x1e337893703d6) (w 0x1094248838f1855 0x189468a854f141a 0x23644428349000e 0x28c43378937024a))) (q (q (w 0xfc42238846800f 0x16644c987430de6 0x63c31288e31122 0x1c031803907ce) (w 0x174a003c12511b2 0x1cc447861b1ab6 0x180c2df85c3166a 0x63e0c3866f126e)) (q (w 0x19720f1c2dd0cf5 0x1b5c30d81d315ce 0x37f43d789ff0e3e 0x14642a58d1d08ae) (w 0x3ac442384a70d3e 0x294c47889390216 0x243c33789370c06 0xd8c0e781e309de))))) (q (q (q (q (w 0xc0c1828867031e 0x63c2778c1305ea 0x78c33789370c06 0x219c17a8363039e) (w 0x2bcc490418f860a 0x293c5018b6b02a2 0x180c0c78ccb0dda 0x24dc17a8c2b126a)) (q (w 0x20420a8c3630cde 0x30e41d1418f80d2 0x1dec2938a5b180e 0xd1413681df03ae) (w 0x31a414f80cd0962 0xb141b4836f0e5e 0x20440398061031e 0x1f4c532873b14da))) (q (q (w 0x1bcc0828a4f0ed2 0x13bc51882b10e86 0x23c449c881100e6 0x1c499866f126e) (w 0x5441b181cf03c6 0x5fc5b18f16819b 0x5ca066c1cf019a 0x334003893316c6)) (q (w 0x1cc5f18bdc82a3 0x25041ef8c2a831f 0x221401a8b9f0ac6 0x24cc0b98d150a32) (w 0x24dc06681b7000e 0x63c48740cd8cde 0x24dc0a8817f019a 0x2d1c84f40cd8cde)))) (q (q (q (w 0x42c0828fb300d6 0x1a7a0a8c6f30fa6 0x1dba0ebca39098e 0xbd40efc71302a2) (w 0x219c27481d7053f 0x33b452a867b1462 0x1c49988f11272 0x1a7a162c0cd00c6)) (q (w 0xb141b182f515e6 0x862162c2c50eba 0x1d4436b89c10496 0xa6c3d787a50f56) (w 0x267407880ed1962 0x115c33689410692 0x219c2af854b1a3a 0x24e418282f70606))) (q (q (w 0x2484337893711e2 0xbd434f8519058a 0x1f8c1ce85d68433 0x32a45a387ab1a6e) (w 0x175a1bbc0f10aea 0x2da41cf87ab0fc6 0xddc17386fc8747 0x1a740bf861b0746)) (q (w 0x9fc15c834918de 0x16fc10c8ced0576 0x33403188f11272 0xb14490866f126e) (w 0x1a7c28c80071266 0x86617a8bc105ea 0x9fe31284490bb9 0x28c42ee83911c15)))))))) (q (q (q (q (q (q (w 0x3472173c9211266 0xb9c4338a690a96 0x1c3128d1504fe 0x86416280cd00c6) (w 0x221419c869c84ff 0x37f2173c0cd00c6 0xd743a186ed14ca 0x3fc427c43399326)) (q (w 0x2a3c33d85c10f92 0xce467682bb0f7e 0x347422b82e70d32 0x18c49c855f0a96) (w 0x1c1628921019a 0x146413f89350432 0xe741cf8c0c819b 0x382c63782e79aaa))) (q (q (w 0x219c19cccad0692 0x23c449c8519019a 0x24d410c80071266 0x336162892104fe) (w 0x23c449c852b0671 0x1c49982c51242 0x9fe13f89350432 0x219c19b90851461)) (q (w 0x864066869f04fe 0x1a7c0158b16819b 0x272210cc0cd11b2 0x13e4263802b162e) (w 0xf9c3de80070cf6 0x86406688d901d2 0xae14589ba800f 0x2502066c0071279)))) (q (q (q (w 0x7f40314219980a 0x9fe0bf82b883fb 0x18a145c29300c5 0x6c451141a18342) (w 0x29246a686868527 0x198c56842c596c2 0xce61b48d790ed2 0x34321bbca6f0f25)) (q (w 0x7ce1ed8e3703e6 0xdbc1a2826d0e55 0xe7e036885106d2 0x1a7a1d1c28d047d) (w 0x27045c843db9ade 0xfd627883f487bf 0x243a212c4f10901 0x10542bd4025804a))) (q (q (w 0x45406c813c888f 0x11be2518a7288d7 0x3f9c445866f1205 0x11ce1c680630f2e) (w 0x1d4c32d826710b1 0x384c356856b0c6a 0x26643a88767106e 0x1f1c33e834905a2)) (q (w 0x1f5443d81b70cda 0x128c449866f01d2 0x1f2407a847307ce 0x194a239c38d00c6) (w 0x84433784818c9e 0x110c20d8903071a 0x224a221c6a50896 0x110c26fc8970cda))))) (q (q (q (q (w 0x59c7204443871a 0x494239879c89db 0xb6c48144ef978e 0xe34277854ba02a) (w 0x15ee074890289df 0x2f1c239459987ce 0x16cc01c89028b67 0x16ce22183b707ce)) (q (w 0x78c34f82b5102d 0x153c4498c0b0072 0xf9c27885b3112a 0xe342778443076e) (w 0x11cc1b88cec83c7 0x1e7430d8d3d0cfa 0x339c33d8b632062 0xe34277887b178e))) (q (q (w 0xe3444984f303c6 0xad6336890283c7 0x78e1c681e3112e 0xed41f3803908e5) (w 0x1e64449896b17a6 0xe345e387c903c6 0xa6405e841086e3 0xe432e83e50b7a)) (q (w 0x106c224844b01d2 0xeec1f384a309ee 0x224c33783710772 0x8441058bc703c6) (w 0x19c444940bd871a 0xe34105c7c903c7 0xdc649d87c68533 0x224c337866d0faa)))) (q (q (q (w 0x1f641c6859910f6 0x1f521dcc299017a 0x240c14c866f1fce 0x225a1dcc3b90f2e) (w 0x21ec49d84438cda 0x1f64673805d14ce 0xee40318299017a 0xe34449866f0faa)) (q (w 0x11ce26f838c8893 0x1e2c3fa87d118ed 0xf0c73283fb052a 0x8441c88797076e) (w 0x19bc3ea83b900c6 0x1a94224838d1126 0xa6405e87d90ae6 0x3a449d887a8423))) (q (q (w 0x1f6410883e7076f 0x19bc3ea8299017a 0x846239838d1126 0x19bc3ea8601076d) (w 0xa643c980bd0fb2 0x240c1c6821109be 0xa6616d90148423 0xede33e83491611)) (q (w 0x1f643cc85291665 0x8445b1879d017a 0xedc22140bd99ce 0x21ec69e85df0c36) (w 0x2d8c3ce838d0532 0x1f2214ccce70422 0x18c7f383b78ce2 0x1e5c33787d50532)))))) (q (q (q (q (w 0x846108838d207a 0xe3410880bd0885 0x2d143ec40bd9206 0x1f1c2668e690a32) (w 0x12444984f50cda 0x21ec05e8a8b0f92 0x25ac1054211978e 0x82e3ce82110f32)) (q (w 0x24ec3ec81eb0071 0x19bc3ea866d0f8e 0x82c0f187c91126 0x1e7405e8a8b10f6) (w 0x240a0f1c54b0073 0x49c05e80e720be 0xf9c02487c902e6 0x1f6403180bd1516))) (q (q (w 0x62024c57b024a 0x78c44080491b46 0x1762024c0390f3a 0x224c07480f70b56) (w 0x78c2a5806283c7 0x2f454587930092 0x1e7201cc79d0072 0x15cc31140499b46)) (q (w 0x417c26987c90a32 0x55c15a87c7017a 0x108c214881501d2 0x4943ec8039083a) (w 0x75c33d41e38f3a 0x78c0738b170b56 0x10a421188150092 0x1263ce8039083a)))) (q (q (w 0x1f640ebc66d06e1 0x55c024879b09e6 0x10742118429102a 0x19b43e341e38072) (w 0x14647948b450417 0x1e6c05e81e3099a 0x10743ce88150092 0x12601c84230852)) (w 0x1260248bc70f91 0x1e742148bc7182d 0x12401c8423083a 0x93))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,262474118076961818845068312595),(2,1805979735667294212),(3,139104932773974),(4,8412688192242478899252),(6,119860593524869),(7,123709488275657),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,7896107239004271452201),(19,62871669760841434258440337),(21,7121298998648018059409),(23,544755279439118145865691381904),(24,56825601668094157741260933),(25,116561655931021),(26,15369674953),(27,1031440876323504277),(28,734167012603887740),(29,59243416400319521383055493),(32,32040297747438611536027701),(33,16979255381),(34,31434469571378417703723016),(35,106115422724148),(36,80273342496892),(41,8781690615065086386311),(42,1013428677374484637),(43,1117016417478754461),(44,262474421489161483201370275844),(45,64987179143083960426365063),(49,1376296),(50,210015244501051),(54,1441221704109383721),(64,1013416031379914917),(70,127001042673703),(76,71334740861516989435453573),(77,8117504253867792375965),(79,1013428127551529120),(80,139103321989173),(82,1216014784571498502),(87,8191322756459131043975),(92,69219305198682468769243342),(94,108311694327940),(95,62569032400989367489888392),(96,564563529583925776382690467982),(97,7674638256168252833927),(101,4612140932571649646633),(102,16980295766),(103,172884213794315999365151217887529065201710),(104,76472860120872193237770402),(105,468430991934406694),(106,1117016417142833309),(107,959351393092788276),(108,86321663205428),(110,117107988783156),(111,86321663090740),(113,117108525670452),(114,117107988668468),(115,702643465285042229),(116,16711688264),(119,982999348172499781776480477213),(121,154484739457046),(123,454910296507981865),(124,463926290513469462),(127,103366958029716177836752903),(128,1013428677172764817),(134,703217044707568014481454235677),(135,1270064574820999191),(136,9335025395928023670917),(141,8191345273908451582099),(146,16980385985),(151,8191210138977971642510),(156,6936818032816577216652),(157,8301958157414907936913),(159,5839044670),(162,1139534415682773193),(168,129661980104098592928055325),(171,119860593524838),(173,46691668915620048241965111134101405749),(184,1139534415280136349),(185,1026874047126208553),(186,572025877991792693),(187,140195182403647),(188,1144034165945630846),(189,4686035998005518549021),(190,1139537163924963430),(194,767561211662715545255395246117),(198,107598382910851810972770309),(199,56629748113444),(200,10773132750418941878276),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(204,95119098552372),(207,92919806599220),(208,125905154768936),(210,125905692565556),(211,125905155432500),(212,774711505958502453),(213,1026915284316102788),(214,842263300809064500),(220,108202698242201285109817351),(224,4612122914324044087318),(228,16912449632),(229,126455112851590),(230,126455515504774),(232,15101288605),(233,51177428028172845508226540979454287876),(234,127007486189744),(235,616538270300857254400972480577),(236,1139531664957227170),(237,12101532540045925842961),(238,837764099563708551),(239,314468810091703526858204610589),(240,15237582622516415488022),(244,89464348029153588610981929),(245,1139536065151549513),(246,4685936921013477875753),(247,15237582615368918433796),(248,1117023562759479335),(249,626464763231352861892042875042),(252,138555177050236),(254,828759099466383400),(255,4686036000755102949417),(258,17614096561584327188257083269163991089),(259,93096475552751582710243369),(261,1121476580557750398),(263,2535563670948496279326200072478766),(266,1711436585126027349),(267,139102986395700),(268,14362329174),(269,102266259734690),(272,138554371768461),(274,11364509455475414466564),(278,8458074321168365905515481684746257),(279,515044718680813022298317660212),(280,50583239548950),(282,68725181423645),(284,102266460979345),(285,563003285574426677),(286,14093884498192760496175),(290,1139540462862049332),(292,563017030878797853),(293,128462463042712374295805999),(295,1711436585126035507),(296,328798510952816657),(297,8302034751048126046365),(298,1860056473280094255),(299,59485508650031222213458178638443257922),(301,4685909894469454905366),(304,58033125377500208186433589),(305,63140865403074276630440289066939695132),(306,1396172514904227881),(311,292768064196706333),(319,103366441467941),(320,8117436684477937197204),(325,12953460776),(329,2398355979150572199958),(335,467979722155793141315049889821),(338,572010484829167689),(339,27807507699143586621923340),(340,11363757328498919055401),(343,1139516820946174112),(345,136354543165644),(347,140204375875623),(348,103366442385460),(349,103366442254388),(350,101166076821556),(351,103365100077108),(352,846777896022474804),(354,631412290155629643059306758196),(356,127007486189734),(362,106115288604724),(363,238048428597286),(364,62871005538427247334113413),(366,105565532782645),(367,1116972981668618280),(369,13134568225872584286281),(371,172881056715544448626274825735525833883708),(373,155039394127890),(374,126941712344346214680379418),(375,213859440975876),(376,572017632325894231),(395,38387305766268417840873500),(397,106115557187636),(398,7674768878700193783944),(400,103916399468596),(401,139100906020916),(403,106115557072948),(404,7933059331129169125523),(405,56631157776425),(409,103915459944500),(410,16979959860),(411,139100905775156),(412,4612172442925433061398),(413,5152356030628971475908617729310921),(414,9408974489714014150812),(415,1135011021691519029),(424,14462814842529937571886),(425,7637807818416422305939),(426,1144053407936053374),(428,63144333702548070753345090521059696648),(430,1878051627853119541),(431,631416521395998294261552521268),(432,1842008532686258180),(437,140200551743650),(443,37885959443480064402527674396307791913),(450,30225949719762040749342724),(451,76472860093848946206097584),(452,7748643116132403840903512268324958),(453,139103590686877),(455,76473265890690620839968820),(463,123624471543818438381576233),(464,11953868503918762827785),(465,8707732500884695056524),(466,120960977658043),(468,869299194304897169),(469,68725315641373),(471,125907571605637),(474,954875284611965060),(475,1121476580557750358),(477,1026937276964839556),(485,9372008965413839175854),(486,12027664488512367419398),(487,12027736546106405347334),(488,12027736550504854511622),(489,2535563672762512274618839613325341),(490,136353803632693),(492,1013427027905683604),(493,1139547059462455484),(495,68623971457932995598547970588594946110),(496,999917878962151559),(498,1035945575865442438),(502,4612235513111626752041),(504,18791079953),(506,1013427027636887685),(507,886464203882927368394676707396),(512,945894393560854487196821233711),(513,8302034749398053027997),(515,871612556682229075378531115037),(517,1416267479735343670697610428981491993435193373),(519,1031427680371900468),(524,15053020595190753755202),(528,102762605791365006472323078),(529,932334193106534532),(530,1013427027636887699),(531,64382863906313925882445969),(533,130870906009286562288074793),(534,1031444175731146949),(537,68723839295510),(541,153948272066633),(544,126035128835749417312296977),(546,5839167517),(547,12913153249393488019533),(550,1265581320789745743),(552,42374254146951490229057084915230965917),(553,1860034479557951510),(554,13134550210374361554989),(559,32040076386509727088418857),(560,4612235510914549719069),(563,2576140869556192473976843096408108),(565,8117414157133615882292),(566,106115556941876),(567,1139541562978214089),(568,4665484110048257434146167671890056),(570,932349587209011350),(576,9372008965414309183662),(579,106397868775004646683508752),(585,1013430876330262673),(587,103366442131508),(588,69823350874141),(591,68010268698602297154052241),(594,16980345037),(602,549493036447744019),(603,1387164214124494853),(605,113812943798447),(608,12987079838376689000521),(610,139103590621397),(612,69219010019235597269631028),(613,123709957972125),(621,15385134050510213914643),(622,15839567909),(624,1135037413527888044),(628,1121515618521759816),(630,1148541614803255489),(637,9408708775686530416797),(643,1396172513494818838),(644,1585320401255923739),(645,2555893126203498307718973206216712),(648,71939388270291888180371598),(649,102769025321356900939997262),(658,15238051006223309529110),(669,2211045119104011747347490360803356),(670,4685896368825488080949),(689,77078356084374783311233076),(690,1135030266232471708),(691,229254349119573),(692,112713432309933),(702,1013430327178821792),(703,311992929939422362203222278210),(717,1022632168038130917407990292518),(720,114860939934234693262360653),(725,136902151184436),(726,1139537164662710374),(727,423386197889564680),(728,436900846203641897),(730,12102005420206628347945),(738,124833028351989302738337814),(739,5838962741),(740,114852565098905084663398469),(741,103372308125991632708026390),(742,292768063391186961),(743,9408979010358152020125),(746,13134550211474074664996),(753,139103590449316),(756,614084758006532751171349880980),(765,13208337187766832341039),(774,563003285440045109),(777,4612235510913610252317),(779,572017632325853249),(780,990910679572783156),(784,1639370194458083372),(791,1148554809278374045),(792,7822320263809011974185),(793,999917878962077843),(798,1648378493358686254),(799,1765480330611507246),(807,1144045712428351662),(808,15302582372),(821,1927607717301207090),(828,16710942806),(833,314474552821451150514035630121),(834,1013428127953821748),(835,9408623198495906701364),(838,1139534415682797773),(842,563003285842878534),(851,136352395419820),(859,1751936540138848260),(861,1480779323962796200058799742124041),(862,107599010100150317097787465),(863,3449113),(864,15827612679809471152133),(865,1823994134176776196),(866,76471494534826902380118024),(867,1135030266232471759),(868,1878069770600226845),(869,563000536660934709),(870,9335079442971776032900),(871,2695176),(872,1751958533056086060),(873,169329153237045),(874,1769972931565568044),(875,3547445),(876,423386199433068552),(879,3318029),(880,4612122911576070422557),(881,3350799),(882,3481873),(883,693278461854797997441634811922),(884,124825649438156246720233486),(887,292766964349321224),(889,3514649),(890,3547417),(891,3186971),(895,3350811),(899,3547421),(901,3252517),(903,262474118076930293647676858374),(908,38387896273771601955954735),(909,3481897),(912,108211847831768195333365839),(913,1878070867628875802),(914,1783483730447679532),(915,4612140935321771155529),(916,1819512527466643500),(917,1842030525603495980),(918,14499618272979467206722),(920,14942340130748496445506),(924,37782769240641937435402317),(926,37782658542159797596684305),(927,1787965337157812228),(928,6267579036338679225455442561146918),(931,1878069770868924493),(933,3449143),(936,3547447),(938,1878068121400131634),(940,564567156693426008649184288820),(941,414377899861278725),(944,1711436585125814331),(945,208915598762076),(946,3210048756537667059734),(952,3547457),(953,3252549),(954,572008834085126182),(955,3252551),(956,123709756670109),(960,3252585),(961,15385147566805177827381),(962,84628718488134521172074562),(964,3449161),(965,3481929),(966,3514697),(968,3318111),(969,1026900988382969956),(970,14610298737421724516418),(971,900800198816596040),(972,954843394345042004),(973,864771401797632064),(975,262472305868950137102397882384),(979,562996686692261900),(980,138555176222816),(982,227053312294950),(984,196266852524068),(986,3449175),(990,1121513967912951894),(993,311992929976338370547801489474),(994,210560637779990),(995,1143994578694602878),(996,963850593599782998),(999,37783433354946639397535773),(1001,3514721),(1002,1035908187637710950),(1004,1008886589873487968),(1005,7674624745370176069774),(1007,3514711),(1008,3449189),(1012,1585335794821480477),(1014,3449191),(1015,3481959),(1018,657604719426961424),(1024,851275997957562420),(1025,1139532766214004893),(1026,1139531116745236680),(1028,4095636594410358423596),(1030,1860053722890649650),(1033,71939388301821483685126281),(1034,136354073264332),(1036,4686035996358532907030),(1037,1148541615004549255),(1039,3579091736498750930966),(1040,1121520017173192861),(1045,3137877),(1046,17114456257),(1052,1531279404482338889),(1054,1139536612759576738),(1056,9150598491437006422173),(1058,1139533865390080096),(1061,3579091739247999762454),(1064,15089914069593136472110),(1066,139100100599860),(1070,572025878663061566),(1072,101166680801332),(1081,4685896380920854224937),(1083,1139514621251829812),(1084,623991603678498999639901225117),(1086,1013430876934693071),(1087,4612122919273859915805),(1089,572024229797994543),(1091,463926291117547561),(1092,1031425479670800436),(1094,38387305919405100231991337),(1100,1585335794821365789),(1103,118208037281844),(1108,972894630990356532),(1111,140203706294335),(1115,1585320401457242185),(1116,63145470000283397004500115044417675293),(1117,4685968447862754254886),(1118,905329638712156295),(1119,126455515504777),(1120,12101532530700077006853),(1121,15089999660526313381934),(1122,436900845800529928),(1123,18791079943),(1124,2576128492272046993798198600974340),(1125,103367843550001706660716583),(1126,3984960646211441106985),(1127,93397821505356625523253301),(1129,562996687229132808),(1137,139103590686933),(1141,7859141733400089698356),(1142,136902083592256),(1143,32039670540121858879045636),(1145,436895898468384797),(1147,154487558414404),(1149,50583239688200),(1150,436895897662758920),(1151,139103321694260),(1153,136349240836228),(1154,31434469665955660219686920),(1155,31435650392705809278074888),(1157,229254349103172),(1164,31133566511758590756855849),(1173,869295894025084980),(1181,572013784035156033),(1188,314474552969101674194794111049),(1194,139102986444973),(1199,14943123743887035875332),(1204,84931097580054907558871062),(1205,8322211925),(1207,572025878461734977),(1211,9187487472685860585656),(1212,9408708773485896532020),(1213,76473708738652469648138293),(1214,2892057),(1215,436900846270750737),(1216,563003286044188694),(1217,9408978994413287260212),(1218,1720444885033271358),(1219,1540282755446382614),(1220,1396172513696170031),(1221,1040401339421261911),(1222,3416421),(1223,51682885550102),(1224,423386198426435592),(1225,20670021685),(1226,3383639),(1227,125907840344228),(1228,3383607),(1229,2547993),(1230,4161183766),(1231,3416445),(1232,4612172460519632535612),(1233,1589839396126687324),(1234,4612235516962065334364),(1235,4612235513113774637133),(1236,309517049934625056153391317009),(1237,3456788386828941772213592664506104151971774468),(1238,2293847),(1239,1878047778421571637),(1240,140201625485474),(1241,122113314269300151913250860),(1242,3468379744109852803089),(1243,1589840493758890006),(1244,1544804497485185046),(1246,38386973832963681820311574),(1247,414379000178745385),(1248,3383679),(1249,3137917),(1250,1013428127551529110),(1253,169329153187869),(1254,1387154319325175837),(1255,136351857418281),(1256,58337681351883070110957725),(1259,106115691282594),(1260,13208364209916567396422),(1261,4612077878329112600605),(1262,1148541614803247264),(1263,38387896273771601955659817),(1264,123709823844559),(1265,136350247157824),(1266,2531613),(1267,53332153114677),(1268,51509735027119074660946957828498800644),(1269,9408695258289840373905),(1270,139103590424628),(1272,139102986444852),(1273,959370085729984564),(1274,4686022494356415168604),(1275,210562987049040),(1276,68010194789996373361197108),(1277,3449141),(1278,1031425480274780212),(1280,32038674262801896899411984),(1281,3416405),(1282,563003286044205141),(1284,869298643609600052),(1285,292768064666509362),(1287,3449173),(1288,27808430166961558508511244),(1290,3837377684774584754217),(1291,123709353992393),(1292,69827377504309),(1293,999917878962102407),(1294,1585320401457242129),(1295,139104060350621),(1296,968391031362986036),(1297,292768063861080086),(1299,56826646987983072070371293606833209348),(1300,9150598491436335333533),(1301,38387232159458098866987049),(1302,20669964324),(1303,139654687866966),(1304,16711139414),(1305,139103590645948),(1306,129359711841280129877147701),(1307,262470492037476332793191841836),(1308,1121515616844546100),(1310,959370087072161844),(1311,27917623313),(1312,7933005284632488460420),(1313,3579051193653321220108),(1314,1013416031379800116),(1315,93702081674230686703493142),(1316,9408636703796895031348),(1317,4685936917165254262831),(1318,972890232944377992),(1319,3416373),(1320,139102986543292),(1321,139101979771037),(1323,2793781),(1324,1265580220942393389),(1327,9408979010358152020020),(1328,37782769078483210838769672),(1329,210560839303216),(1330,3514709),(1333,1032518465439133596885661024309),(1334,3383655),(1336,1720444883154198590),(1338,846777895552704564),(1339,14227914836),(1342,8449563658843489337396),(1343,1139527816062410804),(1344,1135037963283595461),(1346,8302025743848468717728),(1347,76775276079233289346818210),(1348,1860056473280561217),(1350,170978420703292),(1352,129661205255272507137081366),(1354,37783433336941040001228877),(1355,1391681012522254396),(1356,995399430021554241),(1357,7969952819276588228756),(1358,8191223667918795579534),(1359,1396185707835703334),(1360,571992890830897190),(1362,4612235510912603635741),(1363,2629929),(1364,125908377215140),(1365,1445724208050700348),(1366,972894631259349128),(1367,102770058298488782059905053),(1368,274854729019115366590001463342),(1369,55530236583977),(1370,1139531663682060340),(1371,1724930340168548422),(1372,139103590580424),(1373,34087410778120),(1374,11474370266987869290534),(1375,3137847),(1376,1531279404348096585),(1378,125908376657972),(1380,1441220604597739537),(1381,4612235510914550038588),(1382,990910679572701236),(1385,77078171598924046625570973),(1386,14430142548),(1388,139102919516317),(1389,175930383802416),(1390,170428463489062),(1391,13134545706772720951337),(1392,4686022487209388245054),(1393,391859901523542054),(1396,572010484829003829),(1397,15369347124),(1398,3579091739247999860806),(1399,1396185707835727910),(1400,1531277205324840989),(1402,74961702850860256048349344),(1403,1711437685778513980),(1405,194068164886588),(1407,7637857366808617689224),(1408,1031444175731146957),(1409,869291495843684413),(1410,1139536614907257008),(1411,1135037963283595468),(1412,4612235516959917588540),(1413,4686036001304858763305),(1414,3468379744108309430294),(1415,4611924736697375571976),(1416,8302025743298780012704),(1417,136354073288905),(1418,35738288988177),(1419,139101174472756),(1420,869295894964748445),(1421,18791718920),(1422,12544240884268099321929),(1424,1788082988593463319),(1425,8449347444825528172629),(1426,85771907293237),(1427,186923151433779),(1429,4612235516961259929629),(1430,32038969451239472898433028),(1431,1135037963283333292),(1432,18791079977),(1433,8449347445925241126997),(1434,8412679184485817327657),(1435,8191210155471317213334),(1437,6174728277),(1438,563000536660975669),(1439,15385147574503101579341),(1441,1711498158918287452),(1443,218257487486980),(1444,1612349146651205673),(1445,38387896273771601955635238),(1446,1139547060267884750),(1448,7896071240446439505981),(1449,126035128867289459990233148),(1450,9298118361792853803060),(1451,1139527816867717172),(1452,9371594577066536345673),(1453,1711436584052219964),(1454,122060556427421),(1455,140202431127709),(1456,936844940499099784),(1457,16980418724),(1458,454903698096013317),(1459,169337474687026),(1460,1531279404817883141),(1462,567611759361745005446402918074190282473516),(1463,68916889244805179399897220),(1464,1860056471401144342),(1465,1148554259522642124),(1468,436899746288902152),(1469,940944446718709452740103675948),(1470,1139534415213011077),(1471,106115355779234),(1472,2793753),(1473,3375126),(1474,1139534415481471184),(1475,67),(1476,27649032200),(1477,391859901523525685),(1478,8080633274370245238932),(1479,139649050722388),(1480,63473212974266446591045718230008610878),(1481,869299744127860893),(1482,454911396825079849),(1483,50583239802902),(1484,414377900465373192),(1485,1441220604597878813),(1486,18790817799),(1488,50583374045206),(1489,1013431976714281105),(1491,338956798216961478424206800669109368823849),(1492,14943123747737004294150),(1493,1396172512890789910),(1494,14905541226988472623148),(1495,1148541614735728785),(1496,153936527171606),(1497,572025878327337020),(1498,1855551772463710237),(1500,562985691710398502),(1501,8117526762517664342163),(1503,1139534415213011132),(1505,2891784),(1506,3579082725450198794288),(1507,118207298977924),(1508,32040223960462316295143477),(1509,14094753694022032171055),(1510,1441187618913329169),(1511,562979093835128840),(1512,1062963875161890992),(1514,125907840139428),(1516,11806479192864413949969),(1517,1535796200598241372),(1518,1333122119449780260),(1520,15973589168),(1522,10920940906132697063462),(1523,124825649627337670324174870),(1524,1585335794821480533),(1525,12986944728738600443921),(1526,14362132566),(1527,435582533303392589543607963695422059651101),(1528,7674638264415596716168),(1529,1531292598487629853),(1530,140204377366732),(1531,38387896273771052065603625),(1532,797172872333541398),(1533,436899197472710678),(1534,869298643609600157),(1535,8302007727800557576352),(1536,3375191),(1537,4686035998008270299198),(1538,17114513494),(1539,314470321470415540720478142508),(1541,136904298799288),(1543,4686035998006323953693),(1544,64685353340895792359702593),(1546,77077433585028865186873501),(1548,140202833838225),(1549,1013431976446255264),(1550,1013428677844271264),(1551,1013428677844263072),(1552,26644512809),(1553,869298094524874897),(1555,104466222637213),(1556,38386973864496576531513391),(1557,16980418748),(1559,9150557956290641444996),(1560,1013430327178862752),(1561,7674714826158011121799),(1562,1135012671898640540),(1565,8301827554674377588872),(1566,66497856797758229383905413),(1567,13208332683068834390054),(1568,8781650092566125265041),(1569,292768064599400498),(1570,8301904129064263057570),(1571,15369609417),(1572,1139516821281816738),(1573,1720444885033402430),(1574,9298194926832661831741),(1575,9298059818841827450941),(1576,13208337187768711561257),(1577,1013428127954239645),(1580,2293779),(1581,106115624304785),(1582,9335083946569658286237),(1583,4686035998008270356542),(1584,572010485097603134),(1585,1585336894333083677),(1586,170430141284371),(1587,20804255763),(1588,1585336894333083733),(1589,38387232159456451411697686),(1590,136903493492920),(1591,4685909895569302265918),(1593,1013430876934217873),(1594,1585335794821341201),(1595,1585320401457192977),(1597,4685968442362645954608),(1598,1139529467276402889),(1599,136354408882380),(1601,1720545490481061935),(1602,12101519022650443767849),(1604,1585320400853245969),(1605,62871559003799854209179781),(1606,138552828133500),(1607,1148524020469465248),(1608,238048629997628),(1609,64685353331873199203819573),(1610,3137817),(1611,1585335794821406800),(1613,990910129817329812),(1614,8412688192242478907524),(1615,1711436584052072507),(1616,1711436584052023325),(1617,74961075566961964667256977),(1618,136353871487108),(1619,1720444884831576111),(1620,841831266974935055394060419076),(1621,1148524020469465245),(1622,136903559987286),(1623,2515281262251981731506388558430236),(1625,262470492148165809933201719312),(1626,1639378441399271473),(1627,11252991316006586122306),(1628,170427591024662),(1629,136902620020800),(1630,1531292599292960850),(1631,114859316620756203868667949),(1632,15385147564608570695757),(1633,15237560097920201842711),(1634,140200686092433),(1637,18790817797),(1638,1013428677307343008),(1639,572017632392921147),(1640,572010485164728405),(1641,13134568226422474448964),(1642,8032705751221024315005589015511069),(1644,9334957830937624461457),(1645,53332488618006),(1647,881516070503235683983752314957),(1648,12101532530700077023273),(1649,14094897809210108289103),(1650,1441221708136063035),(1652,1035950524204638342),(1654,136901614182452),(1658,1139534415481471191),(1659,564564738657323847749649629316),(1660,14094897809208564785231),(1662,14093884496543492988990),(1664,5131999333438996736523977849225361),(1665,210015244632123),(1666,76170591758970140203647124),(1668,37887298265750795507885342006801834129),(1669,932341890627543180),(1670,8043748802220925706402),(1671,269902968788186869195566759980),(1674,16980418780),(1675,3579091732649990234134),(1676,14905446628855839596585),(1679,614066924542534172011506728968),(1680,4686022485558174400572),(1681,17114792022),(1682,2251609936497299083896645445173292),(1683,153948272525353),(1685,238060912050217),(1687,31434469665959508711882760),(1688,125908041703600),(1689,16644759678),(1690,16644030550),(1691,119688342092277903713206338),(1693,123709488177345),(1696,16644759654),(1699,35738289143816),(1701,37782510954696409709248534),(1703,53332622835720),(1704,436900847076057129),(1708,1531279404817883209),(1710,1139534415615606868),(1711,12101532542244949114885),(1713,3800484180132679155720),(1714,4685909895568832315421),(1717,4686035998008136097852),(1718,194069977014277),(1719,1139547059999383758),(1720,197366498344998),(1721,122408425186410819356295234),(1725,4612122903329531731990),(1727,3800484190580992712726),(1728,972888033719361671),(1729,972891882211819653),(1731,572010484829003824),(1734,436900847076155474),(1735,31133418946813199999688726),(1736,1720444885033402462),(1737,436900846270750761),(1738,1148556458747240655),(1740,16980287693),(1742,936844940499099788),(1745,139102516682909),(1747,272378244514564324466885181462),(1749,180875837481028),(1754,129757473218736),(1755,1117024113858846924),(1756,1540353673946374166),(1759,563003285842878486),(1760,14020966716625669070893),(1762,21104029996757999467943174895263260718),(1763,186923352809557),(1764,188022327492678),(1766,32988906012694),(1767,35737684910102),(1768,15385156583352496177205),(1770,120960776315013),(1771,50583239688214),(1772,436895897662758934),(1773,4686035991409254170653),(1774,3547223),(1776,1531277205324726301),(1779,140202632265903),(1780,1013431976714756297),(1781,8117540287063193264261),(1784,140202833731774),(1787,139102986444957),(1789,140203706294462),(1790,102769025321361849212117070),(1792,136904298897592),(1796,1400686560898859058),(1797,38386973823958132034338845),(1799,136897653973033),(1800,1062976519612522641),(1801,1720444885033271361),(1802,15680200877151237996552),(1805,572025878327336989),(1806,8302034753246813757597),(1807,1148541614534819985),(1808,169333179818037),(1809,1013428677710028960),(1812,14905446628856040898589),(1814,153936527015953),(1816,8302034753247350751377),(1817,1787969188669833225),(1818,14314894102872073764880),(1819,1139528917520589001),(1820,1387177408264028189),(1821,123709488177287),(1822,68010268680581851062206621),(1827,14905446626656480772125),(1828,1010196854899879905402200621122),(1829,8154397742015547228296),(1830,1148541614803345562),(1831,118761551700173),(1832,1396185707835703318),(1834,4685968444013859700798),(1837,7563957791726800871560),(1838,1441187619047596049),(1839,140201625723056),(1842,9371981930071911170222),(1843,140201692881072),(1846,65289853509024612403519621),(1852,47832917049397),(1853,72241804197143180798927044),(1854,15053034108739421585474),(1855,1540300898059345990),(1856,1139534415078695060),(1857,314468809833471633322033012780),(1858,4686036004055785652309),(1859,16644890750),(1863,1819512527936544812),(1864,8781650092015966797969),(1865,4686036005155297280085),(1866,9335115471767049879709),(1867,227055460081726),(1868,15503720512),(1869,102769025321356900939972684),(1870,2547734),(1871,3355754518),(1872,1441321209911746605),(1874,139103723774005),(1875,31133566520765789206003734),(1880,18790817809),(1883,1720480069539602523),(1884,14093884498193632993367),(1886,1585320401322975249),(1887,9408974511706863960236),(1888,436896997912944662),(1890,238048629997616),(1891,4612172457769041264669),(1892,1540300897656692758),(1896,139104865714276),(1897,563003285440004149),(1899,139103322087600),(1900,1139534415213011092),(1901,139101979811997),(1902,1117003217700716560),(1903,9150490364358582894632),(1904,76472675441733133644497041),(1905,123314344747336099095494722),(1906,1396185707030372393),(1910,1860038328989302806),(1913,1013431976714739913),(1915,1013427027637182621),(1916,47833118318621),(1917,12618036865013211799574),(1918,136903425769556),(1919,170430141087763),(1921,1013431975707672733),(1922,1139534415213011140),(1925,2576128491667288936085707345477676),(1926,169328817692725),(1927,193520556818509),(1928,1441187617906696221),(1929,17114595424),(1932,9298059812248247607377),(1933,56629748187143),(1934,572024230267854908),(1937,17047543934),(1938,16711139430),(1941,4026966038),(1942,262469585527588075255755751428),(1943,14906410421716554948637),(1944,423386197755600918),(1945,139103590547632),(1946,1387164214124494889),(1948,262470492295739760873408970758),(1949,170430141284405),(1950,153937466695697),(1951,2535563671855448907461402672087084),(1955,186930197921877),(1956,170428463538214),(1958,14093884496543895789647),(1960,15385039467770274086965),(1962,68009198652320438912565405),(1963,8302034749398522790045),(1965,5838979125),(1967,136352864796681),(1968,32947139744644019507281964),(1969,89464348029149190027550728),(1971,51510140682745135012031167555195731990),(1972,106397573658627413568462856),(1974,14020088513050138288205),(1975,12101532530700077006889),(1976,1720506464261365885),(1977,1842020080779714564),(1979,1585320400853246025),(1980,15385147574503235821645),(1982,13208422760010325221414),(1984,13208337187768711503919),(1985,484582695638971730457588180224453869322289),(1990,1062963875161702575),(1991,31133049917344037193621526),(1992,14020088513049668362285),(1993,12544240884268099321933),(1994,76473745596115678272225465),(1995,8302030241949530955840),(1996,3726535066004918345736),(1997,1720444884832075841),(1998,6308945990),(2000,56631157776457),(2001,1819512526996881452),(2003,227056332455986),(2004,1387144422915153961),(2006,1720444882952626235),(2007,562997787881611286),(2008,13208332683068834390057),(2009,1585320400316342301),(2010,468430991934406697),(2012,122113314174702019280207913),(2016,1639370194458083389),(2017,2576135922632181341784726577864765),(2018,8486511133005321936967),(2019,2150173131189928839054456693186604),(2021,557138912105502405674942070848),(2022,9335174022963675177160),(2023,123709958094993),(2024,68916926151808524284928198),(2027,15385039471619370270793),(2029,1071983710746165256),(2030,106113677393948),(2033,17114579119),(2035,56630687899689),(2038,14905446628856040955950),(2042,932349588282925222),(2043,1139547607807819828),(2044,1139531663682060445),(2045,153933104422919),(2047,783720904035377307),(2049,15237483539476121313302),(2054,11363649248705133297709),(2056,1139534415078727881),(2057,572010484829167681),(2059,126034354081518715711144013),(2061,1013431976714690720),(2062,1396185709312221237),(2063,972891882211803271),(2064,1013415480079679516),(2074,2150170653798176453410861072367660),(2075,56630687998025),(2076,186923151433747),(2077,2576128491667288936085706875715628),(2079,1116984526607818884),(2080,17114792038),(2081,93997893635188841955999766),(2083,68725987008597),(2084,2576128492272046993798201755557932),(2085,136904231075936),(2086,136902620463176),(2087,69825498636373),(2088,138555176239228),(2089,136904499511396),(2090,218271849193538),(2093,1013428677844246688),(2097,1121520016569172125),(2098,1445724207111176252),(2100,1585335794821341257),(2101,972891882211819529),(2102,9371846778646071795753),(2103,1031445275242299525),(2104,15369674957),(2105,3407894),(2107,27490341011464),(2108,8302034753246813757468),(2109,8781663611061588770958),(2112,986407079945412756),(2114,69823350931509),(2115,572025876515299357),(2116,3837138962656239206417),(2118,122060489269405),(2119,1139536064413335652),(2120,628945781760990156851004973196),(2121,2924897),(2125,106115221438621),(2126,572025878663061569),(2129,13023838211936069525533),(2131,4612077878327770497053),(2132,139104865665236),(2136,1013431972486324317),(2137,479138343962291101425352960164701283926060),(2138,114859759342613973703311405),(2139,1117016417478811854),(2140,8191210155471317213326),(2141,1139534415212552337),(2142,224868918960194),(2143,990910679572783251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8201cc0150071 0x58c45e41e38b2e 0xa6624585108423 0x127a15ac4f117fd) (w 0x128418e43718aaa 0xe360b28492863b 0x158a1dccf7912d5 0x181c0f443e1806a)) (q (w 0x1076502896a83d3 0xb62029c64500a5 0x183c7b042d98016 0xe1e00783868853) (w 0x2ac2221c6390e31 0x183c68744498c22 0x122e1a489bc88e7 0x10021afc01506bd))) (q (q (w 0xc1c3c14401848e 0x8be236822e8927 0x25aa24fc6031455 0x12a440944df93b6) (w 0xe3e34c838e89df 0x18a288c2231a1d 0xa1c0314285850a 0xa261448062850f)) (q (w 0x18a0cdc19b00c5 0x9e403141998332 0xa46148806284f3 0x18a16dc2db00c5) (w 0xa5403142d585aa 0x9f613e8062852b 0x18a13dc27b00c5 0x1d4031407b80f6)))) (q (q (q (w 0x1e603c806280eb 0x18a0cfc19f00c5 0x71403141c38386 0x71e0e38062838b) (w 0x18a0cec19d00c5 0x1fc03141a38346 0x152e676806280ff 0x18a0fac1f500c5)) (q (w 0x7dc03141fb83f6 0x72e0e781ca80c7 0x6a20d5c1cf0355 0x73c17041a9839e) (w 0x20e0e7808283ef 0xb72043c1cf010d 0x3b400141cf839e 0x56e183815a8007))) (q (q (w 0x6a216ec1a10bc1 0xb862ee85e1046e 0x13422aac3071765 0x2f483180e7017a) (w 0x2b244d940e79206 0x39c27989028ac7 0x1f541e18e7e81cf 0xdda2bdc0e90cde)) (q (w 0xe0417a82db05c2 0xd0414b81690752 0x20d463b89850fea 0x15ec4ca87df0f96) (w 0x19f42b984610032 0x1f541e180bd0092 0x2f1c3e480e90cde 0x1f643cd89030416))))) (q (q (q (q (w 0x39c3ec81d701ce 0x2f1c3e4866f0faa 0x40dc07440199206 0x643cc8bc70f92) (w 0x1f2200cc66f0faa 0x1241838bc70b8e 0x13ba00cc0190f36 0x6448140e799d2)) (q (w 0x102407380828033 0x13dc2a584131cf6 0x6405e8c0b0946 0x3f9c3cb40838cde) (w 0x19bc3ea84d70106 0x5a607a8d7e81cf 0x1e5c07382dd0f26 0x1f5400c80bd0106))) (q (q (w 0x1f1a073c4d70cde 0x39c3ec866d209e 0x2cbc11b81f481cf 0x75e31a81af0caa) (w 0x3a430089491d4e 0x24ec2b9879b0516 0xb7433687930f8e 0x12434480bd0a96)) (q (w 0x3d433787d50032 0x19b484e87c6817b 0x2f47f380e90f36 0x12633787d50092) (w 0x3f9c05ec54b0cf5 0x1f6427980830f2e 0x19bc3ea80190092 0x240c073879909ae)))) (q (q (q (w 0x280200cc903076e 0x88432c4049994e 0xa540b58c3a8107 0xab2105c09301cf) (w 0x1b0a170c107003e 0xfcc1c24377a072 0x44c20b85091952 0x32401f80050df6)) (q (w 0x168c23e808e800b 0x23bc0028d370402 0x29946f08af1087a 0x1cfc4c986db0e86) (w 0x1bb4085803f0d6e 0x1606490a306ba 0x1409689e51325 0xa9c3348a10800b))) (q (q (w 0x7600f8021003a 0x1c1450789fb155d 0x42c00e80050256 0x1aca002c35d0dda) (w 0x8941268dfd0aea 0x283c4fd8ee515ba 0x1c0438289991382 0x6bc031401d869e)) (q (w 0x7e7728add0516 0x1b0c723834f0e96 0x860bf830511ca 0x3a6c69b863b0d65) (w 0x7a01fcde1087a 0x20c401f87af0ea2 0x42c02e817f0042 0x1b0c723834f0e7e)))))) (q (q (q (q (q (w 0xfa00fc30511ca 0x1cec3a189c114ca 0x8400f82ac8043 0x1cfc3618e47069e) (w 0x280c41b803e803f 0x7a010c7490ea2 0x8456e81bd0cf2 0xd3c14d831312d6)) (q (w 0x7e17e830f0e4a 0x270456e824d0d65 0x3a6c3d787a50ea2 0x44c20b84150a1e) (w 0x1be400e801f0252 0xbf41878725069e 0x23c05985a2803b 0x16a200fc6dd1a6e))) (q (q (w 0x1f34094801f086e 0x12f43d78a030e0e 0x42c00e866105d6 0x1aca00ec6f9061e) (w 0xe74330824d1a6e 0x37845788add1356 0x280c4cc89c1055a 0x7437686eb149e)) (q (w 0xbbc3928709069e 0x3b4078829b168e 0x238200ec30f05fa 0x2da200fc96701d2) (w 0x8614d84b714ae 0x338a00ec01d0009 0x3a0c33089c10fae 0xe7437586f5061e)))) (q (q (q (w 0x4146e6899d172e 0xa6c010801d1bae 0x23e16a837a807f 0x16a42d385751dc5) (w 0xa2413e821a8167 0x4c00680188253 0xec42f2400d802e 0xa5432e40138c4e)) (q (w 0x221a00bc3f110a6 0x79a095c1ed0692 0x1e400c412d80c2 0xec426a420180fe) (w 0x3d407c42258ab6 0xbae1868dda854f 0x62177ca630d59 0x56408a811703ba))) (q (q (w 0x1b541a841dd82aa 0xe1617f8f0c86a3 0x9b468c8e8f1e91 0xec632f86908753) (w 0xd2e1a586391895 0x27646c88f812069 0x19f42df8c070d5a 0xfce2328bd0876f)) (q (w 0xe600580110071 0x7f20cdc19b00c5 0x70c026821b0332 0x154c2a1800c8827) (w 0x105e09288d6882b 0x1a2401c838f1855 0x18a4144865c8073 0x10f60d085e48513))))) (q (q (q (q (w 0x3c0a230cfe712c5 0x1244733446582da 0x14260b689d089df 0x7d2287c1c30109) (w 0x160c2dc45438826 0x124400645538a82 0x196419f864e8af7 0x388c006433f86fe)) (q (w 0x30c460f800c8b07 0x13940b38599a0b6 0x17061e08c508b67 0x322ccc4e50b31) (w 0x388c2eccc310b1e 0x16ec2c6800c8bbb 0x13c415a84a30aa6 0x16f4227800c856b))) (q (q (w 0x27e275809f0afa 0x113e71185d90b75 0x8ce119823703f9 0x1ff211bc8510831) (w 0x154e5bd81950e16 0x1f6c2bec0ab0019 0x2f54277800c8b1b 0x4400c44ef8342)) (q (w 0x2c42005c0150016 0x3d1c2f240118946 0x267c5ad8cbc802b 0x3d522ddc5291406) (w 0xe060b6838104f2 0x379c5f085950019 0x397c504833d0c92 0xeba19ec46d162e)))) (q (q (q (w 0xa1c06343af8346 0xafa143c15d012a 0x103a2f0c0df187a 0x12c440643338666) (w 0xa841a842a38546 0xaa21a8c2d1059e 0x316436142a98536 0xec4390440f970e)) (q (w 0x38821d8ca370852 0x15c450e45f58dae 0x183e31a88ae8bf3 0x37ea04cc0990351) (w 0x1c435d41a986b6 0x19260978b248c47 0x18a326c5470019 0x10b426946598342))) (q (q (w 0x396c2be80c4885b 0x197e14a857d82ba 0x396c2be84950019 0x18447cd4679852a) (w 0x3eb478646158c2a 0xe8c01985e48d17 0x1796314819d0067 0x1a662ba839f1dc5)) (q (w 0x15bc23f839f0831 0xa7614e8c428d37 0x1fb408583ef0bf5 0x20dc4188a370dea) (w 0x395463d86b108f6 0xa7429e8303180e 0x2541b581dc87df 0x262229ec00b0126))))))) (q (q (q (q (q (q (w 0x3b8c7f690bd1336 0xfbc84285751ae6 0xd2414d85270a36 0x31ec23e8a0087df) (w 0xd242ba8e551496 0x19e60ae86788bf7 0x38cc6a746a180ba 0x28dc3928d7308f6)) (q (w 0x3852354c3031fda 0x1dfc71986f107a2 0x1cb43ca8f39217a 0xf46293851b1dc6) (w 0x1aa41e885751851 0x282c293851b07de 0x3c4076829d0536 0x20521e8c349133a))) (q (q (w 0x259c51b845714a2 0xfbe18182f51202 0x301c4c481bd1579 0x1cb43bf83cd1a82) (w 0x259c293851b09ae 0xb5a1e6c29b1202 0x1ac463d88370486 0xb5e1a485750c76)) (q (w 0x2b641e883ef079a 0x282c14e80f10606 0x24044b384d7133a 0x146428d85270ce2) (w 0x17ea1e6c3490536 0xf3469943d1980e 0x1a8442943cd8ce2 0x178a1f7c3f10216)))) (q (q (q (w 0xac44ab839102fe 0x178e5278f51135e 0x28dc395847b0165 0x293c3b787d71d42) (w 0xfbc37686f30dea 0x24044b3834515b2 0xda42f187688167 0x1f5c13a8ec4868b)) (q (w 0x1cd46a785a700e2 0x28dc36a8d7308f6 0xa741a283031fda 0x2ce48089670166) (w 0x15d423d86371ca9 0x3b742be8852868b 0x20dc67c87208bf7 0x17ea31dc7d70fe6))) (q (q (w 0x17ee589826704d6 0x31744ab46a995b2 0x2c12086010d5b 0x1fdc5b286088d5f) (w 0x1abc771873106c2 0x2cc07680f105ae 0x19d44b98349133a 0x259c293851b0536)) (q (w 0x2ce28c83cd1202 0x182a304c00b0d59 0x214451b87f907a2 0x24044b385270a36) (w 0x421417b83030536 0x1d9c354836c87a3 0x1fdc30589891332 0xd241e882d70e62))))) (q (q (q (q (w 0x146c33a829b12e6 0xf3448089670a4e 0x214a059c0b31236 0xf365898edd0cbe) (w 0xfba059c6710165 0x140c53888370dea 0x3da21e8c91b0692 0x2624633900d0c46)) (q (w 0x1b5c3c687d306da 0x1f9c3f287710ea2 0xda2281c29b19a6 0x76c3c7877112f6) (w 0x192c32b849510a6 0x182413e8ad9102a 0x10fc28189570c4a 0xf44657842f0872))) (q (q (w 0x49c3448961068a 0xd2448d890112ce 0x2cc496867512e6 0x214457d41db8a32) (w 0x11ec16b87c10b4e 0xd24657853f0aea 0x76e33b81da85af 0x246c4298f5f1189)) (q (w 0x140e1238808887f 0x104417a848d07b5 0x42fc76f8a41210a 0x19d44b984e70222) (w 0x259c16b41118016 0x1e241fc42d79202 0x2a841b485ef0ed6 0x12547af897b0692)))) (q (q (q (w 0x189413e864b0cae 0x258430089570c12 0x44448d867512e6 0x19dc56c88150536) (w 0x246c217843908fe 0x2cc496811103b6 0xf4416b41db8a32 0x25cc088891b03b6)) (q (w 0x49c34485190cea 0x2ce33880b3125a 0xc14480896703bd 0x21c4088c67512e6) (w 0x7cc61741db9236 0x139c71b8dd518fe 0x24b400581db05af 0x2cc28c88710a56))) (q (q (w 0x286469940b38ce2 0x2ce059897103b7 0x2ca1e8cb65168d 0x60453040b38ce2) (w 0x1f5c3f988290762 0x2ee42fa83470686 0x19dc4b08605036e 0x240403983071566)) (q (w 0x25821d8c91b12ce 0x19d433b8973093e 0x24b41d8803512ae 0x1ec456f43b1860e) (w 0x164c00643db830e 0x26604d809887f3 0x14b428e86710761 0x32ba04dc0b30a52)))))) (q (q (q (q (q (w 0x12e448089670b62 0x3a521d8c0b30136 0x25c31584a11b3a 0x15ac21f8c7f02ba) (w 0x21c404d89710a32 0x13c043449f8016 0x1254325857d08ee 0x10b483782830162)) (q (w 0x13e0058ad91dc2 0x29c32489c11d6d 0x42c65280190dd6 0x358a058c0e101b6) (w 0x13c1c88957030e 0x11fc1d8404f89a6 0x10fc02780b11b26 0x1cc43889710a32))) (q (q (w 0x246c24f867512e6 0x13e059809b1a82 0x32bc21c86cf1edd 0x13c2b7859f0aea) (w 0x1cc302867512e6 0x24044b380b31236 0x13e6a084b90136 0x180c2df83911429)) (q (w 0xd42738957099a 0x2cc28c8d41009e 0x25cc31d8bee809f 0x1bcc37a86750ede) (w 0x246c03986050216 0xf6a058c90112ce 0x139c4ab84cd0722 0x19dc4b080b1006a)))) (q (q (q (w 0x13c297851f060a 0x3b42027c0b30a32 0x1464058c91b01ee 0x19d4095897281b7) (w 0xe9c04c899681c3 0x3ea460383888133 0x1da44e08a4f0d16 0x115c771839f0ece)) (q (w 0x255c3128099102a 0x2b64589851901c2 0x146c293867512e6 0x14ac43889671202) (w 0x13c4968d4101b6 0x266059809b12e2 0x1840e980a30dd1 0x301c68c8a37175a))) (q (q (w 0x3ea4665810b1d62 0x293c35f86e30da6 0x1d9c3b4876b1dc6 0x26434c85751ae6) (w 0x259c059867512e6 0x24b4293851b1202 0x13e3388d41009e 0x3b642cc8133177d)) (q (w 0x2662d6894480c3 0x1202031c1a300c5 0x128404b86271b3a 0xe642a9409b82ba) (w 0xd241ef873a8147 0x423440a40b39c42 0x162c629849d0922 0x19c4027894b125a))))) (q (q (q (q (w 0x132c80d800c81b7 0x2c2070c58b02c2 0x3b5a058c17109d6 0x205452983250252) (w 0x4ae0058cf510fa 0x4ce1f890bb10a5 0x29ac0b8c6011a81 0x255c1cb81330dda)) (q (w 0x4ac275891b1a2a 0x252c28c80b18162 0x4ae33880db009e 0x135c29985210165) (w 0x25c4027890112ce 0x2ce33880db0256 0x5844ee84cb0019 0x162428c81d101b7))) (q (q (w 0x19c44a580b312e6 0x421c43840b3809e 0x32095c6710166 0x61e3468cf510fa) (w 0x61c4b8812b1a65 0x19c4027894b0b16 0x3f3c429412b8a32 0x25c42f186ed07e2)) (q (w 0x13ac496891b0a6e 0x21c4182812b09ca 0x13c4a580b30b16 0x61a027c5190ce2) (w 0x12144bf40b38b16 0x236c29488e68257 0x74e16d867a8347 0x1d020d1c1a311ad)))) (q (q (q (w 0x2afc7a64325836e 0xe141568a37030a 0x19f444181b70536 0x28da0c2c3250552) (w 0xe264c983850622 0xdfa1cfc5191bed 0x7721d3c15f06ae 0xb5a0eec9d718fe)) (q (w 0x11ec6a742d78016 0x316c51b8d731ebe 0x62c17a82fd1c8e 0x5443a182ad0556) (w 0x246c14d890112ce 0x5642508c7e8317 0x1740b180a916c2 0x1bcc1f8810b10a6))) (q (q (w 0xaac6e6874301d6 0x275c48d869f05ea 0x2c0ec895505ae 0x13c47285190536) (w 0x3ac74f41d98ce2 0xa6c0d7825d02b2 0x77604a81dc8557 0x24b4295839f10e1)) (q (w 0x19c4472894b03b2 0x2e4c0aa41d9809e 0x57c07d81151776 0x1bcc82a40fb8016) (w 0x258444183890e86 0x19f401a891b0cee 0x3a0a17ec9671202 0xe7e795899d0622)))))))) (q (q (q (q (q (q (q (w 0xec614d8b65168e 0x37ac1edca1b0031 0x255c1d8891b09ce 0x15d469b80fb05fa) (w 0x13c47285190ad6 0x1474296890112ce 0x14c44388529125a 0x11ec4fb8f4c85fb)) (q (w 0x1bcc590839e885b 0x10b43ca83890e86 0x25841c4c67d1106 0x259c01a891b0cee) (w 0x2904271439f9202 0x2c2738deb01f6 0xca476f8aac81f7 0x37ac65280fb18fe))) (q (q (w 0xec43ca40fb89ce 0xec65a381088653 0x19400187251c66 0x267c4e08255197e) (w 0x1f343e586f50dae 0xca423d85a70fae 0xa6c33e8b650712 0xe7c4ab80fb1236)) (q (w 0x252c496890112ce 0x239428c82fd12e2 0x21c428e852d009e 0x252c4b885290a62) (w 0x19dc0c289608007 0xd448d890112ce 0x19dc0f68960830b 0x24b40c281ed92ae)))) (q (q (q (w 0x13c296851d0a52 0x252c0ec89710006 0x25425540038ce2 0x195411f801308d2) (w 0xcb4314819d0512 0xc747af41858516 0xc699419d80ba 0x161c05c40038ce2)) (q (w 0xe6446040b98b02 0x14dc2d9892c83b3 0xc092897110e2 0x205211fc04f11ca) (w 0x3874248846503a2 0x23940018519047e 0x19c4001858b009e 0x1bd400e81048007))) (q (q (w 0x2e5a027c7d71ada 0x8401f801d095e 0x24c03d80be803b 0x57c0558159194a) (w 0x34c44ab40218522 0x316c0c58c49004e 0x12143eb885318c6 0x1bd41a7847908fe)) (q (w 0xa2c082899d19b6 0x9e005891b10e2 0x214c72381630219 0x1c1c12583f11752) (w 0x259c3eb87d10dea 0xfe14d8f1b1202 0x214c62d81631a01 0x1d3c01f85a9090a))))) (q (q (q (q (w 0x24044b38151106a 0x2d9c351403f8016 0x165c63f8d6f0c56 0x3ac076803e817f) (w 0x9e48d8871004e 0x275c3168c490d39 0x1d0c05f802706ae 0x24044b3800302a2)) (q (w 0x2c48d88710536 0x2c4c6c18c2e804f 0x31fc2a381f3007f 0x139c05fce3705ae) (w 0x3cca013c00b004e 0x742d4895708f2 0xc4b38901009e 0xe6403588fc803b))) (q (q (w 0x9c00e892c809f 0x7669988710516 0x744b8817b1a65 0x2fa00ec29b10e2) (w 0x744b040278016 0xf2a00ec6771296 0xfcc271850103aa 0x275c4ce862d01d6)) (q (w 0x31fc1bf88150682 0x368c0af8ad9074e 0x3b6c198828b0cea 0x264a05fc00b003a) (w 0xf444ce410d952e 0x1524006418b8536 0x62c4ab41f38ab6 0x61648d8901030a)))) (q (q (q (w 0x35cc5a38d6d20d1 0x1ca43928c6f133a 0x19f408682ff0622 0xd044eb8185125a) (w 0x57c145890106fe 0x220c188872505ea 0x19f408682ff12c2 0x252c00e867512e6)) (q (w 0x259c05f89710006 0x2de20c2c00b1236 0x62e48d88531ebe 0x156c2a48d0d007d) (w 0xfe00580fb09ce 0xba07dc2ab1fe9 0x66a017c00b1ffe 0xd4c00c407f80fe))) (q (q (w 0x2bc0e6807f194a 0x31fc36380fb005e 0x6541ce8d72805f 0x7046eb89810036) (w 0x259c00180eb194a 0x84017401b9202 0x31fc0aa8119102a 0x8601f815f0516)) (q (w 0x26042d28d6d168d 0x214c76e8286805f 0x35b464b8c7508f2 0xd044eb899d168e) (w 0xbc6b9842f0042 0x1ca417a89010036 0x220c18887250e16 0x19f408682ff12c2)))))) (q (q (q (q (q (w 0xc4a5867512e6 0xfc496896712e2 0x7405f81850016 0xc44392401b8cee) (w 0x444472401d85fe 0x3ecc824402190e2 0x1f5c75083690b4a 0x1bcc37a8a4f0ede)) (q (w 0x82017c3050dda 0x8648d894b0036 0x1304121847f046d 0x29c41b48adb0b52) (w 0x27043b787d715de 0x1bac37986f51332 0x2b641f7403f8692 0xc01f855512e2))) (q (q (w 0x2394699890112ce 0x6c010891b1296 0xfe8428d328043 0x2be472807f860a) (w 0xc2aa802712e1 0x19d44b984e711ca 0x8c21888ee804f 0x28b425e84c30b52)) (q (w 0x1bd45278a030fae 0x120c5e240238dda 0x2d1c39287950bf6 0xf34011810b00ce) (w 0xc0c56c80f10aea 0x31844ce829d18de 0x259c0018349210a 0x25cc30689711202)))) (q (q (q (w 0x2394013892d0cea 0x252c01080af10e2 0x14839401b8036 0x2c9c79a400586ba) (w 0xaba010ca4f1406 0x23940b18023939e 0x1b244b98971005e 0x1cc08586ed0cea)) (q (w 0x259c001891b0316 0x2c4a5801b1202 0xbe01a81ec804f 0x25cc43880270036) (w 0x19d44b984990cea 0x7a4239402790e2 0xe143479069146e 0x267c38d87d70552))) (q (q (w 0x1bb437886f5149e 0x3544085856f0aea 0x308a033c67d00e6 0x25ca057c00b139e) (w 0x24044b3867500ce 0x9c48d8da312e2 0x19e001894b0036 0x19c33a802f12e5)) (q (w 0x25ca017c01b11ca 0x16a433a847b0d36 0x1bcc37a876f0fae 0x246c0398d510216) (w 0x19e48089670006 0x15544b8855d05ad 0x19c33a89730006 0x9c00d894b005e))))) (q (q (q (q (w 0x214c0108a3e804f 0xbd461580af12ae 0x259c33a8973000a 0x25c447280031202) (w 0x24b400d894b046a 0x25c2002c07f004e 0x60461584730d1e 0x19a4330847b055a)) (q (w 0x12f46e382f50b52 0x280c4cf835d0fae 0x1bb437a8393149e 0x24046938d5111f6) (w 0x246c07b895700e6 0x24b44a5801b0006 0x57c011402f804e 0x15d423940238016))) (q (q (w 0x2fa42d48c690862 0x267c3eb84c30d1e 0x19f437686f51406 0x31c64581dc80cf) (w 0x1742538297063a 0x3ac408580eb10a6 0x1fe005815f020a 0x1fc376802100cd)) (q (w 0x19d44b989010006 0x8c4b88ed30622 0x9c496894b0036 0xbc472800510e2) (w 0x19a426e82ac800b 0xc5278a03097a 0x332c59681048047 0x259c3b486ed00da)))) (q (q (q (w 0xc0c33a89731202 0x8a017c03f05ee 0xbc01089570c4a 0x14001860d12e2) (w 0x6c4a58027125a 0x6e1988c2a800b 0x861cc8dab03b1 0x275a011c00b0435)) (q (w 0x2c58c40278016 0xfe0058800805f 0x2ff2036c00b1411 0x2c611407f8016) (w 0x2fe0058c44815f 0x108a063c00b10ed 0x2c66c40f78016 0x44600588ea81f7))) (q (q (w 0x25e20aac00b16fd 0x2c4c141818016 0x62e0058d0c830b 0x297a0cac00b1491) (w 0x2c343419b8016 0x7360058c148383 0xf820ecc00b1ff1 0x2c55a41dd8016)) (q (w 0x7b6005836a83d3 0x8e210dc00b1079 0x2c54342378016 0x8fe005909a8473) (w 0x21e2121c00b0501 0x2c495424b8016 0xa4600584fa8503 0x34214ec00b1489))))))) (q (q (q (q (q (q (w 0x2c1c740d18016 0x8be005822e8553 0x173a155c00b1481 0x2c01542ad8016) (w 0xabe00582c48057 0xe02162c00b1361 0x2c19e42d78016 0xbf6005850885ef)) (q (w 0x150a094c00b0251 0x2c20942ff8016 0x43433e8d328017 0x25c400188710626) (w 0x1447281250607 0x12dc39f801c863b 0x1b5c12a8c67118e 0x1ebc3d287510dea))) (q (q (w 0x1b2c14d83970986 0x1794353401d8cfa 0x24044b3801d12ae 0x24b448d86cb05ea) (w 0xbd41bf8d330682 0x5b42cc892d0d96 0x4944b88003063a 0x76472828b000a)) (q (w 0xc760818b811ab1 0xa6c4b9867d0f9d 0x24b409289710cea 0x5b4438861b001e) (w 0x128c1458db5013e 0x7600288e5003a 0x21c204fc5b311c9 0x273c14d823f179e)))) (q (q (q (w 0x14472812512e2 0x349a00ec01d00e6 0x246a194c35d0dda 0x34ec472401d803a) (w 0x76002801d0663 0x13942a780b9030d 0x1bb424880168173 0x24b468a85e3169a)) (q (w 0x246c00286250172 0x7443883050606 0x3c142a786cc802f 0xcf6002892d16fa) (w 0x35643d786d71395 0xcf418143539236 0x21c400b895706a6 0x7200bc01d0006))) (q (q (w 0xe2c0edc97103b6 0x4ca19ec017000a 0x184496839711ee 0x255c0ed80050006) (w 0x5e48d8017067a 0x2ca099c3291259 0xc0c00284e50a9e 0xc43883050266)) (q (w 0x24b200bc017003a 0x142ab80610162 0x9ba00bc1db002e 0x21c458282670692) (w 0x5c33a8973003a 0x62c1c34061800a 0x2ce2758cf51dae 0x4ce6f480d11fa1))))) (q (q (q (q (w 0x3c25180610b16 0x76c002801709d6 0x24b42ab80b080c3 0x1400b8061001e) (w 0x142aa8970800b 0xc00e867512e6 0xa14013837c8007 0x79a002c02f02be)) (q (w 0x232200bc1b30802 0x33842d184b1078e 0x280c3c587d7097a 0xe4c37686f10dea) (w 0x8403988fb0216 0x108433281b8803b 0x11ec5018a6d097a 0x741f486ed0dd6))) (q (q (w 0x7603988fb0216 0x3da010c2f51b99 0x1534006406183c6 0x1cfc15187a48163) (w 0xa07bcb8706ee 0x22fc0fe40038ce2 0x1ebc21041b383ea 0x76302801c8373)) (q (w 0x21b204dc09b0019 0x2664a880991f32 0x40a0edc1ff12c5 0x58420141039ebe) (w 0x7fe2b585731296 0x3d9a137c2b31c61 0x289a142c0f50536 0x293c37987df05c2)))) (q (q (q (w 0xa12151c7490e9e 0x3734375830f1332 0x42a46d18871135a 0x2394352896712e2) (w 0xc49e80f50536 0x26543e18986850b 0x38845c5873b0792 0x24f2181c96b060e)) (q (w 0x2052182c003131e 0x15cc4b9882d1b32 0x252c27f8805060a 0x2394001893d024a) (w 0x17c426d89e8860b 0xb3c0328cbf05c2 0x36444cf867d0536 0x1b5c41a823d061f))) (q (q (w 0x1ecc3ef87510dea 0x24042b985cb0f76 0xf0c182897112ce 0x246c001893d12c2) (w 0x12a41c6833e8653 0x186c7af83410a32 0x9245878e79021a 0x25cc33e88710626)) (q (w 0x3f9c145829b12e2 0xc49e89611236 0x114c5818992821b 0x41c37686eb149e) (w 0x106c2488a28867b 0xf0c7af833c867f 0x24f448d8fe70516 0x67419e43538006)))))) (q (q (q (q (q (w 0x15441a984a91452 0xf0c7f3828b021a 0x246c001893d12c2 0x2394194894b13c6) (w 0x24f44b083c3060a 0x4364b9891b0006 0x3d7c0ce82b31745 0xc1d5893c8653)) (q (w 0x3f8c2b5899086a7 0x32ac40a807f033a 0xa2c1a9887116be 0xc49e83c31fce) (w 0x25c4086882d1236 0x24f44b083c3060a 0x436001891b11ca 0x676716897d18ed))) (q (q (w 0xb3c58684b30545 0x16844638cbf0e1e 0x2074375873b0f96 0xa6c2f3888d0a4a) (w 0xd341a785730cfa 0x259c4808e8710ba 0x24f475289711236 0x1972151c10d0006)) (q (w 0x9247af861b0952 0x1c3a124c29b161e 0x267c12a8385197e 0xf1437686eb149e) (w 0xca419e9077020e 0x259c12488710aa2 0xa6c001891b127a 0x25c42f3828b0cfa)))) (q (q (q (w 0x926001893d1d4a 0x273c587823f10e1 0x95614d891b00e6 0x954339824912e5) (w 0xc49e8ea512e2 0x434151894b13c6 0xa2c581410d91ca 0x278c22f8f3b1326)) (q (w 0x2a4411d874f0e86 0x25ac47289671202 0x4344968003127a 0xc49e80f51236) (w 0x293c25b81ee821b 0xa1437686eb12e6 0x24f414d83ab135a 0x32fc4f441ef8006))) (q (q (w 0x1cec3a884db05c2 0x20dc417881d0dd6 0x21741a68eb903c2 0x2cbc4b986350cfa) (w 0x1fc19681cd0482 0xa6c4b3890106fe 0x16fc001893d01ea 0x28da0e6c97112ae)) (q (w 0x36fc4d38311089a 0x19f407a85c7020a 0x21741a6834f0ae6 0xd6c42e89728477) (w 0x57c4b881cd0682 0x255c0f788711b46 0x2584001893d006a 0x736472828b021a))))) (q (q (q (q (w 0xd40e680f912ad 0x3d408689e7125a 0x7364b08003127a 0x7be25184f1089d) (w 0x1cec57a89951b71 0xbd425d899300ae 0xa2c07a837f05fa 0x24b414d90a710e2)) (q (w 0x25c4001893d03de 0x37443a44241824a 0x2f2479d89730b7e 0x12b4120834106b6) (w 0x259c48081ef125a 0x4944b88003127a 0x293c71c88708483 0x2eac4e78749047e))) (q (q (w 0x278c09289710482 0x23944b081cd1296 0x24f407a829b021a 0xd0442e41cd8006) (w 0x323c1bf89730483 0x57c4b8823f0496 0x279c49680350516 0x3a944b883ab10e2)) (q (w 0x8fa124c003127a 0xeac4388249139e 0xc49e8ea512e2 0xbf42b480268493) (w 0x196c0ea8645102a 0x1de411f89cf0516 0x7bc49690a710e2 0x9244a589e30946)))) (q (q (q (w 0xa6c0e68ea512e2 0x4344728003127a 0x19142f48022821b 0x45c11086570c86) (w 0x2e3409e81431626 0x8f422441cd806a 0x1bac22689c103c2 0x19747278db683ab)) (q (w 0x3e3a11ec8050caa 0x246c086824981ea 0x24f2125c003127a 0x2fd415642559276) (w 0x157412a89731b32 0x42a12ac9712152 0x3cc47b9806b02b6 0x35ac216852d0832))) (q (q (w 0x1ae183867d0ae6 0xa1602e86791ebd 0x259c480815b07dd 0x21c4001891b127a) (w 0x19e20adc10d0496 0x2d7c0ad42a385be 0x24b434a806b12e6 0x92c43882550c1a)) (q (w 0x4344a589671202 0xc49e89610786 0x42744b8406b9236 0x434001893d1d4a) (w 0x92e07a8f3082b7 0xc0868307127a 0x1ac0ad8e8684ab 0x3f9c4b0406b9296))))))))) (q (q (q (q (q (q (q (q (w 0x246c49e89711d4a 0x24f20adc06b0006 0x246c03580031fce 0x15cc743406b92c2) (w 0xc4a5893d00d6 0x246a035c15b04aa 0x24f475289610492 0x21020adc10d0006)) (q (w 0x56c43888030996 0x1ac00190a90a9e 0x13620adc9710ad6 0x1bac5278995139a) (w 0x92443842558dda 0x25c47528961021a 0x92648d8003127a 0xb8615988031029))) (q (q (w 0x76419f827d1dae 0x1ac854854f0492 0x42a0ecc00312e2 0xc49e887104aa) (w 0x12941704249821a 0x1cc124854f067e 0x25841e1815b03b2 0x24f44b88ea52152)) (q (w 0x1ae03580031236 0x1ac183800307a9 0x2d7c06d406b821a 0x88c39540db8aa2) (w 0xd2c672836f1cfa 0x27043b78af70d22 0x1bb437586f3133e 0x3d5c27e415b8cfa)))) (q (q (q (w 0x76625481611c3e 0x19f457b853b0d21 0xac411480a28447 0x267c24989af1ea2) (w 0x42a2051c307149e 0x3be449e4145828a 0x8a6438810d0006 0x15740ff82ad12e5)) (q (w 0x15ac49e89712152 0x926296873c83ff 0x8a40ff830707a9 0x1ae086800300d6) (w 0x5160a290110565 0x7fe25382951945 0x1ac34f82f50495 0x25c4854855d127a))) (q (q (w 0x171a035c2290006 0x4340358229860e 0x1fa035c003127a 0x16017800504f2) (w 0x190475f82330ca9 0x2adc355402f8516 0xd6c613829080ff 0x14c443f8aec821b)) (q (w 0x3a3c3408aa48467 0x2cda125c731146e 0x312a12ac15506e6 0x153c85442798c6a) (w 0x26b407a89688523 0x3e740bb899c855b 0x239a0bbc0f5055a 0xab61d580f51f1e))))) (q (q (q (q (w 0x5f2003c007127d 0x25ac497866f0c62 0x123c00642b1800e 0xb5e16d82d685c3) (w 0x236410383251959 0xc49c8937121e 0x81e5c3806b0cde 0x253a17ed06d12c9)) (q (w 0x24ca182c93113ce 0x3e9c18143119926 0x388407a8b870e76 0x148429984ad0536) (w 0xd6c16b4303967a 0xc9611f886685af 0x13cc499829b02f6 0x23644a087bd03a6))) (q (q (w 0x1ac0018007180a 0xca62ba842c82f7 0x1c4908a1902f5 0x1ac518806b0006) (w 0x1ef4636820682f7 0x1ac001892111b2 0x2c2c49b420782f6 0x1ac003817b0cde)) (q (w 0x320bdc2070006 0x5ec51842079602 0x8240d9417b80d6 0x2063378081017e) (w 0xf9c27c828b0f7a 0x1ac46c81d301d2 0x2fe0bd84b90006 0xa545d18f710cb5)))) (q (q (q (w 0x20bc1f888470952 0x28c43385190dda 0xc4433e8235167a 0xc00384b9017e) (w 0x1ac518817b00d6 0x38844678cac8147 0x2fc18880a3121e 0x12e4001806b000e)) (q (w 0x2e9c07440a382f6 0x23c460288d91282 0x1ac33789371272 0x26a05fc0a30006) (w 0x211c5d1838d0b0a 0x2cf412888670a32 0xc1c33786a5046a 0x2cd400380bf0622))) (q (q (w 0x5ec25c80030146 0xc0358cad00d6 0x243c0e78c0a8137 0x2fc1b183110136) (w 0x1c0bd84b90146 0x171c04dc06b0006 0x2fe16d823e8147 0x5ee46b84f903a5)) (q (w 0xdec1a08f5b0135 0x28c17a828b05b6 0x15cc7d0423580d6 0x19bc11a88db11be) (w 0x41da11ac06b0136 0xa6c07a805d035e 0x19b45c781fd03ea 0x1ac04d828b05b6)))))) (q (q (q (q (q (w 0x2374300817684a3 0x28a0bbc3c31856 0x237c474817705ea 0x19bc04d825111ce) (w 0x3bb2051c06b046a 0x15cc4ca81e11196 0x3d44748c0102ef 0x3a446d88df0cda)) (q (w 0x1ac04d866f0146 0x27845c2800c8147 0x34547ca8c7d0946 0x38040f0c4f30a9e) (w 0x28c0fc8417046b 0x9047ee40a380d6 0xbd4189838306f6 0xb6c145809b0b8e))) (q (q (w 0x20d4187424180d6 0x1f7c375873b0ea2 0x39fc0bb87bb0f66 0x15cc1e1888301ea) (w 0x90446d88df11c2 0x2e1c04d867d0cde 0x8ec46e425180d6 0x236c46888d7006a)) (q (w 0x94407488d5003e 0x8ee051806b0136 0x19b41d580bf10e9 0x20fa05fc09b00d6) (w 0x1bcc71681070d42 0x23a44708b5f146a 0x1a24156885f01ea 0x26c035866f11be)))) (q (q (q (w 0xc1f3817b017e 0x2fe11d80a300d6 0x8ec05f80e911d9 0xeac43240bf80d6) (w 0x13cc120893105ae 0x5ee035809b03a6 0x3caa11dc5dd0b6d 0x154411d42418626)) (q (w 0x3d4120885f2042 0x2fc0bd88d709e6 0x28e035809b0146 0x12e40e9808109f1) (w 0xb6c07483e70006 0x23b2040c28b00d6 0x26c4b588db04c2 0x2fe03580a30102))) (q (q (w 0x128c6668f970b79 0x408481b88d509ee 0x217c035866f11be 0x26c4b5829b214e) (w 0x20605f80a30102 0x3d40408e9d2039 0x8434f40a38136 0x25d46e788750aba)) (q (w 0x19b404d80f50536 0x1aa010c06b0102 0x28c01089310cda 0x204114809a8043) (w 0x27842c140218042 0x2fe2a8816103a2 0x3e9c54883030081 0x388407a873b0e86))))) (q (q (q (q (w 0x25ac30684ad0536 0x2040108b870083 0x2232010c0a30136 0x84035866f12ba) (w 0x3f9c01040818136 0x2372040c0810136 0x279c07c88d7006a 0x3a446a88df01ea)) (q (w 0x26c035866f0102 0x28446f40818042 0x3f9c035866f128a 0x94a050c0210136) (w 0x21b42798e230bb2 0x117c58789271fba 0x251446f80f50536 0x284230807312ba))) (q (q (w 0x1ac337809b0102 0x306c00640a18042 0x13cc7118c310bb2 0x847f380a08147) (w 0x302c46d40a18136 0x28407488d5039e 0x206010806b0102 0x76c04c8e011571)) (q (w 0xf9c1b181cf128a 0x840408ae900e6 0x3f9c035866f0136 0x5f204cc09b0042) (w 0xc0ed891518da 0x26a050c06b0cde 0x73c04c80a11276 0x286010808106c6)))) (q (q (q (w 0x3e67008c6d1221 0x3e44228c0b1219 0x5d407cc96b0f52 0xd8c0e780990142) (w 0x1ac04d80210102 0x1ac79280038006 0x8404d8fe70103 0x3a400188ec8133)) (q (w 0x256a050c06b0132 0x5d6336891f006a 0x264001809b054e 0x206040802100d6) (w 0xc04d866d0609 0x24320bdc08100d6 0x2040bd8c0b0082 0x26407481cf0142))) (q (q (w 0x26c0358b870006 0x58405140038042 0x25484886548043 0x106104828f0c52) (w 0x129c7368d810031 0x2060b280a280d7 0x211204cd04f11ad 0x31ca04dc043082e)) (q (w 0xf2403f40a189ee 0x213a03fc5790c6e 0x245c4a3886f0142 0x1ae1de806a8143) (w 0x320bdc4c50cf5 0x407c1f241cf999a 0x2e1c0a841db8812 0x8a65a386f88413))))))) (q (q (q (q (q (q (w 0xc7c19780270055 0x105c497402b815e 0x8ee066893e815f 0x382120c29503e9) (w 0x8fc46f40e195b2 0x90442b423f90da 0x153c0c34241835e 0x12742bd418789ca)) (q (w 0x35cc45b873084a3 0x1932129cfb318c6 0x126c17042618ab2 0x243c4b5890c8537) (w 0x9ee13d8bf0854f 0x62156ca810819 0x58c14b82111916 0xb6e2cb83f885af))) (q (q (w 0x392216bc4a705ad 0x74400642e18a5a 0x154427883d9150a 0xc16145865a8607) (w 0x36a181c1610605 0x150405840db8b22 0x2c601a8ef31b2a 0x18cc00c43078b22)) (q (w 0xeb40c5859703c6 0x326c268854704c2 0x96432741e389ce 0xc462f98f9a861f) (w 0xc4e29985211721 0x1052070c55701c1 0x38dc0f1431f8156 0x2e34213800c83c7)))) (q (q (q (w 0x1345aa82bc865b 0x68414581f503fa 0xcbe473800305aa 0x9f40e180750cb1) (w 0x19c44b8433d8006 0xc0d08b6286a7 0x2e44a5435d86a6 0xc13f818e8173)) (q (w 0x7dc53f8871053e 0x25cc472890112ce 0xd4c33b89610cea 0xc1ae80351236) (w 0x2e633883530172 0xd4c13fc00313d9 0x238c4a540b98172 0x8f41918128853f))) (q (q (w 0xc01a86251856 0x2e401a859d09fe 0xd4e4b8829f12e2 0x15cc0778bc319a9) (w 0x3be039890112ce 0xd764b98fe72081 0x189450f887101de 0x2e449e80351236)) (q (w 0xa7c1a988e512e2 0x86c11e40ef92e2 0x49427f80350c4a 0x2e44b8803501de) (w 0x258c49d905081df 0x1c19787a90cde 0x247210dc0ef0172 0x1c337803508c2))))) (q (q (q (q (w 0x86e10d80b901de 0x8f6001854b02f5 0xa7e00181a11551 0xcbe10d823d01dd) (w 0xd4e48a893b1221 0xdae00183231855 0x25121b9c57310e5 0xd4c1b9837b9fce)) (q (w 0xd40bd85ab1fee 0xcbc00188e30cde 0x86c07780b9000e 0xcbe33682fc82f7) (w 0x5ec3378035047a 0x2e407780070436 0x7f40b7850e8173 0x166456281f50366))) (q (q (w 0xd40d086770516 0xa72077c00305aa 0x1614103416f8006 0x11b4196417b8b1e) (w 0x26642cd42078006 0x8f60018ac48437 0xb4416681b11f45 0xecc03d803a865b)) (q (w 0x104011833d0032 0x38c44f81ad02ba 0xaf201dc0030342 0x18dc1e9404181ba) (w 0x1a9401d843a867b 0x21c401a891b0cee 0x339485a90b28077 0x1dbc3eb834b14e2)))) (q (q (q (w 0x1bcc37a899f1382 0x2e1c01d86ed0dd6 0x19f4194834912ce 0x2e448d867712c2) (w 0x41a4107403b806a 0x1f5c1a58a7106d2 0x1bcc37a89c10ede 0x83e33e83290dd6)) (q (w 0x19f41a48aa50075 0x21201dc94b0172 0x9746528c7f153a 0x7f410983570016) (w 0xa2c0d981f5158a 0xd401d88e505aa 0xc33b81a10026 0x3d7c14a86588017))) (q (q (w 0x34ca01dc00300ba 0xf4c34b400b8016 0x2e1c05c85df0c36 0x18dc3b4899f0b3a) (w 0xd2478e83691a42 0xc340d089670cfa 0x21c405c80ef11ca 0x19dc4b0800b0d0a)) (q (w 0x24f46998003127a 0x186428c8a588017 0x1f5c1a39069146e 0x42437586f508a6) (w 0x21c40719081050a 0x135c27f8967170e 0x3d47608dbf0866 0x3be001894b1236)))))) (q (q (q (q (q (w 0x1f5c34b906908e5 0x1bb437a8a59133e 0x3bc298830d135a 0x170c33989610786) (w 0x36fc84e8973170e 0x2c07a80b91d82 0x9764a580351236 0x7d2020c0030081)) (q (w 0xa2c56281fd207e 0xc0d082d50082 0x97612e832991ca 0x39340918aeb0045) (w 0x37c47f190b7102a 0xd041a4897316e6 0x38c15f43738006 0xce417a830d10e2))) (q (q (w 0x177c30d800301ea 0x68405c801306e6 0x2e001825d0016 0xca2009c3c3027d) (w 0x10d4239400b8016 0x2e1c107810a827f 0x3504107c34900e6 0x252c48d89670172)) (q (w 0xc00580350d0a 0x5fc15f425d9a66 0x11b40718003031e 0x23946a0800310e2) (w 0x21c448d800b04ba 0x386c699418f806a 0x1cdc13b425d8a62 0x16a4129821d090a)))) (q (q (q (w 0x1f5c00b8bdd03ce 0x1bd453689c10e36 0x1cc5c386eb0de2 0x14c45988605036e) (w 0x2e412e8d33002f 0xd448d818f12ce 0x97649e8d410016 0x14e428285111611)) (q (w 0x2ecc3ba8d2f08c6 0x2e1c186834913be 0x27c13bc67d036e 0x246c302807312ce) (w 0x2c05c85c31a66 0x9744a5818f006a 0x27e49e8d41127a 0x21c02683e30bfd))) (q (q (w 0xa5c24a857c810f 0x15cc472819d10a6 0x3a1c0c7c0f5213a 0x2e4321823d010e) (w 0x246c0058fe712c2 0x13fc1129081001a 0xd404f84d70b3a 0x2a22043c00301c6)) (q (w 0x4247ed86eb0c6a 0x3842112c34901ea 0xaf426981110bb6 0x214c254800301c6) (w 0xd8c1a481f70b9a 0x19cc4b9855101ea 0x3f9c4b080871296 0xd448d800b013e))))) (q (q (q (q (w 0x1454321800c84bb 0xa5c2548ba30cb6 0x5b44fc8143013a 0x8f412e88e508da) (w 0x27c7f3896115d6 0x154401a891b0016 0x38c043894b20e2 0x19f411240878006)) (q (w 0x896298898a813b 0x240c011815500a5 0x205428b81210246 0x9c0bd823d216e) (w 0x7c2029c00315d6 0x47c167890307c6 0xdd40aa824f05e6 0x194c32d85190c36))) (q (q (w 0x14c24886430b72 0xa744f1823d01ea 0x9c112894b02f6 0x21c404e88e515d6) (w 0x27c7f38961010e 0x2c01a891b00e6 0x2664376899f0172 0x316a029c0030dd6)) (q (w 0x38b442984a9045e 0x8944a580f500a6 0x2744728aeb004e 0x3f9c4b0808710e2) (w 0xd448d8073013e 0x41c400180b90016 0x27c7f389611d0e 0x2e01a891b0016)))) (q (q (q (w 0x2e1c3988fc70659 0x2b14026801880a7 0x10414581fd03ea 0x7ca043c0030342) (w 0xc30c889f00c2 0x83c30889de80c3 0x2a04ec67d0c0a 0x2f4005409f8ce2)) (q (w 0x154430c40bd8006 0x9dc433809d1266 0x243c4a080730c0a 0x2e42e180350cda) (w 0x2c33789371272 0x47e04f80bd0006 0x41a469b8e331a8d 0x1dbc4cc87d318ce))) (q (q (w 0xd2469083690ece 0x24e433689410cfa 0x132417a800b0172 0x13a45c381a10a96) (w 0x2c08f84f31266 0x28c2091c003013e 0x13cc4998123013a 0x27c49b811f09d2)) (q (w 0x47e005866f0172 0x19c42a5808711b1 0xc92091c0030016 0x19ec2798933002e) (w 0x236410c890f0b56 0x48c04f8939126e 0x2c33780b9006a 0x1d9200bc003023e)))))))) (q (q (q (q (q (q (w 0xd2424583531f8a 0x9f417f409f81ea 0x47e001803f0642 0x99c14a8b590dc1) (w 0x47c43a8c350366 0x170c3368175129e 0x132433780b90d12 0x641b180bd09e6)) (q (w 0x152c56281a10082 0x19bc04f80030016 0x13cc17a829f002e 0x152c05e81a10992) (w 0xd4a04fc0030016 0xd4005866f017e 0x3f9c01089448247 0x27c42e866f0246))) (q (q (w 0xd2400b80b90016 0x313c54682d08247 0x5d607a8fe7036e 0x10cc231826d0a05) (w 0x1cc78e86ef1032 0x48c0ba8915189a 0x19bc00b868901ea 0xd2405c867d013e)) (q (w 0xd4a091c00b006a 0x48c279885d06f6 0x2c33780b9006a 0x48e1a4809f002e) (w 0x2c3378035065d 0x27e00b8123013e 0x217a091c9990b89 0x15cc08f8177176a)))) (q (q (q (w 0x2f447480190992 0x19b40208ac511be 0x2e40d0854b010e 0x5c07a809f0cde) (w 0x2132020c0030016 0x3c942b9819d0502 0x32ec7f388df0b56 0x2c33780350082)) (q (w 0xc00b80f5013e 0x2f427988da8083 0xc005854b010e 0x25142d58e00810f) (w 0x32ec0438fe711be 0xc005866f006a 0x2e04f80170082 0x2ec468b847f03a9))) (q (q (w 0x212a00bc5731b7e 0x198c3d640358a62 0xc3455283690ece 0x21e15584108083) (w 0x6204fc00315d5 0x4fa05cc3af038e 0x338c2d285a90ade 0x47e6348784817b)) (q (w 0x14a409fcb6312e1 0xc0d0800b125a 0x267c5a1801482f7 0x120c23340159406) (w 0x325c7cd8c830092 0x1d243e6882f15b6 0x31842ba80150ed2 0xd2417d830b18be))))) (q (q (q (q (w 0xc33e81a11766 0x2c599892c838f 0x756001817b0342 0x24b46998b3b1279) (w 0x5ee0ea817b0016 0x756001815d055d 0xc0d0817b027d 0x25c4312824482f7)) (q (w 0x2c49685190a52 0x2f4347420f8006 0x10ac3eb8829106e 0x2f633e8bb30616) (w 0x3294056812f0575 0x69c0e081ed0032 0x15fc2868b23034a 0x259c005892d09ae))) (q (q (w 0xc53a856b12e6 0xd1c2198a36815b 0x3cf42b689a914b2 0x259c5c3893d01ea) (w 0x14345558bcc825f 0x135c056857f05ea 0x259c5c38c75025e 0x7dc10785a508b6)) (q (w 0x2c4968c9706c6 0x5741af8ca2815b 0x15ac0568853032a 0x25cc64b85a508f2) (w 0x24b44b3820f017a 0x2e1c0bd85c30016 0x37047dc40ad8006 0x267c5ce840f193e)))) (q (q (q (w 0x1f346b687710dea 0x14f4061412f8fae 0x62061c15d0096 0x5741af80c313fa) (w 0x3af4429819503aa 0x2b423c856b1236 0x25cc0978c970b4a 0x2c49685c3017a)) (q (w 0xd8c0fb820f12ce 0x2b60018b8702f6 0x25c400183371855 0x28cc4b840ad815a) (w 0x2c49685190a52 0x1a3c7e086928187 0x30840d3c6ed133e 0x31d469b8d730ffe))) (q (q (w 0x24f444f82d710a6 0x19f44b385a50ae6 0x1ffc0d341ed8006 0x16948348d73023e) (w 0x7b448d84c10cfa 0x30c0bd89670b86 0x24b44b888e508da 0x25ca0d3c0030016)) (q (w 0x239423681a7021a 0x9944b041a78006 0x33f42398677167e 0x24f4115831714e2) (w 0x19f4668868f0d26 0x30c09389670b86 0x24b44b888e508da 0x267c3eb87510016)))))) (q (q (q (w 0x69c3e589c10f9a 0xc5c3817b015a 0xc236810c8187 0x2b447280c312e6) (w 0x6e05688e50036 0x24b40d081c7027d 0x2b600189670016 0x32408980690451)) (q (w 0x23f46ec8e0b05d2 0x32cc21b84311486 0x14ac2d285a90aea 0x1a61a48b1518c2) (w 0x1bd47978c6712bd 0x1f5c6b687710ea2 0x259c1f380ad00d2 0x2c496852b0692))) (q (w 0x2d1c1188e5080d3 0xbe456d8c830e4a 0x1dbc3a788350612 0x246c027815103be) (w 0x24b4295896700d2 0x1114691404f8016 0x2b6005892d00d3 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,106115221397544),(3,136903559970902),(4,8412688192242478899252),(5,1876181),(6,14631420108),(7,123709488275657),(8,1013430876867469472),(9,56630687899710),(10,126038966042269916991291477),(11,2576175535504770949286673487568918),(12,9798992004),(13,136354811060321),(14,2576128494085509582264480291110953),(15,7181238336),(16,136904298897565),(17,12483674284),(18,7896107239004271452201),(19,12953575596),(21,139101174431889),(23,631425590885602350720634388520),(24,56825601668094157741260933),(25,584376917368192740566452510884),(26,37782510954693659789074454),(27,1031440876323504277),(28,9335083947121696170036),(29,9150616494836908621833),(31,103915527053364),(32,4612122903329531805725),(33,16979255381),(34,31434469571378417703723016),(35,106115422724148),(36,7748194942241065057763209997778960),(39,74961849996903251226140701),(41,51509735009796680003861578041079963670),(42,1013428677374484637),(43,1117016417478754461),(44,262474421489161483201370275844),(45,64987179143083960426365063),(48,972895731307487364),(49,8449401510561984847912),(50,210015244501051),(51,5699671573178719524390652703424556),(52,140204376236061),(53,7969952817073873887303),(54,106115557081140),(58,79723788034088),(60,110510113611816),(61,79723788017704),(63,4686022490507453284431),(64,136904298897553),(65,9298230995219213844621),(67,65289927296000903751991428),(70,127001042673703),(71,7121298999746991915048),(76,7822284248206803656768),(77,9335016388171966111808),(78,38388006922706996517412905),(79,1876141),(80,75263749320341039847014416),(81,136904298897568),(82,1216014784571498502),(86,140204377415709),(87,1013426472713093184),(88,9408974508407926726857),(89,1139534415212912816),(92,8523427196880607658024),(94,2576175536713807494412186553950249),(95,123709555384477),(96,564563529583925776382690467982),(99,139100905914420),(101,4612140932571649646633),(102,16980295766),(103,172884213794315999365151217887529065201710),(104,9335065932723656401095),(105,468430991934406694),(106,1117016417142833309),(107,959351393092788276),(108,86321663205428),(109,140202833780893),(110,117107988783156),(111,86321663090740),(112,139103322169501),(113,117108525670452),(114,117107988668468),(115,8301741978034784763944),(116,16711688264),(119,41210611656506517672823581700979490844),(121,154484739457046),(123,1002851422210201731945732292612),(124,75263528306204721413808200),(125,1139521219596877969),(127,103366958029716177836752903),(128,1013428677172764817),(129,1261144248528535574),(134,140200686092445),(135,1270064574820999191),(136,959367887377899572),(141,8191345273908451582099),(143,58491711203694130967243792534236373058),(145,15237506058024617558038),(146,16980385985),(148,12483698728),(149,53332622778385),(150,10920940892388331929607),(151,106692315744441595796660265),(153,5132014198392055431251357934944457),(156,6936818032816577216652),(157,8301958157414907936913),(162,9335169517714042167497),(170,12953534641),(171,119860593524838),(173,46691709527481883953912084725322227772),(180,463926292795531337),(183,15101075640),(184,1117010912135127113),(185,1026874047126208553),(186,623982231846660459600011575337),(187,15237582618668124790806),(188,1144034165945630846),(190,1139537163924963430),(192,1148524020200898612),(194,1148557006153965620),(195,1139534415682789589),(197,981902929958609095),(198,107598382910851810972770309),(199,41210489947180619744824161300476780617),(200,10773132750418941878276),(201,10773348927599370633253),(202,1148515222295814196),(203,6004316231099598000573751083728900),(204,95118829191208),(205,1148557008100360244),(206,436900845800570897),(207,90718635196456),(208,125905154768936),(209,9298167936027263213632),(210,125905692565556),(212,140203706294465),(213,1026915284114505769),(214,842263300809064500),(217,8486331033006531444776),(220,130567899642501477490565126),(224,1148513574035103796),(225,96218475716648),(226,127005338427432),(227,38051727554879930558662902998393954344),(228,16912449632),(229,126455045472297),(230,343045836609956680006679389932994210013332),(231,8302016736649012650144),(232,15101288605),(233,136903694753832),(234,1148532264726044808),(235,76170739179778345470853159),(236,631424381738394797155126845585),(237,69521204585165703364550852),(238,1148557008569966644),(240,1139547610023633081),(241,1139528917520556180),(244,139102986289204),(245,1139536065151549513),(247,123709353959584),(248,1117023562759479335),(249,121510330744989),(250,828759099600830504),(251,136352328261673),(252,138555177050236),(253,828759099600601128),(254,828759099466383400),(255,9150490370406500933672),(256,110510717607976),(258,17614096561584327188257083269163991089),(259,64382900822320071438401681),(260,15827878430676097769501),(261,8301741978034516303912),(264,110513871790215),(266,1711436585126027349),(267,139102986395700),(268,14362329174),(269,124825428261887042562367526),(272,138554371768461),(273,517250301749823222766139517874676651491356),(278,8458074321168365905515481684746257),(280,50583239548950),(281,37782510954693659789369373),(282,139104932864213),(283,12483698833),(284,9371981943265782390969),(285,14362312790),(287,1035929076210597916),(288,76773578686007688514822160),(289,990898032773144724),(292,4612140935321234145297),(293,170158797699029966205144363589583417737245),(295,1711436585126035507),(296,15101280465),(297,1002837821979234539649605582877),(298,67102504265087619664421014),(299,59485508650031222213458178638443257922),(301,4685909894469454905366),(304,139103053717710),(305,63140865403074276630440289066939695132),(311,74961702841850857367634065),(316,1720506457818898494),(317,7674633752568625430568),(318,11879702568),(319,16980418753),(320,106115221299252),(322,9150566955240403566601),(323,7674624743720103247912),(324,125908041441320),(325,12953460776),(328,1139547060267884758),(329,2398355979150572199958),(330,11879456808),(332,8781663607213298098318),(333,119860794826897),(337,9150566931600166232104),(338,572010484829167689),(339,963886881912619080),(340,9335047911177784369204),(341,968384434159108228),(342,76171108312835801493323912),(344,9187442435589269323817),(345,136354543165644),(346,1148541614333436064),(347,140204375875623),(348,103366442385460),(349,103366442254388),(350,101166076821556),(351,103365100077108),(352,846777896022474804),(354,17114456236),(356,127007486189734),(362,106115287646248),(363,905329638510837905),(364,7674683292164526555269),(365,14967038156),(366,125907235143720),(367,1116972981668618280),(368,123315045764145496264917058),(369,13134568225872584286281),(371,172881056715544448626274825735525833883708),(373,572025877857574941),(374,126941712344346214680379418),(375,4686022494354267422768),(376,572017632325894231),(379,9408744807232529891380),(382,9371981927318366642217),(383,56221839806623085169639464),(385,1013427027636887700),(386,130855843930152),(387,1148556458545815753),(391,1144045712428351665),(392,115457101795687592563843111),(393,63473212974266446591059229029494702142),(397,106115557187636),(398,3726656680789190819848),(399,1139534415615107215),(400,103916399468596),(401,139100906020916),(403,106115557072948),(405,56631157776425),(408,1117016417076060224),(409,1031419432960950324),(410,16979959860),(411,139100905775156),(413,5152356030628971475908617729310921),(414,172884213834880819176954398069029784272925),(415,1117016417411653789),(418,4685936918815461417022),(421,14093884498193162969135),(424,767560909431251630550757457942),(426,1144053407936053374),(428,63144333702548070753345090521059696648),(430,1116961982659502121),(431,77077212075463598836686900),(432,1842008532686258180),(437,16980418747),(440,8302034751047588880529),(443,122416283436329225825599492),(453,139103590686877),(464,11953868503918762827785),(465,8707732500884695056524),(466,120960977658043),(468,122112945239820544485171238),(472,1788082988123226116),(474,954875284611965060),(475,34897343597550057887119129673395410492580658888748),(476,1878068120661958733),(477,1026937276964839556),(487,12027736546106405347334),(492,1013427027905683604),(493,8191327264457543008388),(495,68623971457932995598547970588594946110),(502,4612235513111626752041),(504,18791079953),(506,1013427027636887685),(507,886464203882927368394676707396),(515,871612556682229075378531115037),(517,1416267479735343670697610428981491993435193373),(522,139103322218702),(524,15053020595190753755202),(526,53332622893141),(528,102762605791365006472323078),(530,1013427027636887699),(531,64382863906313925882445969),(532,4021840609816753848364),(533,130870906009286562288074793),(537,68723839295510),(542,1062975419294580776),(544,126035128835749417312296977),(545,4686022491058282995759),(546,5839167517),(547,12913153249393488019533),(548,33551455035463848864268334),(552,42374254146951490229057084915230965917),(553,1860034479557951510),(554,13134550210374361554989),(560,9298194909239469219881),(562,1013431975707943069),(565,8117414157133615882292),(566,106115556941876),(567,1139541562978214089),(568,4665484110048257434146167671890056),(570,932349587209011350),(579,106397868775004646683508752),(581,4685909891719199424534),(587,103366442131508),(602,549493036447744019),(613,123709957972125),(623,391859901724696605),(624,1135037413527888044),(628,1121515618521759816),(630,1148541614803255489),(631,77077470622648143599534120),(643,1396172513494818838),(645,2555893126203498307718973206216712),(649,102769025321356900939997262),(658,15238051006223309529110),(677,136901613223976),(689,1000352270494192435406595129361),(690,1135030266232471708),(691,229254349119573),(702,8043717261627418091656),(703,311992929939422362203222278210),(710,65894131933361395673047185),(725,136902151184436),(727,423386197889564680),(729,123709488275649),(730,12102005420206628347945),(733,1878069770600489020),(736,108202698242201285714059305),(740,114852565098905084663398469),(742,292768063391186961),(746,13134550211474074664996),(752,8117414157133615767604),(764,1585320400987480081),(775,140202832945215),(777,4612235510913610252317),(778,210015244607553),(779,572017632325853249),(780,990910679572783156),(784,1639370194458083372),(785,180759194819677270514990202889),(791,1148554809278374045),(792,7822320263809011974185),(798,1648378493358686254),(799,1765480330611507246),(808,15302582372),(821,1927607717301207090),(828,981871040161447976),(833,314474552821451150514035630121),(834,1013428127953821748),(838,1139534415682797773),(862,107599010100150317097787465),(863,3449113),(864,15827612679809471152133),(865,1823994134176776196),(866,76471494534826902380118024),(872,1751958533056086060),(874,1769972931565568044),(876,423386199433068552),(879,3318029),(881,3350799),(882,3481873),(883,693278461854797997441634811922),(887,292766964349321224),(889,3514649),(890,3547417),(891,3186971),(895,3350811),(901,3252517),(909,3481897),(913,1878070867628875802),(914,1783483730447679532),(915,4612140935321771155529),(916,1819512527466643500),(917,1842030525603495980),(918,14499618272979467206722),(920,14942340130748496445506),(924,37782769240641937435402317),(926,37782658542159797596684305),(931,1878069770868924493),(936,3547447),(938,1878068121400131634),(940,564567156693426008649184288820),(941,414377899861278725),(944,1711436585125814331),(945,208915598762076),(952,3547457),(953,3252549),(954,572008834085126182),(955,3252551),(956,123709756670109),(960,3252585),(964,3449161),(965,3481929),(968,3318111),(970,14610298737421724516418),(975,262472305868950137102397882384),(979,562996686692261900),(986,3449175),(994,210560637779990),(1001,3514721),(1007,3514711),(1008,3449189),(1012,1585335794821480477),(1014,3449191),(1015,3481959),(1034,136354073264332),(1036,4686035996358532907030),(1037,1148541615004549255),(1039,3579091736498750930966),(1040,1121520017173192861),(1045,3137877),(1052,1531279404482338889),(1061,3579091739247999762454),(1066,139100100599860),(1070,572025878663061566),(1072,101166680801332),(1092,1031425479670800436),(1100,1585335794821365789),(1103,118208037281844),(1108,972894630990356532),(1116,63145470000283397004500115044417675293),(1117,4685968447862754254886),(1121,15089999660526313381934),(1126,3984960646211441106985),(1129,562996687229132808),(1142,136902083592256),(1143,32039670540121858879045636),(1145,436895898468384797),(1149,50583239688200),(1151,139103321694260),(1154,31434469665955660219686920),(1155,31435650392705809278074888),(1157,229254349103172),(1164,31133566511758590756855849),(1181,572013784035156033),(1205,8322211925),(1207,572025878461734977),(1211,9187487472685860585656),(1218,1720444885033271358),(1219,1540282755446382614),(1222,3416421),(1224,423386198426435592),(1227,125907840344228),(1228,3383607),(1231,3416445),(1232,4612172460519632535612),(1233,1589839396126687324),(1234,4612235516962065334364),(1235,4612235513113774637133),(1236,309517049934625056153391317009),(1238,2293847),(1242,3468379744109852803089),(1243,1589840493758890006),(1244,1544804497485185046),(1247,414379000178745385),(1248,3383679),(1249,3137917),(1250,1013428127551529110),(1263,38387896273771601955659817),(1265,136350247157824),(1268,51509735027119074660946957828498800644),(1269,9408695258289840373905),(1272,139102986444852),(1273,959370085729984564),(1274,4686022494356415168604),(1278,1031425480274780212),(1280,32038674262801896899411984),(1281,3416405),(1287,3449173),(1291,123709353992393),(1296,968391031362986036),(1297,292768063861080086),(1303,139654687866966),(1304,16711139414),(1307,262470492037476332793191841836),(1308,1121515616844546100),(1310,959370087072161844),(1315,93702081674230686703493142),(1318,972890232944377992),(1320,139102986543292),(1330,3514709),(1334,3383655),(1336,1720444883154198590),(1338,846777895552704564),(1339,14227914836),(1342,8449563658843489337396),(1344,1135037963283595461),(1354,37783433336941040001228877),(1356,995399430021554241),(1357,7969952819276588228756),(1359,1396185707835703334),(1363,2629929),(1372,139103590580424),(1373,34087410778120),(1375,3137847),(1376,1531279404348096585),(1380,1441220604597739537),(1381,4612235510914550038588),(1382,990910679572701236),(1385,77078171598924046625570973),(1386,14430142548),(1388,139102919516317),(1389,175930383802416),(1392,4686022487209388245054),(1393,391859901523542054),(1402,74961702850860256048349344),(1407,7637857366808617689224),(1410,1139536614907257008),(1411,1135037963283595468),(1412,4612235516959917588540),(1414,3468379744108309430294),(1417,136354073288905),(1419,139101174472756),(1421,18791718920),(1422,12544240884268099321929),(1425,8449347444825528172629),(1429,4612235516961259929629),(1437,6174728277),(1443,218257487486980),(1444,1612349146651205673),(1445,38387896273771601955635238),(1448,7896071240446439505981),(1449,126035128867289459990233148),(1451,1139527816867717172),(1454,122060556427421),(1455,140202431127709),(1456,936844940499099784),(1460,1531279404817883141),(1462,567611759361745005446402918074190282473516),(1463,68916889244805179399897220),(1464,1860056471401144342),(1465,1148554259522642124),(1472,2793753),(1473,3375126),(1475,67),(1476,27649032200),(1478,8080633274370245238932),(1479,139649050722388),(1480,63473212974266446591045718230008610878),(1482,454911396825079849),(1484,414377900465373192),(1485,1441220604597878813),(1486,18790817799),(1488,50583374045206),(1489,1013431976714281105),(1492,14943123747737004294150),(1495,1148541614735728785),(1496,153936527171606),(1497,572025878327337020),(1501,8117526762517664342163),(1506,3579082725450198794288),(1509,14094753694022032171055),(1516,11806479192864413949969),(1517,1535796200598241372),(1518,1333122119449780260),(1522,10920940906132697063462),(1523,124825649627337670324174870),(1524,1585335794821480533),(1525,12986944728738600443921),(1526,14362132566),(1529,1531292598487629853),(1531,38387896273771052065603625),(1532,797172872333541398),(1533,436899197472710678),(1537,4686035998008270299198),(1539,314470321470415540720478142508),(1541,136904298799288),(1543,4686035998006323953693),(1544,64685353340895792359702593),(1548,140202833838225),(1550,1013428677844271264),(1557,16980418748),(1559,9150557956290641444996),(1561,7674714826158011121799),(1567,13208332683068834390054),(1568,8781650092566125265041),(1571,15369609417),(1573,1720444885033402430),(1574,9298194926832661831741),(1581,106115624304785),(1583,4686035998008270356542),(1584,572010485097603134),(1585,1585336894333083677),(1586,170430141284371),(1587,20804255763),(1589,38387232159456451411697686),(1591,4685909895569302265918),(1594,1585335794821341201),(1599,136354408882380),(1601,1720545490481061935),(1602,12101519022650443767849),(1604,1585320400853245969),(1605,62871559003799854209179781),(1606,138552828133500),(1608,238048629997628),(1610,3137817),(1611,1585335794821406800),(1614,8412688192242478907524),(1616,1711436584052023325),(1617,74961075566961964667256977),(1618,136353871487108),(1619,1720444884831576111),(1620,841831266974935055394060419076),(1622,136903559987286),(1625,262470492148165809933201719312),(1626,1639378441399271473),(1627,11252991316006586122306),(1628,170427591024662),(1629,136902620020800),(1632,15385147564608570695757),(1633,15237560097920201842711),(1634,140200686092433),(1638,1013428677307343008),(1639,572017632392921147),(1640,572010485164728405),(1641,13134568226422474448964),(1645,53332488618006),(1647,881516070503235683983752314957),(1650,1441221708136063035),(1659,564564738657323847749649629316),(1662,14093884496543492988990),(1665,210015244632123),(1666,76170591758970140203647124),(1668,37887298265750795507885342006801834129),(1669,932341890627543180),(1674,16980418780),(1679,614066924542534172011506728968),(1680,4686022485558174400572),(1681,17114792022),(1682,2251609936497299083896645445173292),(1683,153948272525353),(1685,238060912050217),(1687,31434469665959508711882760),(1689,16644759678),(1690,16644030550),(1691,119688342092277903713206338),(1693,123709488177345),(1696,16644759654),(1701,37782510954696409709248534),(1708,1531279404817883209),(1710,1139534415615606868),(1711,12101532542244949114885),(1714,4685909895568832315421),(1717,4686035998008136097852),(1718,194069977014277),(1720,197366498344998),(1721,122408425186410819356295234),(1725,4612122903329531731990),(1727,3800484190580992712726),(1729,972891882211819653),(1731,572010484829003824),(1734,436900847076155474),(1735,31133418946813199999688726),(1740,16980287693),(1742,936844940499099788),(1747,272378244514564324466885181462),(1754,129757473218736),(1759,563003285842878486),(1762,21104029996757999467943174895263260718),(1763,186923352809557),(1764,188022327492678),(1772,436895897662758934),(1773,4686035991409254170653),(1774,3547223),(1776,1531277205324726301),(1780,1013431976714756297),(1784,140202833731774),(1796,1400686560898859058),(1797,38386973823958132034338845),(1799,136897653973033),(1801,1720444885033271361),(1806,8302034753246813757597),(1812,14905446628856040898589),(1814,153936527015953),(1818,14314894102872073764880),(1819,1139528917520589001),(1821,123709488177287),(1822,68010268680581851062206621),(1829,8154397742015547228296),(1832,1396185707835703318),(1837,7563957791726800871560),(1838,1441187619047596049),(1842,9371981930071911170222),(1853,72241804197143180798927044),(1855,1540300898059345990),(1856,1139534415078695060),(1857,314468809833471633322033012780),(1858,4686036004055785652309),(1859,16644890750),(1864,8781650092015966797969),(1865,4686036005155297280085),(1867,227055460081726),(1868,15503720512),(1875,31133566520765789206003734),(1880,18790817809),(1887,9408974511706863960236),(1891,4612172457769041264669),(1892,1540300897656692758),(1902,1117003217700716560),(1903,9150490364358582894632),(1905,123314344747336099095494722),(1913,1013431976714739913),(1915,1013427027637182621),(1917,12618036865013211799574),(1918,136903425769556),(1919,170430141087763),(1925,2576128491667288936085707345477676),(1927,193520556818509),(1928,1441187617906696221),(1929,17114595424),(1932,9298059812248247607377),(1934,572024230267854908),(1937,17047543934),(1938,16711139430),(1942,262469585527588075255755751428),(1948,262470492295739760873408970758),(1950,153937466695697),(1951,2535563671855448907461402672087084),(1967,136352864796681),(1969,89464348029149190027550728),(1974,14020088513050138288205),(1979,1585320400853246025),(1982,13208422760010325221414),(1984,13208337187768711503919),(1985,484582695638971730457588180224453869322289),(1990,1062963875161702575),(1992,14020088513049668362285),(1993,12544240884268099321933),(1997,1720444884832075841),(2007,562997787881611286),(2008,13208332683068834390057),(2010,468430991934406697),(2017,2576135922632181341784726577864765),(2021,557138912105502405674942070848),(2022,9335174022963675177160),(2023,123709958094993),(2027,15385039471619370270793),(2033,17114579119),(2035,56630687899689),(2043,1139547607807819828),(2045,153933104422919),(2049,15237483539476121313302),(2057,572010484829167681),(2059,126034354081518715711144013),(2064,1013415480079679516),(2077,2576128491667288936085706875715628),(2080,17114792038),(2081,93997893635188841955999766),(2083,68725987008597),(2085,136904231075936),(2086,136902620463176),(2087,69825498636373),(2089,136904499511396),(2098,1445724207111176252),(2100,1585335794821341257),(2101,972891882211819529),(2108,8302034753246813757468),(2109,8781663611061588770958),(2112,986407079945412756),(2116,3837138962656239206417),(2119,1139536064413335652),(2121,2924897),(2126,572025878663061569),(2132,139104865665236),(2136,1013431972486324317),(2138,114859759342613973703311405),(2139,1117016417478811854),(2140,8191210155471317213326),(2142,224868918960194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c496896b1a45 0x13c05689728187 0x2b60d08b22809f 0x9fc4b8800b125a) (w 0xc542dd40c98006 0x19e29586ed00ce 0x18a400683a50045 0x2bfc5b0865d0c4e)) (q (w 0x214c14b8163094e 0x15940858eb100ba 0x21c402788e504fe 0x2c2ce801b170e) (w 0x25c433e80c900ce 0x239429585c304fe 0x413c49e8b87009e 0x2c496801b10e2))) (q (q (w 0x349c00180ac8193 0x9fc4b8867d00ce 0x239429585c30192 0x21c4005892d009e) (w 0x21c2027cb870036 0x13c4b9801b00d2 0x3ca00dc00b125a 0xd52027c1050462)) (q (w 0x19c40ee80071276 0x2c53b88d7125e 0x19e00183e701d2 0x1a64b58671000d) (w 0x24ba033c01b00ce 0xae2056c00b1572 0x2b2064c0030642 0x19e00d806700d2)))) (q (q (q (w 0x19b43388c111261 0x2b600588d70016 0x14a48098939038d 0x3cc59d894081e7) (w 0x2b4294866d0ce2 0x1852079c3e701d2 0x14a405e87631386 0x2f48238a30817b)) (q (w 0xf9c07480ad01e6 0x334446c40f38b86 0x14a4336867111d2 0x2074131824e8227) (w 0x21740bb8b0d069e 0xc07a867d0ae6 0x2b40798112827f 0x6c5c383e701d2))) (q (q (w 0x152c53e40ad80ce 0xc00580f38342 0x44c04e8e0e8227 0x2760058a77121a) (w 0x247c8238675121d 0x170c04e8113017a 0x42c5c08dc682a3 0x2fa47bb847b0afe)) (q (w 0xbf44b6812f192e 0x1cc2e180bd0a52 0x27408981510cda 0x19c44bb409d8cde) (w 0x6a05ec0030b56 0x3ce001800b01e6 0x16740d188e10039 0x7600588d70d12))))) (q (q (q (q (w 0x236400e867511d1 0x32ec46f80f31fce 0x19c3378b87013a 0x167400d80ad017a) (w 0x3ddc08f401b8016 0x1dac3b786bf0fa6 0x19e4b58006803b 0x1de03b807d0031)) (q (w 0xaf203ec0030571 0xc15d409d8006 0x3ce00185aa815b 0xc9a08fc0030635) (w 0xc15f412f8006 0x5ee00182c082a3 0x372071c00301c5 0xc07240dd8006))) (q (q (w 0x69e001831881cb 0xc8a0c8c0030321 0xc0c941c78006 0x69600181a48327) (w 0xcda0eec003162d 0xc01f41df8006 0x1b6001806c807f 0x21820f6c00310a9)) (q (w 0xc063420f8006 0x8960018888818f 0xcd2114c003113d 0xc3ac422b8006) (w 0x260018008845f 0x5ca118c0031151 0xc08841738006 0x60600181808223)))) (q (q (q (w 0x61211ec003092d 0xc47f41858006 0x93e00189fc848b 0x288206bc00301ad) (w 0xc51c425d8006 0x656001819484c7 0x65a132c0031fed 0xc0cd41978006)) (q (w 0x70600181c08337 0x27c213bc00314e9 0xc10b427f8006 0x7a600181e8842f) (w 0x2b3214ec0030d09 0xc51e429f8006 0xae60018b56855f 0x186215dc00313e5))) (q (q (w 0xc06c42bd8006 0x11e001804681b3 0x11b2140c0030501 0xc1af42bf8006) (w 0x37e00180de8583 0xaa20d6c0030359 0xc2a542a98006 0x68600181a085d3)) (q (w 0x67a16ac00305a9 0xc235419f8006 0x666001819885e7 0x23a18bc00309dd) (w 0xc17b408f8006 0xbfe00182fe85ef 0x10f216ec00305b9 0xc01c43198006)))))) (q (q (q (q (q (w 0xc6e00183328073 0x86a001c0030bc1 0x3cc0b7421b836e 0x1d441d483668643) (w 0x230c5c888370ee2 0x18e431b87310832 0x14cc2908349036e 0x6c338894a8647)) (q (w 0x1740d78aba864b 0x4a41a481fd03ea 0xba433680c9129e 0xb42193c0f50342) (w 0x3d41a48329a086 0x21a4193904b036e 0x251c5c385c3088a 0x6c491866f128a))) (q (q (w 0xf9c05e43278016 0x24cc19388db01d2 0x6c005894b064a 0x35742488038817b) (w 0xe6005892f1a2a 0x30ac20a84910551 0x2f433889711a2a 0x36476f8086864b)) (q (w 0x9e432b408781be 0x2c243b3861b1382 0x54409482f506d2 0x128c2758087035a) (w 0x21e338867d0342 0x20bc13cc99f2169 0x158c1b38b9104ea 0x1cc420c87351186)))) (q (q (q (w 0xd2431c86370e5a 0x1bdc3fd43278cfa 0x1c8c196c621021e 0xcbe4cf82fb0ec2) (w 0xe6404881930d81 0x27a436f83f10e16 0xb1c19787290e4a 0x41c0de834918ce)) (q (w 0x259c2e181af0076 0x24648d800b125a 0x19a42fe83eb097d 0x24454f8b4b0cce) (w 0x280c4cf87ed216a 0x20c441a87510dea 0xc9c6258837105e 0x6c5c385330a42))) (q (q (w 0x24b409389670cfa 0xd24043891b0016 0x2f433884d7064a 0x5633e80148123) (w 0x122440e8cc31c59 0x23bc30d87a3042a 0xe4c79c831906c2 0xfec1fe83910732)) (q (w 0x17b42f985f10076 0x6c5c381af037e 0x246c005892d12ce 0x10a43c884468077) (w 0x64e85a868f0e52 0x64c4118a0f0841 0xb4454f80f10542 0xd2c62586370076))))) (q (q (q (q (w 0x19f400d85c31c26 0x1e1c376891b12ce 0x24b400a874918ce 0xc94338800b09ae) (w 0x5441783490342 0x24b41a480870122 0x19c400581a1064a 0xc4c00a403b817a)) (q (w 0xec3b387691382 0x24b41a4801b170e 0x68419289670016 0x21c200ac67109ae) (w 0x24b400a803b85d6 0x5619286710016 0x1d84166832d05d9 0x34ca043c2a105f6))) (q (q (w 0x19c46a08671002a 0x7b412c8022802b 0x2461b5846f160a 0x17dc2918535180d) (w 0x199c150842104da 0x3c454f83c103ce 0x2664536821b0e36 0x1bac3788abb1406)) (q (w 0x349c03986050dda 0xe2c43880911236 0x6dc496896712e2 0xd243388b870016) (w 0x64e06f80188123 0x24633880911a81 0x19c404880c312e5 0x8a412780188123)))) (q (q (q (w 0xd8c33881f71c76 0x3c421581b88187 0xd246978abb04da 0x277c31b832300e6) (w 0x30c48d81b98c0a 0x135c00d8b87036e 0x24b401d89670cfa 0x19c400a80910016)) (q (w 0x9e42154015817a 0x2e4441b882f0ee2 0x1484299867d0692 0x19c400a8d408123) (w 0x15140c58d82802b 0x38ec0088e3d0032 0x8a42c584a309d6 0x54699401182c2))) (q (q (w 0x10c01c40158ce2 0xe60058c8d019a 0x3712021c2e91815 0x19f4376815b0772) (w 0x3d40de81050af2 0x3d419440c392de 0xd242e180c3020b 0x30e005892d12ce)) (q (w 0x2c164805715e9 0x3640d6415b8086 0x6840e280b90046 0x30c4b0809f02b6) (w 0xec4b7856b02c2 0x2c021892d127a 0x3c2a05cc039170e 0x1d441dc90b5010e))))))) (q (q (q (q (q (q (w 0x1ed40de8767103a 0x2b8c22987bb0f66 0x19f41a483c31df6 0x15dc22284ad01ea) (w 0x714031408792de 0xed40948023005a 0xb7401b8627035a 0x21c4b0809f0bbe)) (q (w 0x259c49e891b0076 0x68405c8113125a 0xe45c3800b0b86 0x196a016c0bd002a) (w 0x312c01bc63517f2 0x3d41688751106e 0xd2453b8921036e 0x6dc08240638946))) (q (q (w 0xb240e881568173 0x30c0d783288187 0x3d405c8961188e 0x170c4b3893d0076) (w 0xb40318349170e 0x2f400a80390016 0x5840e881ce8187 0x55e2b58820820b)) (q (w 0x219a082c4f70209 0xd8c0828b511bb6 0x159c28c80a0820b 0xb442e687490172) (w 0x6dc08280f5088a 0x21b2050c3e70692 0x24dc222896f02ae 0x30c3378c470142)))) (q (q (q (w 0x2e1c00585c300c6 0x2f400a80390036 0x190c6204063805a 0x12a41b8826f00ae) (w 0xef44b088530ad6 0x3d47f385cd12de 0x13f448d803b0d06 0xd244968967127a)) (q (w 0x30e31889208143 0x2e1c49c81b9121d 0x30c0db867d0036 0x245c05c41058016) (w 0x170c06181051fce 0x4161a48b870016 0x15ac5d18519137d 0x17344b7886d109a))) (q (q (w 0x29dc48a80f509be 0x2843378105126e 0x2c1a4802d00c6 0xb605e80150072) (w 0x21c401ccfe30381 0x25cc5b984450512 0x10c4cb892d127a 0x18e0d0800b0946)) (q (w 0x214c14a8baf062d 0x3bec3dd86f51c5a 0x19cc222896110e2 0x246c4b980f5095a) (w 0x18c089892d127a 0x15c56940638016 0xca4082c3411be2 0x3d415b844510e2))))) (q (q (q (q (w 0x24b44b3893d12e6 0x55e031800b0b86 0x5843bc8ccd02f1 0x19b4623844510ea) (w 0x55c27b8a311dfa 0x246a0abc00b0946 0xe20adc93d06ba 0x218c04fc591013e)) (q (w 0x2c0618fe7088a 0x137c04f886c82f3 0xbf40bc8a77122a 0x55c0ad866f1462) (w 0x2c00a802d00c6 0x7d200ac0bd170e 0xa2c18281b304be 0xb540b7402d85aa))) (q (q (w 0x214014822480c7 0xb402684a30952 0xa2c2f381f503fa 0x6844728d4105aa) (w 0xa605e8671002a 0x18a41d181350635 0x2054013833f034a 0x3ac12a81d106fe)) (q (w 0xafc0b7867105a2 0xca016c58b0996 0x99c1bf80270c52 0x2c5ee81e702fe) (w 0x246c30281b700e6 0x952019c2bf0ce2 0xb41a0837f1636 0x1c5438e89990de6)))) (q (q (q (w 0x246c03982bf0066 0x162c0db86711a76 0x34ac3d7402d82de 0x6dc165866917e6) (w 0xddc38681968067 0x1bcc2618b9d0732 0x1d343a78a030e36 0x65a026c0730e92)) (q (w 0x87436887090eb6 0x6dc0398bdd03ce 0x170421040858c0a 0x1bcc5f98b9d0cca) (w 0x1c5438e8a0314da 0xd341a780850e2e 0x21c429b804d0066 0x6dc30289e3005a))) (q (q (w 0x259c00d8b870b86 0x34ec48d812512e2 0x24b4014801511ca 0xa605e86710016) (w 0x34cc01486711a81 0x10c08940298ce2 0x40843bc8fca805b 0x14dc027403390be)) (q (w 0x128c27b8c470066 0xb40db8fe71976 0x239446c806701ea 0x552016c00b11ae) (w 0xce15f837f008e 0xcc023cfaf10e1 0x3d44f1816f0472 0xf9c074893d125a)))))) (q (q (q (q (q (w 0x2c0928c8d0d4a 0x24f47f3891a8067 0x18c0198321009b 0xa400d85e7005a) (w 0x237a016c0bd002a 0x14645d040339d32 0x278c15985b9009f 0x3a449e80f5188e)) (q (w 0x29dc01983e70946 0x5b406a40858016 0x13f448d84df10e2 0xc840058a77127a) (w 0xb4019808500c6 0x2f400a80290036 0xb647688e48037 0x25cc251804f09d9))) (q (q (w 0x3f9c074892d1236 0x3d405e802d00c6 0xa400a801b0432 0x3a1c4b0400b8016) (w 0x56a027c3e701d2 0xcc02780631e4a 0x54014801b0016 0x1ec105400b817a)) (q (w 0x5843bc81ce802b 0x1bfc0878e508037 0x106415082fb0e46 0x35c47be4029946e) (w 0x42a2027cb4b0cc6 0x2ba03dcc8d00ce 0xbcc00c40859176 0x6e02a801a813f)))) (q (q (q (w 0x1e943e585130b51 0x37c0a840558dd6 0x97427383da815f 0x54c08c8678817b) (w 0x57407e80a700ea 0x974273806080eb 0x37416d80bc80c3 0x25c2053c1e31c6e)) (q (w 0x1840538871181e 0x1c41ca890680c3 0x2b8413a8d73090a 0x1b4439482e10e66) (w 0x19f41a284430e56 0xda4672821f1a82 0x18448d896715b6 0x29e005834912ae))) (q (q (w 0x29c467e90690dcd 0x270435f87d318ce 0x1d9c3b5876f1332 0x18448d8967014e) (w 0x255c0b8867d0692 0x2c1a480611236 0xa141c88d1e814f 0x157456c82b9045e)) (q (w 0x35600589711236 0x2ea40848001168d 0x320c71486230e4a 0x87c3a886f518ce) (w 0xd241b482f915b6 0x320c104874e8003 0x43eb82531c52 0x61a4836915b6))))) (q (q (q (q (w 0x21c400082091069 0x18448d896701aa 0xd241b482f5014e 0x246c0b889568003) (w 0x4005834900c2 0x25c40ef80d48003 0x1dbc104887102e2 0x18448d80a70002)) (q (w 0x2e1c4b389570692 0x24f4496800b02e6 0x6aa000c94b11ca 0x39400c4061847a) (w 0x67c04e40a781ba 0x17c05240d581ca 0x32202fc0bb016e 0x3f5a030c00b00c2))) (q (q (w 0x2b842d287cd0cc2 0x2c1558cf6814b 0x8a40a18003016f 0x16c0e18e648177) (w 0xeec08b81470252 0x6405b840d0282 0x2c11482010556 0x2ec0a8819f0cee)) (q (w 0x16e58982290402 0xaac2068a510775 0x2c10081df01be 0x2dc0ef805a816f) (w 0x2de1148ad91626 0x169c1b680b50211 0x2dc44db87670dd6 0x67c05740b58692)))) (q (q (q (w 0x77c05b8ca5015f 0x1a9428c852912e2 0x31ba05dc91b0972 0x2d7402d40c98692) (w 0x1ca46b680f680b7 0x16fc2218c970e4a 0x19dc206896108f2 0x259c25c841f0776)) (q (w 0x2ecc17d830b0cfa 0x3f6005803d12ae 0x3f45898e4b0ac1 0x1a94155801900b6) (w 0xbd411482010972 0x16e4a589711766 0xbd402d819f02a1 0xab202dc9711766))) (q (q (w 0x3f47cd8b130c6a 0x15415580191382 0x19f4114896701be 0x2db206fc00b12e2) (w 0x325c5e287cd04d6 0xbbc1268a2281fb 0x3f42418205146e 0xbec06f805b01d6)) (q (w 0x25c433e8bb30616 0x15ac100834918c2 0x7fc42980c90aea 0x255c05d891b0452) (w 0x2c4a58b8712ce 0x10342af83ba80b7 0x80465282ab016e 0x2c56c8b130452)))))))) (q (q (q (q (q (q (q (w 0x16c057c1df015e 0x16e48d86a50972 0x1e041778c070c15 0x3f42418d37040a) (w 0x19f45d9830b05f6 0x3242ba834918c2 0x2dc0578970816f 0x2ec11481ff10a6)) (q (w 0x259c5c384b900b6 0x246c352894b12ae 0xa8c429405b8016 0x2be1148ad90256) (w 0x80c68182e30c79 0x1bac0d3898d1382 0x42f465a821f0dda 0x1ffc403836d06d2))) (q (q (w 0x35cc00e8ee30ebe 0x149c4b880af0aea 0xd244ab89670a52 0x329a057c00b024e) (w 0x106451b90bd192a 0x87c33e872719ca 0xd2400e836906da 0x2b6414288fa803b)) (q (w 0x2942ba801d12e2 0x31844b38b87015e 0x255c1cb83e70692 0x16e4a5805b0016) (w 0x28dc3618d6d1911 0x29629582f91c52 0xd246b282e71c15 0x3c41ce8dd8815f)))) (q (q (q (w 0xc2417c80a5146e 0x1afc3e98406814b 0x1da43b5876f1406 0x1b440528e348177) (w 0xc2405d836d1906 0x270463380af05f2 0x35942ba80551332 0x318402d88710a56)) (q (w 0x255c4a5834902e6 0x2c5c3800112ce 0x23a000c93d11ca 0x5ea02ac1dd0516) (w 0x484682405b833e 0x64072805a814b 0xafc07180ac80b7 0x16e157805a815f))) (q (q (w 0x280c4cf85c90985 0xc5404587a68177 0x9c0cc807c8117 0x9e0ee82d500aa) (w 0x31fa064c0d90325 0x3b7c05e82ab149a 0x29406b40bd84ba 0x29665280bd01ba)) (q (w 0x292002c2d50009 0x40a052c25d09ce 0x1ca40b18ba901da 0xd3c30f86f506f2) (w 0x1944d287d70682 0x259c48087e9130a 0x246c29889570cfa 0x424c83440658016))))) (q (q (q (q (w 0xc0439540bd8d7a 0x82441340df862a 0x2f420c80df0d26 0x19dc4b085bf0886) (w 0x2404032856f0aea 0x14c44ab867d12ce 0xf6005803d1236 0x19630e89a320d1)) (q (w 0x1fa43e589c10079 0x214c16f8c32807b 0x258206fc479090a 0xf42b78677076e) (w 0x246c03289671202 0x2c4ab867d0a62 0xc0453689c102e2 0x226430987cb062a))) (q (q (w 0x19f4157805b01be 0x2c48d82d512ae 0xb646528158807b 0x15ac42981630152) (w 0x2b2c1ab8479090a 0xbd4036811f0c26 0x19f4052891b007a 0x1443885310516)) (q (w 0x214a01ec9711296 0x129c07b8b471ff6 0x195c394872516d2 0xd341a786f51406) (w 0x186c30f86350cca 0x363462f87d70f9a 0x24043f48e851d26 0x14c44ab867d12ce)))) (q (q (q (w 0x199459540658016 0x3502052c61d0e72 0x3a0c51b8c4b0c72 0x3964b3890101bf) (w 0x1f8430d81910ba5 0x208c32b85bf0112 0x328431a84490f4e 0x39462582030602)) (q (w 0x32cc385808b1d06 0x240423c80a51a6e 0x14c44ab867d12ce 0x1942ba856f07ce) (w 0x2c1458871125a 0xc5418080e4814b 0x2944798613073a 0x15d42b789570cfa))) (q (q (w 0xa2c438892d00ca 0x6ec16940a58016 0x2d1c3348a371d06 0x32a46508d37062a) (w 0x1d1c2dd8b6917e6 0x20bc3a88a03133e 0x15d42b78531106e 0x18745ed8de081d7)) (q (w 0x2d1a076c531073a 0x17b43d382d30112 0x39462582a10602 0x1f34243808b1d06) (w 0x29405d860b0e92 0x1e0407583e70a62 0x3b439687a11a6e 0x15d42b789570cfa)))))) (q (q (q (q (q (w 0xa2c438892d00ca 0x196005890112ce 0x3284347861f01bd 0x27043e6882718c6) (w 0x1e945018a6508f6 0x246c1cb8d5911e6 0xf449680ed00ca 0x240400288710a62)) (q (w 0x25c44ab867d12ce 0x252c0b9800b1296 0x160058001127a 0x5cc00280270001) (w 0x300a000c00b1296 0x237449289590692 0x266401440058016 0x2c243b387690c3e))) (q (q (w 0x110c20c88c306d2 0x1f3464b403d817a 0x110c51b8cc1152a 0x2032c5bf0cfa) (w 0xbd405640898ce2 0x1c33e82e91a42 0x2a6415e408b8692 0xf2052c0e3015a)) (q (w 0x15d405284e90c02 0xba4071808b0ade 0x19f449c88f1024e 0x24d45f685bf000e) (w 0x342201ec00b0692 0xa5425384711cb6 0x80405b884702ba 0x7413b8065121e)))) (q (q (q (w 0x15d417a82fb0616 0x14a46308c5f1766 0x19bc1a4803d1242 0x1c49c88f105d2) (w 0x2c0008bed126a 0x2eca00ec08911b2 0x1c4338b510a62 0x400e808911b2)) (q (w 0x3e441fb8028803b 0x1d444cf87890fda 0x2e4441b882f1062 0xe5c2df85210a66) (w 0x19f430084430692 0x2b6c1f88048807b 0x242c3b486ed105e 0x19f45d982fb0616))) (q (q (w 0x24ca01ec03d072e 0x7600e80010ce2 0xe6c37a83b10e49 0x241c3eb83150602) (w 0x121403885a90c26 0x219c2988281108e 0x74c27c80af0886 0xba407483e70c02)) (q (w 0x24e45f688f1003a 0x400389330cfa 0x60058089126a 0x64049813905b1) (w 0x2003c15d0192 0x1bc482400182e6 0x1874205401d9092 0x2c245d9804f0eea))))) (q (q (q (q (w 0xd24301867d061a 0x44994049836e 0x255a000c00b0112 0xf5c00c404f8016) (w 0x3b2422e8cb680cb 0x26e42d382751e1e 0x2d410f8247136e 0x361c30b83490916)) (q (w 0x2e1c2b9896711ca 0x134a044c00101ea 0x804053829f080a 0x7a413e81fb00f2) (w 0x22e174867a80f3 0x24e473893b12c5 0x994052cb711705 0x24c00080f50ae6))) (q (q (w 0x224049c66f0002 0x13842468f8c815b 0x83c64e827d03e6 0x3540718111057a) (w 0x18dc74140b58016 0x35ac178825b062a 0x217c6df89a70a62 0x3d45c3867d0ae6)) (q (w 0x2c84e88dd11c2 0xba427a80b4816f 0xb0c796866a816b 0x20d435e8d5f130a) (w 0x1edc3ef898d0f16 0x31ac73f81bf0f66 0x235430083c31d4e 0x237c2df80b7016a)))) (q (q (q (w 0x3d484e88dd11c2 0x22433780010ae6 0x2e1c056867d0d12 0xb0c09f40bb8016) (w 0x49c3d987551032 0x16fc05b84ad130e 0x1446f88d70346 0x42b980f5213a)) (q (w 0x19bc05d867d0d12 0x6aa002c0ad0112 0x29447240898c5a 0x296000857301ea) (w 0x6aa056d09d0001 0x2240a840bb841e 0x98424682a90d3a 0x2260058231099e))) (q (q (w 0x2b4049c0930149 0x41c246906a815b 0x2a6c84086eb001a 0x2dc0bb83bd01c6) (w 0x180c27a80f51f6a 0x2c46e866f11be 0x2dc7f388d4816f 0x404980ad11be)) (q (w 0x16052866f000a 0x400280ad0131 0x9e0138970800b 0x24e2b9832b12c1) (w 0x25c40ee80fb10a5 0x24c29286eb1e7a 0x14013857301ea 0xd0474b40938002))))))) (q (q (q (q (q (q (w 0x2ec442986eb18b6 0x25c40ee891b033a 0x24c01380f50ae6 0x3492013c001000a) (w 0x27d442582e5062a 0x2fec6a589a718be 0x24e33e85730a62 0x255c04980af10e1)) (q (w 0x45c380f512ce 0x2c00282d5004e 0x35ac7e189a48133 0x19f42b989a71b7e) (w 0x5dc37540a5970e 0x73442989611e7a 0x3d4179824305ae 0x2b607182bf02be))) (q (q (w 0x14640f984570149 0x15cc40c8689015a 0x259c4ab809310e2 0x2960058b8701ea) (w 0x12c26a813108e9 0x63c24a80070182 0x81c21380ab1a16 0x240ce8853052e)) (q (w 0x2e3405284ff1236 0x21c40af82bf01c6 0x259c4ab83410126 0x135c5c380f51032) (w 0x9c00080050ae6 0x24b2003c00b0132 0x42b98007083a 0x9fc2638262800f)))) (q (q (q (w 0x9e0e9800983ba 0xf0c1408f19103d 0x19bc0e9800912c6 0x3a42b983e701e6) (w 0xac426400981ea 0x242308fe7033a 0x3a4079866f0ae6 0x75c6d3400981ea)) (q (w 0x13e4158808a8057 0x41f384d70012 0x26002800701d2 0x254443583c30069) (w 0xac75340358016 0x2c1e185bf0c02 0x2574049886c8057 0xa2c05780350056))) (q (q (w 0x1a24079866f0ae6 0xac7f380168057 0x5e5c380f501d2 0x13e453b8fe703a5) (w 0x135c1528009002e 0x1400380e907ce 0xc40d540058002 0x7406e806a800f)) (q (w 0x180c0db80891f6a 0x244407c84f505d2 0x135c4a183490026 0x44a5866f128a) (w 0x260058005129a 0x236c0748fe7004d 0x19bc4a2894d0012 0x2600280011296))))) (q (q (q (q (w 0x2704229831105a1 0xd2400080f51332 0x1bac4d68000802f 0x236c3378945002e) (w 0x252c004867d000a 0x14e4067401d800a 0xae002894a804f 0x29b45f381d7187d)) (q (w 0x2e2400586010786 0xa2c140884900e2 0x2434480f51fce 0x19bc4a2800101e6) (w 0xac07480051286 0x3c2a004c00b003a 0x251c47a8f3f1f26 0x248c00084ad12d6))) (q (q (w 0x2c00289430012 0x12b47048e50803b 0x24491896b0cfa 0xae000800501ea) (w 0x741a581bd0f89 0x1e9485a802b0542 0xd2403f8767103a 0x3a446d801712de)) (q (w 0x19bc4a285bf1afe 0x250c25680f51296 0x24491896b0cfa 0x60058001000a) (w 0x61c27584a30265 0x105410b40058016 0x2cc00281290b0e 0x2c3288934800b)))) (q (q (q (w 0x13c11a908e8013 0x44ac800909ae 0x38c18140178016 0x1d9c5cd886a803b) (w 0x6dc1688999017e 0x254400084f30116 0x2c07a83490cde 0x244c05c80428057)) (q (w 0xd240158925010e 0x25444a988f90002 0x5c00489570cde 0xc8446e40098016) (w 0x2c4ab80010012 0x5e03180008013 0x5600a80750031 0x312015c0a71d01))) (q (q (w 0xa540b28fcf063e 0x19c402e8f5f0952 0x3e0a018c58b000a 0xffc1fd866508b2) (w 0x1e2c3b783651582 0xbd42918a03131a 0x23ec37686f10de6 0xe5c018810b0d8a)) (q (w 0x3840c38871125a 0x19c4002891b0b16 0xc65c3859d0392 0x52c063864b0531) (w 0x34461789c5047a 0x162c6f4868d082a 0x13ac25181f7183a 0x16740e481250ce2)))))) (q (q (q (q (q (w 0x1164139879e806b 0x14d41fd8c8506ca 0x1e2c3b782f50a46 0x1bc437986c511f6) (w 0x21c46938073072e 0x2b5433889671236 0x91401a858b030e 0x72400483490062)) (q (w 0xc65c380010b3a 0xc4025c26511c9 0x42ce81c9024a 0x72401a80048063) (w 0x5c448d40058b3a 0xc40008671000a 0x42ce81c9019a 0x4401d40058012))) (q (q (w 0xcc4000800f125a 0x47409e40118002 0x190c01f8023001a 0x88404a86570c8a) (w 0xa5425480e71cb6 0x1baa011c00b02d6 0x42c290853307be 0x2e1c000859d11f6)) (q (w 0xe5c4b38f5f0692 0x52018c91b125a 0xa7401882290b16 0x258200ac0110002) (w 0x2ecc78e8d21067a 0x54438830d0cee 0x2e1c33e80010b3a 0xd24002800912ce)))) (q (q (q (w 0x10ac3d784c2802b 0x42ce83ed0122 0xc61cb8b870cfa 0x1bd44cf90b5148d) (w 0x20dc41787710ea2 0x259c018892c806b 0x21c402489608063 0x54018829d0cee)) (q (w 0x259c5c380010b3a 0x2400280111236 0x1e2c2da9078802b 0x349c47d86f10a32) (w 0x49c48d839700e6 0xc446988708063 0x24b448d839700e6 0x239400b858b0b66))) (q (q (w 0x240008011002a 0x3db2008c671000a 0xf448740158c3a 0x24e4478859d0086) (w 0x6a00bc0010012 0x236200dc4f70946 0x6c0128063002e 0x2409380211242)) (q (w 0x4449e8bed000a 0x376c49040178002 0x18c27988d916a2 0x6e43380010116) (w 0x96000859d0091 0x6c012832111b1 0x24002801710ce 0x24f45f6893911e2))))) (q (q (q (q (w 0xc72002c0110002 0x46438892d0a6e 0x42a40f581451235 0x9c69040178016) (w 0xc342198bb31612 0x24044b3800510e2 0x6e004867d0692 0x1f7411186bd1b89)) (q (w 0xf0c2bb8453103a 0x7448d896f18d6 0x16fc221801b024e 0x24044b380010b3a) (w 0x19f41a4800501ea 0x8a012c4b90012 0xbd44298bbb05be 0x207437582231c5a))) (q (q (w 0x25c448089670b3a 0x15440b081270972 0x400e891b01c6 0xb440468c4a8047) (w 0x9e4cc89c108a6 0x1d9c0118b9b10e1 0x25bc2bc8577004e 0x3d4012802392c2)) (q (w 0x135c00b89710692 0xb544728001000a 0xb442f98c4a8063 0xee4cc89c108a6) (w 0xd9c39b856304e9 0x3e4466f8dc50e62 0x1d9c40e87a50fba 0x242df84430076)))) (q (q (q (w 0x12b433e834901ea 0x144b785770af2 0x312c5e58448807b 0x1d9c4b785770af2) (w 0x2584013881d002a 0xd244b38901007a 0x2394018892d01ea 0x5c4b8867d05aa)) (q (w 0x24000800509ae 0x6ec41c83ce8093 0x1ed416880291b92 0x20dc41788310ea2) (w 0x543ca87770092 0x9c40e87a51f22 0x15e42bb803d12c2 0x24b4256844512de))) (q (q (w 0x3d448089670062 0x25c4004867d0692 0x400284d7002e 0x3c72014c2d511ca) (w 0x21c400d830d0c72 0x4300891b003a 0x19f400280f50012 0xd2407a80230063)) (q (w 0x1426b801712e2 0xa416a88e50002 0x17b42f58ae28093 0x3c2c3a8850680d7) (w 0x1ac7cd8ccf106e 0xec40e8f91002a 0x19f41a480f50b7e 0x144b784ad0012))))))))) (q (q (q (q (q (q (q (w 0x1e0485e860a80d7 0x1bac00a87950832 0x1ac4b08027103a 0x24b44b785790aee) (w 0x25c433e80290092 0x239407a8349002e 0x135c004800105aa 0xa64808967000a)) (q (w 0x7a401581c300f1 0xac0f5891a8057 0x16740e482912152 0xae00584d70002) (w 0xd2401180310049 0xa4015868901ea 0x1ac01e4023800a 0x329c55f8cb8804b))) (q (q (w 0x25bc6e28adb0063 0x9c40e80150ece 0x259c480802512c2 0x8c49680f50692) (w 0x14014802b0cfa 0xc413a403d8012 0x3d433e83670ac6 0xf439b8349000a)) (q (w 0x207400a8f910e62 0x944b080270ece 0xd244b785790aee 0x24044b3800901ea) (w 0x24b4014802b0cfa 0x239200ac0050046 0x56000801500c6 0x6240f283a10ba9)))) (q (q (q (w 0x1cac394877d0d86 0x6c13482928047 0x25c5b7401b8692 0x84c0548d9d05b2) (w 0x173442984a90222 0x58400e855101c6 0x4ec08d401d8016 0x15c65180d9022a)) (q (w 0xa3c01f8060804f 0x3a440138283046e 0x3e6c429856b0c6a 0xd42e6896f077a) (w 0x24b405086830946 0x25c433e801b003a 0xd8c1a481f7002e 0x259c00a84d70002))) (q (q (w 0x8ba00bc00501ea 0x5b415f8ef70aa2 0x3d42d7401b8016 0x7bc48d8073000a) (w 0x400b88e502ce 0x187c0c6401d802a 0xb3402983610cce 0x11044cc841918ca)) (q (w 0x1bb437581b5131a 0x181c07a8e2d1576 0x190c041402780e6 0xa5c7e790b71a16) (w 0x15dc01388530952 0x167400e856b0af2 0x25c448089670012 0x6c438891b024a))))) (q (q (q (q (w 0x59c0f7804d12c2 0x54000801711ca 0x76005800509ae 0xefc220822d1d05) (w 0x264437686650966 0x1407a8e2d136a 0x9e03980090c0e 0x1b432280831b39)) (q (w 0x59c254829718b6 0xd6451b40298016 0x15dc4cf84410e36 0x9c37686f10af2) (w 0xd3401488531c5a 0x258400e8341069e 0x134438860700e6 0x135c0f7801b1236))) (q (q (w 0x3d44808967002a 0x4944b8867d000a 0x5c47281670012 0xf7404f401b8002) (w 0xb240f880570006 0x6bc0db863512c2 0x1d4441a82d10d66 0x3d44c387bb0fbe)) (q (w 0x59c09289710cfa 0x162001c2bf0002 0x1d24501901716d2 0x3ed40db84b505a2) (w 0x12b407a85bf0c06 0x25843218b06803b 0x119428c8057003a 0xc2b585771c3a)))) (q (q (q (w 0x19f44b38015000a 0x5c472812512e2 0x128c00d892d0012 0x542001c00b0002) (w 0x42e2003c00b000e 0x1b642b5825500a2 0x1bc08b80070192 0xdfc4298155051a)) (q (w 0xafc0b3816f18b6 0xc5ca891a800f 0x5400480070682 0x400b88e501ea) (w 0x11c002801b125a 0x4944b8801b125a 0x407a801711ca 0x2ec04e4003800a))) (q (q (w 0x2a9c78840158016 0x7ac07c40179ec6 0xba426b859d03f2 0x25bc002401b8016) (w 0x1af46e28368804f 0x18043b387dd0886 0x3d41a485bf0076 0x2e1c53b8929121a)) (q (w 0xa600280090cfa 0x19bc48a89170049 0x20ac7cd4025970e 0x2c1c28c8635163a) (w 0x74426582510b72 0x11146bf886d02c2 0x4337800901ea 0x940058005095a)))))) (q (q (q (q (q (w 0x10c013856b0052 0x19f4344808b09e6 0x400280030036 0xcc0b488d68037) (w 0x13cc031801b1976 0x1400480430116 0x7aa00dc0010006 0x40ec70940258016)) (q (w 0x20cc85a8a9f0d7a 0x1dc43a8898d133e 0x110c3f987eb0fde 0x24a42df8fb1036e) (w 0x19f4303800514ee 0x3242013c3490012 0x3e6c5fb8837189a 0x2c1c33e86350692))) (q (q (w 0x2fc50b81e103f2 0x19bc0048c0b0946 0x400184f30036 0x2c7e640298016) (w 0x245401081748057 0xd24000802b0cde 0x1734040884c8043 0x3d41a480211fce)) (q (w 0x1401480010cde 0xda010c01b0006 0x6dc04280f50692 0x7e4033817d0c06) (w 0x19bc00284d70012 0x425180210036 0xc3c6da40298006 0x106c0ed844b1502)))) (q (q (q (w 0xa4344802b8676 0x135c35284f70946 0x4001866f000a 0xa9a014c00b0042) (w 0x72012c1f9004a 0x15ac2bb88432162 0x245c0ba896f0b9a 0xc337890d122a)) (q (w 0x19f4344801b0002 0xd2400280f50012 0x745ca8026803b 0x945c3801b0012) (w 0x135c00180210052 0x8a00ec001000a 0xd343348f0b01fe 0xb3c0c1861d069e))) (q (q (w 0x1f7c2ea8cd305a2 0x1fc438a87dd0ea2 0x2d2409183910fe6 0x19f425a86351cf6) (w 0x180c0db80f5160e 0x237c50b81f90b7e 0x128c074801f0096 0x1426b800907ce)) (q (w 0x745c3801b0cde 0x400184f30972 0xc8446f40098016 0x32ec33780011fce) (w 0x6c00180050012 0x128c0154009803a 0x433786a509ee 0x3cc11f401f8016))))) (q (q (q (q (w 0x3f9c53b88df09be 0x7c65d801b0cde 0x24000859d0136 0x14001801d09ae) (w 0x342ca819a8003 0x366411582c504c2 0x160008d348007 0x135c854800312e5)) (q (w 0x264b880050002 0x8ca00dc3471cb9 0x22e200ec5710792 0x1fc43b8899f0fa6) (w 0x2f412b87f30fd6 0x16fc119801d0ada 0x7e00083c30c02 0x641ec881b0161))) (q (q (w 0x661fa842501c6 0x28dc170848319b5 0x861a3830b1186 0x962b8847d1b1d) (w 0x1da437783a116a5 0x187c56482710ee6 0x841248a370f2a 0x89c2eb4027868e)) (q (w 0x1b941d0859f00be 0x1db43779003131a 0x9c43b987670ed2 0x1e54371861f1592) (w 0x16fc29682e1146e 0x3d401289a9068e 0x187c8328ac88053 0x84014873d146e)))) (q (q (q (w 0x26a41a38025004e 0x9ec0e0402181ea 0x3b740ae829b050e 0x10cc5af802110a6) (w 0x2e1c00c894b1b7e 0x259c0048689009e 0xf9c00280f512e6 0x268200cc0010972)) (q (w 0xc341258cb30c3e 0x87450040258a62 0x1dc43f0836f0bae 0x1a5c21888291046) (w 0xc34012861d1342 0x846bd83470a62 0x16fc00e8dbf0866 0xc1c4a5401d81ea))) (q (q (w 0x12e400c8871003a 0x24344804f170e 0xf9c002897312ce 0x411c49640198002) (w 0x8600480050032 0x4005845112e5 0x844a5859102c2 0x64496844510e2)) (q (w 0x25cc26b80090d12 0x142a00cc001000a 0x3ba010c00100e2 0x49c00483c30b3a) (w 0x6448d8d7f125a 0x9e00280f5009e 0x25cc01380db1295 0x6448d8d7f125a))))))) (q (q (q (q (q (q (w 0x4027800501ea 0x30646f890b6804f 0x7c4a5800112e6 0x4c1a0802710e2) (w 0x844298d7f125a 0x1407a80191236 0x41045c3804f0012 0xbfa002c00112e6)) (q (w 0x29c06381c704fa 0x25d4174809d00fa 0x21d2004c001000a 0x302c05a894f003a) (w 0x25944b68b87123e 0x2e3c00486890cde 0x24c4338894112b6 0x2c000800505d2))) (q (q (w 0x34c01082408027 0x3d400986010786 0x2e1c17486711282 0x256c002866f12ca) (w 0x44988b8f0012 0x26002866d0016 0x2502009c00500d2 0x4c0048671208e)) (q (w 0x143368001000a 0x400590528027 0x4605894e8033 0x4134174866d003b) (w 0x4e00280130002 0x259433881691281 0x6433680010cde 0x1400480130033)))) (q (q (q (w 0x260008972800b 0xa2c17b835b011d 0x14472891b0027 0x19d4004401f8012) (w 0x9e0c280548043 0x3d41f38f5f0a15 0x58c005800112ae 0x66417f805a8053)) (q (w 0x258475f820d025e 0x24f401389710052 0xb540c0828b0042 0x2e1c004800511ca) (w 0x7e496801f0016 0x24002801311c9 0x4bc08680108027 0x25840178ebf00ba))) (q (q (w 0xa2c009891b1afe 0x1447282d512ae 0x2c00f80090972 0x24f403d90a901ea) (w 0x4600f84b90042 0x16000800511da 0x6cc0fa81c3014d 0xba4337828b013a)) (q (w 0x24c45c780050022 0x19b400840138002 0x440748004803f 0x4e00f8012800b) (w 0x4c00280190021 0xb447c08350800b 0x460028001036e 0x141a381b10081))))) (q (q (q (q (w 0x28dc2b88bea8027 0x187465086930cfe 0x1dbc763899f0fa6 0xc345ec82730ed2) (w 0x6600285310196 0x7e253807703a9 0x342c14f81370575 0x2a6c2be800d00ee)) (q (w 0x8dc0ae84a72102 0x215a013c0e3035a 0x1044013805d008a 0x3ed400683bd091a) (w 0x420454d8603036e 0x3a427a896511d2 0x256c07189730cde 0x5cc07a8b8f123e))) (q (q (w 0x360058001000a 0x9e00282732111 0xd0c36a863f0245 0x2aec00b86eb068e) (w 0x129c208805d0212 0xef41e4802710ae 0x23a430181b71f6a 0x19bc07484f512ca)) (q (w 0x3d4006887512e6 0x247c4ad896d02e6 0x3600580050002 0xd1c133812d0045) (w 0xb3c168865d0542 0x60c30d861d1dfe 0x1f742ea85d10ea2 0x48c1c887f30e2a)))) (q (q (q (w 0x2c1c31a8e7b1692 0x6dc0f08a1703f2 0x259447486030b7e 0x25cc33780e9003a) (w 0x256c484896d01ea 0x3c4a084a309e2 0x1448f800d129e 0x1b2006c0010016)) (q (w 0x3e662816316c2 0x5e002800b02e5 0x424429805d03a9 0x7600280f51e7a) (w 0x6c56485f9146d 0x3d46df843318ea 0x1bd43eb86f30ede 0x57464580148037))) (q (q (w 0x7400d8853032a 0x259c0718b5f1626 0x14336800312e2 0x1a5c6ee8828802b) (w 0x642b880250c3a 0x14c4009830d1a96 0x25c46df801510e2 0x2e1c1b181f70006)) (q (w 0x3d4336895712ce 0x2c002800d002e 0x174253800e8027 0x3d479e810910a6) (w 0x14006866d11ca 0x115430f88cc801f 0x258430185bf0022 0x29b400189710ce6)))))) (q (q (q (q (q (w 0x1bb4375898d1332 0x5c07a8013001e 0x34336895712ce 0x34789800b000a) (w 0x34336891a8007 0x192001c003001f 0x52483d80d70462 0x37c4323814d029e)) (q (w 0x13c42c88ef3216e 0xc00682b50cda 0x3bf44964003801e 0xbf2001c0010006) (w 0x253c1f381731e46 0xc00580050002 0x135c0269040801b 0xf9c3368005002e))) (q (q (w 0x3c825894a801f 0x36000800d0006 0x19bc007c2fd145d 0x400283e712e6) (w 0x183c1b240118006 0x1c6c536876d1692 0x211c1398be50e2a 0x18bc0518b5102ca)) (q (w 0x24d411d8601036e 0x19d41b1893d17da 0x4102009c00b000a 0x4c0028fe70cda) (w 0x29dc33a80c28027 0x4400183e70026 0x2582009c005001a 0x141f3866d009a)))) (q (q (q (w 0x19040d488e4802b 0x4433a80150cde 0xe009800d0006 0x1400581731295) (w 0x4625c8002801b 0x252c006904712d5 0xb0400f40138006 0x1734429816b0b22)) (q (w 0x3d42228871020a 0x14008893d1236 0x239400980210006 0x76442940158012) (w 0x41407a85cd0b22 0x24f41f3801311ca 0x4400480150042 0x24648204013800a))) (q (q (w 0x1ec00988710a6e 0x255c00a8021127a 0x4400280030012 0x4e33880098016) (w 0x2504004904700cd 0x253c00180010026 0x56004866d0002 0x3d4256806f1731)) (q (w 0x32b200bc003000a 0x6600080090026 0x400590530011 0x21d408088568037) (w 0xcec07a8445004e 0x1a2433784f70cda 0x6dc00c801300ce 0x54004801b0c06))))) (q (q (q (q (w 0x2c00880030002 0x5a4001400b800a 0xe4265858c8023 0x5ac2548baf0b22) (w 0x111401388631086 0x54005891f01ea 0x6c0088603036e 0x1400080030032)) (q (w 0x259433680088017 0x4004866f0016 0x32004c001005a 0xf9c074893d1a76) (w 0x27ac036400b8012 0xd6c66282970396 0x14a400b88530422 0x2c4b589730bce))) (q (q (w 0x1400483e701d2 0x1a006c0010006 0x2c07a897306b6 0xf9c074800d1296) (w 0x400280090006 0x2c4b580f5008e 0xc00483e701d2 0xf9c0748972800f)) (q (w 0x1c82080090002 0x1e00483e701d2 0x246c0108b951279 0x140018007009e) (w 0x19bc003800e8007 0x19b400080050006 0x6 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h27 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),Z1851,Z2650⟩,⟨⟨Z186,Z3996,Z186,Z186⟩,(R u120 Z1217 120),Z2024,(R u57 Z3112 57)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R Z4097 u60 60),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1510,(R Z2275 u76 76),Z3451⟩,⟨Z894,(R Z1657 u128 128),Z2409,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1079 21),(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2053 120),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u79 Z657 79),Z4114,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1532,Z2335,Z3517⟩,⟨Z924,Z1734,(R (R Z2456 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3905,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,Z1931,(R u120 Z2837 120)⟩,⟨⟨Z401,Z4041,Z401,Z401⟩,(R Z1340 u122 122),(R (R Z2142 u10 10) u58 58),Z3323⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1553,Z2356,Z3568⟩,⟨Z959,Z1771,Z2511,Z3749⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3948,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,(R (R Z1445 u76 76) u91 91),(R Z2196 u59 59),Z3380⟩,⟨⟨(R u79 Z807 79),(R Z4151 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,(R Z1601 u91 91),Z2376,Z3608⟩,⟨(R Z1010 u28 28),Z1809,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R Z1865 u116 116),(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z258,Z4002,Z258,Z258⟩,(R u120 Z1221 120),(R Z2035 u56 56),Z3158⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4101,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1514,(R u37 Z2285 37),Z3488⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),Z2414,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u120 Z2792 120)⟩,⟨⟨(R u79 Z334 79),Z4026,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),Z3231⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4118,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1538,Z2341,Z3524⟩,⟨Z930,Z1751,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1358 27),Z2158,Z3331⟩,⟨⟨(R u79 Z753 79),Z4136,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u27 Z1560 27),Z2362,Z3574⟩,⟨Z981,Z1782,Z2553,Z3756⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3952,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1187,(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨(R Z507 u76 76),Z4078,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u21 Z1455 21),Z2252,Z3401⟩,⟨⟨Z817,(R Z4157 u60 60),Z817,Z817⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2381,Z3615⟩,⟨(R Z1015 u28 28),Z1819,Z2598,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R Z1869 u116 116),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z271 u5 5),(R Z4011 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1225,(R u120 Z2045 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4105,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1518,(R u37 Z2296 37),Z3505⟩,⟨Z904,Z1712,(R u79 Z2418 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2797⟩,⟨⟨(R u79 Z346 79),(R Z4031 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u57 Z2074 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z706,Z4123,Z706,Z706⟩,Z1542,Z2345,Z3540⟩,⟨(R u27 Z941 27),Z1755,Z2476,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3913,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1144 21),(R u101 Z1940 101),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z434 65),Z4065,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z3336⟩,⟨⟨(R u79 Z771 79),Z4141,(R u79 Z771 79),(R u79 Z771 79)⟩,(R Z1577 u15 15),Z2368,Z3579⟩,⟨Z990,Z1791,(R Z2562 u58 58),Z3761⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3958 u60 60),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1196,(R u101 Z1997 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4083,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u85 Z1487 85),Z2260,Z3436⟩,⟨⟨(R Z829 u76 76),(R Z4165 u60 60),(R Z829 u76 76),(R Z829 u76 76)⟩,Z1633,Z2387,Z3619⟩,⟨Z1029,Z1828,Z2607,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,Z1229,(R u120 Z2049 120),Z3204⟩,⟨⟨(R u79 Z648 79),Z4109,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1525,Z2329,Z3510⟩,⟨Z920,Z1727,(R u79 Z2428 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R u37 Z1910 37),Z2824⟩,⟨⟨(R Z378 u16 16),Z4037,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1336 u89 89) u122 122),Z2117,Z3318⟩,⟨⟨Z718,Z4127,Z718,Z718⟩,Z1546,Z2349,Z3551⟩,⟨Z946,Z1762,(R Z2485 u128 128),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z491,Z4069,Z491,Z491⟩,Z1435,(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨⟨(R u79 Z775 79),Z4146,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1588,Z2372,Z3598⟩,⟨Z996,Z1799,(R Z2567 u58 58),Z3769⟩⟩,⟨⟨⟨Z177,Z3984,Z177,Z177⟩,Z1213,Z2011,(R u123 Z3088 123)⟩,⟨⟨(R u27 Z532 27),Z4087,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1503,(R Z2271 u76 76),Z3445⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,Z2399,Z3637⟩,⟨(R Z1039 u116 116),(R Z1840 u44 44),(R Z2618 u59 59),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),Z1855,Z2651⟩,⟨⟨(R Z188 u76 76),Z3997,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1218 120),Z2026,(R u57 Z3117 57)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R Z4098 u60 60),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,Z1511,Z2276,Z3452⟩,⟨Z896,(R Z1658 u128 128),Z2411,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R Z2777 u56 56)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4023,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 (R u27 Z1251 27) 57),(R u120 Z2054 120),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u79 Z660 79),Z4115,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1533,Z2336,Z3519⟩,⟨Z925,Z1735,(R (R Z2457 u16 16) u44 44),Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3906,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨Z403,Z4042,Z403,Z403⟩,(R u27 Z1352 27),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3325⟩,⟨⟨Z723,Z4133,Z723,Z723⟩,(R u27 Z1554 27),Z2358,Z3569⟩,⟨Z968,Z1773,Z2541,Z3752⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3949,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1447,(R Z2218 u105 105),Z3390⟩,⟨⟨(R u79 Z811 79),Z4152,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1606,Z2377,Z3610⟩,⟨(R Z1011 u28 28),Z1810,(R (R Z2592 u113 113) u122 122),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),Z1866,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z261,Z4004,Z261,Z261⟩,Z1222,Z2042,Z3168⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4102,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1515,(R u37 Z2287 37),Z3491⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R u79 Z2415 79),Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z335 79),Z4027,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2059,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4119,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1539,Z2342,Z3525⟩,⟨Z932,Z1752,Z2465,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z420 1),(R Z4047 u60 60),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2161,Z3333⟩,⟨⟨(R u79 Z755 79),(R Z4138 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1562,Z2365,Z3575⟩,⟨(R Z986 u91 91),Z1785,Z2554,Z3758⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3953,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1190,(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,(R u21 Z1467 21),Z2254,Z3432⟩,⟨⟨Z818,Z4158,Z818,Z818⟩,(R (R Z1630 u16 16) u64 64),Z2382,Z3616⟩,⟨Z1018,Z1821,Z2600,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R Z1870 u116 116),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z284,(R Z4012 u60 60),Z284,Z284⟩,(R u120 Z1226 120),Z2046,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4106,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1519,(R u101 Z2304 101),Z3506⟩,⟨Z905,Z1723,(R u79 Z2421 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2804⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,Z1325,(R u57 Z2076 57),(R Z3237 u59 59)⟩,⟨⟨Z709,Z4124,Z709,Z709⟩,Z1543,Z2346,Z3545⟩,⟨Z943,Z1758,(R Z2482 u128 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3915 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1154,(R u101 Z1941 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4066,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u27 Z1367 27) u59 59),(R (R Z2168 u105 105) u122 122),Z3337⟩,⟨⟨(R u79 Z772 79),Z4142,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u79 Z1582 79),Z2369,Z3589⟩,⟨Z992,Z1796,(R Z2563 u58 58),Z3762⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3959,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1199,(R u101 Z1998 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u12 Z521 12),Z4084,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R Z1496 u89 89) u125 125),Z2261,Z3437⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1637,Z2388,Z3620⟩,⟨Z1032,Z1831,Z2613,Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),Z2753⟩,⟨⟨Z293,Z4019,Z293,Z293⟩,(R u57 (R u27 Z1239 27) 57),Z2050,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z651,(R Z4111 u60 60),Z651,Z651⟩,Z1527,Z2330,Z3512⟩,⟨Z921,Z1728,Z2429,Z3670⟩⟩,⟨⟨⟨Z87,Z3900,Z87,Z87⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2826⟩,⟨⟨(R Z379 u16 16),Z4038,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1337 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),Z3319⟩,⟨⟨Z719,Z4128,Z719,Z719⟩,Z1547,Z2351,Z3563⟩,⟨(R u27 Z953 27),Z1763,(R Z2486 u128 128),Z3724⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z492,Z4070,Z492,Z492⟩,Z1438,(R (R Z2193 u44 44) u59 59),Z3372⟩,⟨⟨(R u79 Z776 79),Z4147,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u79 Z1589 79),Z2373,Z3601⟩,⟨Z999,Z1800,Z2586,Z3774⟩⟩,⟨⟨⟨Z179,Z3988,Z179,Z179⟩,Z1214,Z2016,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4088,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1504,(R Z2272 u76 76),Z3446⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),(R Z2404 u15 15),Z3639⟩,⟨(R Z1040 u116 116),(R Z1842 u44 44),(R Z2619 u59 59),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1052 21),Z1859,Z2657⟩,⟨⟨(R Z189 u76 76),Z3998,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1219,Z2029,(R u57 Z3118 57)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4099,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1512,(R u37 Z2278 37),Z3454⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R u79 Z2412 79),Z3652⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3877,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u120 Z2790 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4024,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1288,Z2055,Z3211⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1536,Z2339,Z3521⟩,⟨Z927,Z1749,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨Z404,Z4043,Z404,Z404⟩,(R u27 Z1353 27),Z2154,Z3327⟩,⟨⟨(R u79 Z751 79),Z4134,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1557,Z2359,Z3570⟩,⟨Z969,Z1774,Z2548,Z3754⟩⟩,⟨⟨⟨Z151,Z3950,Z151,Z151⟩,Z1180,(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z505,(R Z4076 u60 60),Z505,Z505⟩,(R u21 Z1449 21),Z2250,Z3395⟩,⟨⟨(R u79 Z812 79),Z4153,(R u79 Z812 79),(R u79 Z812 79)⟩,(R (R Z1627 u16 16) u28 28),Z2378,Z3613⟩,⟨(R Z1013 u28 28),Z1817,(R (R Z2593 u116 116) u122 122),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R Z1867 u116 116),Z2700⟩,⟨⟨Z262,Z4007,Z262,Z262⟩,(R u120 Z1223 120),(R u120 Z2043 120),Z3178⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1516,(R u37 Z2290 37),Z3495⟩,⟨Z902,(R u101 (R u65 Z1692 65) 101),Z2416,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1102,(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120)⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u57 Z2067 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4121 u60 60),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1540,Z2343,Z3528⟩,⟨Z934,Z1753,Z2470,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2851⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2164 u105 105) u122 122),Z3334⟩,⟨⟨(R u79 Z756 79),Z4139,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u27 Z1566 27),Z2366,Z3577⟩,⟨(R Z988 u91 91),Z1787,Z2557,Z3759⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,Z1193,(R u101 Z1995 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4080,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1470,Z2255,Z3433⟩,⟨⟨Z819,Z4160,Z819,Z819⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2383,Z3617⟩,⟨Z1026,Z1822,Z2601,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,(R u120 Z1227 120),(R u120 Z2047 120),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z645 79),Z4107,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1520,(R u101 Z2317 101),Z3508⟩,⟨Z906,Z1724,(R u79 Z2424 79),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2806⟩,⟨⟨Z372,Z4033,Z372,Z372⟩,Z1326,(R u57 Z2080 57),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z715,Z4125,Z715,Z715⟩,Z1544,Z2347,Z3546⟩,⟨(R u27 Z944 27),Z1760,Z2483,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3916,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z1957,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4067,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1431,(R Z2169 u122 122),Z3338⟩,⟨⟨(R u79 Z773 79),Z4143,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1583,Z2370,Z3591⟩,⟨Z993,Z1797,(R Z2565 u58 58),Z3763⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,(R Z1205 u56 56),(R u101 Z1999 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4085,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1500,Z2263,Z3439⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4167,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1643,Z2390,Z3632⟩,⟨(R Z1037 u116 116),Z1834,(R Z2615 u59 59),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2770⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z654,Z4112,Z654,Z654⟩,Z1529,Z2332,Z3514⟩,⟨Z922,Z1729,Z2435,Z3672⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R Z2829 u56 56)⟩,⟨⟨Z396,Z4039,Z396,Z396⟩,(R (R Z1338 u89 89) u122 122),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3321⟩,⟨⟨Z720,(R Z4130 u60 60),Z720,Z720⟩,Z1550,Z2353,Z3564⟩,⟨(R u27 Z954 27),Z1765,(R Z2487 u128 128),Z3742⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z495,Z4071,Z495,Z495⟩,(R (R Z1441 u76 76) u91 91),(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨⟨(R u79 Z805 79),Z4148,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u79 Z1595 79),Z2374,Z3602⟩,⟨Z1001,Z1801,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3775⟩⟩,⟨⟨⟨Z180,Z3992,Z180,Z180⟩,(R u120 Z1215 120),Z2020,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z556 79),Z4090,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1506,(R Z2273 u76 76),Z3447⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),(R Z2406 u15 15),Z3641⟩,⟨(R Z1041 u116 116),(R Z1843 u44 44),(R Z2620 u59 59),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1862,Z2663⟩,⟨⟨(R Z191 u76 76),Z4000,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1220,(R Z2034 u56 56),(R u57 Z3124 57)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4100,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1513,(R u37 Z2281 37),Z3458⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),Z2413,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1082 21),(R u101 Z1896 101),(R u120 Z2791 120)⟩,⟨⟨(R u79 Z331 79),Z4025,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1309 u10 10) u28 28),(R u120 Z2056 120),Z3227⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1537,Z2340,Z3522⟩,⟨Z929,Z1750,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u120 Z2840 120)⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,(R u27 Z1355 27),Z2156,Z3328⟩,⟨⟨(R u79 Z752 79),Z4135,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u27 Z1558 27),Z2361,Z3572⟩,⟨Z972,Z1775,Z2551,Z3755⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3951,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1182,(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨(R Z506 u76 76),Z4077,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u21 Z1452 21),Z2251,Z3399⟩,⟨⟨(R u79 Z813 79),(R Z4156 u60 60),(R u79 Z813 79),(R u79 Z813 79)⟩,(R (R Z1628 u28 28) u64 64),Z2379,Z3614⟩,⟨(R Z1014 u28 28),Z1818,Z2594,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R Z1868 u116 116),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z270 u5 5),Z4008,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1224 120),Z2044,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4104,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1517,(R u37 Z2291 37),Z3500⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R u79 Z2417 79),Z3660⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z1905,(R u120 Z2795 120)⟩,⟨⟨(R u79 Z344 79),Z4029,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1313 u10 10) u58 58),(R u57 Z2070 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z698,Z4122,Z698,Z698⟩,Z1541,Z2344,Z3536⟩,⟨Z936,Z1754,Z2474,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3912,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z2858⟩,⟨⟨(R Z429 u10 10),Z4049,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2166 u105 105) u122 122),Z3335⟩,⟨⟨(R u79 Z758 79),Z4140,(R u79 Z758 79),(R u79 Z758 79)⟩,(R u27 Z1571 27),Z2367,Z3578⟩,⟨Z989,Z1788,Z2560,Z3760⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3955,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1194,(R u101 Z1996 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u12 Z516 12),Z4082,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1475 85),Z2257,Z3434⟩,⟨⟨Z823,Z4161,Z823,Z823⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2385,Z3618⟩,⟨Z1027,Z1825,Z2604,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z288,Z4016,Z288,Z288⟩,(R u120 Z1228 120),Z2048,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4108,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1521,(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨Z908,Z1726,(R u79 Z2426 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u37 Z1909 37),Z2823⟩,⟨⟨(R Z377 u16 16),Z4035,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1328,(R u57 Z2083 57),Z3317⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,Z1545,Z2348,Z3550⟩,⟨(R u27 Z945 27),Z1761,(R Z2484 u128 128),Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3917,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z1958,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4068,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1433,Z2170,Z3339⟩,⟨⟨(R u79 Z774 79),(R Z4145 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,(R u79 Z1587 79),Z2371,Z3593⟩,⟨Z995,Z1798,(R Z2566 u58 58),Z3764⟩⟩,⟨⟨⟨Z174,Z3982,Z174,Z174⟩,(R Z1206 u56 56),Z2009,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u27 Z528 27),Z4086,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1501,Z2266,Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),Z1644,Z2394,Z3635⟩,⟨(R Z1038 u116 116),(R Z1839 u44 44),(R Z2616 u59 59),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2771⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2052,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u79 Z656 79),Z4113,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1530,Z2333,Z3515⟩,⟨Z923,Z1732,Z2437,Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1128,(R u37 Z1913 37),(R Z2830 u56 56)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,(R (R Z1339 u89 89) u122 122),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3322⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1551,Z2354,Z3566⟩,⟨(R u27 Z956 27),Z1770,(R u57 Z2490 57),Z3746⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3946,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z502,Z4072,Z502,Z502⟩,(R (R Z1444 u76 76) u91 91),(R (R Z2195 u44 44) u59 59),Z3378⟩,⟨⟨(R u79 Z806 79),Z4149,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u79 Z1599 79),Z2375,Z3603⟩,⟨Z1008,Z1808,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3776⟩⟩,⟨⟨⟨Z183,Z3994,Z183,Z183⟩,Z1216,Z2022,(R u57 Z3111 57)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4092,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1507,(R Z2274 u76 76),Z3449⟩,⟨Z883,(R Z1656 u128 128),(R Z2408 u15 15),Z3644⟩,⟨(R u21 Z1044 21),(R Z1844 u44 44),(R (R Z2643 u113 113) u116 116),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
