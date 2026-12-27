import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2695898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 10847144912193109426215) (lf 1794255) (lf 7584211047)) (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 3288719375) (lf 14295916691) (lf 1024123)) (node (lf 10182981059645083369476) (lf 11289668611578937106450) (lf 53332555767885) (lf 3162383)) (node (lf 1794203) (lf 35738356244535) (lf 128108474179749) (lf 3293509))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 15906480325) (lf 62129856946257)) (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 16040583343) (lf 990910679573217476) (lf 563017030879117372)) (node (lf 117110136283269) (lf 12148162724) (lf 139103322218709) (lf 3244315)) (node (lf 10335993998) (lf 1581121) (lf 131407277777063) (lf 3293521))) (node (node (node (lf 4764803079) (lf 1490998) (lf 4764803079) (lf 4764803079)) (lf 1044931881915957412) (lf 13893165199) (lf 9445818463007429755056)) (node (lf 97316511015053) (lf 62126769446953) (lf 9076770979996205891734) (lf 141304224751841)) (node (lf 12282175639) (lf 855784546461073558) (lf 712783) (lf 3162407)) (node (lf 55528894308389) (lf 1613893) (lf 136905372803301) (lf 3162467))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 123709085573265) (lf 1859763)) (node (lf 10403094675) (lf 106114751766673) (lf 1117015867454570648) (lf 3195139)) (node (lf 18143619751945) (lf 16845889723) (lf 1859683) (lf 3326257)) (node (lf 125905692565637) (lf 56630687883271) (lf 68726792429613) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 6241787981) (lf 7584210991)) (node (node (lf 756688309946753156) (lf 131955757547606) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449468967) (lf 981902380739747986) (lf 1007675)) (node (lf 12147925139) (lf 12550856883) (lf 12839366271999406669900) (lf 3178773)) (node (lf 14832328853) (lf 4362592303) (lf 1044961022799544484) (lf 3227975))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 8707854109071898083468) (lf 62129789829168)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 35737416622121) (lf 990910679573102740) (lf 141304224653533)) (node (lf 30238247673863) (lf 12148048020) (lf 16980386013) (lf 3178785)) (node (lf 104463940632718) (lf 35738221944865) (lf 9076870068535266394310) (lf 3277139))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 1044931881915941000) (lf 62128917192783) (lf 811091)) (node (lf 936845489248256140) (lf 91882494649641645491191848) (lf 136903762043093) (lf 141304224555201)) (node (lf 118209782161559) (lf 1107989974220062870) (lf 6510321697) (lf 3309863)) (node (lf 55528894275589) (lf 1459212463857246212) (lf 1117024664621465828) (lf 3342691))) (node (node (node (lf 13745036271621) (lf 1835104) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 132505178579089) (lf 16712130775)) (node (lf 14161240211) (lf 132504104607913) (lf 8255152219) (lf 3293443)) (node (lf 17593863929864) (lf 35738222026805) (lf 15436906723) (lf 3178813)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 13429788191944442740780) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 5167947789) (lf 132507192058063)) (node (node (lf 11611021453) (lf 126458870415456) (lf 11611021453) (lf 11611021453)) (lf 11879702695) (lf 50583239802948) (lf 138555311210682)) (node (lf 12147957909) (lf 33538661834789) (lf 12839492374438441812044) (lf 3326229)) (node (lf 120956615032972) (lf 106115691405495) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 26391030841352) (lf 7449747535) (lf 141303419363505)) (node (lf 927837190414786694) (lf 62126769446959) (lf 47834259308566) (lf 139105000063196)) (node (lf 47832446984199) (lf 34638307581975) (lf 16980353229) (lf 3293473)) (node (lf 53330676293649) (lf 35738289045536) (lf 9076870068535266164902) (lf 3277149))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 163831125229612) (lf 53331750395921) (lf 2056439)) (node (lf 1543675923) (lf 97318524493969) (lf 136903762043033) (lf 141303419248833)) (node (lf 12282159239) (lf 4094124083) (lf 141302345474265) (lf 3244331)) (node (lf 99517413531813) (lf 125907840311429) (lf 1941613) (lf 3309933))) (node (node (node (lf 9740061023700435124228) (lf 2031736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 1728595) (lf 16577650871)) (node (lf 46730922074131) (lf 8855234388183685070992) (lf 14832853147) (lf 3178761)) (node (lf 118757524684948) (lf 68723839311925) (lf 55531981545509) (lf 3326269)) (node (lf 56628003282983) (lf 117661570228358) (lf 139104396091597) (lf 116557896908816)))) (node (node (node (node (lf 1409392645) (lf 98967321215016) (lf 1409392645) (lf 1409392645)) (lf 127005875298439) (lf 14027432133) (lf 131957436235950)) (node (node (lf 13758734477) (lf 126459138850916) (lf 13758734477) (lf 13758734477)) (lf 12819226791) (lf 119311307530437) (lf 68726792364093)) (node (lf 117110136316053) (lf 32988906012708) (lf 139103053766869) (lf 3293463)) (node (lf 10403111055) (lf 12953575599) (lf 60480052543558) (lf 3342667))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 14027448519) (lf 9445818464107210014928)) (node (lf 44533509529617) (lf 62125695672361) (lf 135804250415255) (lf 1007679)) (node (lf 10268893331) (lf 34088551759894) (lf 6510272591) (lf 3227941)) (node (lf 1351717) (lf 140750441922736) (lf 128108608659625) (lf 3244383))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 12483674284) (lf 12396644407632502292496) (lf 2056419)) (node (lf 3422740499) (lf 132503030849681) (lf 136904298930329) (lf 1157563658807279808)) (node (lf 1253401) (lf 4228341787) (lf 140752589652184) (lf 3178801)) (node (lf 125906229469349) (lf 125358017388676) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 1062946280693858444) (lf 5839151123) (lf 140754200477912)) (node (lf 46732801155093) (lf 3557187603) (lf 1810525) (lf 3326217)) (node (lf 155037179535378) (lf 11658900736126696767532) (lf 55531914428452) (lf 3178821)) (node (lf 30239724199943) (lf 745551) (lf 139104127393965) (lf 126453501706256))))) (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 10847144907794660253702) (lf 14631420108) (lf 62129856897103)) (node (node (lf 756683911430455428) (lf 123159664394326) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 14698602707) (lf 8389615707)) (node (lf 10268876947) (lf 12282405043) (lf 68725987057749) (lf 3211535)) (node (lf 14698111123) (lf 4362592315) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 13758931085) (lf 62129856946225)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 990910679573217428) (lf 563017030879117372)) (node (lf 1237015) (lf 12148162708) (lf 15101305045) (lf 3277083)) (node (lf 12751945878) (lf 35738356260913) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 1543626759) (lf 116560447045686) (lf 1543626759) (lf 1543626759)) (lf 8560081976655523119240) (lf 16040714383) (lf 1007715)) (node (lf 114910844559503) (lf 62125695639569) (lf 1108004270018969750) (lf 141304224751809)) (node (lf 14429659287) (lf 1107989974220161190) (lf 1576312652178309198) (lf 3211559)) (node (lf 55528088969221) (lf 55531042086981) (lf 132506789388457) (lf 3195235))) (node (node (node (lf 13745036271623) (lf 138551351017536) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 132505178595473) (lf 1728691)) (node (lf 14161191059) (lf 132504104607917) (lf 1117015867454554264) (lf 3227907)) (node (lf 17593863946260) (lf 12550824091) (lf 6913040483) (lf 3227955)) (node (lf 125906229436549) (lf 1468229559387799623) (lf 13429788193594314358828) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 7315529805) (lf 7449927759)) (node (node (lf 1206988890464952324) (lf 136353804124246) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 4228243471) (lf 1744981) (lf 16980599003)) (node (lf 14295408787) (lf 12282388627) (lf 12839492374438441861204) (lf 3227925)) (node (lf 14832328845) (lf 4228341815) (lf 1062975421309026468) (lf 3293511))) (node (node (node (lf 10000375941) (lf 131952670539816) (lf 10000375941) (lf 10000375941)) (lf 216195324652584968) (lf 1695823) (lf 62129789599792)) (node (lf 11745222791) (lf 26941189333009) (lf 1761367) (lf 1153060609606910172)) (node (lf 47830433718279) (lf 1499191) (lf 139103053717709) (lf 3211553)) (node (lf 35736342700049) (lf 292768064666468384) (lf 9076870068535266394278) (lf 3293523))) (node (node (node (lf 2582715319200744800263) (lf 126456051843126) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 385069) (lf 53331750412305) (lf 811059)) (node (lf 936845489248256136) (lf 91882494582086001678942224) (lf 119311441764505) (lf 141303956250849)) (node (lf 12282159251) (lf 9076653868811560468630) (lf 6510223393) (lf 3326247)) (node (lf 10773132750418941878276) (lf 1459221259950268420) (lf 1080992019110461608) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 1867876) (lf 22541666164741) (lf 22541666164741)) (lf 7315234829) (lf 132506252353681) (lf 16712130743)) (node (lf 7748434236364146507923) (lf 132503030800529) (lf 745555) (lf 3318163)) (node (lf 119307280490633) (lf 68723839311931) (lf 1876069) (lf 3244349)) (node (lf 1368103) (lf 118211393151111) (lf 139104396091621) (lf 100065222246416)))) (node (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 7315628109) (lf 132507192058031)) (node (node (lf 13758505101) (lf 131956428636256) (lf 13758505101) (lf 13758505101)) (lf 12819243183) (lf 50583239802900) (lf 2072701)) (node (lf 14295441557) (lf 33538661834773) (lf 123709890978005) (lf 3211543)) (node (lf 14765211796) (lf 12953575611) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 26391030824968) (lf 647239) (lf 141303419347121)) (node (lf 1187857) (lf 62125695688721) (lf 119311441748167) (lf 140754468831452)) (node (lf 10256632912558071889926) (lf 34088551858214) (lf 9298167940976811344076) (lf 3326241)) (node (lf 1297089471455625232) (lf 35738154827808) (lf 9076870067985174806694) (lf 3293533))) (node (node (node (lf 10134610055) (lf 1572928) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 62127843418129) (lf 2023651)) (node (lf 3422724115) (lf 132503030849705) (lf 136904298930389) (lf 1157563659344281824)) (node (lf 14429642887) (lf 4094124059) (lf 141302345441489) (lf 3260715)) (node (lf 95119098552453) (lf 125908377182341) (lf 68727060930661) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 2064508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11611185293) (lf 5839167571) (lf 2039929)) (node (lf 46732801122323) (lf 1466419) (lf 14698569883) (lf 3211529)) (node (lf 972861642219094152) (lf 68723839311917) (lf 59930162274341) (lf 3211583)) (node (lf 30239321546759) (lf 126457663250566) (lf 139104396091565) (lf 117657408552976)))) (node (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 819750800968704134) (lf 15906513101) (lf 131957436039342)) (node (node (lf 918828891648401540) (lf 131956697071716) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 121510599237829) (lf 68727664902236)) (node (lf 12147925125) (lf 32988906012692) (lf 14832853205) (lf 3326231)) (node (lf 12819062935) (lf 12819325111) (lf 60480052543526) (lf 3178833))) (node (node (node (lf 1006706695) (lf 131953475846196) (lf 1006706695) (lf 1006706695)) (lf 128104984289445) (lf 16040730831) (lf 9445818464107210014896)) (node (lf 2951623176328392572936) (lf 35737416605713) (lf 1108004270019068102) (lf 909375)) (node (lf 100615582834835) (lf 105015642841255) (lf 794711) (lf 3260709)) (node (lf 29140078370853) (lf 17181450430) (lf 136905372803303) (lf 3293535))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 12396716465226540220432) (lf 2056403)) (node (lf 5570224147) (lf 106114751766697) (lf 1117015867454570708) (lf 1157561459784024256)) (node (lf 18143619768341) (lf 4501284810151336230938) (lf 140752589652176) (lf 3211569)) (node (lf 125905424130181) (lf 125358554259588) (lf 68727060930605) (lf 3309935))) (node (node (node (lf 84122371432581) (lf 126458065109076) (lf 84122371432581) (lf 84122371432581)) (lf 1433647) (lf 12470404365078758055954) (lf 136905708339416)) (node (lf 46732801122309) (lf 3959873587) (lf 53332555817045) (lf 3178765)) (node (lf 155037179789339) (lf 11658900734477227950124) (lf 59380406452260) (lf 3195205)) (node (lf 56628540203047) (lf 181425459019852) (lf 1080994217999302828) (lf 131951059927056))))) (node (node (node (node (node (lf 155655) (lf 105563317338136) (lf 155655) (lf 155655)) (lf 10847144912193109417990) (lf 1679437) (lf 62129856897071)) (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228243495) (lf 14430134419) (lf 8389615675)) (node (lf 99516071190675) (lf 12550840499) (lf 68725987057741) (lf 3244303)) (node (lf 12550627475) (lf 35738356211759) (lf 1062977070778040516) (lf 3162439))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 15906611405) (lf 62129722499121)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 972894631594852500) (lf 68726725247036)) (node (lf 30238247673875) (lf 99517749035156) (lf 139103322218701) (lf 3293467)) (node (lf 12751945870) (lf 35738356260897) (lf 127008828350631) (lf 3162451))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 1044928033423917192) (lf 1071971074416623758) (lf 1007699)) (node (lf 792713258540826760) (lf 62126769446929) (lf 1108003719927611542) (lf 141304224686305)) (node (lf 100615582834823) (lf 1107989974220161174) (lf 1843297) (lf 3227943)) (node (lf 29140078338053) (lf 46734412128261) (lf 136904835899561) (lf 3228003))) (node (node (node (lf 22541129293831) (lf 1736788) (lf 22541129293831) (lf 22541129293831)) (lf 7315234853) (lf 132506252353741) (lf 1126035161941164210)) (node (lf 12013723795) (lf 132503030833297) (lf 761947) (lf 3252619)) (node (lf 13745371906056) (lf 16845856923) (lf 194620404039779) (lf 3309875)) (node (lf 810742502202318980) (lf 1468220762757849094) (lf 13429734148748914294828) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 6241755205) (lf 7449927727)) (node (node (lf 1207006484530044932) (lf 138552827412566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449600047) (lf 51132995624981) (lf 16980598971)) (node (lf 117110136283283) (lf 837769598330101906) (lf 12839492374438441861196) (lf 3277077)) (node (lf 14832279693) (lf 4228309039) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 26391030841380) (lf 5436465223) (lf 62129655382064)) (node (lf 13892706439) (lf 62125695688745) (lf 5839151175) (lf 140754468946156)) (node (lf 47832447000599) (lf 34638307680295) (lf 14832804045) (lf 3244321)) (node (lf 53328528744465) (lf 35738289143856) (lf 8781695141208057757862) (lf 3342675))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 62127843434513) (lf 679987)) (node (lf 936845489248239752) (lf 91882494649641645491191824) (lf 136904298930391) (lf 141303956250817)) (node (lf 14429642899) (lf 1531963) (lf 53332555735073) (lf 3162411)) (node (lf 10773348923201055662084) (lf 125908377247941) (lf 1117024664621465768) (lf 3195245))) (node (node (node (lf 22541666230281) (lf 1884262) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 1080987069898670284) (lf 16577781975)) (node (lf 1220629) (lf 132504104607889) (lf 1007707) (lf 3326211)) (node (lf 84122707067016) (lf 68723570860085) (lf 59930162520133) (lf 3277117)) (node (lf 30239724216359) (lf 127007486173319) (lf 132507057823949) (lf 105562780467216)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 6241755149) (lf 132507191861423)) (node (node (lf 11610988677) (lf 136354475212896) (lf 11610988677) (lf 11610988677)) (lf 11879702671) (lf 46734747664404) (lf 68727732019293)) (node (lf 99516071190661) (lf 29140480991253) (lf 139103322218715) (lf 3227927)) (node (lf 14765211788) (lf 106115691372719) (lf 56631493189671) (lf 3260747))) (node (node (node (lf 13221798021) (lf 116560312827956) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 909391) (lf 141303419314385)) (node (lf 44532435656713) (lf 35737416605737) (lf 119311441748119) (lf 1007727)) (node (lf 10256777027746147745798) (lf 34088551858198) (lf 6510305367) (lf 3178789)) (node (lf 1297089473536073752) (lf 141300197744817) (lf 132506789404901) (lf 3342685))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 62128917192721) (lf 2023635)) (node (lf 5570207763) (lf 106114751783057) (lf 123709622493337) (lf 1157563659344281792)) (node (lf 14429905047) (lf 8254890043) (lf 1153045214430691536) (lf 3309867)) (node (lf 125905692598437) (lf 125358554316997) (lf 62129722662989) (lf 3211631))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 6107603027) (lf 1153058410315186392)) (node (lf 29138736029701) (lf 3691421747) (lf 16846119067) (lf 3227913)) (node (lf 118757524684936) (lf 68723570810925) (lf 59380406698052) (lf 3277119)) (node (lf 56628540153895) (lf 647245) (lf 139104127590605) (lf 123154966773776)))) (node (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 14027432077) (lf 131407076245678)) (node (node (lf 1216014783430656015) (lf 136354743648356) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16040452263) (lf 121510599237781) (lf 68727664902204)) (node (lf 14295408773) (lf 29140413874196) (lf 16980353243) (lf 3162395)) (node (lf 12819062927) (lf 12819292335) (lf 56631426072614) (lf 3211601))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 14027448463) (lf 8892402629997261095088)) (node (lf 2951695233922430500872) (lf 62126769446957) (lf 972895731106496662) (lf 8188182590)) (node (lf 118207768879251) (lf 100617327796375) (lf 794703) (lf 3309861)) (node (lf 55528357437477) (lf 140750441922736) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 12396716473473078771728) (lf 2056371)) (node (lf 3025491222364862709779) (lf 97318390276241) (lf 1008925627905638552) (lf 3162371)) (node (lf 13745439023113) (lf 12819325107) (lf 140752589619408) (lf 3260721)) (node (lf 99517413499013) (lf 1630279) (lf 62129722466349) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 131955623329876) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 14430150867) (lf 140754200363224)) (node (lf 10182836929063844724740) (lf 3691405331) (lf 68725987057755) (lf 3195149)) (node (lf 1269907) (lf 11658900736126696718380) (lf 130307766132933) (lf 3227973)) (node (lf 56628540137479) (lf 1695949) (lf 1135039063399170220) (lf 136349106503696))))) (node (node (node (node (node (lf 141838207991812) (lf 1245208) (lf 141838207991812) (lf 141838207991812)) (lf 100617059377319) (lf 5436448837) (lf 7584211023)) (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 3154436111) (lf 14698569875) (lf 1007707)) (node (lf 117108257235091) (lf 12148170899) (lf 68725718556749) (lf 3326223)) (node (lf 10403094669) (lf 4362592311) (lf 1062977070778040484) (lf 3211591))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 15906480269) (lf 62129789829200)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 1450033) (lf 990909030104334484) (lf 141304224768237)) (node (lf 47830433718291) (lf 99517749035156) (lf 15101305037) (lf 3326235)) (node (lf 12751913102) (lf 35738356162593) (lf 131407143297191) (lf 3227987))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 1712209) (lf 1007667)) (node (lf 936828446616682632) (lf 91880723694654925561987088) (lf 123709622509781) (lf 141304224686273)) (node (lf 118207768879239) (lf 1107986125593821334) (lf 6510321745) (lf 3260711)) (node (lf 55528894341157) (lf 55531042021381) (lf 136905372803241) (lf 3309923))) (node (node (node (lf 22541666164743) (lf 1753174) (lf 22541666164743) (lf 22541666164743)) (lf 4094009357) (lf 123709085556881) (lf 16712130791)) (node (lf 12013756563) (lf 106114751733905) (lf 6241869907) (lf 3260675)) (node (lf 17593863946248) (lf 1126004372998078618) (lf 15504023779) (lf 3326259)) (node (lf 1026915284316102788) (lf 1468229558850871302) (lf 13429788193594314162220) (lf 92368640737296)))) (node (node (node (node (lf 9798992004) (lf 125354526933016) (lf 9798992004) (lf 9798992004)) (lf 127005875314855) (lf 7315497029) (lf 13503521126143398363182)) (node (node (lf 9731940485) (lf 125359358771296) (lf 9731940485) (lf 9731940485)) (lf 4058562945784431820814) (lf 51132995510293) (lf 16846119099)) (node (lf 10268876933) (lf 1482805) (lf 12839492372788973043788) (lf 3293461)) (node (lf 10335977612) (lf 11732417495893935570990) (lf 1892455) (lf 3162443))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 22542538801160) (lf 663631) (lf 141303419363565)) (node (lf 13892968591) (lf 35737416622097) (lf 5839052823) (lf 140754468946140)) (node (lf 47832446984211) (lf 30239992635415) (lf 16980353237) (lf 3277089)) (node (lf 53330676293657) (lf 35738289143840) (lf 9076843046387410583718) (lf 3178845))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 62128917192781) (lf 67076786634802)) (node (lf 1204243) (lf 106114751783081) (lf 123709622509721) (lf 141303956119745)) (node (lf 118209782145171) (lf 4228358203) (lf 53332488618016) (lf 3195179)) (node (lf 10773348927599370608644) (lf 117111747289221) (lf 1117024664621449384) (lf 3244397))) (node (node (node (lf 9739988966106397196292) (lf 1966192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686285) (lf 1080978823360118928) (lf 16577781943)) (node (lf 29138736029715) (lf 8855301943827497320616) (lf 16846135515) (lf 3350935)) (node (lf 972861642219094152) (lf 35738221977645) (lf 59930162520101) (lf 3309885)) (node (lf 25841275035655) (lf 127008023044231) (lf 132507057823917) (lf 1179664)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 3984911095072614285324) (lf 131407143362735)) (node (node (lf 13758472325) (lf 138553498501216) (lf 13758472325) (lf 13758472325)) (lf 16040468655) (lf 50583239688212) (lf 68727731888189)) (node (lf 117108257235077) (lf 33538661720085) (lf 15101305051) (lf 3277079)) (node (lf 14765162636) (lf 12953575607) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824393) (lf 647183) (lf 141303419314353)) (node (lf 44533509398537) (lf 26941055115281) (lf 119311441649815) (lf 8255299647)) (node (lf 10256777044238822162438) (lf 30239925518358) (lf 794715) (lf 3195173)) (node (lf 1297089473536073744) (lf 12953567408) (lf 136904835916005) (lf 3211615))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 12396716473473078771788) (lf 2023603)) (node (lf 1812127763) (lf 132504104607919) (lf 136903762026649) (lf 1157563659344150720)) (node (lf 118209782145159) (lf 4228341811) (lf 123709823844560) (lf 3326251)) (node (lf 99517145063557) (lf 116561924366468) (lf 62129722662957) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 5704933395) (lf 140754200477928)) (node (lf 46730922074117) (lf 3959857203) (lf 1126020867820241050) (lf 3293449)) (node (lf 118757524668552) (lf 11658630518499585720364) (lf 59380406698020) (lf 3350935)) (node (lf 56627600613383) (lf 745549) (lf 139104127590573) (lf 125353990062096)))) (node (node (node (node (lf 4630683653) (lf 1376296) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652230) (lf 14832738501) (lf 1974385)) (node (node (lf 1216014783430647814) (lf 138553766936676) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226767) (lf 119311307415701) (lf 68727664771132)) (node (lf 14295670933) (lf 32988905898004) (lf 123709890928845) (lf 3195163)) (node (lf 104463940632718) (lf 864796144299327662) (lf 60480052314150) (lf 3244369))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 16040714439) (lf 9445818464107209818288)) (node (lf 2951695242168969052172) (lf 35737416572945) (lf 1108004270019068054) (lf 141304224751857)) (node (lf 10268893319) (lf 135802505322663) (lf 745559) (lf 3326245)) (node (lf 29139809902597) (lf 17181450416) (lf 136904835915945) (lf 3342687))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 132506252353743) (lf 1859795)) (node (lf 10134659219) (lf 132503030833321) (lf 1117012018962530456) (lf 3187075)) (node (lf 18143619768329) (lf 12819325083) (lf 1153045214430691536) (lf 3309873)) (node (lf 125906229502117) (lf 56630687948871) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 136353669906516) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 14698586323) (lf 2056315)) (node (lf 10182981044251920580612) (lf 3959840787) (lf 68725718605909) (lf 3260685)) (node (lf 1532059) (lf 1564735) (lf 130307766132901) (lf 3260741)) (node (lf 10846928735012546469894) (lf 1794253) (lf 1957999) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3a455c52f0d61 0x22be03a88ad80f6 0xd061a086570691 0xca21a4c0f902c5) (w 0xd12458c11b03ba 0x75c19448b38606 0x9cc0c748b58236 0x1a6c3228490916f)) (q (w 0x22ee211809a9173 0xbd445ec0f90635 0x19c0358006917f 0xe340f683329183) (w 0x1cd43a881cd04a2 0x1b7437186df0dca 0x19842d548c3800e 0x4b40b148c58cae))) (q (q (w 0x232630086bc918f 0x3a465c6470669 0x128c01988cd8216 0xbd419a48cf8942) (w 0x234e239849291a3 0x235609c813f001d 0x12f625e86550985 0x2162261c7d90e8d)) (q (w 0x218a3a3c6c30d82 0x1d1e3a388970d9e 0x96246bc6510d55 0x166246cc3930732) (w 0x135c43248db8ac6 0x237e403887111bb 0x238643884d910d1 0x46425148e3900e)))) (q (q (q (w 0x239e3f1879091cb 0x23a643484d510c9 0x23ae43484cf10cd 0x1af2476c6710689) (w 0x74412c48ef8d02 0x23ce108805e91e3 0x1c7a47ac68d06cd 0x195c191471f8fc6)) (q (w 0x23e6389813491ef 0xc7247dc2db04b1 0xa1c19948fd85ea 0xe1c1d842878516) (w 0x23fe17483be8517 0x20ca480c4270d61 0x241643289038232 0x1c62483c5eb0d65))) (q (q (w 0x1ef43cb46eb8dd6 0x1c6612883fb0eaa 0x19e2484c6690cf1 0xc1c191490b8cd6) (w 0x1d5a487c10d121b 0x128a3abc2510dde 0x8341a0491188fa 0xd1248ac3971227)) (q (w 0x192c2bc49178616 0x246e34682589233 0x128a38ac7df0e29 0x14b4201491d8a5e) (w 0xc8a490c51b123f 0x1bbc38d49238606 0x249613682588e37 0x249e29885f10d65))))) (q (q (q (q (w 0x21c4494c4d110cd 0x83c33785b09257 0x24be08f8922925b 0x1302498c503102d) (w 0x174435949338cc6 0x19543318346926b 0x24e6081800e926f 0xd1a49dc5250aa9)) (q (w 0x1474201493d85e6 0x25063268494927f 0x1aba3aac75504a1 0x60c27b49438a52) (w 0x7441244183890e 0x19c41a3448785b6 0x51409d800e928b 0x251e1f488668277))) (q (q (w 0x233a4a4c3870671 0x70418f48cf9242 0x25361c383ae9297 0x3a4a7c2f50635) (w 0x254e08b8951820e 0x1a7a4aac10f1271 0x1a0434e49578d02 0x233e23e88ce92b3)) (q (w 0x5da4adc3870665 0x10842fe495d821e 0x1a3e347866492bf 0x3a4b0c64d0635) (w 0x239c3ea496381be 0x259e307896587f6 0x1b8a4b4c1b90459 0x9d42fe496b8fbe)))) (q (q (q (w 0x9224b6c5850b12 0x25be2fe827104ea 0xfec003896b0f25 0xd141b0869092d7) (w 0x25b24b8c30b0cca 0xbd418c497387a6 0x25de3ef879292eb 0xc924bcc6430aed)) (q (w 0x147427b497b8606 0x17d42c3497d8302 0x2606346866492ff 0x24fa4c1c2f50665) (w 0xcc214493f8a62 0x100c12c800f0bf2 0x6540c0817f01c2 0x60a4c2c93f032e))) (q (q (w 0x23c201800f0d16 0x60e49f89850126 0x964007803104f1 0x65c0ca868d01c2) (w 0x106c20e80c30d62 0xa6c058818308da 0x7042bc40c3927e 0x6841af839e8307)) (q (w 0x1bbc376435f834e 0x1bb618380ea873f 0xfec37d87e10f1d 0x18cc4af46ef811a) (w 0x161c124858904e2 0x19242ba495f83b2 0x42400749858922 0xc0c19189878236)))))) (q (q (q (q (q (w 0x262e30786bc9313 0x13d633284f50d21 0x24324c6c4b70cf5 0x704116490d8212) (w 0x26461848258931f 0x1a6a4c9c11b1245 0xe1c4c149958d02 0x26663248494932f)) (q (w 0x9624cdc68b0cc9 0x1a2c34684030bf2 0x267649f86b30d5e 0xeea4cfc1c10af5) (w 0x193424849a18722 0x21242e9884c9347 0x269e2648674934b 0x1a724d4c2c10761))) (q (q (w 0x188c34e49ab8bb6 0x26be3338676935b 0x174434d49b18b46 0x9424dac5871367) (w 0x1b8c37287518ea2 0x1b8c00349b7800e 0xa441dc49b98dca 0x193424949bb8532)) (q (w 0x5fc0d149bd863a 0x21ac2e9886e937f 0x26a61c389a89383 0x210443789c3835e) (w 0x271e40f89c590a6 0xf5a4e4c06d02cd 0x120c34749cb8832 0x273601a81e48d1f)))) (q (q (q (w 0x1f724e7c3710d3d 0x174431e49d18eae 0x2756091816293a7 0x1c3ea87e30dc1) (w 0x1af4094853d0c1e 0x103c34d49d78672 0x1af414183b093b3 0x1a0424980f713ae)) (q (w 0x49430f81af0a06 0x7ac199864d0672 0x151434983a10db2 0x276e107881e93af) (w 0x275c41989891081 0x1a0428189cf0b1e 0x26464c8834493af 0x263445949dd842a))) (q (q (w 0xdfc1c388331082 0x17433389cf13ae 0x263628186810b46 0x25c24ebc9db1081) (w 0xd400783d707fe 0x125a4b8c5850b0e 0xc0c19049df81da 0x278e281849693c3)) (q (w 0x278e4f180f91065 0x277418483610cc9 0x3a4f2c21504b2 0x82c12c49e7860e) (w 0x26c44c6880693d3 0x12dc2598970931b 0xdfc35e49718cf6 0xa9c31183b713d7))))) (q (q (q (q (w 0x27be4e0869a93db 0x140c34088530d9a 0x27ce0bf819493e3 0x9624fac0f911f9) (w 0x26cc2c249f782fe 0x278a4fcc5030d02 0x21aa4f1c9f90782 0x174c34d49f9878e)) (q (w 0x27be34089ee93f7 0x16942d189e313e1 0x27f6366885293c7 0x26344d889e3100d) (w 0x27fe0ef89e093c7 0xa4500c42107ad 0x95c4b8821a9407 0xc1c1ff86650d22))) (q (q (w 0xd400783d7090a 0x25c602e85850b0e 0x26ce34085031365 0x26cc2c381d912e1) (w 0x16942d1866713c6 0xc6a4b8c6930916 0x273c1b880f90c8e 0x124c322869a9367)) (q (w 0x2816323869a93c7 0xfea503c6430ae9 0x140c4f747938f26 0x26c44c689f093df) (w 0x191434f497192e2 0xc9a4f8c491131b 0xf5a504c6af0cba 0xb044c74a0b806a)))) (q (q (q (w 0x21bc419886b141b 0x250418e4a0f903e 0x21bc4d488409423 0x3e418e4a13903e) (w 0x271c1818833142b 0xec250bc1b905e6 0x199c1a28a1986fe 0x271c429881f0582)) (q (w 0x1b0c42981af142e 0x199c33d84b70d7e 0x21bc2d188071362 0x9624d8c9b10d7e) (w 0x26060e883071302 0x285e42089f51065 0x174333800f1302 0x82c10781b90b4a))) (q (q (w 0x26040eb8a169303 0x19ec25989b1041e 0x201c2d186670372 0x267435f886e9303) (w 0x19da4cec3e90416 0x30c1af49b18d86 0x285e02e861f0a8a 0x19941b1835d0351)) (q (w 0x39c18641a98d1a 0xd76048827881cf 0x12dc107820b142d 0x168c4d883e90cf6) (w 0x1bc40384a178cce 0x286e00386dd0dbe 0x267250ec4550fdd 0xbcc193499d942e))))))) (q (q (q (q (q (q (w 0x1b9437188c0942f 0x1b9630f89c68dc7 0x283c460c5f70b0d 0x1b9410a82591166) (w 0x187c0f586670352 0x12cc33d41a990a6 0x26c44c085a50352 0x199c2d18807133a)) (q (w 0xfa402e85450186 0x55450940c38c3e 0x6a450c80c28353 0x214c16081af0c3e) (w 0x199c2d188071362 0x19da061c99d103e 0x199c43781a98d7e 0x1a061c0c30b46))) (q (q (w 0xeda2d2c6df0dba 0x30c43946dd872e 0x137433d40c392e2 0x122c2d185450cce) (w 0x4a40b340c38186 0x1b963b9838e8dbf 0x16223b9c1810805 0x3d40b4496992d2)) (q (w 0x2606264886692e3 0xbd419b499d90ca 0x30e06188649363 0x100a4e3c53b10cd) (w 0x214a28cc52b0a32 0x13244e3452b8d86 0x284e1f489c6941f 0x12c250fc3d30b11)))) (q (q (q (w 0x13244674a218c9a 0xfc2467c05d07d2 0x3a509c05d1426 0x233c5094a23806a) (w 0x70411740c38186 0x284e0be8192919f 0x1a7a512c0910191 0x28a618d8a278c8e)) (q (w 0x32238ec7e10e39 0xf4c2544a2b85ca 0x28be075800e945b 0x255a518c53b1045) (w 0xc2c3324a3386e2 0x5f40754a358902 0xc2c51cc10b146f 0x1a043504a3b8902))) (q (q (w 0x32c049846c8d43 0x134433d4a3d818a 0x30c2d18667147f 0xcec19e81a68187) (w 0x5b2520c6650677 0x135c33d4a438246 0x27364e68584948b 0x1622523c5f512fe)) (q (w 0xc3400581e507ae 0x291c201868b0cca 0xc342418402861b 0x30c4e3430d948e) (w 0x291e29586768187 0x183a524c1810325 0x11f425f4a4b93a2 0xd941b18664949b))))) (q (q (q (q (w 0x176c1ba869c86cb 0xfec47387b6949f 0x2c614d80b091cf 0xeca528c1230961) (w 0x5041a24a53857e 0x295e1e084a894ab 0x129252cc4390aad 0x192c2bb4a5b88fa)) (q (w 0x132433d4a5d863a 0x29861f484dc94bf 0x298e25886490b31 0x2996356857f0641) (w 0xc82484c4cd1211 0x9c4356865d04da 0x29a6269867894cf 0x16ec535c6cb0ced))) (q (q (w 0x159c2d74a6d8cce 0x962537c6670b6e 0x2422538c391072a 0x120c25d49098d9e) (w 0x29d624284c094e7 0x1a6a53bc14f001d 0x29ee2ba8a798c86 0x167a53ec06d0fdd)) (q (w 0x158c2cd4a7f8c02 0x1dee3f1877a9503 0x79c1904a838f3a 0xd1a542c255060a) (w 0xca2543c05b00ba 0x10fc30d4a898372 0x182c30687189517 0x2a3e324859c951b)))) (q (q (q (w 0x167a548c5670b55 0x18045404a9383ea 0x5dc0138324952b 0x18042cc4a97822a) (w 0xb5c4d082589533 0x18a24d0c3bf05c6 0x190c2cc4a9b8c02 0xefc17188d8953b)) (q (w 0x117c2ae4a9f8776 0x2a8e293855e9543 0xd1414881450439 0x174c34e4aa58686) (w 0x7ac0918346954f 0x5d401281709553 0x199c2db867a9557 0x2abe2dd867c955b))) (q (q (w 0x4441944ab18d96 0xefc17088d89567 0x29c1524ab58776 0x2ae632e8322956f) (w 0x12c255dc2150685 0x1b244a14a8f951e 0x2afe1c88258957b 0x2932560c17f06cd)) (q (w 0x9c1944ac3898e 0x5fc0c94ac5804a 0x2b262f586ac958f 0x16ba492c2931249) (w 0xc144924acb80a2 0x2b361df83230652 0x15ea567c1190949 0x19841904ad19512)))))) (q (q (q (q (q (w 0x2b5623e8ace95a7 0x1a56bc41b0abd 0x19b42d7439f873e 0xd1a56cc5670b6a) (w 0x29c0d34adb8432 0x2b7e0f1832495bb 0xd1a570c29d0685 0x2b8e18188b30532)) (q (w 0x2b96328868d04b2 0x1fea573c66f1165 0x69a574c2c1057e 0x2bae1ce83410536) (w 0x1672576c02d032d 0x19fc3564aef8ac6 0x9b41774af18ba2 0x1ffc16188a885df))) (q (q (w 0x13c02a80c495e7 0x21bc16187ee95eb 0x2be629084a295ef 0x16a257dc3c1006d) (w 0xa42524afd8ace 0x2c061cb834095ff 0x1562581c14102e1 0x25dc3be4b0589f2)) (q (w 0x17644bbc3cb07f6 0x19642c54b078ba6 0x2b3656683ba9613 0x2c2e016827303cd) (w 0x2c245dc02f1175 0x19ac45940b180aa 0x269e33489a6961b 0x19da073c36301cd)))) (q (q (q (w 0x19a452f43638cd6 0x2b562658ad494bf 0x2452587c1110645 0x19ac52a491582a2) (w 0x277633789dc94ab 0x1a4f2c66f13c9 0x1b8400346e98dd2 0x1e37380068dc3)) (q (w 0x942373c74d04a1 0x1d4c128474d8e9e 0x1d3e3b1830084a3 0xc023a9c7650601) (w 0x1e3c1fd43018ece 0x1d963c883fa8ec7 0xfea3b3c79507f5 0x1e641fd478f8f2e))) (q (q (w 0x1e463d5847a87f7 0x11ea3cac7a708f5 0x1eb423d47978f52 0x11ee3d2847a8f33) (w 0x15923d2c7c50ac9 0x1f0c2b247a78f92 0x1eae3e385648f53 0x1c022b2c7c10ac9)) (q (w 0x1f843a047018fc2 0x1e163f087848e83 0x1d8a373c7e10dcd 0x1f8423d47638fc2) (w 0x15963f0856488f7 0x1cda37ec7e30df9 0x1f8c3e647378fc6 0x1b863f186e08f5b))))) (q (q (q (q (w 0x1d923a6c7e30e99 0x1f8c3d447658fc6 0x1bd63ef86f48f53 0x1ce2385c7df0e15) (w 0x1f7c3a247398fbe 0x1df63ef877c8e8b 0x1d3a3c4c7df0f11 0x1f7c3ca474f8fbe)) (q (w 0x1e963ef87a48f2b 0x1dfa39dc7d90e75 0x1f6437f477f8fb2 0x1d763ec875c8dff) (w 0x942003c7d9000d 0x1f643b342518fb2 0x1bde3de86f68ecf 0x1c92387c7bd0e1d))) (q (q (w 0x1ef439847258f7a 0x1e063de87808e63 0x1e823c5c7bd0f15 0x1ef43d947a18f7a) (w 0x1eee3de87ba8f67 0x1e3a374c7bd0dd1 0x1ef43c8478f8f7a 0x1c1e3bb87068f23)) (q (w 0x1c9a39fc7770e7d 0x1ddc3a547278eee 0x1be63bb86f88e97 0x1dc2388c7770e21) (w 0x1ddc39947718eee 0x1d863bb87608e67 0xd02180c7770601 0x17144af477793ba)))) (q (q (q (w 0x1f060e08a5c8f7b 0x1f0e0e089190631 0x1f1617c82f7136d 0x1f1e18f831b037e) (w 0x83c3e4c66f0b5d 0x1f6632d86ae8f9b 0x1f8629087df8946 0x9843f1c40f0e31)) (q (w 0xec248cc5770af2 0x834007495f858a 0x117c2aa49dd926e 0x2c46240800e94bb) (w 0x2c4e161806d0465 0x2afa58ac1c10631 0xefc1dd82d505c2 0x2a9c3238b14957f))) (q (q (w 0x55c57a8346962f 0x17fc35e4b198ce2 0x196433f85b31637 0x2c7e1798334963b) (w 0xa7e149829f0189 0xc14590c0310641 0xa4c12c8a85950a 0x2b341df83bb14ce)) (q (w 0x2c963bc83c89647 0x15dc2ba87630386 0x2ca616083b2964f 0x2cae1948b0b032d) (w 0x29e42bb4b2d823e 0x11dc23a896a94f3 0x2cc6227854e965f 0xc8421282750bf5)))))))) (q (q (q (q (q (q (q (w 0x194432b86ad0d5e 0x2cd64a0831a9667 0x1acc35782711235 0x19a426486789237) (w 0x7c40fb89b6966f 0xc413a81e69673 0x1abc32e83210646 0x7ac1164b3b8d66)) (q (w 0xc0c4f083430372 0xc145428322967b 0xb8416a8258950b 0x2d0609289b8967f) (w 0x166a5a1c37f076d 0x2d162b1860103ea 0x1d525a3c61b0b65 0xcc41c5822d037a))) (q (q (w 0x113c1fd4b49871a 0x17541fd4b4b8892 0x2d2c316853d169b 0x19c092839f0a6e) (w 0x2d3e0b4816300d6 0x18ac2b786b70c9d 0x1ba406a854b0c5a 0xbcc19a838b0eaa)) (q (w 0x70c0f981ed064e 0x8cc11881b9037a 0x2d46076816102b6 0x2d4e118833102c9) (w 0x1ac206bc0d702f1 0xc9c2fd8b558cba 0x65c58580910126 0x2d662ea862696af)))) (q (q (q (w 0x14f429b86bb0f1e 0x2d6e1c587550a96 0xbec111853d1231 0x14dc19a83390c96) (w 0xae4156815b16b6 0x2d7e32d84c096bb 0x2d860b282270671 0x2a025b1c0a90805)) (q (w 0xc145604b6583ea 0xef459f868d16cf 0x59c198823096d3 0x2db6092896a96d7) (w 0x1af25b7c2fb136d 0x18aa578c62715e2 0x1da41bd4b718d76 0x2cbc2494b738dce))) (q (q (w 0x1534224844f16eb 0x1ac0338b710a9b 0x15325a8cb5116a6 0x1536035806702c2) (w 0x2dc25bbc7ab0c9d 0x3c44db4b798a96 0x2d4c0de81c303e6 0x25f25a9c2330462)) (q (w 0x3aa4bec68b0906 0x5f41838485029a 0x2cfc3f54b7b8212 0x2cf63388b3c96fb) (w 0x14dc3c94b7d96fa 0x3c403389b916ff 0xe345a78b5301ee 0x2dc422784490716))))) (q (q (q (q (w 0x2d4e5bd800e969f 0x32c0508b81811e 0x111c5a787f7019a 0x2dac0308b7108aa) (w 0x1fdc5428b3e9707 0x11541108b4f1706 0x1ba45a44b8396e2 0x58c0358067024a)) (q (w 0x2de45c14b4996d6 0x2e1600387169707 0x3c40228b87826e 0x5a40b3823101ee) (w 0x8845428b7c9713 0xdfc5b884551686 0xcd25a1c8651706 0x2e0e2498b7d82b6))) (q (q (w 0x3b40ad8b1f064d 0x70c2ea896a9717 0x1e3c3e885e8971b 0x2e462078496971f) (w 0x4945c68b8f0a02 0x9940f98b8b02ca 0x1a4c11982310372 0x19342a484929717)) (q (w 0x2e2c0af8161066a 0x152c316862b0c0e 0x2cbc2484b8b8a6e 0x70c2b981f3171b) (w 0x2dd25c9c2330462 0x2dd6035806702c2 0x3dc0788129073d 0x58a5cac16902ce)))) (q (q (q (w 0xe7a5cbc12501e2 0x2e545ccc06b00ce 0x14f41fd4b9b972e 0x2e765a5854f0a02) (w 0xcd25cfc5371736 0x1d5c1cf82fb024a 0x70c0de81f303da 0xcd25d0c2330462)) (q (w 0x2e960928ba385fa 0x2e665d28b991741 0xd6a5c5cb8b173d 0x140bc85491346) (w 0x1d5c102837d0d12 0xfec393874b0ee2 0x99429b85d50ae6 0x21241cb8b3c9347))) (q (q (w 0x8cc4d18230967b 0x17542a48b751347 0x18043038609167a 0xc3c2a5862d0c56) (w 0xd125bac3a10d26 0xc0c5d0c155072e 0x151c2494ba78ce2 0x11242278b2f1753)) (q (w 0x193a5d5c39f01e2 0x18ac35a8bad8ada 0x36c24a8b3d0c5a 0x3c40b180d91756) (w 0x2e240358067073e 0x2e2c5ba8537173a 0x2d3a59ec8651686 0x9b41db4b4396a2)))))) (q (q (q (q (q (w 0x2784191803103ce 0xdfc5a188450606 0x1b725a1c8850442 0xc8c01881e704da) (w 0x2e2c422830313c2 0x21941108b3d1686 0x2d0e27d8490967b 0x2cbc4dc80f11751)) (q (w 0x1e4c5c4806b00ce 0x2d3e29b844f0892 0x2aa61168aa902c5 0x153c31684f91269) (w 0x2dd62b8864e96a3 0x2e2a5d4c64d0669 0x2cbc24a4b7996f2 0x18ac2ea85730c0e))) (q (q (w 0x19c0b0854d0c5a 0x15361168231002a 0x268c3a580670409 0x180430485d507f6) (w 0x152c578862d0a7a 0x7ac1a5837f0a6e 0x19c418181550a9a 0x215c42d8b79107e)) (q (w 0x1536349830f035e 0x268e5cd85371695 0x2d444d18b4f16a1 0x187c2a286db0a9a) (w 0x69a2a6cb3d10ca 0x140459849a38142 0x2d5c13b88ba95e3 0x47c3588197094e)))) (q (q (q (w 0x88445dc65d0a5e 0xc9a598c47d0c3e 0x14bc08f81971616 0x2cc61108b311617) (w 0x1fcc297811f16ad 0x22ec5854b3d9662 0x2c2e003870c9177 0x22ea5a7c26d03cd)) (q (w 0x2cc42a648bb88fa 0x6e40768aa88a9b 0x143a554c9e10646 0x1394287c7630f5e) (w 0x19c41818aa89663 0xc9c01a83d89553 0x1acc253865d0842 0x11f4297811f0d5e))) (q (q (w 0x2dac371875096a3 0x9a45b946e3870a 0x2dae0fa859c96af 0x128a2a6c54d10cd) (w 0x158c54c4b79823e 0x2e2e32383329533 0x2d825d5c123097d 0x11c425f812316ba)) (q (w 0x21b45ae866d0926 0x2d145ad84e30a92 0xae4156854502b2 0x17a43038626975f) (w 0x1f4c28084fb07f6 0x26e40f983369763 0x3dc078815b0c9a 0x189c20784970922))))) (q (q (q (q (w 0x14dc29e86bb0f1e 0x1d5c3aa87511762 0x7cc5b74bb18716 0x2d8419c833501ee) (w 0x138c25f4b61974a 0x7d444c866d1767 0x124c32684710666 0x15245b0812302b6)) (q (w 0x5645d7854b1762 0xae415686930a8a 0x268e0a989a2975f 0x2845d8c0910189) (w 0x2ede5d38840976b 0x2e9c4244bb990a6 0xb045dc4bbb90b6 0xf1c5974baf975e))) (q (q (w 0x4a424984970786 0x2d745b085490a7a 0x211415c82ad16b6 0x2ebc44288570dba) (w 0x21942a682c1054e 0xa9c36e884096b7 0x15345cf82c110a6 0x2d025adcb5b10ca)) (q (w 0x2d7619b8b418252 0x2cf25d7c6010c4d 0x1534161861f0442 0x140c4ca454d96b6) (w 0x2d6e15383be967b 0x2ee62a2861f0da6 0x21e45dec681154d 0x174c59e4bbf9102)))) (q (q (q (w 0x218c42d8855167b 0xdda5dcc2c11772 0x2f0e3738bc18ed2 0x1d5c5a54bc586aa) (w 0x1a6c2a7868306aa 0x140c53c4bc78d4a 0x109413c4bc98ba6 0x100c08d819703ba)) (q (w 0x5fc0078b8104b2 0x28405480a70302 0x2e065bd81a70346 0x2f025dcc54d1771) (w 0x113c34183550ec6 0x18b4352869b0892 0x140c5e485d3037a 0x11c40918bb29783))) (q (q (w 0x1eac17d864f066a 0x22643c7866d0eaa 0x182430385370d76 0x2eec2a2862b0c02) (w 0x17642ed854b0742 0x140c0ac86810d36 0x21cc1d0830f1782 0x2f2e5d388509767)) (q (w 0xfec5e6c4350c55 0x2e7c5e54bcf9696 0x124407b83ca973f 0x1e0c5e784750926) (w 0x113c5e08bbb1736 0x2ecc5cf85030a9e 0xe845dc854d061e 0x190c3418b26973f))))))) (q (q (q (q (q (q (w 0x2e7e5cf8864964f 0xf0404781dd006d 0x1244007825901da 0x284053817f0926) (w 0x19c0d381a3165e 0x2dec0aa806100d6 0x115422487ff1712 0x8125d9c8510a9e)) (q (w 0x6f411685770ac6 0xdec033824b0bae 0x2f3c3a587711712 0x2bc41878bb309f6) (w 0xec41bf834f070e 0x227c43181af0766 0x6bc5e0885a9767 0xec41468bc69777))) (q (q (w 0x174c5e081bd0c52 0x2bea5e5c5031792 0x1244177800f01da 0x30414a80a10926) (w 0x19c5c081a7165e 0x2dec0aa806100d6 0x187c11088491712 0x113c22484550fee)) (q (w 0x216c1d8837f0a9e 0xbbc5cb86e285df 0xecc1d8836b06e6 0x140c5dd8bcb10b6) (w 0x2f3a177c30f1766 0xa343ab8bc709fa 0x18a41b58373089e 0x6bc1d983b10c5a)))) (q (q (q (w 0x220443c88550ba6 0x15345dc8b9f05de 0x1a945e2869a85df 0x108c01783d88dc7) (w 0x2bee08f8197094e 0xc3c37184f91659 0xae415682c10442 0x2bea5c0c8730ba6)) (q (w 0xd3c35e4b8988fa 0x21aa5cfc78f0eaa 0x2e06177854d1702 0x113c59385470d35) (w 0x2c9e2e9862d0892 0x21aa5d9c6850d3d 0x122c5c08873164e 0x21d2177c54d05de))) (q (q (w 0x1b8c27c8503165a 0xc3c16082ad0572 0x2cb644285d30442 0x2c9c5e581af1781) (w 0xbbc442888d165a 0x2652177c54d061e 0x54c007454d8ba6 0x55c53b4b27829a)) (q (w 0x9fc14186bc94ef 0x2c6e33f8b1a965b 0x59c11780450b49 0x1b407b80f10ae6) (w 0x11d422d84930922 0x1f2c3e887630f42 0x153c205842f0bce 0x191c3228b829703))))) (q (q (q (q (w 0x1af42ff863e9707 0x14dc3b14bb98be6 0xfea5ddc45b0f36 0x2f164268bc19736) (w 0x1d5c12c86891771 0xdfc1cc839307f6 0x2e9c5e286c7077a 0x2eec15b82ab0a6e)) (q (w 0x10bc22383c3054e 0x2f163b2879c9773 0x59c5e3c045045d 0x196c5d54bcb80ce) (w 0x2cb43568b610ca2 0x23645c1825b0be6 0x2e9c5b4884106fe 0x6b443787ef0d8e))) (q (q (w 0x179c3d6875a96c3 0x2da6130840b059a 0x5642718b6110a5 0x21cc0d7848b0a8a) (w 0x1d8c3e585e696c3 0x2eae130840b1707 0x2ee62a78bb91309 0x153c21785371755)) (q (w 0x9845c04bb99772 0x214c15f8bba9703 0x153c21783c31772 0x2d844398b81130a) (w 0x23641de4b6185de 0x22ec43e4b818be6 0x3c1f584029177 0x196c29881dd0976)))) (q (q (q (w 0x1ab435982790ca2 0x138c46c85f30122 0x1b1c5a883bd0fe2 0x56445d8b7b12fa) (w 0x6b415382210a8a 0x11f42978afa9177 0x22ee0d788bb10aa 0x2cb25a8c2611705)) (q (w 0x2e2e13f827d1716 0xb345dcc6e70eb1 0x2f4600f857a979f 0x2d8417788bb10e5) (w 0x1ab458d863e9177 0xef41bf88d90be6 0x116a31fc84d0d8e 0xe2c1994b1b978a))) (q (q (w 0x192c12e8223179e 0x2c6c20385750af6 0x192c111833297a7 0x2f4a5eac5750af6) (w 0xa9c31f8b8b16d2 0x2da65d383a1088e 0x1e0a5e9c2610bcd 0x2f5e00f83c9073e)) (q (w 0x2f5c2bd81c312d5 0x14dc06881291706 0x2ade1ce8ab697af 0x89e0b38227066d) (w 0x2c6a5ecc01f02d1 0x2f7629b8bdb885e 0x2da629b842f16d1 0x5a40b38bd71081)))))) (q (q (q (q (q (w 0x2da403682b708a2 0x285a5b4c42f174e 0x2da42a74a178372 0x1a2c1f4840296d3) (w 0x15842b1866510da 0x19c41818575098a 0x11f40aa8405080e 0x219458d88411756)) (q (w 0x4dc38d83fa97af 0xbbc5eb4bdf9796 0x2f525ebc537085e 0x2c6c5d58387080e) (w 0x10bc1778bd710a6 0xafc4294bd58a6e 0x2d841778b6917aa 0x167245dc8bb0a9e))) (q (q (w 0x22ec4394b618c96 0xb343b083fa9177 0x1a6c596825f0bbe 0x1a044ab85370a7a) (w 0x9fc13e833896d3 0x2f5e1a8864e97ab 0x2f860d781ad16d1 0x177c29b8bdb0a9d)) (q (w 0x183a5edc6810d36 0x11c5cf856f0b3a 0x3c409b8bcb008a 0x2f6c036816902ce) (w 0x1c5c4ab825f165a 0x14dc3c787db0ece 0x10bc340869b0bbe 0x10bc1fd8b9b0a9e)))) (q (q (q (w 0x1a6c2ef85370a9e 0x40804be38d02 0x1d9c3848717026e 0x5a40b380d10ec6) (w 0x10bc1878bdb00da 0x1a6c2ef85370a9e 0x1c625edcbe30d02 0x97c3408b2d06d6)) (q (w 0x183c2b1864e97cb 0x1f6c38c8b9f05f6 0x3443b387970f1e 0x2da4036816902ce) (w 0x177c5f18bdb17ca 0x14dc34d8b2d04be 0x10bc177868112ae 0x97c3524b698a9e))) (q (q (w 0x177c1e18984973f 0x2f8e1b58bb297b7 0x29ee2ef840714f5 0x402541ca8308b5) (w 0x2f845b44b0b9616 0x167245dc8bb05de 0x9f45404b69808e 0x3dc0b44be18506)) (q (w 0x158c2bb4be580d6 0x125c1e18b2e97cf 0x10d42cc4be98926 0x2f625f6c43317d7) (w 0x3441cf4bd980d6 0x8a40e1816902ce 0x2fc601881e697df 0xf225b4c04516d1))))) (q (q (q (q (w 0x102c5e94bf3880e 0x2fde2b1857497eb 0x25ea5e8c1c317a1 0x116a5fcc16901da) (w 0x21325fdc3f907ee 0x2ff6428883f0d8e 0x2fe60dc822917f1 0x2ffe20684130af5)) (q (w 0x183c126838f0d79 0x1d843ed8b2d059a 0xfec3c786430eea 0x2d445f385770ece) (w 0x13942a48bf917fe 0x1054377438f8a7a 0x70c5c380430176 0x2ffc5ef46ef81a2))) (q (q (w 0x59c0b480d10dde 0x14f41c7806d056e 0xe3e2a4854709ca 0x1bbe33881550695) (w 0xbbc45d838f17f9 0x4a409286e08ec3 0x70c16681670eb6 0x89a3bac25d0452)) (q (w 0x15ec3258bd916da 0x2f2c5ff8b510aee 0x2ec20a808c844f 0x169438186fb013e) (w 0x59c09481250dc2 0x97411481c30eea 0x151c272853d044e 0x1d84113cb8b0a92)))) (q (q (q (w 0x1aca37dc8bb05de 0x20fc42687619702 0x13e4153838f10a2 0x19743574227844e) (w 0x22ec1778226871f 0x104c5a842278df6 0x5a407683288df7 0x1dd60d781b90452)) (q (w 0x1d941c187d51315 0x15dc5f386430e32 0x1bec3ba8b6d97fe 0x22ec17784e50a7a) (w 0x89e11382b50552 0x1dd65e987570fa5 0x2da25c0c4130ae9 0x11f42534bdf8ac6))) (q (q (w 0xb342a380ba97f3 0x1c3437f875d011a 0x34458581010086 0x70c2a4816702d2) (w 0x1414281825d0452 0x4da046c681165a 0x158c10287490dd6 0x3445858bd90af2)) (q (w 0x2cb4117816702d2 0x1a7237fcbcb0d02 0x262a5e5c5e104be 0x59c37f81f50662) (w 0x1f54166806d045e 0x14f43b187650eb2 0x140c187808d0a92 0x2f2c59684fd0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c384408d8d02 0x59c0b480d10202 0xeba080c2290386 0x1c6434c86ff8706) (w 0x6bc29e810116da 0x1414281830f011a 0x1a045e58b2d09fa 0x4062b7864e811b)) (q (w 0x281c34e498b8d2a 0x2db60688b0a940f 0x25e62f089791795 0xbbc45d808d044d) (w 0x17cc0f3408d90d6 0x1b7e03386de844f 0x124a45dc01d045d 0x2e7a5e5c0f101b6))) (q (q (w 0x14f438c4b9f84c2 0x70c035823297b3 0x30061c483b097fb 0x2db2601c225066d) (w 0x8c40b38169008a 0x2e265c4886496db 0x2e22602c53d0f25 0x3b45444c0789f2)) (q (w 0x302e0b482331813 0x2aa60468aa91081 0x2e5c36f89b91809 0x140427d8aa917ca) (w 0x6bc4294aa9980e 0x301608f84a6972f 0xbb43b04c0d88fa 0x21cc43787ef0d8e)))) (q (q (q (w 0x140c5cb81ad0ec3 0xbbc27c8aa9180e 0x301e1c4874c9553 0x1e7a607c663097d) (w 0x2fa422d80f11372 0x1e7e605806700da 0x2616203840b1309 0x10bc4c28be50f3d)) (q (w 0x12f23cfc2ef0a9e 0x304e0918c1187ba 0x1e7e554808d0f3d 0x14f45f44c159712) (w 0x2fa65fe806702c2 0x7b4371853d1725 0x8c45ed830f176e 0x1b8e5f48233037a))) (q (q (w 0x2e5c0d68761035e 0x2341778c151712 0xdcc60347619552 0x214c1d983b117c6) (w 0x29ec22d879d011a 0xbbc554854f085e 0x2e260468c0b00da 0x2a0e5f984071505)) (q (w 0x8b42bd828516ad 0xe245b94b57869e 0x2a0c1a78b57037a 0xecc1d88c0b00da) (w 0x153c2178bfd061e 0x2aa404682ef10a6 0x1b45dd4b579712 0x29ee2a78a7b085e))))) (q (q (q (q (w 0x29ec5b6c30f16d9 0x5745a44a7b97fa 0x192c11283370666 0x2f7420585750af6) (w 0x2ff4217806d1506 0x1fac176863e9507 0x111c5418851109a 0x1af231fcba700da)) (q (w 0x2ff45b64a838d12 0x2d5c2a78a7b0c7e 0x1e7c554808d05de 0x3223cfcb970c7f) (w 0x100c23181a10316 0x32253dc1530142 0x100c5a4c0a908c6 0x29ee53d800f011e))) (q (q (w 0x2dec296851b05da 0x27ae2ff89ea96af 0x6b43f78b5710dd 0x6bc371886496af) (w 0x14745bd8a7a8dc7 0x1fbc43982ed0a62 0x6b45ab86e310de 0x18441f484448dc7)) (q (w 0x1e7a53dc0a908c6 0x2aa43b0863f0dc6 0x22e2046c08d05de 0x1792177c4070816) (w 0x9e231fc78f0fa2 0x21aa371c0910be6 0xdcc4db408d811a 0x23604688668ec3)))) (q (q (q (w 0x1d5237fc36b0dfd 0x16aa3cfc2a9056a 0xee2554c613042a 0x299c5f843b9872e) (w 0xee649189e10772 0x2d5e1c5838d1785 0xad438c85df0d35 0x14f429b83b10552)) (q (w 0x2db65f183870d02 0x2e263388a77097d 0x9625c9c4750921 0x1a343584bbb8736) (w 0x4a41f2859c97bb 0x2d925f4c1f50ac6 0x1e245f44b658d76 0xbb41de4be98f26))) (q (q (w 0x2fec4c28b1a97e3 0x3223d1cb9b0f46 0x46c0074985811e 0x30c10c84c5090a) (w 0x19a40aa8923068e 0x24458c4b1b8606 0xe6c10e825905ca 0x5545868ae3068e)) (q (w 0x29f433482211636 0x107c1ec4b1b8606 0x4345cdc4a3094a 0x118c0634bf38016) (w 0x146c2014bfb8152 0x1a343564bfb97f6 0x107c0178bfa97fb 0x3c09084a3094a)))))) (q (q (q (q (q (w 0x12fc25d805b17e6 0x2fee334847d0992 0x100a5b6c50316d9 0x1e8c2a74c0792fa) (w 0x14dc5e087a38a02 0x2194036861f0a7a 0x29f4030808d17f6 0x23458d884110d6)) (q (w 0x248c07681689637 0x59a5e0cb1b1082 0x19a426484bf0246 0x14dc3c74bfb88fa) (w 0x2fbc1174c0b8a7a 0x2dfa5cccb990dbe 0x2e641fd4b7f8a7a 0x21925ccc5370a7a))) (q (q (w 0x2fbe58d808d17f6 0x187c29e87a31731 0x1e8e1c383b1057e 0x16c25ccc64712b5) (w 0x301a5fdc611128e 0x21ca603c6bf124e 0x16ec5fd8c0716da 0x1e8c0f581f510da)) (q (w 0x11d45a147a38cd2 0x2db632f84c49687 0x214c04687a310d5 0x1e8e5e08b1b17de) (w 0x2c6e23e84c90945 0x2c325e0c56316d5 0x210416081551432 0x2343d1885310de)))) (q (q (q (w 0x286419589c49433 0x2ad453e47a38f46 0x11442a749c58d9a 0x2fa45f7c5011433) (w 0x1fbc29e853702ce 0x21b44e28bb7156a 0x16ec59b886b10ca 0x19a43d186cd0cee)) (q (w 0xb5c12c49c5811a 0x13e44ca4bb785c6 0x27040908b1b17d3 0x2fcc3618873001e) (w 0x21ca5f9c4c908fa 0x16ba4f7c86513de 0x21425fdc4c50cbe 0x11542a74c078a06))) (q (q (w 0x88459189ee982b 0xfbc2604c17966e 0x11f43348bf302a6 0x88452f85cb0992) (w 0x271460b86c313de 0xca23d1c08d0f46 0x2c6c20f83d9006a 0x11f4264811f094a)) (q (w 0x2e5c36686c313de 0x1fba046c7a3011a 0x6b40468b97156a 0xb64064408d8f46) (w 0x27163b88b4a8f47 0xeca4f7c4070ae9 0xa7410d4b9786e6 0xc8a5f9c5af0b52))))) (q (q (q (q (w 0x88c3144b219642 0x3a60bc5771502 0x24c0cb4c19890a 0xb6405380c89837) (w 0x2aee1ce8aba85b3 0x219a60ec11f0645 0x284062408d811a 0x2c841138320983f)) (q (w 0x89e32886570d5a 0x305e2b18601182d 0x186a1dcc6c30771 0x47c1934c218876) (w 0x30965f083b09847 0xf62613c4eb0c9d 0x1241f24c298842 0xf2c3c087d09857))) (q (q (w 0xcca617c5e5185b 0x30ce1c28c3183f6 0x1ba45a081fd066d 0x166261ac7550ea2) (w 0x3a216c431085a 0x30e603b8c3780fa 0x125a15dc2bb0765 0x1a7261dc3c701ee)) (q (w 0x144c2014c3d86e2 0x19e2620c51f187f 0x1792621c66909a2 0x4ca622c6e70f96) (w 0x19e2623c0070e2e 0x174c3144c498d82 0x31363648acc9897 0x3122627c04f001d)))) (q (q (q (w 0x12a2628c4d90cd6 0x17ac3554c538a42 0x315e1cb83ba98ab 0x2b6a62cc17d001d) (w 0x50c25f4adb8cde 0x2b2a62ec4cf18b7 0x17b42c64acb809e 0x28c6518882498bf)) (q (w 0x872630c2130681 0x318e02e829d0b4e 0x5da632c6c71341 0x1b0c33c4c6780f6) (w 0x31ae087819698d3 0x1302636c6bf0cf1 0x5d2637c149126e 0x18b2627caab189e))) (q (q (w 0x121425f4c7188aa 0x4fc0ba4c738cd2 0x2cca63bc07518eb 0x1340bb4227844e) (w 0x50c0b84b3382e2 0x16943bc83ca98f3 0x31f62fb86b098f7 0x161a63fc2e1076d)) (q (w 0x19da640c5ef03be 0x16aa641c6670b76 0x161a642c5a90186 0x170433b4c878ace) (w 0x43c03d816c9913 0x16dc2b385849917 0x2b82647c5d1191b 0x5440074ae18542))))))) (q (q (q (q (q (q (w 0x11f42604c918296 0x325610c8a6e9927 0x321264bc6bf1911 0x326633385b70ace) (w 0x326e33385b70ced 0x235e2f588d7192d 0x29e264ecb3f076d 0x131c4884c9f8372)) (q (w 0x3286148821c9223 0x69a651c5210d65 0x329e1a08ca580aa 0x324a654c11b15bd) (w 0x2e7c1d94cab82ae 0x7ec5b74cad86e6 0x2dbe19c8335174a 0x32be27284eb0925))) (q (q (w 0x23ba658c12d0961 0x1992659c5ff06fe 0xe1c19a4cb58ace 0x32e61b88b16996f) (w 0x128a65dc6cf0ab1 0x257265ec4a10066 0xc1c5114cbf80fe 0x58a660c3290646)) (q (w 0x33042534cc3835e 0x26b64d686bc998b 0x2392663c2a3034d 0x11ac2ad48e589aa) (w 0xca2665c6c51993 0x111c2ab4ccd83b2 0x334622f8402999f 0x1302669c6810c9d)))) (q (q (q (w 0x9d40f24cd58cda 0x33662c184a699af 0x43c0cb802302dd 0x3376360894299b7) (w 0x337e33484c9097d 0x19d2670c08102d9 0x107c2524ce38cce 0xafc1d84ce58946)) (q (w 0x338e2db8ce299cf 0x12fa674c51f0951 0x1562675c4bb00b6 0xfac25e4ced8a4e) (w 0x33aa678c15319df 0x33ce334847d0992 0x19d267ac1530989 0x33de33484cd0d96))) (q (q (w 0xf6267cc5eb0b0d 0x69a67dc5eb0be2 0xfac2624cfd827e 0x132c089891c99ff) (w 0x23641db4d0188fa 0x341605681a69a07 0x341e328865b19d5 0x128a56bcad70d65)) (q (w 0x11942ab4d098a46 0x343630088ee9a17 0x128a687c1d90649 0x17ac5fe4d118902) (w 0x33be0a38cee97fb 0x1622689c2770bf9 0x1840b74d158ace 0xe1c1d64d178246))))) (q (q (q (q (w 0x26ae1b989aa9a33 0x32da68dc5270aad 0x347e0968d1d85ea 0x33aa27bc51709ed) (w 0x16fc33d4d218906 0x3496160862a9a47 0x332693c11102e1 0x18ea694c4690126)) (q (w 0x4440c9463b8c2a 0x34b628184909a57 0x12fa697c1eb0461 0x83c1224d318906) (w 0x34d636289069a67 0xfca69bc6710695 0x14842504d3980ba 0x34f610783469a77))) (q (q (w 0x19c4027805118dd 0x34fe3358a4498df 0x1ac26a0c5bb0351 0x4141924d4389f2) (w 0x1d141024d4583b2 0x352613981e49a8f 0x25ea0c2c18506cd 0xdc41d7436783b2)) (q (w 0x12fc1f78c1892f7 0x23ca60cc66d097a 0x186a479c3ef0142 0xc141904297852e) (w 0xb3c47d4d4b83b2 0x3536337834291f7 0xfea6a7c4730961 0x1c626a8c41309ca)))) (q (q (q (w 0x19d26a9c38b071a 0xa240ff4d5589a6 0x1f326abc5990b3a 0x1b1c3594d598ace) (w 0x3cc07d839e9ab7 0x357e28189f09abb 0x1bb6240810d0dd9 0x1a7400e839f1aa1)) (q (w 0x358618c869f0636 0x2c46b1c1410681 0x1f163e2831a8163 0x5c2566c6c31599) (w 0x846234d6589b6 0xc6c18f82f505f2 0xb741214d67891e 0x12f26b4c07d03a6))) (q (q (w 0x35626b5c149099e 0x19643564d598b72 0x262c1328c449adb 0x35be34f869d0826) (w 0xdd418c82650d49 0xcdc02484b09ae3 0x135c5674d738262 0x35de1818b0e9aeb)) (q (w 0x2a426bcc4f912ad 0x1b40b44a91842a 0x35f633183249af7 0x35fe29285fb0d59) (w 0x1e5a479c07711e5 0x179434e4d818ece 0x361628188d29b07 0x16ac6c3c43f07e1)))))) (q (q (q (q (q (w 0x51403c816c9b13 0x36366c487cc9b17 0xd0a528c3dd14a1 0x19ac33d4d8f8612) (w 0x109c13b85fa9b23 0x365629786ae9b27 0x295a6cbc65b094d 0xe740d34a5781da)) (q (w 0x19bc54840a38146 0x104c204862c9523 0x366e1848ac09b33 0x5da6cec5031451) (w 0x14c45054d9f80fe 0x1acc2c385851b43 0x19026d1cac90cb2 0x2b5a6d2c5f108ca))) (q (q (w 0x131c57c4ad78a4a 0x108c1ec4da788fa 0x109e2138d129b53 0x337a5fac62517e9) (w 0x1b1c4934cdf88fa 0x32163338c849a27 0x32d255dc66f1575 0x19c46554cb58cce)) (q (w 0x235e35f88d69957 0x2eaa479c15311e5 0x141c5ed46258c4a 0x2f6e0d58ce69757) (w 0x25e258ec6511639 0x24044497984ba 0x194c2d84087810e 0xc1c6a240898b5a)))) (q (q (q (w 0xbbe28382ee8b5b 0x23f22d8c0df14e9 0x14041fd4a758382 0x158c0c14d4589f6) (w 0x36ae29489068307 0x1acc504865b19b1 0x336608f852f0d5e 0x196c25380351851)) (q (w 0x47c3578a090d66 0x29f44034dad8a5e 0x364e6c981969b5f 0x1e9c3274db18d66) (w 0x36d60e4831c9b67 0x36de0fb8067045d 0x1476345851d0d5d 0x368e35f85eb1b45))) (q (q (w 0x1aca2b4c5690cc9 0x107c5054db98842 0x11e409384b09417 0x36f62e383629b77) (w 0xcca6dfc4df0ab1 0xf626e0c34f06a2 0x5922c0c0350b02 0x17542ba4dc3825a)) (q (w 0x4bc17e83369b8b 0x141c4ec84909b8f 0x1a7c00f87609b93 0x3f23b0c4930922) (w 0x73a6e5c5a50e12 0x4546334dcd84ba 0x373e08c832298cf 0x340a6e8c4d502ed))))) (q (q (q (q (w 0x46419481d1059e 0x744191830504b2 0x3a6e9c1190652 0x11544374dd58272) (w 0x4bc0988dca9baf 0x14a43584dd9825a 0x1194293855a9bb7 0x9f4144862a9bbb)) (q (w 0x37862638d3a9bbf 0x2e3a6f1c0f90f81 0x3796313862b04c2 0x1a7a6f3c4eb0f2d) (w 0x6ac15d4de986e6 0xccc02281348577 0x17425e4deb866a 0x14425e4ded80b2))) (q (q (w 0x175c38c4def809a 0x37c62bc8577081e 0xf9a6f9c8cb0d79 0xf1424a4df58f1a) (w 0x14fc2a087189bef 0x37ee17b88bc9bf3 0x119c6fec4610805 0x19a435f86749bff)) (q (w 0x380e2e28d909c03 0x80a702c66918d9 0xd1a703c6e90e92 0x16e42d54e09918a) (w 0x1bc2705c567041e 0x1ba439e4e0d8b4a 0x1d140ff4e0f839a 0x13346244e118ea2)))) (q (q (q (w 0xecc1c0879e9c27 0x192c2cd4e15875e 0x260a70cc3371c2f 0x38760fd8e1b871a) (w 0xc726dcc41f1b71 0x9c1204e1f8382 0x9dc0cb4e21848e 0x51c6f7816e9c47)) (q (w 0x19540a483449c4b 0x1ebc2844e278cc6 0x747074e298ec6 0x260a707c3190636) (w 0x354c38c88ef0512 0xdd41b6850709fe 0x181c21786269c57 0x8441f785ae9c5b))) (q (q (w 0x3446e54e2f8cda 0x14e429a87929c63 0x38d6141860e9c67 0x155a71bc11515bd) (w 0x34f271cc4250836 0x4b419a4d3d8cde 0x19bc7054e3b85ea 0x38fe02883f09c7b)) (q (w 0xc8c6608663159d 0x16a2567c1191666 0xf9a660c5ab00ba 0x33d2720c7930f12) (w 0xfc42d94cf587de 0x39160a483469c87 0x25aa723c1f51305 0x18046254e498262)))))))) (q (q (q (q (q (q (q (w 0x393607c81649c97 0x1c625e2cbc508b1 0x1aec19c4e4f8bb6 0x374608b8dd09ca3) (w 0x222729c4e50e31 0x1b41184e5587ba 0x37d61cf8df49caf 0x32c272cc03307ad)) (q (w 0x161a72dc3370c9a 0x11e432749cd939a 0x397e35c864e9cbb 0x12c2730c0e1001d) (w 0x148c2ad4e63988e 0x4b45d48cb09ccb 0x399e26683f09753 0x32f26f0c47d1bc1))) (q (q (w 0x12fa734c52108fa 0x12bc19c4e6b926e 0x15da737caef1cdb 0x5b2738c26304d2) (w 0xdbc3ab4e738286 0xac0c94e7586d2 0xdc468c402b832a 0xbdc17c8b389cef)) (q (w 0x39ee28189b29cf3 0x2d860fa8b6112b5 0x39f61b583730e31 0xbf447cc6e111f1) (w 0x3836706806e9cff 0x2a3e1f08131151d 0x1d42740c1af0761 0x13fc34d4e838e72)))) (q (q (q (w 0x7d47374e858d06 0x55449b84c49cdf 0x3a2632b83209d0f 0x7d41c38e6d16c1) (w 0x13c11b821c9cdb 0x3a2e2818a32846f 0x265a746c6050e31 0xe1c6864e8f83ea)) (q (w 0x3a4e37487489d23 0x1c6274ac11302e1 0x306274bc5d70baa 0x124a74cc1431556) (w 0x15c1f94e9b88e2 0x3a7e5a087509d3b 0xcca750c2f70631 0x3d41e44ea385f6))) (q (q (w 0x155a1e4ca15063a 0x8ca752c523098e 0x28e2753c1bd056a 0x28e6240830b0296) (w 0x49c754c0f102c9 0x70c1e385789d57 0x7dc1f08aee9d5b 0x3ac62a083fa9d5f)) (q (w 0x2cd2759cb4102c5 0xe0c5414eb581f2 0x3ae631088ee9d6f 0x3aee1fd8733036d) (w 0x1a6a75ec34f11dd 0x10bc5e64ebf8a0e 0x3b061428230979b 0x3b0e3a881f31371))))) (q (q (q (q (w 0x1a6a762c2c10759 0xe7a763c68309ca 0x1a72764c1270256 0x1c64765c68506da) (w 0x3b3e20585e89d9b 0xeb2768c25f0e31 0x25ea769c373057a 0x1ec4286497b835e)) (q (w 0x3b5e2a08ed58ece 0x3b5276cc17906b5 0xfc72d4edb881a 0x5ea72dc12d0082) (w 0x1d343a1435986b2 0x1a6c20486269dbb 0x3b741014edf8bb2 0xe241c187549dbb))) (q (q (w 0x2a7654e88c89dc3 0x2322771c4731b91 0x14a43594ee58d12 0x4745164ee78d92) (w 0x3ba60f58338945b 0x166a775c02f032d 0x1da41bc4eed8c86 0x141450c4eef8dce)) (q (w 0xa14146859a9433 0x260c11183189de3 0x2e146f54ef3875a 0x3bd6134862c970b) (w 0x339a77bc30b146d 0x1442624ce78362 0x3bee28189569df3 0x26e277ec1eb1305)))) (q (q (q (w 0x4ac0b24eff81f6 0x1241184f0180ce 0x3c161f380411e07 0xfec3c38ec90962) (w 0x3c1e6578bcd0eca 0x8ca784c1ab12bd 0x3c1a0e1c0130386 0x11cc2498495081a)) (q (w 0x3c2e72084b09e0f 0x12c2786c0210465 0x1ba47704f0f8866 0xd3c13187549e23) (w 0x8c411986e9050a 0x57409583b10766 0x98c1d94f1382b6 0x8c41168161039e))) (q (q (w 0x354463d84909e2b 0x165c31586290816 0x1ba41cf873d1e2a 0x3c4c2588bcd07c2) (w 0xb0407880f708e6 0xe7c1f084b09e2b 0x13945c94f179d92 0x2e4e3c183fb0796)) (q (w 0xf84118803d1a9d 0xd441d64d4f83ee 0x15d278cc75306ae 0x1e4c1e184911aa2) (w 0x3c4c258843309da 0x193c07880f708e6 0x3c5c37489b91e32 0x353c07880f708e6)))))) (q (q (q (q (q (w 0x1b144a14f1b8ac6 0xf0c5c084909287 0x3c7629f83fa9703 0x2f9c1118a810c16) (w 0x2f4e78b87d317a6 0x1e4c11184351501 0x2f8c24784ff0af2 0x158c15482b50eaa)) (q (w 0x3c407b89b90dd2 0xebc0ad8f0e9e3f 0x193c27f83570f26 0x1d543428be306d6) (w 0x3dc23986e91372 0x13a43274f2181e2 0x1ed478c850d09d3 0x2faa791cf170dd2))) (q (q (w 0x11cc78b83fb07be 0x1c642f08be697d7 0x2a32792c1f1044a 0x3c94540822d037a) (w 0x158c340864f05fe 0x49c75584b10866 0x158c23984ff17d6 0x3c9e0d580709e4b)) (q (w 0x32bc2198b5117cd 0x49c75584b10452 0xf1c249840d17a6 0x193a5a8c473092a) (w 0x2f9c48c869505fe 0x3aac25882290866 0x2d4427f8beb024e 0xf1c249840d0ac6)))) (q (q (q (w 0x2d461548473092a 0x3b52791c4731e45 0x1432794cbcd195e 0x12c47648caf0f6a) (w 0x11cc2498495081a 0x3cb61fc850c9e57 0x193c14286970759 0x1ba43a18f19040a)) (q (w 0x8cc09585710dc2 0x11cc75581650462 0xfe41f34f2f878e 0x1e343da8f2b0a1a) (w 0x10340b2812b1d92 0x3cc62398493092a 0x10341878eab1e45 0x3c8e2398493092a))) (q (q (w 0x3cce53e846b0abd 0x3c9443986c51e46 0x103427c861f16a2 0x12ac26f83c70926) (w 0x21a424581590ce6 0x3abc2b18473092a 0xb047928f2896a3 0x124c2068b5110de)) (q (w 0x2d462398495078e 0x21cc79886c51e65 0x21a4239849309f2 0x3c9623585569e47) (w 0x3ca627c8f2f14fa 0x3ca415f8f250fdd 0xf1c24984f91e46 0x56433984ab09be))))) (q (q (q (q (w 0x11cc24a88690916 0x21bc1608f069e47 0xf1c1878b511e46 0x2d4629d8473092a) (w 0x3c1e1fd86f900e1 0x207a791cec91d61 0x3c845e94b5196a2 0x3c6c16082b50552)) (q (w 0x11cc2b18eaf1702 0x2d4407880f7061e 0x12c40338f0297a7 0xeaa781cec9073e) (w 0x814127828506f6 0x56c0ae8ea70462 0x12c42198f0486f7 0x3c0c3c68f1308e6))) (q (q (w 0xeae07880f708e6 0x150478dce351505 0x3c6c3a84f259dc2 0x190c35e4f1b8fae) (w 0x1f741fd8e351702 0x192c5c087649e53 0x1a24307835b0faa 0x1c9c3ab81791506)) (q (w 0xdac34e4f299e52 0x1d4411786430ade 0x1b843a182051e42 0x3dc0ae812b1372) (w 0x3c8615482b501e2 0x1e4c3a884ff17c5 0x13fc341869e9e5f 0x1e7c1608f249e63)))) (q (q (q (w 0x1dac3a1837b1e4b 0x26e437086e90fba 0x5740958ec91d4e 0x124544822e86f7) (w 0x12c42198df500ce 0x3dc076847306f6 0xc3c5a88bd301e2 0x3dc7908f1286f7)) (q (w 0x3ca23b5cbab01e2 0x59c1d383a91e62 0xaa479789b900ce 0x10cc1d582c1056a) (w 0xdec5d5876b0962 0x2f4c07880f708e6 0x14a4595437b96a2 0x2d462a08f1c9513))) (q (q (w 0x207a5e9c5e10d39 0xf0c248437b86f6 0x7d46e3896a9e43 0x10341e38e5b1c82) (w 0x124c24a8dc3195e 0x3cbe2398cb10866 0x37d2799c3871cdd 0x3c407b8f358866)) (q (w 0xce41d382309e6f 0x3cdc36f81f300ce 0x11cc6588f2f1e66 0x396c7834f33825a) (w 0x32bc20683c70356 0x124c24a88c71b86 0x3c1e2398cb10866 0x1d846f4838516dd))))))) (q (q (q (q (q (q (w 0x193c54482fb105a 0x38cc27284ed104a 0x3c5c5c089b907f6 0x10cc2b5856307c2) (w 0x3b409684731962 0x3ccc78380f101ee 0x3cd4658476186f6 0x3c1c07880f708e6)) (q (w 0x1d863b0837b1e66 0x32c43b080491291 0xdee239837b025a 0xe5c1a082a71a5d) (w 0x1d8642888630dba 0x22ca1abc3570ea5 0x2144431866f072e 0x9f41024949914a))) (q (q (w 0x100a544c22f0466 0x3aea5b7c5170a4e 0x58c03684330a92 0x2fac0938eab0962) (w 0x3ab41bd8493195e 0x34be23985631702 0x34bc078853f17d5 0x11cc2b18ead1702)) (q (w 0x34be219876297d7 0x32bc2868f2b0f5e 0x11cc2498495081a 0x58c7648d449d57) (w 0x11cc24985490a72 0xe7c03381649d77 0x141f34f079d92 0x3b2478387870962)))) (q (q (q (w 0x32bc2a083fb0eca 0x11cc2498495081a 0x3cae2398495078e 0x12c479ac049045d) (w 0x2a2279cc12b00ce 0x1b84258874302ba 0x3dc2398f391e6e 0x15cc4ca4f3b81e2)) (q (w 0xd3c4c5869c9e7b 0x1d543078a8306ae 0x1a040db8b2d0586 0x302479d4357837a) (w 0x211a5f5cbeb1e56 0xc9c32e8abd0a76 0xd5c0b34abd9246 0x1ebc3ea82290a1a))) (q (q (w 0x1e3c3998ec91e06 0x15041fd87630eca 0x3c407b84730a7e 0x3cf424843579e76) (w 0x2eac79d847306ae 0x2d965b28e6e86af 0x6f413f8b811bf1 0xce432582fb0462)) (q (w 0x7cc6b980671e72 0x32c47978b651e6e 0x2fac5b2c12d08e6 0xe5c6488ca697d7) (w 0x15ac595811b130e 0x13e41bd881d1036 0x30265f584730926 0x248a653c6c91675))))) (q (q (q (q (w 0x2fac40d8c0901da 0xbf41ac80dc9813 0xfec393839f174a 0x32bc20683c71cb6) (w 0x10cc24984951b86 0xd6609684731962 0x158c78b8b811e39 0x39be2398cb10866)) (q (w 0x1b2478ec5291b7d 0x28c62558a311e57 0x14fc6a98e7117a5 0x191c32583391e5f) (w 0x10cc6fa8d730092 0x28c441684731962 0xd6407b80f11cde 0x19cc2458159025a))) (q (q (w 0x3024518882d1756 0x19cc1bd8beb103a 0x14321bdc1590916 0x49c63d4a318f5e) (w 0x36aa604c12b17d7 0x1a146c14dab8d8a 0x1d8c38c87cb1b07 0x1a1434e4e6f89fe)) (q (w 0x124420789949e6f 0x92c1024f3b8a0e 0x2a246e681cf0462 0x3cfe58088509e7b) (w 0x152476bc6931dad 0x3d0e2c9864e9e83 0xd3c7a2c3511506 0xb0c15b8e6f1bf2)))) (q (q (q (w 0x1a041fd8733036e 0x152423988630a82 0x28c27a0cf4104fa 0x1504518c7631cde) (w 0x39be1d482c1056a 0x8bc13e85491e82 0x2f9400b80210466 0x32bc780840d17d6)) (q (w 0x11cc249837b092a 0x1d0c2a087649e83 0x840968f411512 0x124c2068beb002e) (w 0x12541bd8caf1e02 0x3d0c4774f4188e6 0x1c64518834f06a2 0x6dc16182b70d02))) (q (q (w 0xfec3a587331512 0x8bc13e854908e6 0x3cfc7a3c5410466 0x8bc0f585491dae) (w 0x845f28f410742 0x48c0968beb002e 0x10347808caf06f6 0x3b5e2398493092a)) (q (w 0x594219806b12ed 0x32bc2068ed70962 0xdec2398493092a 0x360e1b58d829daf) (w 0x3c41cf85411725 0x26a5c9c12b01ee 0x5fc00782590146 0x64c016827302fa)))))) (q (q (q (q (q (w 0x28e41f81970652 0xe0c3448f45075d 0x3c4c6e6879f045e 0x2e4c20280a31e7f) (w 0x56c09180ed09f2 0x1ba439e8f3d08e6 0x57407886e10e86 0x4b40958ed701ee)) (q (w 0x218a5c9c30f06f6 0x3cfc42c80a30a52 0x56c09180ed132a 0x1d0c374873d1e7a) (w 0x4b4095815d0dc2 0x1014207853b061e 0x11cc5c984911812 0x3b5c07880f706f6))) (q (q (w 0x2e4e2728eb08147 0x11cc5c98beb0921 0xa9c1de4b938256 0x77c364823311b2) (w 0x2af442488470372 0x3cec1d087611246 0x28c5c9853b08e6 0x3dc076837b073e)) (q (w 0x4ac096812301e2 0x3ce2051ced702ba 0x1cfc781839f1b9a 0x1d860f1800e86f7) (w 0x8bc34485970d79 0x1cf46e6879f074e 0x98c35c83ac957b 0x3c642ca81cf0c9e)))) (q (q (q (w 0x1cf455e82310466 0x2af621986e91bea 0xe9c16087391e35 0x3c1412e82a91b9a) (w 0x59c55e83e11e72 0xdec3c684b10866 0xce40f98df4957b 0x1af25c9c3871cda)) (q (w 0x10cc5c94c09870e 0x21025c9c4730962 0x285c79c4f199246 0x1aec70b4a179ae6) (w 0x37d40fa8339066e 0x12c42198f19142e 0x3dc07880ed08e6 0x8bc6e68230942f))) (q (q (w 0x3b5c0518a169c2f 0x285e2068c7a8147 0x25da051c0a3103d 0x12c40b28433002e) (w 0x152400b81689daf 0x11cc24a84931d76 0x3cee0bf819e9d77 0x12542068caf1dad)) (q (w 0x25da79ec4730926 0x165c19c4f3f8a7e 0x1b241de4f419be6 0x20bc41b883d072e) (w 0xbe47838eb09e8b 0x3b5a783c1c1142a 0x10346578f0117d6 0x2fae2398493092a))))) (q (q (q (q (w 0x10346578f071065 0x2fac2398493092a 0x158c78d4beb8146 0x3c4c5c082a90582) (w 0x14fc2a08ee11e46 0x57437489b91d4e 0x3c1e07884730256 0x3c0c3ea82b51e49)) (q (w 0xfec3b2878f1e2e 0x20ea791c53f1e07 0xb043f48ccb9996 0x158c1d58f25857e) (w 0x12c42198f231702 0x11cc41e85291e0e 0xeae07c883701e2 0x4ac3b58f1f1e25))) (q (q (w 0x1dae5d58f3301e2 0x193c79c86e90ea5 0x12445f1856d0ae6 0x11cc27284ed1d8e) (w 0x1dac25884331e06 0x11cc79983ab1756 0x2d421d5c0f901e2 0x3c5c1ab47539d92)) (q (w 0x12c4219853f07f6 0x3cac41e8bab0ea6 0x19cc1d58b651062 0x56423984ab0916) (w 0xd5e07c883701e2 0x20f42948f251e25 0x3c5466543ab906e 0x19c03683e70fd2)))) (q (q (q (w 0xd5c1bd878d157a 0x10cc41b883d0a52 0x3e407883ab0962 0x7cc1f343ab88e6) (w 0x1e341c38e6d0672 0x11cc6588433025a 0x3e41ab837b0756 0xfea1d5c47301e2)) (q (w 0x14fc2a086811dc6 0xdec41883ab0ea7 0x3c405180f906ae 0x20f21d5c47317d6) (w 0xdec1d58f2b0ea6 0x3e4078883706ae 0x11cc255848b17d6 0xd5e33981590146))) (q (q (w 0x3d121bdce6f1061 0x41bd83a11e8e 0x10345f28dc3195e 0x9f415383c70926) (w 0x1254010822f0466 0x1ac051847301ee 0x1664544437b86ae 0x1c643a684350e86)) (q (w 0xeae117823304fa 0xc7c17b825f1bf1 0x8cc13e837b142a 0x12542068021045e) (w 0xd5c07b806b0926 0xc7a1abc53b08e6 0x3c9a1bdc36f038e 0x5940b1876b8082)))))))))) (q (q (q (q (w 0x2af637c8ec90962 0x125420683c71d62 0x207465784730926 0xd5c051881901f2) (w 0xc7c1b8850c96cb 0x1d8c76487af0042 0x2d9479e854107f6 0x124c24a840d103a)) (q (w 0x206407c8caf08e6 0x3aaa5b2c0a306ae 0xf9c17c856319a6 0x12c40b28041073e) (w 0xfec3c98ec90f12 0x32bc249840d0a82 0x11cc07c8495078e 0xd5c051881917d7))) (q (q (w 0x3c02a834a9997 0x355c414817d0cde 0x8450a82f30c96 0x48c3a58ec90022) (w 0x3ac4096881b0256 0x206c1cb81a3034e 0x3cf4091812d095e 0x10346578b651996)) (q (w 0x206407c8493092a 0x3aec051847306ae 0x28c1ab881901f2 0x2d961b98bd28147) (w 0x31ea5e9c1111655 0xdac5184ccb825e 0x3cda518c4ff0e32 0x360c3a64cd386d6)))) (q (w 0x2a243a187ad8f5a 0xad41608a3107be 0x84119822f04fa 0xefa6c1c40d002e) (w 0x7c438c4e6f8d92 0xeab87be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(21,14765211781),(67,92369178460297),(68,1071984270166769830),(70,8412530502476195242009),(81,756671263690891289),(88,7600914342913118437519),(97,1121523314164293729),(107,155037179535383),(115,100067639189659),(128,4501496501875354517541),(157,100615582834820),(193,463926291520200745),(194,1126004372998078611),(212,1139547611433148648),(225,454889953395122181),(275,9445872512250003497128),(283,1035925232752582793),(296,220455974060076),(323,30239925592079),(325,35737819283488),(331,131957436039345),(335,860283745827127432),(349,292766964148019217),(364,1085481871150817420),(375,68725181653069),(384,15089697890763104739346),(390,23112737947774411899109361344386833404154432815272),(413,100617327796366),(416,104465886920854),(420,382835107532316694),(427,6198650992155781570585),(428,3726634162789846032404),(430,1062946280693858449),(431,864791195691434126),(433,140754200363191),(434,1108009767241474203),(435,1031424932129874068),(445,454899300049461268),(455,140754468700339),(463,224851335888900),(469,133405643189596916995656750354167941365766),(476,76473745596100832851828904),(484,97925795604661681705484313),(509,224306412503116),(531,138554573168781),(534,56631426162767),(573,14351972260597132320786),(579,8560158544446727987336),(606,118761685827734),(609,3285287),(628,441403896880578610),(634,76171403451734880096239771),(635,1126023616599310490),(647,4575211414528975290444),(652,139103053717710),(654,17181941979),(661,141304224751680),(678,68727060865116),(690,213861857525859),(692,9224480048822248685746),(704,128106796458149),(722,213856219611140),(726,1031423831812808851),(728,9076770979995400183955),(786,4575283472122811891761),(797,77380144848956864486310063),(799,33853944789827131569438764),(839,9076816018191838306482),(848,68726725247036),(878,12953510064),(879,247720521641435143),(880,216055242866692),(881,9335137965575863828625),(882,14462535618802949210158),(883,213858904293420),(884,222652312633348),(885,3318039),(886,959366236768223379),(887,968378385771675814),(890,3252489),(891,3318025),(892,3350793),(893,37480832969669508069965873),(894,3219725),(895,68723839295520),(896,3186959),(899,3350799),(901,3252501),(903,3318037),(904,3350805),(906,3252503),(908,3320765255823988736044),(909,3350807),(910,3186971),(911,3219739),(914,3318043),(915,3350811),(920,3318049),(921,3350817),(923,3219749),(924,3252517),(925,3285285),(927,3350821),(928,3186983),(930,3252519),(931,1157562001754161216),(933,3350823),(934,216057927548972),(935,14646976032994075500562),(936,217707194990636),(937,224308761387093),(938,222105241501740),(939,224854020571180),(942,3285297),(944,1031423831544316038),(945,213861052039244),(946,216060075294796),(947,220458121805900),(949,653653801574235836525544808452),(952,3350845),(953,13826097307),(954,307042983687456031321362907180),(955,1040435979809554582),(957,3219781),(958,3252549),(959,3285317),(960,3318085),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,15052948535398095282194),(975,1819489987478298665),(976,3318097),(977,8892267488467496321164),(978,218259904036963),(979,224307217989731),(980,216060880781411),(981,222108194734179),(982,973058653942692927491902128172),(985,3318109),(989,3318111),(990,636377351706831180215142916232),(992,486444288650321940),(993,454900949786730537),(994,18135842856281024290144260),(995,18135842856281025699545094),(996,8560329705973257527462),(998,8560329705973257527465),(1004,140754468700371),(1007,9445872497405791477908),(1008,9445872500154570547348),(1009,32946549349750620708782124),(1109,139105000063189),(1110,689131017068421254),(1111,84122438606985),(1112,12148121733),(1113,1107989974220185750),(1114,12148088965),(1115,95118830026900),(1116,563009333223923780),(1117,184668476852469765),(1118,382838957232504857),(1119,382838957366747161),(1120,9335097462319832473764),(1121,2028384578034299038793861311807492),(1122,1071984270166614182),(1123,391843406298685460),(1124,67077793439806),(1125,67624126308374),(1126,117107988676740),(1127,454892702174330888),(1128,34088551882774),(1129,50583374045204),(1130,10268893316),(1131,1139547611097506012),(1132,12953575596),(1133,60480052568134),(1134,136903761535060),(1135,119305065365528),(1136,119307280253024),(1137,119305065463832),(1138,8302025742199402438809),(1139,192970331111500),(1140,119307280056404),(1141,119307280056406),(1142,968378385771675798),(1143,8389509182),(1144,837769048171552933),(1145,1040449722765156487),(1146,1139515171880190106),(1147,16577372308),(1148,3172948079714691497988),(1149,106115355779241),(1150,30240126828564),(1151,140753663172777),(1152,1139548159443837069),(1153,117108257234996),(1154,84122639433780),(1155,1153060609002873052),(1156,136904298913985),(1157,140754200232119),(1158,1482899),(1159,14295670931),(1160,1013430876867567764),(1161,855784545856962695),(1162,106115154387079),(1163,1107989974219931795),(1164,250093509938992619872183500836),(1165,1153060607593160878),(1166,1139529467276443796),(1167,121510666346702),(1168,14832804046),(1169,12282405012),(1170,105015844151461),(1171,140754468872397),(1172,136903761535062),(1173,119307280253014),(1174,8781695141206178586793),(1175,14295687349),(1176,9297843613625530097688),(1177,9076770979995400429718),(1178,140754468700269),(1179,116010759012502),(1180,84122639843460),(1181,9445872500154570506445),(1182,1107986124788383795),(1183,16980353230),(1184,46733808001044),(1185,139105000104161),(1186,968374537145335958),(1187,127007486173270),(1188,76169005032684441536299062),(1189,454896551270359060),(1190,35738154885152),(1191,32989040254996),(1192,959350843269759108),(1193,117108257235078),(1194,10268876934),(1195,8389361724),(1196,8389492796),(1197,35737819299878),(1198,118757524570245),(1199,508942496181780497),(1200,45633759518740),(1201,83023128215684),(1202,201766424133708),(1203,33854018585810625662386222),(1204,70126147164355522254413862),(1205,3320765255821304053764),(1206,76171182117838041390874820),(1207,76171182140357687318487176),(1208,238708374114467845),(1209,623994323909329235074650570885),(1210,32989040255012),(1211,3689754181594427990020),(1212,68726255132717),(1213,4612122903329531928601),(1214,16980336855),(1215,9335097462319832735908),(1216,136903762026582),(1217,34088551882790),(1218,936845489248256133),(1219,12147925126),(1220,12282404998),(1221,37782953708079925550268453),(1222,68725651431484),(1223,454892702644117542),(1224,9076653868811292082326),(1225,12282404997),(1226,8389492828),(1227,35737819324454),(1228,54431530385428),(1229,9335160511064878760114),(1230,136903760986196),(1231,486444289657053225),(1232,140753663172791),(1233,118210251858055),(1234,8855464076159572877366),(1235,1153058409375523029),(1236,508942495712092192),(1237,563017031214440493),(1238,4612235519708495314993),(1239,140754200363239),(1240,30240126844950),(1241,4612100396326712680473),(1242,70126147164337935236415580),(1243,2140029502323630850052),(1244,218254266122244),(1245,140750441799847),(1246,414377898519330836),(1247,12752216214),(1248,131956697178221),(1249,4169401045560032829465),(1250,1427703210793713745),(1251,1753185),(1252,184665178586136593),(1253,116562259910788),(1254,71335183677961894102401192),(1255,563017029805154357),(1256,201764276387884),(1257,8892402627796626964589),(1258,83015275585556),(1259,127004800630824),(1260,563017029805252677),(1261,127005875298344),(1262,7785350250756039655556),(1263,81919790981188),(1264,12282405028),(1265,563009333223923732),(1266,69823804956922690162450582),(1267,99517815898244),(1268,1040433780048076967),(1269,16040583290),(1270,869261805875994673),(1271,486444291670548557),(1272,563000536661000252),(1273,14765482124),(1274,382836208453320729),(1275,11678351515),(1276,125350030385157),(1277,563017031214735452),(1278,141303956250688),(1279,125906363785389),(1280,130306356584580),(1281,130306356584585),(1282,68726725247027),(1283,563009333827764284),(1284,9445872497403442266260),(1285,121510263562405),(1286,4169419059958408093734),(1287,136903762026593),(1288,382843355278901268),(1289,14765162643),(1290,382835108740366361),(1291,3689767687441614946308),(1292,563003284902903825),(1293,1475820599486753849348),(1294,79172421296209),(1295,8560320698775009263749),(1296,47833453846550),(1297,108312969494662),(1298,936845491127328910),(1299,68725651243059),(1300,563000534983155732),(1301,8892267487367984693388),(1302,1031445275444158597),(1303,63475173264295088192798852),(1304,170159794680888893517279396277449465905196),(1305,68725651284021),(1306,9224480046622218576019),(1307,945853788350218387),(1308,14295687315),(1309,117110270509203),(1310,72543814246061062355009672),(1311,1121531562716487833),(1312,75566940541927565307469966),(1313,84122572750871),(1314,1121531562716471449),(1315,1139547611433074752),(1316,14765744276),(1317,33854018585804027250196524),(1318,1108004270019092630),(1319,563017031214342189),(1320,109411541114962),(1321,292766963879641105),(1322,1121500773102272665),(1323,990910679572062229),(1324,1013430876934627527),(1325,972895731307806868),(1326,9445818456959310561487),(1327,136904768676053),(1328,69823731201487537983512728),(1329,495452589698629654),(1330,77380587633865579530985650),(1331,1153060604975915181),(1332,1153058410315129045),(1333,1121531563320606945),(1334,136905372786913),(1335,1121523316177813670),(1336,106115691372716),(1337,1108005919353659590),(1338,454893802491289620),(1339,118209782145156),(1340,563009333827960868),(1341,1085494518219399313),(1342,79167588868105),(1343,62129319755814),(1344,60480052568102),(1345,7382483003),(1346,125356876406952),(1347,1107994922022486151),(1348,88859811120683203371794438),(1349,131957435981998),(1350,4095641104608263618604),(1351,463918594066268167),(1352,8781695141208258961583),(1353,495452588557656105),(1354,62129320009766),(1355,972877037260972165),(1356,62129320009798),(1357,62129655570480),(1358,508967237945180222),(1359,17181843649),(1360,1153054010859258063),(1361,1153045214162190541),(1362,609136019573621941037767655577),(1363,563017031214735420),(1364,74357830281905344559374511),(1365,118757524684933),(1366,136904701681880),(1367,1153058409979633880),(1368,1121528813870391512),(1369,12148048025),(1370,17181450385),(1371,8781474434586324025489),(1372,16845807764),(1373,127005875388591),(1374,1012661249297576467108089462788),(1375,140750441865361),(1376,137451705688242),(1377,1108009217821417622),(1378,12147826821),(1379,14765482132),(1380,1153060609606951141),(1381,9076843046387410083975),(1382,1139547607875887252),(1383,118761551470745),(1384,815232903663099972),(1385,15235195044),(1386,968391031027835033),(1387,1153060607929024717),(1388,8892371100950437871782),(1389,1040432131183132807),(1390,104465349918865),(1391,1031423832416747653),(1392,1108016912255041711),(1393,1107986125795221654),(1394,9335183005420965167254),(1395,1040435979809628310),(1396,1080943079768596521),(1397,12282355862),(1398,120957353230469),(1399,56631627399206),(1400,508960089911697440),(1401,9298239956233342033961),(1402,792725353370058887),(1403,131951059410985),(1404,9335065929974743187604),(1405,1026941675615436981),(1406,9076870068535266418886),(1407,7969952822021810364549),(1408,106115154362518),(1409,118759537975444),(1410,140752589619293),(1411,37783101318059662709923844),(1412,1130533264211607716),(1413,3099287203109908037636),(1414,1121500773102297238),(1415,12148162713),(1416,117112149426308),(1417,508929300297359377),(1418,454896551270432809),(1419,4612194980714644938793),(1420,64986515114354796263473287),(1421,1121517267924459668),(1422,1130530513351917630),(1423,98410451886102),(1424,12148162693),(1425,9445872501802294223016),(1426,1747442840008957956),(1427,14429642884),(1428,508942496047636512),(1429,1026941673467609236),(1430,8187682863),(1431,3136320334185749331972),(1432,558497486722416716),(1433,118757524668551),(1434,382843355748802580),(1435,140754200223957),(1436,31131979875570177766735876),(1437,9445872501804106162344),(1438,563012082607071317),(1439,106115355779217),(1440,1787959290313760772),(1441,53332421550148),(1442,508963389520142377),(1443,609139043400997661833436709030),(1444,1085481321462112396),(1445,1837530776884428881),(1446,15053052130835049431118),(1447,1026918033095172228),(1448,27381129292),(1449,118209647788164),(1450,139104060407987),(1451,2361467001750143008812),(1452,508967237811044429),(1453,17181450289),(1454,14646962519995230396420),(1455,9261373529272213880982),(1456,463909248888660009),(1457,119860458823823),(1458,563017030409134125),(1459,137451705688245),(1460,56631425687559),(1461,463924642386993193),(1462,1108010317332922518),(1463,15101305038),(1464,62127776194608),(1465,4575067281746565644332),(1466,4501460462632102674469),(1467,14905518706793661481010),(1468,990910679573217461),(1469,14429888659),(1470,2287643990609495269397),(1471,26575904844),(1472,454917444139106381),(1473,37480832969667857997201452),(1474,212944427136656475319624056836),(1475,3173083187703512612868),(1476,972895731106373764),(1477,3691388975),(1478,27808430148951558582222852),(1479,37480722248671019093557292),(1480,490942942623146004),(1481,215427258907647428805622120452),(1482,15089819488501457166344),(1483,562985690770808864),(1484,67624327634982),(1485,8412688192243149996164),(1486,15053052124237241425952),(1487,68725651152941),(1488,1108003718786638002),(1489,34088551628819),(1490,34088551653395),(1491,118210453495989),(1492,391851654649405465),(1493,68726255427661),(1494,4501496501875354673202),(1495,62129655570512),(1496,792728651904958600),(1497,68725651243067),(1498,792728651904909447),(1499,132504104681649),(1500,167679415926828),(1501,105015642800300),(1502,68727060865084),(1503,9298185950420471021628),(1504,463926291654434857),(1505,2361457992901419450412),(1506,3542180230654153293840),(1507,184667377475059719),(1508,4612194980717128228900),(1509,414377896640176147),(1510,7583948848),(1511,33852284393686771224117264),(1512,486444287844851717),(1513,1026941673467609241),(1514,30239858483222),(1515,549493036112388155),(1516,3579073716051450904620),(1517,292768063391211537),(1518,139104060407995),(1519,56631627014151),(1520,56631627227183),(1521,68725651284027),(1522,382828510462550021),(1523,59380540940324),(1524,14832083052),(1525,3726674696288017489945),(1526,6913015887),(1527,436895898266763281),(1528,1153054008711561361),(1529,609136625549358428175966994566),(1530,1639378441399312433),(1531,59380540940356),(1532,990910129817288852),(1533,74357498235999620187865238),(1534,1153060609002873019),(1535,55531578957860),(1536,35737349513248),(1537,2029367050631890780169),(1538,990909030104334517),(1539,9297978721614351212598),(1540,67077591801911),(1541,27179884620),(1542,990910129817288885),(1543,1108004270018814102),(1544,118761685434439),(1545,118761684787223),(1546,508960090381090833),(1547,508966138433806377),(1548,1040450275608019076),(1549,120960037585041),(1550,14295670962),(1551,792713258406576263),(1552,131957436063918),(1553,117110136520868),(1554,3800484178484821090336),(1555,67076786708530),(1556,130307430326404),(1557,1468220762757849127),(1558,1643868844672458756),(1559,33853944789819434383802372),(1560,463904850171019311),(1561,463906499438460975),(1562,2089231806845254059076751080964100),(1563,761188611106349190),(1564,92918531629193),(1565,454914145603756037),(1566,563017030878896181),(1567,1013431426489106636),(1568,123709890928846),(1569,140754200223897),(1570,33853944789819433645621292),(1571,1992356458997280194564),(1572,1139547611433017560),(1573,563012083211083824),(1574,1139534413736353940),(1575,972869339001831570),(1576,1139547610023387289),(1577,9335065929974743072916),(1578,9445872513900143747292),(1579,17181450423),(1580,10402971780),(1581,1108004270019068057),(1582,1108009217821393049),(1583,8892375604549394137252),(1584,855784546259615879),(1585,131404995559591),(1586,139104395731127),(1587,972877035583185029),(1588,1139547611432943809),(1589,120956547858565),(1590,1139547611433148632),(1591,7969961814377993674887),(1592,508966138030718993),(1593,1121515068900688019),(1594,118757524570247),(1595,118757524643975),(1596,118761685459092),(1597,3689691126247949647876),(1598,1139548160047939757),(1599,106115624181905),(1600,8892375604550803300525),(1601,140754200436967),(1602,9187550532977523703905),(1603,1062977070912282788),(1604,1153058410315260133),(1605,84122707042437),(1606,1121526065091354820),(1607,1121523316177797229),(1608,12282159236),(1609,9076770979996407218326),(1610,9187519006128649724039),(1611,1139547611433148645),(1612,1121527164602982497),(1613,140754200355045),(1614,106115624288401),(1615,743162665241452636),(1616,1035925232349929606),(1617,1153060608667295957),(1618,104464813047943),(1619,76472970819353782246613160),(1620,125906229543045),(1621,7969961830873688367239),(1622,563000535318634528),(1623,6107602964),(1624,391858252256043033),(1625,16040583293),(1626,9224493560170953719986),(1627,35737819299862),(1628,4612194980714980483113),(1629,1121520017039098049),(1630,990910679573217413),(1631,118758598451333),(1632,9076870068535266394247),(1633,436884899660742676),(1634,8117526774613701460102),(1635,131404391637142),(1636,1153054010859290769),(1637,247614304797868550980628430852),(1638,125906229469332),(1639,123709823844433),(1640,1085491219885859020),(1641,68726725025851),(1642,8523368657784919343254),(1643,1067452079008948356),(1644,1153060608197435573),(1645,990910675546194053),(1646,139105000169697),(1647,136903627808918),(1648,761192459732680849),(1649,1153058409308528856),(1650,972894631594926228),(1651,436884902143926289),(1652,8302007727800557535380),(1653,1108004270019068039),(1654,140752589619405),(1655,972895730904801415),(1656,118761685901447),(1657,136903627808903),(1658,1108012516356276359),(1659,1121528813937500375),(1660,9335137996365948010660),(1661,1139543212782297220),(1662,104463873458311),(1663,9076766473647597731975),(1664,139102651064473),(1665,12953452716),(1666,113812205387911),(1667,138003206561927),(1668,1013428677710069908),(1669,1085491220020134093),(1670,68727060881470),(1671,1031423832416919700),(1672,990910679572709523),(1673,139104395829441),(1674,1044962122512498852),(1675,972861642083852297),(1676,35738154885168),(1677,123709555343565),(1678,35737819324438),(1679,391848905400557593),(1680,1108005919353659527),(1681,1121531562649387177),(1682,508967236401635369),(1683,118759403757718),(1684,1085480221950484616),(1685,120958427021465),(1686,563003285440184388),(1687,213861052022855),(1688,1108005919353659542),(1689,8560329682331811217544),(1690,1139543212245655772),(1691,7932955736241568268438),(1692,126457663250599),(1693,9335065929974743187652),(1694,1040432131183288470),(1695,1121523864859762841),(1696,1139547611433148647),(1697,139105000063069),(1698,1837521980522930254),(1699,14647174191377277050886),(1700,810740302977540228),(1701,125906632220841),(1702,1040435979809603750),(1703,3800421139084214607879),(1704,224307687694414),(1705,3320765255824324354092),(1706,9445854497302006997205),(1707,88859848212345678522023942),(1708,1040457421293019305),(1709,1139543212715376833),(1710,1842018980395655174),(1711,563003285440069692),(1712,309521884936805635531355602950),(1713,104465886920857),(1714,74961665921338909469622420),(1715,230282539526668469289428901894),(1716,8560068465856640852101),(1717,1013428126947401881),(1718,140754468831459),(1719,2535603291678992921266053890555941),(1720,563000534513369133),(1721,391858251249369095),(1722,9187437930889862357145),(1723,12282405017),(1724,14832083004),(1725,184665178586120209),(1726,116010624778388),(1727,633901773896658352168423366828),(1728,27204004159657838140555282),(1729,11419096709591488517494840943821032655660850921477),(1730,563003285574426644),(1731,131406002446470),(1732,609136625549358436973200851078),(1733,824251650810216583),(1734,4990047236500344315675665480597638),(1735,1107989974488637606),(1736,136904768684215),(1737,1080994217999433876),(1738,140754468946133),(1739,1130524467044843668),(1740,62128648724528),(1741,137451705688247),(1742,4612122914324513988628),(1743,972870438513442949),(1744,1139532215988297893),(1745,9335174030110970650836),(1746,77380587593332632860598448),(1747,1139534415213011092),(1748,125357547167876),(1749,139104396026081),(1750,1153060608130326709),(1751,83572547723273),(1752,9445872508401713119380),(1753,15053092659383337893938),(1754,454892702778163205),(1755,463893304023654407),(1756,140754468577477),(1757,47833453633555),(1758,1153058409979240617),(1759,77380403053827703919247512),(1760,33539064520742),(1761,391843405828882440),(1762,508962289807368260),(1763,47832447107091),(1764,563017029335531597),(1765,1918569481602930360324),(1766,10773348927599706152964),(1767,117110136520857),(1768,1013427024415490181),(1769,959372835650085017),(1770,84122774061188),(1771,131947905556497),(1772,3209981195393813356548),(1773,139105000063201),(1774,140753663434957),(1775,62127776063527),(1776,1139534415213011140),(1777,3984951630216428855321),(1778,307043285955912527111399260236),(1779,1801487135586017298),(1780,563017029805154349),(1781,84023517582450822507331602),(1782,118761685573767),(1783,118761685328007),(1784,279804977871408416812245041188),(1785,60477300727830),(1786,3763487110841554223108),(1787,382851053470777349),(1788,391854952915779628),(1789,382838957635182617),(1790,1013429776953213073),(1791,123709689569425),(1792,9335174030110970544343),(1793,1121522215793647785),(1794,1139547611097399511),(1795,30829305680793252013326340),(1796,74357719601440899416244374),(1797,9076870067985376010409),(1798,885524789128048197636),(1799,247606143699950350403966746630),(1800,17531416839961858464342022),(1801,1139547611433017559),(1802,14905261978522136944672),(1803,88255274414892394825711620),(1804,495452587550883862),(1805,30240126918694),(1806,56628540252207),(1807,454892702778335252),(1808,1044931881915957381),(1809,130306893258900),(1810,972895727280881799),(1811,968389931113570457),(1812,3542193746401240399948),(1813,37782363340203725060235317),(1814,7584186447),(1815,8560329705974398263431),(1816,1918569482702643314692),(1817,217709812572236),(1818,13503521126143398363185),(1819,1031423832416788613),(1820,130307229155533),(1821,391847256133115929),(1822,1071983720276615337),(1823,117661570228361),(1824,3763541157889266212870),(1825,609138438938087858917432672390),(1826,9076766458802244731033),(1827,463904850171043881),(1828,222855504085979446974875844612),(1829,563012082741321776),(1830,382835107062530056),(1831,309519165997544756920166334510),(1832,61026586640406),(1833,3431445720266246045740),(1834,1071984270166507591),(1835,216195324652494865),(1836,116561924366485),(1837,391843405828792327),(1838,549493036447842323),(1839,53881573204018),(1840,85222151471236),(1841,215426352397745645625091866628),(1842,140752589594832),(1843,9187491977934352736390),(1844,9335065929974877429893),(1845,9076770979994393690262),(1846,463918594737496105),(1847,139103321989296),(1848,55531914371117),(1849,118207768854664),(1850,1842007985816510510),(1851,562985691240636464),(1852,31131795439656287464644612),(1853,4612122914324849532953),(1854,37782252628212986168188974),(1855,25993934493259411985842180),(1856,436884902143983641),(1857,161082346160172),(1858,68726725238869),(1859,1108003719122182310),(1860,16577372324),(1861,563003285440045109),(1862,279808000370424894123485380652),(1863,463906499438485545),(1864,563012082741026871),(1865,162179173105668),(1866,118761551241366),(1867,34156176249234388490338350),(1868,127008090284185),(1869,116004651442196),(1870,126457663250575),(1871,17531453733450004876681220),(1872,32989308690468),(1873,34088820334630),(1874,123709488275664),(1875,454899299512557576),(1876,382819713698390024),(1877,2089311044680134223620899460161575),(1878,454917444138770437),(1879,463926292795170823),(1881,14646962510098753290244),(1882,382843355748802585),(1883,7382507579),(1884,563012083143811134),(1886,68726859210811),(1887,563017030879060045),(1888,283753167957860360),(1889,143617668984422448746939432964),(1890,508942496182009897),(1891,8389492827),(1892,1842020078028251140),(1893,68726724976693),(1894,309517654139239919536151314476),(1895,13429788191944442781740),(1896,27203708975711765798461486),(1897,563012080190865453),(1898,4575224926977527496780),(1899,2028463815869400595801986396504084),(1900,698235057715145910666859528210),(1901,4575224926977527496773),(1902,30829748429675369062522886),(1903,563017031214809165),(1904,222105711403052),(1905,563017029469773901),(1906,62129319690299),(1907,139104060448961),(1908,91813382119446),(1909,120959500714117),(1910,67627347927078),(1911,4575080794195117850668),(1912,56631426015279),(1913,19647332235249081842548777),(1914,508950742452011053),(1915,945856537129287827),(1916,9076766473643772420231),(1917,68725986992188),(1918,91813382119477),(1919,14647097629632178044934),(1920,391835709247488007),(1922,12027736546106338050089),(1924,508942496181723153),(1925,252566972055261712116812529670),(1926,310774765319159813),(1927,47834259382294),(1928,2398360480549229871108),(1931,123616465476733266517180420),(1932,12147916854),(1933,980482364800457493232830758956),(1934,77380587624853981223354520),(1936,454914145604223053),(1940,10231648936810477264425593746595332829818315440146),(1941,76473708689113433368961176),(1942,12839492374438441771084),(1943,2535603288355037334744369166016567),(1944,68725584339004),(1946,319778115947659271),(1949,104466155225230),(1950,3689740674640413638676),(1951,3689740670795545878532),(1952,463909798443147286),(1953,4501505510174120886311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695898,get4 s2695898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a6a3cd470ea1 0x5c7864eb186aa 0x3c0e1cb87769d77 0xd12783c2190b5d) (w 0x4c45d4f0d94e2 0x4c00e82329177 0x28403a805e9e27 0x3c7e05f806e9e2b)) (q (w 0x3c8e4918c4d108d 0xc7a155c2ab0ea1 0x8ca792c1bb06de 0xe745dd4f2784c2) (w 0x179a799c7771777 0x7043e0831f04d2 0x3ce646c83ba9e6f 0x3d1642489a11135))) (q (q (w 0x2134328865d1e19 0x3d1469a85f70d5e 0x226a7a2c6c90d66 0x3d127a3c84918ca) (w 0x2fc7064f458a52 0x2fe12f82670466 0x1d4404f81bb0632 0x37d4723838d0716)) (q (w 0x1e0c1e583f5080e 0x3ec4dc87051aba 0x230a133c2f501e6 0x162a3c1c2f50376) (w 0x7043c14f498bee 0x3d2e050805e8f07 0x1d4475587451511 0x1dfc1e54f4d845e)))) (q (q (q (w 0x1dfe206850d0f62 0x15923d8c78f0f55 0xf2c4bb877907be 0x10343bf86970c9e) (w 0xae415687508d2f 0x141c27f87929e9f 0xaae15b82aa9ea3 0x21a215bc529111d)) (q (w 0x14a442c4f538a52 0x9f4706822e9eab 0x3d5e4dc87510556 0x3cb2750c36d1d41) (w 0x3d5c1164f2d87ea 0x7b43a84f579672 0x285c24a4f59845a 0x6fc47e4a178926))) (q (q (w 0x1e7c7ac4f5b81f6 0xbd418c836f06d2 0x3d1e7a3885a9eb3 0x3cb21bec37d06b5) (w 0x2e0c3e885390f66 0x32bc7928bff0bce 0x70423984930f82 0x2e0e0208f348bcf)) (q (w 0x12c4022803d045d 0x3b6c24a4b839706 0x3ec4bb4f358926 0xebc15f81b29ebb) (w 0x6ec18b8ee1075a 0x33463458cd09ebf 0x21ac7a98c550ab6 0x3d8620288690d8a))))) (q (q (q (q (w 0x1a2c2014f5d9eba 0x12447b08ed49ec7 0x14fc2a08f351eba 0x21cc43784730a76) (w 0xfec5ff8f209ebb 0x3ec079839f1ecb 0x3d740e085e71706 0x179e239853f0a82)) (q (w 0x21627aec9071e8d 0x3d747b3c6c50d8e 0x3da63648c569ebb 0x3d74449885f109a) (w 0x117c05881a69ebb 0x156c1cb814108d6 0x214445488970da2 0x13e47ae8863102e))) (q (q (w 0x119466840b18926 0x33467a3855b18aa 0x223c42c85eb1ab5 0x35b42c54cd199a2) (w 0xfec6ae8b830372 0x11cc66882b70bd6 0x13e42488f610782 0xade2398f6719a2)) (q (w 0x217c42681411e89 0xade15b88131126 0x225c668c6d11341 0xadc43188511152) (w 0x14ec29f85410162 0x26e43e740b188e6 0x2ffc1e382f91e6e 0x7042498495063a)))) (q (q (q (w 0x14fc2a08f64856f 0x7045c182b71aba 0x28c23985e70162 0x18b42a38ed48163) (w 0x32bc792840d171e 0xb045e68493092a 0x179e207862c856f 0x35223e7cd991da9)) (q (w 0x13943e74d49805a 0x179c1fd47cf979a 0x103c5c745e79696 0xc5c1d9854b0c5a) (w 0x179c6ae8b830376 0x11cc15b82c1179a 0xc5c5c14d6d8a6a 0x35142a48d5d0766))) (q (q (w 0xb045e68d6d0922 0xeb26b6c473056e 0x1aec2078b8f06de 0xb045e68d250c5a) (w 0x35747af8b829b33 0x101c1fd878f0e66 0x1f3c248853f1b32 0xb045e682b71ada)) (q (w 0xade05880a308e6 0x14fc2a084731e69 0x3cfa6ccc53b1adb 0x359279bc0fb0a82) (w 0x3cfe1df86c90282 0x21027a2cf2b1019 0x103c31682a71e7e 0x12ac2458f37080e)))))) (q (q (q (q (q (w 0x11843b94f3781da 0x1fac364855b0326 0xa9c1618f3f108e 0x13e476a87cf080a) (w 0x214c7a28f370922 0x122c3398d9901da 0xadc05184730956 0x2c42a0853f0a76)) (q (w 0x162c13883b69b33 0x8c279bc4950782 0x5b4030807b15e6 0x3c0f08f3701da) (w 0x19bc3bb83450616 0x15414d821d0ace 0xe5c1a081a703d6 0x205c44f88510282))) (q (q (w 0x11cc15b8d9910c6 0x1ee058861f0146 0xf1c6a882f9073d 0x124c24a87c1063a) (w 0x10cc73142b78382 0xadc1e382f915e7 0x7042398495063a 0x366617b8f56856f)) (q (w 0x2f9c276864f0bae 0x10cc6fa83fb0ac6 0x3ec1e18c470962 0x2e0c15b8d5d01e6) (w 0x1432731c4730382 0x12445ff84e51c66 0x35744dc87b51cc6 0x2e0c15b80fb01e6)))) (q (q (q (w 0x11cc058807b0382 0x14ec3bf407b8146 0x3d6c2498495195e 0x3d7c7ac40b188e6) (w 0x169439489b90dd2 0xbd46b980b101e6 0xd6a3bfcf5b08e6 0xc5c461838b0d12)) (q (w 0x167a461c2f50376 0x398e0fa8e470d76 0xde4125809f017d 0x398c3d3864f06aa) (w 0x101c4618319017f 0x14fc2a0817907f6 0x11cc17a81b504ce 0x16943b487291aba))) (q (q (w 0x1b8438180070e46 0x1ae46d9426781e6 0xd5619b833503ea 0xc641aa84af017d) (w 0x10240da81791186 0x1244272850d1e5a 0x35743da877f04ce 0x1c8c2d287690e52)) (q (w 0x3cc3708703000e 0xbd46b98f5b0162 0x14ec051807b08e6 0x2ffc272850c8163) (w 0x12441e18b50817f 0x1ed40e08473017e 0x351479040bf9aba 0x26e405f85391c66))))) (q (q (q (q (w 0x70447e80f31aba 0xbd47ad8d730162 0x25da03dc47300f6 0x124c28380b18a82) (w 0x2fe2398495195e 0xdd413e8f4d0755 0x8bc119864b05ee 0x6fc00b831d063e)) (q (w 0x32bc28380bf0002 0x2fe2398493092a 0x123c351840f18f5 0xc545c183130c8e) (w 0x99e07980fb08e6 0x2e0c4dc8af31ea1 0xc4e07980fb08e6 0x11cc18a82670922))) (q (q (w 0x35743a94267817e 0x255a1d5c0bf06ab 0x123c1d58b83062e 0xeae03d80bf08e6) (w 0x1a8e21981330961 0x357400383fb0e2e 0x1c5e07980fb08e6 0x17940fb83e114fd)) (q (w 0x1a04327869d0f4a 0x11cc7a8878f0fa2 0x1c5c2a0850709ca 0x141c18981bb062e) (w 0x99c1d5849109ca 0x11cc03d80a3017e 0x193c2f08d98817f 0x12c46fa856317ce)))) (q (q (q (w 0x1c5c62383f909da 0x2e0c15b80fb01e6 0x11cc05f81c11756 0x12c205fc07b0146) (w 0x140c28386971996 0x124c24a8caf0636 0x11cc17a8d731eb6 0xbd46b9807b06aa)) (q (w 0x260a0fbc0bf08e6 0x1d540f6898f04fe 0x3cc1b683750dd2 0x7dc0e088fd0632) (w 0x2fc17a8f5b1ae6 0x20da03dc47300f6 0x2dda05fc84713c2 0x1cf20fbc6b50c02))) (q (q (w 0x11470b83cb0f02 0x421984b1007a 0x25da133c00112ee 0x19642c242b7803e) (w 0x21046bb88068627 0x211c362884c86ab 0x28c1aa88328757 0x16d42c2435580f6)) (q (w 0x1c5e0978ba28d2f 0x12c23bfc2fd1cbe 0x5c11783e7065e 0x1dfc327839f0042) (w 0x1e062a084730f56 0xe7c0108017045d 0x39bc42f48c39b8e 0x29fe3578f671126))))))) (q (q (q (q (q (q (w 0x2bce1608f131b95 0x385a5a8c01f1be9 0x2e8e0f98b778082 0x4c40f98b770961) (w 0x7925bbc7370dc2 0x7cc1cf4c7b8bee 0xe1c38b8b929997 0x366600f8dd91727)) (q (w 0x1f5478982b50e99 0x7b4579860f1b96 0xce46f982fb03e6 0xeba731c387066a) (w 0x9445b9872f0366 0x3c6c3d2864f0d12 0xaa415a82bf065e 0x4c00e8f13045e))) (q (q (w 0x398c0988af31bb2 0x15041c387171cda 0x1ec1aa8d6d08e6 0x159c34b40a38146) (w 0xaac12e8bce8d2f 0x3c1417d873917aa 0x2d446b98b831746 0x7c2398b770f0e)) (q (w 0x1eac3c583e68557 0xaac397c0050efe 0xaae257854108e6 0x3c1417d87391e9d) (w 0x2bce3c38d731746 0x7c2398b7716a2 0x1e3c2ee862896a3 0x1eac3d287511e9e)))) (q (q (q (w 0x1dfc0f686bb0716 0xaac5a88dc70e2e 0x35b42a0853f08e6 0x1dc41be87568557) (w 0x193c39287a701ae 0x189c15c86b503ee 0xdf455c8a7e86fb 0xa9c0f68331065e)) (q (w 0x4c00e8f13045e 0x3b546ec84130812 0x3b405184b11066 0x150429f807b1ada) (w 0x1a4c1aa849109f2 0x193a197c4730442 0x1ea4344837d85f6 0xae43c3878b0eaa))) (q (q (w 0x478983e717aa 0x2ddc5798df48e4b 0xcb46f947258e4a 0x1f6c33f860f0c9e) (w 0x1e1c3c58a7f0f52 0xf9c11782a717aa 0x4009801d1e26 0x2f5412e875094ff)) (q (w 0x2e8c78282fb0e72 0x37d43c38d731706 0x15043928a7f16ee 0x12bc239849109f2) (w 0xd546b680a3065e 0x1cbc110807b0d26 0xcbc23983550a82 0x3764258432f8442))))) (q (q (q (q (w 0x11cc197801f0556 0x28c03d83551ada 0x372a155c2210d26 0x7d46e38a8f1176) (w 0xd5c03d8d6d0556 0xaae110869306aa 0xcbe6e388bb01f9 0x372a155c53b0555)) (q (w 0xbec7584725803e 0x29fe196864e8e5f 0x311a1aac22106a9 0xf470b4ab981a2) (w 0x1cec21984b1008a 0x3f4384870d0ec6 0x3902579c0050002 0x2ae42588b518866))) (q (q (w 0x1d9437586a296ef 0x7454487430e92 0x2bcc5bb80030026 0x2dde1cf87528d47) (w 0x1e4c1cf87a50efd 0x14fc2a0826707f6 0xd54110807b08e6 0x26544394ba3803e)) (q (w 0x123c1558ba3081e 0x1af415c8e349747 0xbec1968f131bf2 0x1f6c3bf864f1b96) (w 0x1e3c3d281f303da 0x141c7a88711065e 0x1ec23987530d02 0xcbe11084e506ae)))) (q (q (q (w 0x11cc24884e51da9 0x26c59f8d028eff 0xca40bf802d04e6 0x101441e8d2b032e) (w 0xcbc40b88630efe 0xaac110807b06ae 0x124427c853b01da 0x150423983551746)) (q (w 0xdf6342837c8eff 0x2e0c6a7873b1b99 0x11cc07e8dcb0e1a 0x1c36110835700f6) (w 0x2a7a39dc923108d 0x35dc4268ba38da2 0xa5467e800e988f 0x77c0f18b3f05e2))) (q (q (w 0xca41db8305060e 0x187c686837f161e 0xa565e9873b188e 0x214c14a89231005) (w 0xadc24884f91066 0x14fc2a086811dc6 0x88403d835708e6 0xbc629d877f01da)) (q (w 0x371c54788bb16ed 0x21cc3bf82f103ea 0x35dc41f42f18556 0x1ec4188357100a) (w 0x7d43c0477f8442 0x1e3c3c0c8c30f12 0x150434087531ea2 0x1254657850704ce)))))) (q (q (q (q (q (w 0x11cc431877f0926 0xbc4155822100f6 0x1dfe15383b68557 0xbcc32787a51ea1) (w 0x1a040888b0f052a 0x5441a0429589f2 0x8b400781eb0f4b 0x278415381090372)) (q (w 0xe5c36e8ca91246 0xa54401880f0606 0x9bc63542958442 0x15412c800f076e) (w 0x69c14d817f02fa 0x5041cb83410346 0x13e414a8801105e 0x1e3c133878084df))) (q (q (w 0x1ec23987531ea2 0x1a0411085410a7e 0x125413782958a0e 0x1ec1ab847311a6) (w 0x150429d82ab05e2 0xbc429d8d6d0442 0xaae0f88f0484df 0x1bcc378874d0f0a)) (q (w 0x8cc55c806f0962 0x8c2178cb83045a 0x34403784b10556 0x1bdc38780fd000a) (w 0x1cd439e87850dce 0xdcc1d482f1039e 0x103c2a786a50362 0x1ec1ab82b7080e)))) (q (q (q (w 0x140c5f185350a72 0x34b400f826f0442 0x7cc39242ab88e6 0x25da178c7170672) (w 0x1a9229ac5350a72 0x101c207854f074a 0xaac6ec82f10a6a 0x11cc2818d2d003e)) (q (w 0x9bc110835700f6 0xbc6160862c8557 0x4ce09987ad0e25 0xdcc4d58d6f0459) (w 0xe241c18ee1057e 0x164470b88ef00de 0x34c258864f0b2a 0x1e3c579870d1c62))) (q (q (w 0x1a0477186a30a82 0x1cfc239807b0a7e 0x9bc1ab87530df2 0xb0451845358442) (w 0x14d478982a9056a 0xaac23982b70922 0x1a0477185410a7e 0xcbc24842ab84de)) (q (w 0x15041558d991cda 0x9bc110807b08e6 0xad416081328557 0x360c11984b10552) (w 0x36140018021002e 0x124c283849504ce 0x1ec13782ab195e 0x2c4239822106ae))))) (q (q (q (q (w 0x124c2838caf092a 0x1d52058c4730556 0xa5424a4133870a 0xaac05884730926) (w 0x2c429d80a28163 0x12c2051c22104de 0xdda058c231007a 0x2f8411642679ce2)) (q (w 0x390438c826f9d56 0x2e0c71884b10866 0x1a9434285730bc2 0xd5c03d8f310d3e) (w 0x12441e38bab0442 0x372a14ac0a308e6 0x15b45c1864f01a6 0xaae2768ec70ae6))) (q (q (w 0x15b407e80d30c9d 0x1a043a989950e22 0x1ec2398491078e 0x234c051822106ae) (w 0x20345e98836856f 0xa2414288ee865f 0x1a04596822d09db 0x193c2b18e408a6b)) (q (w 0x1406880d30962 0x158c54445398d02 0x4009801d1d5a 0x1c4429c86a381fa) (w 0x11cc2a087530e96 0x1ec051850709ca 0x14e615b822106ae 0x193c17f826f0ea9)))) (q (q (q (w 0x158c2bb86950bc2 0x1c3634a8bac84df 0x12c434e857304dd 0x193c17f80d904ce) (w 0x3af43aa42678ac6 0x8b416189791c6a 0x14d4544820500de 0x1c34327869d0ae2)) (q (w 0x99c72084b101b2 0x1e3c3ed8681000a 0x1a741a8830084cf 0x2e0c2b885730c9e) (w 0x1be43b88267073e 0x150434087530e96 0x141c29c8495078e 0x1ec23982b709ca))) (q (q (w 0x99e051822106ae 0x1e7c21981ef0161 0x1c2438787630dce 0x2652058c0fd1b96) (w 0x2c40698681175a 0xa541e383730556 0x11cc469849117c6 0x28c5d5807b06ae)) (q (w 0x262c2ba41ef8442 0x1a8a14ac56304de 0x3902155c70b0e8a 0x9be002878f04de) (w 0x3643868e7d0d39 0x1a0429a826f0962 0x3645468f0a84df 0x3b8432786bd05fe)))))))) (q (q (q (q (q (q (q (w 0x11cc13781bd0ae2 0x2eac2a0878f0d02 0x9be00284e50146 0x34c25882951c81) (w 0x14137849501a2 0x2eac2a0878f08e6 0x99c0f784e50146 0x1a741b5874e84df)) (q (w 0x2e0c2b885730c9e 0xaac24a83c71372 0x1504340879304de 0x1ec23981ef09ca) (w 0x99c0518bab06ae 0x14fc72041ef8442 0x12c40fa8b5084cf 0x11cc002812f1b8e))) (q (q (w 0x139405181ef1756 0x11cc5c18b7684df 0x28c1e382b704de 0xadc1378b76852b) (w 0x3cba155c0a3078e 0x12c432383390866 0xaac0988d7303e6 0x2eac23982950ae2)) (q (w 0x3ca214ac0a303de 0x7bc5d584731aa6 0x6d405d42ab8146 0x1d545e7873105ff) (w 0x1ca417f82cc8603 0x35c391871d0eba 0x12c4198830106b6 0xaac219842f086e)))) (q (q (q (w 0x640e188bb03da 0x192c2b18dcb0026 0x1a542f085d30d32 0x1ec2bd85791706) (w 0x884272850306ae 0xa5424a82b704de 0xb3605181ef08e6 0x3f42588d2f0e11)) (q (w 0x1254166801d1bb2 0xadc272826f052a 0x8841ab807b08e6 0xb3605181ef1756) (w 0x1cac38f8ed90e99 0x12c419883af0366 0xaa415f82ab0866 0x158c6e581c31176))) (q (q (w 0x1ec2bc8b830c96 0x139428182cd06ae 0xa5424a826f0442 0x178434a81ef08e6) (w 0xadc34c80a30ba6 0x262c17d80b08387 0xd5c2f081c3003a 0x13941668bab00f6)) (q (w 0x125415b826f0442 0x28c0f78473052a 0xdac1b980b08387 0x12540e18a0717a2) (w 0xadc272826f052a 0x88403d835708e6 0x2c616680a31756 0x9ac22b8f1f0465))))) (q (q (q (q (w 0x6f45f38df11232 0x2a040f88eab013e 0x6d432786b50d12 0x1c1c399879b0ac6) (w 0xfec3b18e410dea 0x10cc29d853f0f26 0x124c06980d10962 0x8841ab8473000a)) (q (w 0x34e05183c3078e 0x205c42881411291 0x20fa0dac8331e46 0x3abc0da88311246) (w 0x14fc2a087931372 0xf1c1e180d30a76 0x28c110835700f6 0x11cc24980ed0162))) (q (q (w 0x99a069c4730922 0x371c25881f50866 0x6d62398005025e 0xce40de838d1bf1) (w 0x35cc0f98b8305f6 0x15043c989b90262 0xf1c1e181b50a7e 0x28c23980d30922)) (q (w 0x15ac5e9881681a7 0x28c06984f90162 0xcba0dac22106ae 0x13e42b5835700f6) (w 0x88429d80a301a6 0x28c2b581b5194e 0x20cc11080d309f2 0x34e429822100f6)))) (q (q (q (w 0x1b6a0dacd771081 0x39245c941bd8be6 0x14fc05183c70786 0x34c1c387170a82) (w 0x745ff41c386aa 0x12547318ed51bb2 0x39b438b81c30922 0xd5429f8541070e)) (q (w 0x1ec23980d30a76 0x2c4051822106ae 0x28e07c849280f7 0x3574058c2f51ae5) (w 0x70e36888fe81a7 0x170c0ea85ef0b0d 0x122c795883683df 0x9ae47d83b684cf))) (q (q (w 0x35fa137c30511f5 0x23ec48d8d4b0d1a 0x39bc47f82cf14ce 0xeec1c888fa852b) (w 0x3e440142ab877e 0x34a166c82f056f 0x23c01b40d388e6 0xbfe2b981cc806f)) (q (w 0xc0640b89cf1001 0xeb2197c5b91a29 0xd5618c8e0f04ba 0x1d521abc5950405) (w 0x3a1c8c36906de 0x158c2bc44578296 0x14e62fb86ac8a6b 0x1ac404880930bf5)))))) (q (q (q (q (q (w 0x11cc6584695832e 0x1ad61b583ae8d47 0xcba383c5d30af5 0x23c0cb432f83b2) (w 0x1c3e05380c48e1b 0x244a388c06302cd 0xb7c12c471f828a 0x4b479e472585a6)) (q (w 0x2444fb435986b2 0x3a39ec1970326 0x20b4431874f922a 0x99439a81cc8f03) (w 0x8434e85a50ae6 0x3ad418d831f0c8e 0x1ec07c812b024e 0xd5e1ab864e8f37))) (q (q (w 0x12523d6c1d913c1 0x5fc13548c3881a 0x19740ec869484d7 0x1e6a34ac3230652) (w 0x71c18c491386e2 0xda43aa491986de 0x2f40d949499c1e 0x262e302862a92f3)) (q (w 0xec24e7c3031a79 0x9624fbc3850562 0x1ec40f4a8f958e 0x74447d8d029573) (w 0x2bce1918329060a 0x74404d865d1201 0xca40cb83230d2a 0x123c5684695916a)))) (q (q (q (w 0x203c40985d313f6 0x203440183670386 0x2f5c1bb490181da 0x255c1e585e10ada) (w 0x15b63408491132a 0x22d4568cc590325 0x26e401c856d09f2 0x1d8c3c9876f0ef2)) (q (w 0x150429f84730f1e 0x3dc07880ed1dc6 0x14ec55c86811202 0x52c45a800e9203) (w 0xe7c42e8039139e 0x1d4c07880f71e2e 0x11cc4808805107e 0x123c38349019572))) (q (q (w 0xca440781b913f6 0x70c40980ed199a 0x64a4e7c681101a 0x13e41bf8b0f84d6) (w 0xe7c024856d0672 0x4b465880f101ee 0x14ec55c8473139e 0x1e3c3b7875301da)) (q (w 0x150448087630ef2 0x15b629f86811dc6 0xce47978d0f10b5 0x35cc02482f30c96) (w 0x32c407880f7073e 0x1d4c2b68805025a 0x2ae423980ed1202 0x15b63408ee30a82))))) (q (q (q (q (w 0x744480c8d904d5 0x2ae44e7c3290326 0x2dde239849309f2 0x23640d280530345) (w 0x38fc11f40539202 0x17fc10885b307da 0x343435e884b1203 0x2b4c74483b706fe)) (q (w 0x213402981d105b6 0x12ac423800f0386 0x42408d874f0d02 0x15b429d8b771572) (w 0x1af448088108e9f 0x354c5698e891a1a 0x14c12d81d105b6 0x22d44e78109001e))) (q (q (w 0xd6440681c31026 0x14ec55c84ab0e9e 0x1a0477185410a7e 0x11cc2b6849309f2) (w 0x3c0a88ae280a7 0x7440bf817d04b2 0xca447b88b50326 0x744744474f89f2)) (q (w 0xd041ce839b04b2 0x3c1068151068e 0x1d3c480c1090236 0x20141ac883f0606) (w 0x11cc2b6849300a6 0x2bca029c8331572 0x250c34a456d81da 0x218c7aa83230cba)))) (q (q (q (w 0x15b6076856d10b2 0x205c14ac6c90529 0x52c3c04695901a 0x313442883031e1a) (w 0xca447b81d103ae 0x1ec34a83590e76 0x23ec07088f48e77 0xc0c36e81d7001e)) (q (w 0x225c05f8915072e 0xa5442840bf908e 0x234c15387ce81c3 0xa5466888a90dba) (w 0x15b439d80bf01c2 0xd6455c853b00a6 0x14ec029856d0d2a 0x8343d240bf9572))) (q (q (w 0x1a56181890081c3 0xd6441f873b9246 0x2ae42b680bf100a 0x20f205fc0530a76) (w 0x12ac05f883104ce 0x14e029853b0ce6 0xcdc35c838d06ad 0x1b2415540bf866a)) (q (w 0x8e446a816c84cf 0xca40eb81d11a06 0x14e0298ab90222 0x8e603c813f02d9) (w 0x8da029c05310a5 0xedc0b68207041e 0x8de1cb81411ac6 0x2362029c0531065))))))) (q (q (q (q (q (q (w 0xd5e1dd83bf05b6 0xaf43e7456d8d92 0x1d4c1e2860f0922 0x1d94370874d0fba) (w 0x12410187430e96 0xce42cb828905f6 0x11cc2588df3066a 0x1c5c2a0853f0a76)) (q (w 0x2af21e2c07b070e 0x1ec239848f078e 0x3c407b839e8c1f 0x234c3078ed68e9f) (w 0x3b8c23987530a7e 0x1834518460f8d02 0x4b440347819a1a 0x1f3e78c8053078a))) (q (q (w 0x125234ac6951005 0x27e2307c4730c1e 0x183c4208ec90f5a 0x234c20683fb0d2a) (w 0x3b424a85410a7e 0x103429d8ed508e6 0x12542a0853f11a6 0x201a307c47301da)) (q (w 0x1f3c076860f06b2 0x1af21accab900a6 0x1e4568460f8c12 0x6d60da83588d2b) (w 0x5b23e7cbbb1ac5 0x7c24884f90d2a 0x48c6ec801108e6 0x16b411c800e8d2b)))) (q (q (q (w 0xe7c00883c710d6 0x234c24a840d07f6 0x1c5c55c84730d2a 0x14c1e28131070e) (w 0x14fc2a08359036a 0x2102029c3590222 0x158c5c041b586ce 0xd9e0ec8d1486b3)) (q (w 0x20ca1e2c1af02d1 0x2a2c705405380a6 0x2b422d6c66f1ab2 0x362c0a0816d00fe) (w 0x125447ac0ed0d2b 0x5b2480c4f908e6 0x2404248494381da 0x99418c490188e6))) (q (q (w 0x1af431183ac939f 0xdc434e8a4f1dc2 0x38d41d649f98d02 0x3e44034a318d7a) (w 0x14c2398495157b 0x156a480c8411202 0x207a568c6c508be 0x2172480c07b1202)) (q (w 0x193c1798d3d19a2 0x26fc12c47ab8f56 0x9ac0d14b779776 0x1e025c0c39704d7) (w 0x28c434e831f0ae6 0x96c1b889f90d7a 0x8343e7885306fe 0x40c00789150e3e))))) (q (q (q (q (w 0x13e43408695021e 0x14c76a840d091e 0x1d943ea878f0a76 0x14fc4808541081a) (w 0x1c7e59683ac8d2b 0xdc4076823710a5 0x8de029895711a6 0x21cc4698f5311e9)) (q (w 0x8de34a853b046e 0x14ec2a0853f1db5 0x8de11b88408d2b 0x201c29d8beb00a5) (w 0xf2c008800e8f03 0x1de40a8814b0f02 0x15043408ee30ec6 0x8417f47818a7e))) (q (q (w 0xdc434e831f04ca 0x1f3e5c0880485ff 0x22843eac6090c51 0x34f46ab8b2d0f56) (w 0x1a64179864b1bf2 0x1e6c1e4837506da 0x3cf40008021095e 0x1e043e78beb0796)) (q (w 0x1d2c3c784730a76 0x150477187630ef2 0x1cfc24782ff0a7e 0x240411b86810ea6) (w 0x9aa1e4c07b00a6 0xe5c5f58f3d0246 0xbfc1e48859101a 0x8dc29d807b091e)))) (q (q (q (w 0x1d4c39f80530d02 0x2c1c409426b9202 0x203440280fb19a2 0x28c46989950602) (w 0x14fc29d830f04d6 0x1a4c11b89010a82 0x9ae23980530d02 0x9ae13586951201)) (q (w 0x9ac23980a3100d 0x331a135c053046e 0x1f342d58a8b073a 0x21343688dbe85ff) (w 0x1a643aa8b2d0faa 0x1e6c41f837506da 0x1e3c3408f3d1226 0x2fac27c840d1daa))) (q (q (w 0x211c40182cd0146 0x12ac245823704d6 0x14c187867308e6 0x24042a0853f0a76) (w 0x3d4211bc07b103e 0x124407980fb1372 0x1b24429426b892a 0x170c2f583128603)) (q (w 0x7a4120431398aa 0x73418e43c99c42 0x21bc36388fe8e7f 0x3a3bcc85310e6) (w 0x1d143c9478180f2 0x16541f3479b83fe 0x1d2435c878b0c9e 0x12bc05f8337066a)))))) (q (q (q (q (q (w 0x25e41d840bf8a82 0x1eae1c38b8b050e 0x1f3e1aa836f1291 0x1cc3d5820306b2) (w 0x105439686f10e86 0x169437086e90812 0x9ac07d8ed51372 0xbd41c38997092a)) (q (w 0x1a547158d6684d7 0x4bc2a0853f04d6 0xbd405880bf0962 0x8dc239805300f6) (w 0x1a047158d6084d7 0x1fc04d435985ea 0x388c0cb894319c2 0x101443988531dce))) (q (q (w 0x151427c80ed1daa 0x1034010896a8d2b 0xd6434a8495063a 0x12c4091812f04d6) (w 0x1ec29f8541017e 0x14c23980b105ea 0x1a560ac8545046e 0xd6440b848b1e55)) (q (w 0x12c4135812f100a 0x12ac2a080bf0d46 0x2c417a807b0ce6 0x1514029823708e6) (w 0x14ec43440bf8d2a 0x1f3a05fc0bf04d7 0xd6617a83870f56 0xd643bc81f70c4d)))) (q (q (q (w 0xf0c2088407081e 0x15043a983fb00e6 0xbd403d853b0a7e 0x1ba406984910146) (w 0x169437889b90e5a 0x124c07980b101f6 0x14c11b8473017e 0x2edc1de40539572)) (q (w 0x16fc6c485ae80e7 0x28e54585aa80f7 0x2f0a05fc4d902e1 0x1cec41940d384d2) (w 0xb7c71f824683ef 0xa84545843f04b2 0xd042df88c50f9a 0x19ac1a383090cc2))) (q (q (w 0xd662df89ae846f 0x21c2208c1d51181 0x184c2d5469580a6 0x1bc61e18ed48d47) (w 0x3152396c0771769 0x17dc12c473b8d8a 0x1de614981a68ea7 0x2fc3d5c2391ba9)) (q (w 0x1f3e26c8cbf0222 0x171c469c6cb0cf9 0x23fe5998dd491eb 0x1f3c34a490182e2) (w 0x244e281869e8f9f 0x161a3e7c7cf04d5 0x37540b849159402 0x26e471949498472))))) (q (q (q (q (w 0x25e626c8c4892d7 0xf841cf49f984d6 0x2c1e08888f69573 0x214a5c0c6011811) (w 0x21cc4378b839d22 0x1b3c4208b9390da 0xc825dac6cb175b 0x21045c983bf04de)) (q (w 0x7dc5da86770b8e 0xb44120426f8d2a 0x6ac3f74b938416 0x9144638077176b) (w 0x42408d800f0422 0xca4076880710a6 0x1b3c3e781f71082 0x1a5413785bf135e))) (q (q (w 0x9be2e38a6a848b 0x916744824504d5 0x29e2535cb2d0fa9 0x32c25e8c707091e) (w 0x4b40b181650ed6 0x1bd424a83c70ed7 0x15045e8869b1ea2 0x16fc4d786cf10a6)) (q (w 0x11cc3408be710da 0x21cc43789c10442 0x1a540fb8841100e 0x26be12281b90f9e) (w 0x2f4634a826f10d6 0x214a5e9c0ed11ed 0xfec37c876b0386 0x11cc65883df0a7e)))) (q (q (q (w 0x15e41e183c70442 0x201c436856317a6 0x1f3c0fb89af1082 0x2f4433382450372) (w 0x70e135886b0d2a 0x2f9a122c6671a45 0x1acc19085d10372 0x15147a98cdd0cba)) (q (w 0x1b041ac886d0d82 0x21ac0e1869504d6 0x1ef450185868387 0x17142b3836706b2) (w 0xcc500436783b2 0x19da3b5c5890b0e 0x1dac329826f175a 0xd9c0ec85c5199a))) (q (q (w 0x1dac192426f8916 0x9ba1b3c6530cae 0x19ec33b84dd0d82 0x70c2e281d906ce) (w 0x1a540fb84ab0916 0x9ec12c41c38f9e 0xca418288f083ef 0xb74396426f8646)) (q (w 0x18140fd859a8e5b 0x1ef62ec8e4e8c0b 0x1af20e1c1c31065 0x118404d47cf8512) (w 0x18b4218862891e3 0x26be1eb896c8863 0x19e2500c5290ab1 0x136447a4a0389b2))))))))) (q (q (q (q (q (q (q (q (w 0x1454292840291eb 0xeec2fb88d88a4b 0xc542bc4bad8d5a 0x1c7e1c4871e862b) (w 0x2fe26c88ff017d 0x23fe007807918e9 0x136465f80bf0206 0x1f5615887d4817f)) (q (w 0x2a9a5e8c6cb10dd 0x2f4e34081c306e2 0x22fc4264bd197a2 0x2ef25f5c81317af) (w 0x2f444394c4786e2 0x83c11b4bd18d2a 0x40c3c08174846f 0x136465f89490282))) (q (q (w 0x31ae1bf8d0c9293 0x1ea5e8cbd110d5 0x19ac2b3807b841e 0x17144718d9098eb) (w 0xfec55c859e994f 0xbe41a1854103d6 0x1804635831b05e6 0x3c63a801110da)) (q (w 0x12ac437814b02a2 0x141c07c866b06e2 0x329c0e189b309fe 0x210255cc54500a6) (w 0x48c0e18ab91a3a 0x16241e084949573 0x329e0108b3498eb 0x212c2a083fb1e2e)))) (q (q (q (w 0xbe40dc8c750ace 0x141c27f831b063e 0x32fe40182cd1366 0x7541a2866118e9) (w 0x3e42398b7718d6 0x16b44368aeb0386 0x14c43788e315d6 0x15142e28d910cd6)) (q (w 0x3a444364c758d96 0x1364556884110de 0x11cc68e8cbe999b 0xd5265fc371061e) (w 0xb3417a83870262 0xb361b8830f01e6 0x21041aac371129d 0x8846668cbf059a))) (q (q (w 0x32fe0e185c50ad6 0x1b2c5e88ab918ea 0x21a255cc8730d2a 0x2f460e183711df6) (w 0x2a1c0074ab99572 0x2ae655c887298eb 0x333628384ff0e31 0x2ae434a86cf10a5)) (q (w 0x33862e2867a9573 0x125255ccab910d1 0x193c4fa8cfd8ae2 0x1a0417a80f908e6) (w 0x345601084949a1f 0xe343738735039a 0x2ae629d8ab89a47 0x3052647c3c1191d))))) (q (q (q (q (w 0xed46c74c15835a 0x11941eb4d2b91f6 0x34be1ce834a9a5b 0x157a6a5c20f0b5a) (w 0x348c19a4d4f88ca 0x348e1b6837513ea 0x36f203dc66b00f5 0x21026aec6951572)) (q (w 0x70c40388531a3e 0x23d66ae869511ea 0x204a6aec5c506c5 0x203a6b0c0bf17a6) (w 0x20126b0cd611292 0x19f24a4cd611292 0x23d44a44d618b7e 0x252655c86951aba))) (q (q (w 0xb326b1c0bf0d29 0x204c4018d1d17a6 0x200c1aa81c30442 0x252442981c31ac6) (w 0x2fc40b42cd91ea 0x21aa05fc695059a 0x357447a886f188e 0x214c0e18ab90d2a)) (q (w 0xdc45e98bd6859b 0x6040c848178386 0x22fc65f88489293 0x70c1b88695102e) (w 0x205c687883e902f 0x70c16688f5017e 0x2f4c69188be97a7 0x205c41f82f5025a)))) (q (q (q (w 0x23d41108473059a 0x21cc0e180bf01f2 0x2fc5e88852817f 0x19ac50140bf90e6) (w 0x2fc55c8356859b 0x205e2818492817f 0x238c43585c50cf9 0x280e22a862a91eb)) (q (w 0x285e18e8d15142d 0x100a4afc1b112bd 0x1cd255cc6b10bea 0x7320bdc17b0e3a) (w 0x1c7618d831d06de 0x1bc624a86f10925 0x7325e8c2d104b1 0x11cc3784bd39d06))) (q (q (w 0x70c07c80bf0d26 0x32fe3378d4a97af 0x246a099c3810265 0x1a8c12c4d0f859e) (w 0x2eec1a586610612 0x98c7774d158cde 0x21a26a5c34f1a47 0x14ec05f86950d82)) (q (w 0x359e68e88529ac7 0x238c4348f530ab1 0x2fc0298d6f8a76 0x35ce0e180f91ac6) (w 0x238c6bfc90b1081 0x35745eb886a9b07 0x14fc2a08d630d2a 0x357615e8e1097af)))))) (q (q (q (q (q (w 0x14c6c18bd71081 0x2f5e29d86951ac6 0x347409686f111e9 0x14c23985410a7e) (w 0x358c05f86950d26 0x14ec5eb81c31ae6 0x1bc66b18356817f 0x6fc3c148f590a6)) (q (w 0x4bc0988a168f07 0xcdc53a82f508e6 0xcda097c1f505ea 0x3b440381710246) (w 0x238c40f81f5025e 0xbd447a86730a76 0xeec149891a825f 0x25e43288cdc8263))) (q (q (w 0x224464d888e8527 0x2044149889092f3 0x19cc47186790cce 0xd7a097c12f0a76) (w 0xefa149c6170886 0xe5c42041318262 0x4be0978a178776 0x19443358cdd108d)) (q (w 0x4be097885297af 0x23626b9c3231065 0x20cc1dd83bf14ce 0xc14532412f825e) (w 0x299653382590d1a 0x2fca097c12f10a5 0x14ac0974d839b0e 0x14ae0d689c8825f)))) (q (q (q (w 0x122c4e4c4dd18d1 0x151409781590956 0x361e0d68d7a9b0b 0xcdc4fa822502c9) (w 0x362607c812d05ea 0x1b0c62b881f1082 0x3b456688329b17 0x39bc16a8a64959b)) (q (w 0x36bc6e188409b1f 0xe645324d9982b2 0x3662532ce6f0776 0x20cc33b8b231b1e) (w 0x12ac24589c9159a 0x2b366c586c302b2 0x209433b8a651645 0x362c3618acd1032))) (q (q (w 0xee42bf8ee69033 0x1b0c33b883313c2 0x36146c588191392 0x56447a84ab0916) (w 0x36245eb43b9825e 0x207c097853b0772 0x1b0c113412f91ea 0x89c66e8836844f)) (q (w 0x1b0c5d642278ca2 0xee447a8651044e 0x4be429812f0a76 0x36d2113c9350f81) (w 0x2ac12c43b981f6 0x4be09786948aff 0x20662c28c7b0b11 0x91a47ac0590b5d))))) (q (q (q (q (w 0x28c2d7493591f6 0x17ee2fd86b08147 0x1ca532c39316cd 0x343c1de4acd91b2) (w 0x2d9e5fe8bb69647 0x1acc5d6c5f304b1 0x1abc32c868d1552 0x31ee2dd887097af)) (q (w 0x21c2687c66f1c11 0x366c12c4d858d7e 0x363e74788409b17 0x27342c3826d0c81) (w 0x273413685869b33 0x368e2e08da29b37 0x321a6decbbb034d 0x9dc0c74c878b6a))) (q (q (w 0x371e37483909b7f 0x28326e5c6c104d5 0x1a343a94dcd83da 0x17dc5dd8d8a8ea7) (w 0x1a4c6b64d8b8d62 0x3e46b74d6d8a76 0x102c5c74d6d9ada 0x35b66e58d6c9adf)) (q (w 0x1ba26eac06702cd 0x35b44194dd9824e 0x37c617b87189adb 0x1d4e35787530d65) (w 0x382612c85f90d65 0x2062697c2151a5d 0x38ce0048e0b87ae 0xe42720c5f70d65)))) (q (q (q (w 0x14a43a94e498562 0x398e3018e8c9c9f 0x34ba737c1bb0631 0x13cc2444d2f8cde) (w 0xa8c72144f381d2 0x384a721c0af0156 0xc0c71b4e138cd2 0x39a62638e689c6f)) (q (w 0x2aa26d2c6c51b49 0x9843ba4aa98cde 0x2fee3368bfa8eeb 0x39aa738c6711d0d) (w 0xa6c7214e6b8ce2 0x39f61c58a829c87 0x160c66280091851 0x19743588663094e))) (q (q (w 0x47c194852f0646 0x15f465e83d88b07 0x195425084210cfa 0x194429086ab09a6) (w 0x36b22bec6c114d2 0x133c74c4cc599b2 0x36b60818a1299b3 0x32526a0c6671a81)) (q (w 0x3d4c59d4e83950e 0x2cee2948b3a9d0f 0x3a3629d88690d82 0x27fc6488bbb1619) (w 0x3a366b68e8d1326 0x1fbc2ad841b1bf9 0x3d4c28e86b317b6 0x14ec43486c1070e))))))) (q (q (q (q (q (q (w 0x3a1a28ec841025e 0x122c35f8da30a76 0x22bc0b64d6d9ada 0x27e633389f89bfb) (w 0x21a42ae84471a49 0x21b4300853b11c6 0x21bc28e880713f2 0x372c746812f1ada)) (q (w 0x10e42d4451d903e 0x35b66b7862a93f3 0x1abc359868d1759 0x147405f812e975b) (w 0x83c33782fe817f 0x194432e834a825f 0x181c3008df485ff 0x35be13486288a3b))) (q (q (w 0x2b765dd8add16ed 0xc7205fc0bf10e1 0x6ac0b34dcb837e 0x11842ad4e8780da) (w 0x65c478855a9d1b 0x1de41af48f18806 0x3abe77688c88ef3 0x1d5a758c6bf155d)) (q (w 0xfc275ac2bd0562 0x14c05f4ebd8c2e 0x194c3308344817f 0x3b5e32c86ae9dab) (w 0x16b26fac5411be9 0xda470745ad8542 0x48c68e424d849a 0x19bc2978bd69db3)))) (q (q (q (w 0x361405f88651dc7 0x21946aa88689b0b 0x31ec6c24ee790e2 0x31ec6a0884e98f7) (w 0x361617c831c98f7 0xdbc3cf8ee11d01 0x1ac374831f06d2 0x7046c281691e02)) (q (w 0x7243e24efb835e 0x21aa3e2c37b063e 0x3c16419881f1df6 0x3b9e43486c11dcd) (w 0x3c143378871017e 0x3c5e29085589e17 0x3c66432857d10d1 0x2b5c2014f1b817e))) (q (q (w 0x3c1478d85ce95af 0x81263dcc7b1e16 0x31ec4034205807e 0x15f477d884698f7) (w 0x212441788031086 0x2fc63d884f1036 0x2fc29d8ee69037 0x21c440d85b70cce)) (q (w 0x42c240891c9037 0x21ac2978226905f 0x12ac42989c90d86 0x199c40d88330a8a) (w 0x31ee29482269393 0x4c277dc87910ee 0x1d1c4298efb0a5e 0x20da3a3c0bf0d26))))) (q (q (q (q (w 0x27243a388350afa 0x291a3a3c81b017e 0x206c40f87470b6e 0x14bc35947478cce) (w 0x1d1e3a388709037 0xf4c50f80310951 0xef416a891a9393 0xecc114831e85ab)) (q (w 0x1e7c6008390948f 0xb5c1de4efb86d2 0x6f445542d7975a 0x19bc3bb83450cba) (w 0x17cc35841bd8ce6 0x1f0444d4f059e66 0x2fc4324f0b9076 0x3c7e10a82589e37))) (q (q (w 0x291e3748efb148d 0xb047854efb90aa 0x27941d885f30bee 0x17441a2834706fe) (w 0x1abc359865b0cba 0x14bc429866f1dae 0x48c05f806b1df6 0x3bee0b4812b024e)) (q (w 0x3c243f384611cc9 0x20ac201834506fe 0x17cc2fc865d0d16 0x3c862908ca30d5e) (w 0x208440e88251e66 0x19bc09180bf1df6 0x291e5238f669df7 0x21bc1608f110761)))) (q (q (q (w 0x1ac52388531e4a 0x3bec0b4812b024e 0xebc72483b0948f 0x291c40f4e499dc2) (w 0x58c42088330a76 0x21e42e887c0948f 0x94c29487530d66 0x223a77dc8771e66)) (q (w 0x14bc12982270ea6 0xbc478547539e66 0x156c2f985f7088e 0x196c32e834713ca) (w 0x328c76b86af0ba2 0x1d4c4f2c5210cde 0x216c2fb8ca28ea7 0x21642908f33044e))) (q (q (w 0x362a3a9cefb0ea6 0x7ac43c83470cba 0x14a411982310382 0x3ccc43e82530582) (w 0x19bc43b88550d8a 0x196431a8aca9df7 0xb9400780c50192 0x1b6c08e819d1e0a)) (q (w 0x28ec0488197032a 0x1fd4799852f037a 0x226a0dec66f0ce6 0x197418e8d8b0382) (w 0x3c10c834705e6 0x1fec0488197023a 0x28ec3378f3304a6 0x17443ea8dc68c6b)))))) (q (q (q (q (q (w 0xdfc32e83ad0d62 0x6fc0f58341068e 0x18d416082330462 0x6f429086c50cde) (w 0x6fc5444f058356 0x3bec78288529513 0x2fc780853b0ea6 0x48c523815f024e)) (q (w 0x2b2c062415f8e8e 0x1ac46c582710b9e 0xd1c77dc65d0cc2 0x47400782190142) (w 0x2444f281970d8a 0x3ccc3f482531476 0x20c441b81ab0a42 0x14ec091815f106a))) (q (q (w 0x291c3a38673017e 0x474711415f8cde 0x1a3455d8259001e 0x148465186af0cba) (w 0xbe46fa84b09063 0x52c41844b18c9a 0x3c6c3a9886902a2 0x24f23a9c0bf0a76)) (q (w 0x704506831d03d6 0xd1c10c800e9063 0x362c0cb865d023a 0x20c453e886b0122) (w 0x19bc0368a3b0c6a 0x1b1479982530a42 0x65a0dec06d037a 0x3c31ac08f023a)))) (q (q (q (w 0x5440a5852114fa 0x3c6c42981bd10d2 0x57c0b2853b0ea6 0x3bea0afc8330e8e) (w 0x28479083470d8a 0x65c08e800f0432 0x3ccc51d82530122 0x6f6290866f0ce6)) (q (w 0x6040cc8dff018d 0x47403081910333 0x48c6488165011e 0x6ac29087e7037a) (w 0x57c410881d104a 0x291c3a380bf0a76 0x2a40d3415f9082 0x246c10a82fe837b))) (q (q (w 0x48c1cb83bd0d5e 0xb523a3c6c90a42 0x29c216ac6c90a42 0x36bc16a886b0bee) (w 0x12c418e81c11946 0x163c3a3816500d6 0x207c4198f010d92 0xb560af8f1b04d6)) (q (w 0x1484258c6c90261 0x57c16a8843108e 0x57e403853b017e 0x16fc03d805b0f99) (w 0x388413a81e880f7 0xa5c12142d58482 0x22542df8ee68e8f 0x57c33780bf0a76))))) (q (q (q (q (w 0x1f9e15887c48ea7 0xd623a9c7531081 0x34bc545481d8d82 0x3b5c32e85ab0f9a) (w 0x2086107866f0d5e 0x20c661084390b65 0x24f6107866f1b19 0x16aa40ec81d10e1)) (q (w 0xbc6cb49e59842 0x4746c981970d62 0x20743a94a478a42 0x1b0c1ac475382be) (w 0x363629d8876903b 0x388e7718df5817e 0x2162771c53b106d 0xe9435e4ee78a76))) (q (q (w 0xa8417f812302c6 0x16ac3e685ff1516 0x14bc3578ed70cfe 0x3bee6fa820f0cde) (w 0x3b5c3e68a511041 0x3bec18d864d0a5e 0xaf477048219bea 0x388c4108ee294a3)) (q (w 0x27ac2d548219dce 0x1ac432c867f05fe 0x19fe3378d150be6 0x4740d5870d0fe9) (w 0x19fc0918c9102c6 0x14ec1078df50a5e 0x159c0ed8a1e8cff 0x19cc33f86da93d7)))) (q (q (q (w 0x3b9c0af87531042 0x1abc5688f628cff 0x37d62948821924e 0x16ac3e682a11516) (w 0x19bc3578ed705fe 0x4ba17fc529041e 0x9d4711c6b10cb2 0xec4153824303d2)) (q (w 0xd2c65f837f148e 0x1d1a0f4c20f0cde 0xc743e681b9087e 0x83c1798661118a) (w 0x14a40f488648e8f 0xbfc36280610e8e 0x2fc0b181690246 0x1f3402d893c83d3))) (q (q (w 0x14a425582ff1dae 0x15dc2078df885ff 0x192c188860f0af2 0x14fc5a64ed78c8e) (w 0x26e43a887d50a82 0xda476b8db51d92 0x2d36095812706f6 0x4ac5a687e70759)) (q (w 0x65c73081948fcf 0x2eec0488d690e5a 0x2d36337820f0696 0xc2c3a38acb186d) (w 0x19bc3f88b4d0cc2 0x17442bb87f6969b 0x19640078ddb0e5a 0xc463258311025e)))))))) (q (q (q (q (q (q (w 0x15de3fb87e70ff5 0x1ac4066865913c9 0x19bc121827504e6 0x3a3f3c2dd041e) (w 0x35a43f380771476 0x34bc2bb8bbb041e 0x2d341a58cbf06fe 0x1f9e107866f017e)) (q (w 0xc723fbc2711c45 0x90c0dc831f0622 0x83c51d8a470fee 0x1f9c0b280611776) (w 0x14a45a6834b197e 0xc4605f866f041e 0x19843a38acb1279 0xc4625583110cde))) (q (q (w 0x654121817f17a1 0x35a4386808f0062 0x291a121c7f1001e 0x52c0a8800f13d6) (w 0x2eec0e98d328e8f 0x1f9e0a8814b001e 0x14a410787470485 0x594030814b02a2)) (q (w 0x90e05f83110246 0x90a188c5ad1c79 0x7a40d582ff0d8a 0x19bc3628bd683d3) (w 0x18d43f442438a42 0x5440a581ab001e 0x1cb43f442ff93aa 0x2eec5238f09001e)))) (q (q (q (w 0x19bc1a58cbf06fe 0x16b651d883b041e 0xbfc2d68661025d 0x7a441a85210486) (w 0x19fc0af8853017e 0x32f470483d883d3 0xe6c357865b0942 0xe3c337834b1a5e)) (q (w 0x90e339852f0db6 0x3c3fa852f0c69 0x52c0b181af0356 0x83c121812302a2) (w 0x2fc25584e110ca 0x23c0cc42438ce6 0xbfe1c887c48333 0x5942a980c90aed))) (q (q (w 0x6540308d3b033a 0x17e413b823f07b2 0x198c1bf8bbb04e2 0x15c7218b46833b) (w 0x6740d3800f015a 0x16f4107866f0956 0x15e2dc830b0cc2 0x392401c8db51bb1)) (q (w 0x3c437886b02c6 0x1abc52380570356 0xc741b781b90d62 0xbcc32e830b0636) (w 0x14a42dc85bd1a7a 0x47438687ee80af 0x6ac0a58151001e 0x219402b812302c6))))) (q (q (q (q (w 0x15e05f815f0a52 0x6761d78a510765 0x16f412180571065 0x1d4c0f4815f0b72) (w 0x7a620c83d880af 0x1b7202bc05710a5 0x83c33782ab1a56 0x15e202bc15f00ae)) (q (w 0x92c1c8415f802e 0x1ba40cece49033a 0x201c02b88408487 0x9de03b8f4a80af) (w 0x2ea2155c2f70635 0x4b46f985ff1caa 0x3b721c7c12d1dd2 0xa1472d8263069e))) (q (q (w 0x38ec19b8dc3129e 0x300c09682f511fa 0x20cc09682f511fa 0x15e02b858f1b86) (w 0xeca2a9c10b1425 0x15de1b7831f04ba 0x2eb202bc057100d 0x1c946d245798416)) (q (w 0x1a2c2d586110806 0x16f432886590d1a 0x17e62908db08b5b 0x17e42bc85ad0d5d) (w 0x15e629080ed0ad6 0x16bc2d6c4390805 0x1a2c25389e9079a 0x159c328865b0d1a)))) (q (q (q (w 0x16c097467f8b72 0x16e42b38d59127a 0x156c33f86ae825f 0x19fe2fc85211c82) (w 0x36ac424866f17ad 0x15c076867f0b7a 0x15e602b85790a42 0x12ac270852f0fbd)) (q (w 0x15e602b80ed0af2 0x148465185f711e1 0x210455d8e4e8cff 0xbc443747478cba) (w 0x156c223881f10a6 0x14843a386ab0ba2 0x20822fcc0ed0bf2 0x15c2fc86ab8a42))) (q (q (w 0x1d1e1e684028bf3 0x15e62bc85f910d1 0x12ac2bc8f1d10ed 0x90a2bcc53b017e) (w 0x3bc07a812b02b6 0x376c1ec8d968487 0x291c6c981970132 0x1c3400745f9951e)) (q (w 0x94c56e81510296 0x6ac386c7ef0bf2 0x12ac097852901da 0x90c38886e88ea7) (w 0x3d4076870d033a 0x1d4c437852901de 0x4be42984ab025e 0x2102121c05b0681)))))) (q (q (q (q (q (w 0x15c2bc86db025e 0x54475e85ae825f 0x2aec5758661118a 0x17a386c66f042a) (w 0xfb4056821902a2 0x2443a3800f010e 0x65c2a984a7012a 0x362c547865b0d16)) (q (w 0x129c1e9800e810f 0x2bac331830b02a2 0x17e2043c0871576 0x12ac04385cf0e1a) (w 0x15c36d852901da 0x3c6c09785791082 0x21c3628868810f 0x138448e40878af2))) (q (q (w 0x21e29d8086825f 0x13846d883d30cfd 0x1a2c253891d1b72 0x12ac29786af0cb6) (w 0x13822bcc05701da 0x3d8c32d891d15a2 0x12ac2978d130d5e 0x15c07680870af2)) (q (w 0x15e47958d8c8af3 0x15e604380bf0956 0x21c2bc86c910d1 0x3752043c8330a76) (w 0x4b46b345798256 0x2c8a2fcc0871066 0x21da33fc5290d92 0x11c429d867f025e)))) (q (q (q (w 0x12ac1108e070162 0xbd40968337017e 0x2c671d838d06fe 0x1fd2097c6c90775) (w 0x8cc0bf806d193a 0x1e0c29782a70326 0x209443b83b703e6 0xe2c058853b025e)) (q (w 0x2fc71d833706fe 0x3d417a812d01da 0x21c2fc858f01de 0x1f82043c83300ae) (w 0x3b443486c109a6 0x21a202bc08700ae 0x14ec02b408789a6 0x2c629484b080af))) (q (q (w 0x1e7a02bc0571e35 0x4be1d983af0706 0x3fa258c057100d 0x3fe06885a50e12) (w 0x17e61c681ed1305 0x17a33fc1130961 0x1c261f685b30886 0x5c2063c0a1018d)) (q (w 0x19fe258867f09aa 0x314c007802902ed 0x13540898af90902 0x19fc258813f0962) (w 0x135478b467f90d2 0xc7a3a9c6c50e1b 0x2b323e1c7c314ae 0x1abc359868d0be6))))) (q (q (q (w 0x1f7e2f58c868f8b 0xcda33fc67f1e35 0xa923f0c2f503ea 0x14bc3e242a58c2a) (w 0x1fa609687e08c2b 0x1fba3fbc1d10641 0x126c2c248218a56 0xc4c3458746904b)) (q (w 0x1a2c62a431398aa 0x3234308849b0e8e 0x20d675885eb1932 0x129c478c3c1133d) (w 0x328c357865b0ba2 0x2476290822701da 0x1044392863b04b1 0x170c2f586590d1a))) (w 0x823 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(21,14765211781),(27,7231862348606625349765),(41,8120885333),(43,9335092931777203462169),(57,1153054008711561402),(61,75264155684703895750516887),(67,136903762026592),(68,1071984270166769830),(70,8412530502476195242009),(81,74357793388417197140197542),(88,16980385985),(95,16979255381),(97,1121523314164293729),(99,936828446482432135),(105,4021678471983831351342),(107,155037179535383),(112,104465886945415),(115,100067639189659),(127,3099161103420054618116),(128,4501496501875354517541),(151,1819489987612450848),(152,140754468700353),(153,1819489987813892140),(157,100615582834820),(175,454917440850173957),(189,161084493742107),(193,463926291520200745),(194,1126004372998078611),(204,8301732974134400450693),(206,1819516376227160096),(212,1139547611433148648),(218,1031423831812767798),(222,113812205387921),(225,92914571714612),(244,125358352932996),(247,1085493419445690537),(251,12483657775),(258,10847144912193109417993),(275,77380587498685011130130452),(283,9187518997881305768086),(284,92919001415815),(289,896320791733649543),(290,136904701575337),(294,247607655078599311672366743558),(296,220455974060076),(307,1139534413736370345),(309,1835095),(311,99517480640660),(315,7305671852795540676743),(323,30239925592079),(325,35737819283488),(329,8818584112559428124822),(330,1139534413736353961),(331,131957436039345),(335,860283745827127432),(338,72845418439608621499465870),(341,32989308690452),(347,6715299436706505596949),(349,292766964148019217),(358,1153058408905498777),(362,71637415128336662732808358),(363,9445872508950931841214),(364,1085481871150817420),(375,68725181653069),(376,508966136890007593),(383,122105234316143551899140102),(384,141304224555072),(390,23112737947774411899109361344386833404154432815272),(392,8855477612801408032937),(393,633901773564567414846898421929),(394,3726683693039764267029),(407,1040457421158785193),(413,100617327796366),(416,104465886920854),(420,382835107532316694),(426,562985691240636436),(427,17181450409),(428,140754200354985),(430,1062946280693858449),(431,864791195691434126),(433,140754200363191),(434,1108009767241474203),(435,9113736533434378395812),(445,454899300049461268),(446,563003834994483255),(455,8560329629548071542809),(456,1819489987679658030),(463,224851335888900),(469,9482765964655509372982),(476,454910295165779973),(482,436884899660726280),(484,70126110063690805182537894),(509,224306412503116),(520,77380587638373577205080233),(531,138554573168781),(534,56631426162767),(536,62129655373872),(555,100615448477828),(573,14351972260597132320786),(579,8560158544446727987336),(600,1139537711398584407),(606,118761685827734),(609,3285287),(628,441403896880578610),(630,8388993063),(633,117661972979867),(634,76171403451734880096239771),(635,1126023616599310490),(647,4575211414528975290444),(652,139103053717710),(654,4169464099250867585028),(658,139103322218702),(661,436871705521209361),(666,56631627382820),(668,1153060609606852781),(678,68727060865116),(681,14765695123),(690,213861857525859),(692,9224480048822248685746),(694,139103321989289),(699,292763115857379348),(700,391835709717291015),(702,139104932864213),(703,102266125279367),(704,128106796458149),(705,16980287669),(722,213856219611140),(726,119860794851527),(728,9076770979995400183955),(755,123314603001751481291939888),(764,30240126918697),(765,76473782543651419736080556),(770,508963389318815791),(775,67077793103919),(778,1153060609002741953),(786,4575283472122811891761),(794,120960574431365),(799,33853944789827131569438764),(831,1139537711398125655),(839,9076816018191838306482),(842,16643711061),(843,1085497268072390852),(848,68726725247036),(849,74357830281905344559308966),(853,1153060609002840277),(858,562985691710447648),(878,12953510064),(879,247720521641435143),(880,216055242866692),(881,9335137965575863828625),(882,14462535618802949210158),(883,213858904293420),(884,222652312633348),(885,3318039),(886,959366236768223379),(887,968378385771675814),(888,106114214191189),(890,3252489),(891,3318025),(892,3350793),(893,37480832969669508069965873),(894,3219725),(895,68723839295520),(896,3186959),(899,563012082606833700),(900,609136323133350497794323972231),(901,3252501),(902,1153060607929000089),(903,792729751416569992),(904,144128933447737351),(906,3252503),(907,47832917008403),(908,3320765255823988736044),(909,3350807),(910,722987208486467894123423760388),(911,67074571862063),(915,3350811),(918,95119098388615),(919,441397847553171511),(920,3318049),(921,3350817),(923,3219749),(924,3252517),(925,9335178533710396661980),(926,120957957210257),(927,722987208043732522256977526788),(928,3186983),(930,3252519),(931,1031444175731146949),(933,3350823),(934,216057927548972),(935,1842018978516606982),(936,217707194990636),(937,1139543211977121945),(938,222105241501740),(939,224854020571180),(942,3285297),(944,1031423831544316038),(945,213861052039244),(946,216060075294796),(947,220458121805900),(949,8560320698774942154901),(952,3350845),(953,13826097307),(954,37480832969660160073408558),(955,1040435979809554582),(956,864791195892760718),(957,3219781),(958,3252549),(959,12953567281),(960,761192459464155268),(961,17531453764973553806098438),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,15052948535398095282194),(973,222852783928999253625931096070),(975,1819489987478298665),(976,3318097),(977,8892267488467496321164),(978,104465886920839),(979,224307217989731),(980,216060880781411),(981,761192459799789700),(982,125906363785385),(984,3763586205431351590988),(985,3318109),(989,3318111),(990,37783101318059662709833774),(992,486444288650321940),(993,544758907138594382882588139556),(994,1153060609002799297),(995,18135842856281025699545094),(996,8560329705973257527462),(998,8560329705973257527465),(999,67074370428967),(1002,62129655259183),(1004,140754468700371),(1007,1139543212379906212),(1008,463901001746030614),(1009,32946549349750620708782124),(1011,70126220793698691430146184),(1012,3800421122591875735577),(1019,99517749108905),(1035,563003285440184340),(1036,626467786025566774630070681732),(1037,140754468831445),(1038,1139547610426122409),(1040,648571675406966806),(1042,71335183677961896854233301),(1047,139102718173331),(1048,609139043400997663483308130470),(1050,633901773859769369270167445601),(1109,139105000063189),(1110,689131017068421254),(1111,84122438606985),(1112,12148121733),(1113,1107989974220185750),(1114,12148088965),(1115,95118830026900),(1116,563009333223923780),(1117,22542538678277),(1118,382838957232504857),(1119,382838957366747161),(1120,9335097462319832473764),(1121,418881500093194260),(1122,1071984270166614182),(1123,391843406298685460),(1124,67077793439806),(1125,67624126308374),(1126,117107988676740),(1127,454892702174330888),(1128,34088551882774),(1129,1121528813937500376),(1130,10268893316),(1131,1139547611097506012),(1132,12953575596),(1133,60480052568134),(1134,136903761535060),(1135,119305065365528),(1136,119307280253024),(1137,119305065463832),(1138,8302025742199402438809),(1139,192970331111500),(1140,119307280056404),(1141,119307280056406),(1142,968378385771675798),(1143,8389509182),(1144,887268506998317097),(1145,1040449722765156487),(1146,74357498236005667501695111),(1147,16577372308),(1148,3172948079714691497988),(1149,106115355779241),(1150,30240126828564),(1151,972870438513426564),(1152,118757524668548),(1153,117108257234996),(1154,84122639433780),(1155,1153060609002873052),(1156,136904298913985),(1157,140754200232119),(1158,1482899),(1159,14295670931),(1160,1013430876867567764),(1161,563017030140862524),(1162,70126147164364328347664516),(1163,1107989974219931795),(1164,454899300049502253),(1165,1153060607593160878),(1166,77380587521264585139462185),(1167,121510666346702),(1168,14832804046),(1169,12282405012),(1170,105015844151461),(1171,140754468872397),(1172,136903761535062),(1173,119307280253014),(1174,8781695141206178586793),(1175,14295687349),(1176,9297843613625530097688),(1177,9076770979995400429718),(1178,8560158547195238596744),(1179,116010759012502),(1180,84122639843460),(1181,9445872500154570506445),(1183,16980353230),(1184,46733808001044),(1185,84122706968597),(1186,968374537145335958),(1187,127007486173270),(1188,120960977109132),(1189,454896551270359060),(1190,35738154885152),(1191,32989040254996),(1192,959350843269759108),(1193,117108257235078),(1194,10268876934),(1195,8389361724),(1196,8389492796),(1197,35737819299878),(1198,118757524570245),(1199,508960088569397265),(1200,45633759518740),(1201,83023128215684),(1202,201766424133708),(1203,33854018585810625662386222),(1204,70126147164355522254413862),(1205,3579060205249884110852),(1206,76171182117838041390874820),(1207,76171182140357687318487176),(1208,238708374114467845),(1209,623994323909329235074650570885),(1210,32989040255012),(1211,3689754181594427990020),(1212,9445854485198653915232),(1213,4612122903329531928601),(1214,16980336855),(1215,9335097462319832735908),(1216,136903762026582),(1217,34088551882790),(1218,936845489248256133),(1219,12147925126),(1220,12282404998),(1221,508963388110798895),(1222,68725651431484),(1223,454892702644117542),(1224,9076653868811292082326),(1225,12282404997),(1226,8389492828),(1227,35737819324454),(1228,54431530385428),(1229,9335160511064878760114),(1230,136903760986196),(1231,486444289657053225),(1232,140753663172791),(1233,118210251858055),(1234,8855464076159572877366),(1235,1153058409375523029),(1236,508942495712092192),(1237,563017031214440493),(1238,4612235519708495314993),(1239,623994323909329235074583462020),(1240,30240126844950),(1241,4612100396326712680473),(1242,70126147164337935236415580),(1243,2140029502323630850052),(1244,218254266122244),(1245,140750441799847),(1246,414377898519330836),(1247,12752216214),(1248,131956697178221),(1249,4169401045560032829465),(1250,1427703210793713745),(1251,1753185),(1252,70126147164368727669645445),(1253,116562259910788),(1254,71335183677961894102401192),(1255,490925348289396781),(1256,201764276387884),(1257,8892402627796626964589),(1259,127004800630824),(1260,563017029805252677),(1261,127005875298344),(1262,7785350250756039655556),(1263,81919790981188),(1264,12282405028),(1265,563009333223923732),(1267,99517815898244),(1268,1040433780048076967),(1270,869261805875994673),(1271,486444291670548557),(1272,563000536661000252),(1273,14765482124),(1274,382836208453320729),(1275,508942495712141344),(1276,74357719601440902302277839),(1277,563017031214735452),(1278,141303956250688),(1279,125906363785389),(1280,140754468741336),(1281,508967237542346769),(1282,68726725247027),(1283,563009333827764284),(1284,9445872497403442266260),(1285,121510263562405),(1286,4169419059958408093734),(1287,136903762026593),(1288,382843355278901268),(1290,382835108740366361),(1291,17181450294),(1292,563003284902903825),(1293,1475820599486753849348),(1294,79172421296209),(1295,8560320698775009263749),(1296,47833453846550),(1297,108312969494662),(1298,936845491127328910),(1299,68725651243059),(1300,563000534983155732),(1301,8892267487367984693388),(1302,1031445275444158597),(1303,63475173264295088192798852),(1304,906208985126926689974234890300),(1305,68725651284021),(1306,9224480046622218576019),(1307,945853788350218387),(1308,14295687315),(1310,72543814246061062355009672),(1311,1121531562716487833),(1312,75566940541927565307469966),(1313,84122572750871),(1314,1121531562716471449),(1316,14765744276),(1317,33854018585804027250196524),(1318,1108004270019092630),(1319,563017031214342189),(1321,292766963879641105),(1322,1121500773102272665),(1324,1013430876934627527),(1325,972895731307806868),(1326,9445818456959310561487),(1327,136904768676053),(1328,69823731201487537983512728),(1329,495452589698629654),(1330,137451907014837),(1331,1153060604975915181),(1332,1153058410315129045),(1333,67077793480751),(1334,136905372786913),(1335,1121523316177813670),(1336,106115691372716),(1337,1108005919353659590),(1338,454893802491289620),(1339,118209782145156),(1340,563009333827960868),(1341,1085494518219399313),(1342,79167588868105),(1343,4501446951832817950759),(1344,60480052568102),(1345,7382483003),(1346,125356876406952),(1347,1107994922022486151),(1348,727939572700690847966047551493),(1349,131957435981998),(1350,4095641104608263618604),(1351,120957957406868),(1352,8781695141208258961583),(1353,495452588557656105),(1354,62129320009766),(1355,972877037260972165),(1356,62129320009798),(1357,62129655570480),(1358,508967237945180222),(1359,17181843649),(1360,1153054010859258063),(1361,1153045214162190541),(1362,609136019573621941037767655577),(1363,563017031214735420),(1364,8892375605650314944687),(1365,118757524684933),(1366,136904701681880),(1367,1153058409979633880),(1368,1121528813870391512),(1369,12148048025),(1370,17181450385),(1371,8781474434586324025489),(1372,9335178527112722858190),(1374,83568588398613),(1375,140750441865361),(1376,137451705688242),(1377,1108009217821417622),(1378,12147826821),(1379,14765482132),(1380,1153060609606951141),(1381,9076843046387410083975),(1383,118761551470745),(1384,1139543211977179343),(1385,15235195044),(1386,968391031027835033),(1387,9445872500154704789710),(1388,8892371100950437871782),(1389,1040432131183132807),(1390,100616857895057),(1391,1031423832416747653),(1392,1108016912255041711),(1393,1107986125795221654),(1394,9335183005420965167254),(1395,1040435979809628310),(1396,1080943079768596521),(1397,12282355862),(1398,120957353230469),(1399,56631627399206),(1400,508960089911697440),(1401,106115020169364),(1402,792725353370058887),(1403,131951059410985),(1405,1026941675615436981),(1406,9076870068535266418886),(1407,7969952822021810364549),(1408,106115154362518),(1409,118759537975444),(1410,140752589619293),(1411,16577372313),(1412,1130533264211607716),(1413,3099287203109908037636),(1414,1121500773102297238),(1415,990898033645658260),(1416,117112149426308),(1417,508929300297359377),(1418,454896551270432809),(1419,4612194980714644938793),(1420,64986515114354796263473287),(1421,1121517267924459668),(1422,1130530513351917630),(1423,98410451886102),(1424,12148162693),(1426,1747442840008957956),(1427,14429642884),(1428,508942496047636512),(1429,1026941673467609236),(1430,8187682863),(1431,3136320334185749331972),(1432,558497486722416716),(1433,118757524668551),(1434,382843355748802580),(1435,140754200223957),(1436,31131979875570177766735876),(1437,9445872501804441706664),(1438,563012082607071317),(1439,106115355779217),(1440,1787959290313760772),(1441,53332421550148),(1442,508963389520142377),(1444,1085481321462112396),(1445,1837530776884428881),(1447,1026918033095172228),(1448,459416645115895814),(1449,118209647788164),(1450,139104060407987),(1451,2361467001750143008812),(1452,508967237811044429),(1453,17181450289),(1454,14646962519995230396420),(1455,9261373529272213880982),(1456,463909248888660009),(1457,119860458823823),(1458,563017030409134125),(1459,9445872508951535820977),(1460,56631425687559),(1461,463924642386993193),(1462,1108010317332922518),(1463,15101305038),(1464,62127776194608),(1465,4575067281746565644332),(1466,4501460462632102674469),(1467,100616992293014),(1468,990910679573217461),(1469,14429888659),(1470,2287643990609495269397),(1471,26575904844),(1472,549501283858915383),(1473,864759855516016695),(1474,212944427136656475319624056836),(1475,3173083187703512612868),(1476,972895731106373764),(1477,3691388975),(1478,27808430148951558582222852),(1479,37480722248671019093557292),(1480,490942942623146004),(1481,8560329677933764706449),(1482,15089819488501457166344),(1483,562985690770808864),(1484,67624327634982),(1485,8412688192243149996164),(1486,15053052124237241425952),(1487,68725651152941),(1488,1108003718786638002),(1489,16175079617),(1490,34088551653395),(1491,118210453495989),(1492,391851654649405465),(1493,68726255427661),(1494,1153060609002799278),(1495,62129655570512),(1496,792728651904958600),(1497,68725651243067),(1498,79169199546393),(1499,132504104681649),(1500,167679415926828),(1501,12819292332),(1502,68727060865084),(1503,9298185950420471021628),(1504,463926291654434857),(1505,2361457992901419450412),(1506,3542180230654153293840),(1507,184667377475059719),(1508,4612194980717128228900),(1509,414377896640176147),(1510,7583948848),(1511,33852284393686771224117264),(1513,30225285519868054475153412),(1514,30239858483222),(1516,3579073716051450904620),(1517,292768063391211537),(1518,139104060407995),(1519,56631627014151),(1520,56631627227183),(1521,68725651284027),(1522,382828510462550021),(1523,59380540940324),(1524,14832083052),(1525,72542264476329302475374645),(1526,6913015887),(1527,436895898266763281),(1528,1153054008711561361),(1529,609136625549358428175966994566),(1530,1639378441399312433),(1531,59380540940356),(1532,990910129817288852),(1533,8560329699925943435414),(1534,1153060609002873019),(1535,55531578957860),(1536,35737349513248),(1538,990909030104334517),(1539,9297978721614351212598),(1540,67077591801911),(1541,27179884620),(1542,990910129817288885),(1543,1108004270018814102),(1544,118761685434439),(1545,118761684787223),(1546,508960090381033489),(1547,508966138433806377),(1548,1040450275608019076),(1549,120960037585041),(1550,14295670962),(1551,792713258406576263),(1552,131957436063918),(1553,117110136520868),(1554,3800484178484821090336),(1555,67076786708530),(1556,130307430326404),(1557,1468220762757849127),(1558,1643868844672458756),(1559,33853944789819434383802372),(1560,463904850171019311),(1561,463906499438460975),(1562,2089231806845254059076751080964100),(1564,92918531629193),(1565,454914145603756037),(1566,563017030878896181),(1567,1013431426489106636),(1568,123709890928846),(1569,140754200223897),(1570,33853944789819433645621292),(1571,563012082606809141),(1572,1139547611433017560),(1573,563012083211083824),(1574,1139534413736353940),(1575,972869339001831570),(1576,1139547610023387289),(1578,9445872513900143747292),(1579,17181450423),(1580,10402971780),(1581,1108004270019068057),(1582,1108009217821393049),(1583,8892375604549394137252),(1584,855784546259615879),(1585,131404995559591),(1586,139104395731127),(1587,972877035583185029),(1588,1139547611432943809),(1589,105011749986407),(1590,1139547611433148632),(1591,7969961814377993674887),(1592,508966138030718993),(1593,1121515068900688019),(1594,9076694401208206639236),(1595,118757524643975),(1596,118761685459092),(1597,77380587521203009266982932),(1598,1139548160047939757),(1599,106115624181905),(1600,8892375604550803300525),(1601,140754200436967),(1602,9187550532977523703905),(1603,1085497268072390820),(1604,1153058410315260133),(1605,84122707042437),(1606,1121526065091354820),(1607,1121523316177084485),(1608,12282159236),(1609,9076770979996407218326),(1610,9187519006128649724039),(1611,1139547611433148645),(1612,1121527164602982497),(1613,140754200355045),(1614,106115624288401),(1615,743162665241452636),(1616,1035925232349929606),(1617,1153060608667295957),(1618,104464813047943),(1619,3136216737647807332357),(1620,125906229543045),(1621,7969961830873688367239),(1622,563000535318634528),(1623,6107602964),(1624,391858252256043033),(1625,16040583293),(1626,9224493560170953719986),(1627,35737819299862),(1628,4612194980714980483113),(1629,1121520017039098049),(1630,990910679573217413),(1632,9076870068535266394247),(1633,436884899660742676),(1634,140754468642997),(1635,131404391637142),(1636,1153054010859290769),(1637,15089684372816524361732),(1638,37782363340203724858834988),(1639,123709823844433),(1640,132506252222647),(1641,68726725025851),(1642,8523368657784919343254),(1643,1067452079008948356),(1644,127008694263961),(1645,990910675546194053),(1646,139105000169697),(1647,136903627808918),(1648,1121531562515169449),(1649,1153058409308528856),(1650,972894631594926228),(1651,436884902143926289),(1652,8302007727800557535380),(1653,1108004270019068039),(1654,140752589619405),(1655,972895730904801415),(1656,118761685901447),(1657,136903627808903),(1658,1108012516356276359),(1659,1121528813937500375),(1660,9335137996365948010660),(1661,1139543212782297220),(1662,3726688205987186515988),(1663,9076766473647597731975),(1664,139102651064473),(1665,12953452716),(1666,113812205387911),(1667,138003206561927),(1668,1013428677710069908),(1669,1085491220020134093),(1670,68727060881470),(1671,8781695141205171814550),(1672,990910679572709523),(1674,72846340961463739788607638),(1675,972861642083852297),(1676,35738154885168),(1677,123709555343565),(1678,35737819324438),(1679,391848905400557593),(1680,1108005919353659527),(1681,4575080794195117850661),(1682,508967236401635369),(1683,118759403757718),(1684,1085480221950484616),(1685,77682560577619534850367654),(1686,8892344070006422151300),(1688,1108005919353659542),(1690,1139543212245655772),(1691,7932955736241568268438),(1692,126457663250599),(1694,1040432131183288470),(1695,1121523864859762841),(1696,139104932995303),(1697,139105000063069),(1698,1837521980522930254),(1699,30829748465705265861550086),(1700,98967322140813),(1701,4575080795294830805029),(1702,1040435979809603750),(1703,9445818456959310561485),(1704,224307687694414),(1705,3320765255824324354092),(1706,9445854497302006997205),(1707,88859848212345678522023942),(1708,1040457421293019305),(1709,1139543212715376833),(1710,2292073234949162710815533139550214),(1711,563003285440069692),(1712,1153058409308422313),(1713,141298586280021),(1714,74961665921338909469622420),(1717,1013428126947401881),(1718,2515298598551167508531403343396908),(1719,508967235126427693),(1720,563000534513369133),(1721,11946590260),(1722,9187437930889862357145),(1723,12282405017),(1724,14832083004),(1725,184665178586120209),(1726,116010624778388),(1727,140754200231990),(1728,27204004159657838140555282),(1729,4990064567963310287404147288637574),(1730,29139474219027),(1731,436871705521192977),(1732,3210116305033915342873),(1733,9335178527112722571438),(1735,819711761392771113),(1736,136904768684215),(1737,1080994217999433876),(1738,140754468946133),(1739,1130524467044843668),(1740,5192893616968946859784893688610984),(1741,71335183677961894102442152),(1742,4612122914324513988628),(1743,972870438513442949),(1744,1139532215988297893),(1745,1139547611097506004),(1747,1139534415213011092),(1748,125357547167876),(1749,139104396026081),(1750,14765203603),(1751,83572547723273),(1752,9445872508401713119380),(1753,15053092659383337893938),(1754,454892702778163205),(1755,463893304023654407),(1757,47833453633555),(1758,100616857895054),(1759,130303738986644),(1760,33539064520742),(1761,391843405828882440),(1762,508962289807368260),(1763,19647295310230786880356356),(1764,563017029335531597),(1765,238718270792957957),(1766,34155880939180379420876841),(1767,117110136520857),(1768,1013427024415490181),(1769,959372835650085017),(1771,131947905556497),(1773,139105000063201),(1774,140753663434957),(1775,62127776063527),(1776,1139534415213011140),(1777,3984951630216428855321),(1778,307043285955912527111399260236),(1779,1801487135586017298),(1780,563017029805154349),(1781,84023517582450822507331602),(1782,118761685573767),(1783,118761685328007),(1784,27203708975707367282163756),(1785,60477300727830),(1786,140754468872417),(1787,382851053470777349),(1788,391854952915779628),(1789,382838957635182617),(1790,689133216293077137),(1791,123709689569425),(1792,9335174030110970544343),(1793,1121522215793647785),(1794,1139547611097399511),(1795,30829305680793252013326340),(1797,5132024103121443089840328007811204),(1798,885524789128048197636),(1799,247606143699950350403966746630),(1800,17531416839961858464342022),(1801,139104932864215),(1802,14905261978522136944672),(1803,88255274414892394825711620),(1804,495452587550883862),(1805,30240126918694),(1806,56628540252207),(1807,454892702778335252),(1808,1044931881915957381),(1810,972895727280881799),(1811,968389931113570457),(1812,3542193746401240399948),(1813,37782363340203725060235317),(1814,7584186447),(1815,8560329705974398263431),(1816,1918569482702643314692),(1817,5132024103121443089840328007811207),(1818,13503521126143398363185),(1819,1031424932129742981),(1820,130307229155533),(1821,391847256133115929),(1823,117661570228361),(1824,1153060608197492909),(1825,9076838540038198648975),(1826,9076766458802244731033),(1827,463904850171043881),(1829,563012082741321776),(1830,382835107062530056),(1832,61026586640406),(1833,3431445720266246045740),(1835,216195324652494865),(1836,116561924366485),(1838,549493036447842323),(1839,53881573204018),(1841,34156250045217882449068076),(1842,140752589594832),(1843,9187491977934352736390),(1844,1139534415213011077),(1845,972895729294295190),(1846,463918594737496105),(1847,270245118056177705),(1848,118210789040294),(1849,118207768854664),(1850,1842007985816510510),(1851,562985691240636464),(1852,31131795439656287464644612),(1853,4612122914324849532953),(1854,7382458423),(1855,25993934493259411985842180),(1856,436884902143983641),(1857,75264709109552351511199879),(1858,68726725238869),(1859,292756517445353489),(1860,16577372324),(1861,563003285440045109),(1862,1153045214430617745),(1863,463906499438485545),(1864,563012082741026871),(1865,162179173105668),(1866,118761551241366),(1867,34156176249234388490338350),(1868,127008090284185),(1869,116004651442196),(1870,126457663250575),(1871,17531453733450004876681220),(1872,68723436593188),(1873,34088820334630),(1874,123709488275664),(1875,454899299512557576),(1876,382819713698390024),(1877,2089311044680134223620899460161575),(1878,454917444138770437),(1879,508967237945114662),(1880,1139547611097522392),(1881,14646962510098753290244),(1882,1842034374364053553),(1883,7382507579),(1884,563012083143811134),(1885,37936372719621),(1887,563017030879060045),(1888,283753167957860360),(1889,143617668984422448746939432964),(1890,508942496182009897),(1891,8389492827),(1893,68726724976693),(1894,309517654139239919536151314476),(1895,13429788191944442781740),(1896,27203708975711765798461486),(1897,563012080190865453),(1898,124807321936022),(1900,83017490423861),(1901,4575224926977527496773),(1902,30829748429675369062522886),(1903,563017031214809165),(1904,222105711403052),(1906,62129319690299),(1909,120959500714117),(1910,67627347927078),(1911,4575080794195117850668),(1912,56631426015279),(1913,19647332235249081842548777),(1914,508950742452011053),(1915,945856537129287827),(1916,9076766473643772420231),(1918,91813382119477),(1919,14647097629632178044934),(1920,391835709247488007),(1921,1040437629076996246),(1923,74357498236005667501957255),(1924,508942496181723153),(1926,9076667379610442629270),(1927,47834259382294),(1929,26391030702085),(1930,7305658334849832984711),(1932,139104931807316),(1933,16980279383),(1935,1040433780786299047),(1938,292763115857453076),(1939,490917101146767368),(1942,1567320846489067599),(1944,68725584339004),(1945,127005875339414),(1946,37480242588286357860892692),(1948,17181450412),(1949,104466155225230),(1952,463909798443147286),(1953,4501505510174120886311),(1956,9335083949869669654692),(1957,7305658333200229924999),(1961,16980353120),(1965,382836208453361669),(1971,1157564208629153856),(1972,139103321989303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a31dc5210f89 0xfb42d943138822 0xc82208c617042e 0x1c9635781d90cba) (w 0x1f1640c83fd07ad 0x20ca40cc38b0ea9 0x331441b493d998a 0x275615483b0906f)) (q (w 0x2752400ccc51001 0x81411649d58712 0x27960a08b00840b 0x35323fdcdd70ff5) (w 0x7d470c49eb8432 0x2a6c767862a9427 0x18045094a3b8c02 0x14bc6c988aa9427))) (q (q (w 0x29460358970948f 0x180e30183df11b5 0x295e1cb8c7f0eed 0xe7a55dc5831065) (w 0x1852566c0f501de 0x12b42cc4af98d8e 0x7240af4b018c92 0xf742cf415f92e2)) (q (w 0x207c48e886a9647 0x1d4c135491d8d8a 0x24744194b47900e 0x9ac2908d3504d6) (w 0x247613586c5198a 0x111c31385d11945 0x148443786010ab6 0xc04135891d10da)))) (q (q (q (w 0x3adc755430184d6 0x175454c859b0a7e 0x158c3008c170bae 0x247440f886f10d6) (w 0x2d41194b4d8602 0x9a413284590766 0x10bc3b28b8f0f3a 0x14fc54d8d250816)) (q (w 0x207c43786010582 0x14ec3498b4d0ad6 0x2d64368301123a 0x3b843ce8f0908b1) (w 0x175c2ea878f0eca 0x1c32180c6290c56 0x3d9c30a44598d92 0x214a30ac53b10b2))) (q (q (w 0x189a22cc26b08b2 0x1164403445388a6 0x3d9c31d861488b3 0x397a30ac8530a76) (w 0x158c43786011602 0x210231dc2f51c76 0x18ee31d826784ce 0x9ac31d82951065)) (q (w 0x1ae453f429590d6 0xbe4370463b9be6 0x1ae40ff864f0e86 0xa5405a470d9de2) (w 0x1e6a14ac61508b2 0x11663138ddf0baa 0x37ca14ac29510a5 0x21bc3008a99095e))))) (q (q (q (q (w 0x9ac14a8753070e 0x190c25785988c2b 0xe1c6f986bd0f37 0x18543a9889b0c02) (w 0x1856403829504d6 0x1d4e555895102e1 0x11623cec25d1535 0x2a0429f83e1199e)) (q (w 0x21343008a990c06 0x5d4083878088b3 0x1e060a08b031556 0x1354110845909aa) (w 0x1e0442444598a42 0x2a6a22cc4d508b2 0xf847088e97057a 0x2a643018a810a7e))) (q (q (w 0x226e1c483830c02 0x18545a38459100d 0x2ea222cc26b016a 0x4b41c386159e82) (w 0x384407a837a923b 0x236c58083e10e1a 0xe0c2b186bb1502 0x1aaa386c91d0712)) (q (w 0x3842355c26b0d8a 0x191c48c830117c2 0x23245408a8307c2 0x14fc43786011532) (w 0x88429d870d0a82 0x226c437470d923a 0x20ea44dc91d0442 0x357241dc84d125e)))) (q (q (q (w 0x2a0c1f0830117c2 0x180c54c853f1502 0x1c3444d883b0c02 0x21ac48e82210a76) (w 0x2d414a84590d56 0x4ac1f08a62852b 0x1484189873a8603 0x298c198859e8627)) (q (w 0x2d42b6885287c3 0x1b14189445984d6 0x18043cd88c88627 0x15b61c38d1d10de) (w 0x13542b687811081 0xa54135831308b2 0x177454d4459816a 0x38443a182bd0eca))) (q (q (w 0x116440341ff83fe 0x7646be88e488b3 0x116405f8833120a 0x2d414a826b0a42) (w 0x15b6364872488b3 0x21ba22cc459100d 0x2c0431d45dd8626 0x177430083e10b2a)) (q (w 0x4b417a8e3b066e 0x99c42943e184d6 0x20ca133c26b07c2 0x148413388530ada) (w 0x2d414a845904d6 0x93617b824c84cf 0x383c3e583a31475 0x2a6a1f0c24d0dce)))))) (q (q (q (q (q (w 0xf8415e836f139e 0x166c32586431192 0xf86300824d03fe 0xc6c38e835302f5) (w 0xc17c80ef01ba 0xac46b687d481bb 0x3740bdc3e10496 0x15ac53183df095a)) (q (w 0x14fc1808d1f0442 0xf7c0bd40dd8c02 0x7fa0bdc6010a7e 0x190c46485410712) (w 0x9340bd859f0b32 0xc0429f80dd024e 0x1a4c68f886f0c02 0x9ac189856b0442))) (q (q (w 0x116413380b5052a 0x5ee0da883281bb 0x5ec0dac11f1065 0x2d414a80dd123a) (w 0x19fc436845904ce 0xe3a05ac5830a76 0x2ee416540dd870e 0x7fe278853282f7)) (q (w 0x2b7a126c4b5126d 0x184457e42678242 0xc4e367890a852b 0x20d21a9c9610925) (w 0x7b4761438f8d7e 0xf8620785e487bf 0x184425b8a8707e1 0x11662d585af068e)))) (q (q (q (w 0x3bc07a83df16b9 0x7ec54044ad85ea 0x16a402e821a89e3 0x195c56045218b56) (w 0x14542ac456d8ca2 0x160e05f88668a2b 0x100a2eec5f30d65 0x39a45c4460395a2)) (q (w 0x1af231dc47d098e 0x3c7c2d9467f9dda 0x197c2d946ab8ace 0x1c363288b5e8d93) (w 0x4e0b3801302c5 0x1c961b9836b1bf1 0x1cee6568be30ea1 0x22b2359c6db0d65))) (q (q (w 0x5c459987ef0272 0xe5c476478182ee 0x20d61ba8e6e8f37 0x20ee328865b097d) (w 0x124c01e8017165d 0x226e0b18169092e 0x59c01f80410b39 0x47c48848ad97be)) (q (w 0xc2c0a780ea9193 0x2f541d848ed890a 0xbec01f89b69223 0xcd419c801302ce) (w 0x12ea488cba51222 0x210a48cc6570cc6 0x215a48ec845017e 0x1f4c2f4495180a6))))) (q (q (q (q (w 0x113c5ac49618eae 0x28ee0a08ae6939f 0x343a531c5b70b11 0x94c10a87770542) (w 0x237e33988de94ff 0xeb2568c309176d 0xa44b74afd86e2 0x2c06046882292df)) (q (w 0x17042c48cd70b09 0xf943c48750968f 0x2d662338d1a969b 0x38a25aec5230941) (w 0x239c2a14b5f8826 0x2e2667283d891cf 0x2e122fac5f50b15 0x2e1617a80f301f6))) (q (q (w 0x3bfa5e8c4330e31 0x11dc2494bd581e6 0xfca5f0c0f317af 0x2ee416344398872) (w 0x166c61585989773 0x305e28189e29807 0xeca615c5230951 0x35ea61bc2c50356)) (q (w 0x148c4644c538356 0xe1c4d68d189193 0x14fc28449ad8d02 0x38aa63fc7b301f2) (w 0x59265fc6991c5a 0x109c0cb4cc5807e 0x333e0aa8adc884f 0x133c66bc1430979)))) (q (q (q (w 0x346e1b981329a27 0x1ba2697c5d90d35 0x186a078c0f101ee 0x34ce2d785a9053a) (w 0x1e4c69ac7891805 0xeec49283be9a77 0x359e2e987c09abb 0x2d72602c4f91809)) (q (w 0x13546154b5d89a6 0x35a61818ade9857 0x1bb6376848106c9 0x2c2a6b6c0ef0dc1) (w 0x30926bdc7171c76 0x1292612c5631de2 0xca4252cce50b02 0x289e5138b148b03))) (q (q (w 0x3612529c1b114a5 0x35d258ac0ef0382 0xa525c4c4d71712 0x10f40624ce587d2) (w 0x1b3464440c5819a 0x17b42c2443d8cd6 0xc626bac5c11913 0xb0457e4d8d86e2)) (q (w 0x2a9e3238aa695fb 0x16b26c9c5d317cd 0x15642ae85130a3e 0x36e621f84bc9b4b) (w 0x12ea47ac8f517e5 0x353a6eac66d07d2 0x9841d9451f8a3e 0x159c3e44dd784d2))))))) (q (q (q (q (q (q (w 0x38261b683de9bb3 0x116e2a7842f08b5 0x19f2711cbb70da5 0x1552714c6cb0b82) (w 0x298a2aac45f0d96 0x146c2514a638ace 0x30ae0898c2a9c7b 0x392612f825d063d)) (q (w 0x5dc25180291621 0x2c462918c2b1666 0x153a615c2a91d01 0x1302727c50305de) (w 0x241425144c1827a 0x33a272ac48b09f2 0x2d6c7254ce9879a 0x10e621c84bc96b7))) (q (q (w 0x6ce3a6872b0365 0x181c1b583731999 0x1cae1608c4b177a 0x392e0a3813d001d) (w 0xd2a72dc78916fd 0x16640f583dd1266 0x2fb469d49338b36 0x34d43a84d3b95e2)) (q (w 0x398626882449a6b 0x12dc53f8a8b1a1d 0x3aae5938c189cdf 0x2a842928d4f0805) (w 0x35e42ad45258a2a 0x1ef4284869a9a9f 0x19c40aa8ac29af3 0x3a762208e9c9587)))) (q (q (q (w 0x1564550851f187d 0x2f9a28fc6d1098e 0x30fe2eb8a9b04ba 0x161c2c4842112dd) (w 0xfbc655496f83b6 0x149c20c855a9957 0x3b0e27983649d7b 0x395a764c2fb07bd)) (q (w 0x1b345574e578586 0x2e863358ba0955f 0x300a1e4c2530791 0x96c7644e5b9cb6) (w 0xdfc46c83350672 0x13d61b284f49d9f 0x12fa76bc17f031d 0x3943324ee381be))) (q (q (w 0x3b8c25184ef1832 0x3962b3866d08fa 0x392277c66d19c9 0x19c42624ce58016) (w 0xf7c19b4ee382aa 0x34c2773c64d08ee 0xe1c5ab4ee98286 0x2ec00c816896af)) (q (w 0x1344774401980d2 0x11f425d4ee98cd2 0x2a7225dc6690992 0x1b1c5b34a9d8c02) (w 0x198c19e84c496cf 0x232e4658c08867b 0x13ba69dc5371a75 0x1d406344ef8b6a))))) (q (q (q (q (w 0x2e3607b8b8c9df7 0x35627580d51b01 0x253266ac3ef19a9 0x53c1a34d81835e) (w 0x2bfa77fc6710616 0x19b425f4aff822e 0x3c2e08e88cc9e0b 0x258e679896319bd)) (q (w 0x3352788ccf31e15 0x98c2bd4f1782a6 0x3c7e5a087929e3b 0xec24a4c51b1291) (w 0x24446c08f2184be 0x322791c1af070e 0x27cc59f4f298142 0x3cae1e98bf893e7))) (q (q (w 0x132465e89631635 0xe1c673496388fa 0x3cde150861a9e5f 0x108e017842307ad) (w 0x3cf64198111100d 0x5d26b6c0f51ad9 0x191c41a4f3f8286 0x5447e4f419356)) (q (w 0x3cea4b8c97101ea 0x34f21c9cb3f0726 0x1f2c2f14f3b82aa 0xfdc28545e38dce) (w 0xa841a543f78a22 0x19bc10a8a910a17 0x2a4607189228a23 0x2b9a7a2c14f07e1)))) (q (q (q (w 0x19941b0892301be 0xc0c2b3866f1522 0x77c08483269523 0x2a44181821504b2) (w 0xc0c06f83469e8f 0xc9a7a6c66f1e8e 0x3d142884f4f83be 0x10fc7a68f4f04b2)) (q (w 0x2a447a387c90b56 0xc0c2b3866f001a 0x78c3b58ade801b 0x2b7e02988769523) (w 0x19bc10c8a870f91 0x3400783030ace 0x2a1e18185671522 0x11fc3a38c890805))) (q (q (w 0x16c1a583610cca 0x96418185a707e2 0x2a1c2b38aa91902 0x1d821b0c6110cde) (w 0x287c0074a918432 0x2a4610c8a911913 0x159c00683610b5e 0x32221b0c66f150e)) (q (w 0x16aa644c00f03c6 0x2a1c00685671522 0x14445454a918cde 0x322410c87c900b6) (w 0x2a1c00683030ace 0xd8654883611522 0x144633783ef1e0d 0x3c0198a23064d)))))) (q (q (q (q (q (w 0xcc3b085888067 0xd84288800d0606 0x16d4437400d8ace 0x120c4cd4033801a) (w 0x100c1e885f486c3 0x3bfc00745f583c6 0x1f26654800e8ec3 0x162e0f183d10b15)) (q (w 0x19bc77f8b2118e9 0x266e00685a30606 0x2a1e00685b710e1 0x219a548c1810341) (w 0x21945438c8980a6 0x16c22b499b9336 0x78c0ef8bbb0696 0x168c1818c230606))) (q (q (w 0x266e4cd866f001a 0x2a1e33781570989 0x99c007810d1245 0x266c181847d150e) (w 0x1aac10a850a84cf 0x266c181866f04b2 0x43418186ed1e9e 0x142e0a585670cde)) (q (w 0x1aae34884010c35 0x225a376c9ff14e1 0x1b54446853b1cca 0x2d44334a8791de) (w 0x3cdc21d8a871847 0x17fc2da837f0dda 0x159c33782190b66 0x342db82671336)))) (q (q (q (w 0x2b6a133c30313d6 0x4846b44145828a 0x99e2858267001e 0x142e18186ed13d5) (w 0x3a543c6ed15cd 0x142c54380df1642 0x2b6a06fc3031246 0x13d4476450b82ae)) (q (w 0x51400748ed890a 0xd2a0a2c3031c6e 0x1c24543c5b31e6e 0x8b4007806103d6) (w 0x19bc0dc81e30466 0x342da83030ace 0x55418183271336 0x23b402988670582))) (q (q (w 0xc0c2b3866f10ce 0x23b2019c0530066 0x1c2618185670cde 0x8642d98cb30695) (w 0xc9c0f188ed801e 0x266c18185670cde 0x16e44118709105a 0x208c0aa800d00a6)) (q (w 0x342dc80530066 0x23b2019c26710ca 0x19bc43981090236 0x4140a247098606) (w 0x266c2b38708828b 0x55443340338066 0xcc43280530e13 0x37c429403384ce))))) (q (q (q (q (w 0x51449140338066 0x16dc019887081bf 0x3c6c3844033801a 0x1c262c18864828b) (w 0x51601982670289 0x51438484850989 0x19bc019899b04ce 0x3c10c8a869047)) (q (w 0x51438483610bea 0x342da899b04ce 0x19bc2b383030066 0x77c7a443619046) (w 0x1ab42a886b0905b 0x23b42fb8bba91db 0x196c18185a10696 0x1c2425e866f098a))) (q (q (w 0x266c1338033028a 0x8643e4434b801a 0x266c1a585a18b66 0x208c33785670606) (w 0x138c6dc85a08697 0x37c38483610696 0x16dc4cd8267028a 0x159c1818033001a)) (q (w 0x1a42006c8230cde 0x259a019ca8b04ae 0xa0c311843509ca 0x30f420983ad0d7a) (w 0x37e1b889570d02 0x1a9413f840b0e31 0x32b45f183b3075e 0x34e1a780d2828b)))) (q (q (q (w 0x17ac34b8a0b0fbd 0x28c4209896484cf 0x139434089570d3a 0x23bc21a86810d3e) (w 0x78c4f383228697 0x56c1d743618652 0x1a965c684968b43 0x1c2671a8b8b13a1)) (q (w 0xdcc1d682610d39 0x6960bf81a48f93 0x1e6a411c669147d 0x16d414a479b82aa) (w 0x130624284c0852b 0x2e22476c14114ad 0x3bc6c249658232 0xb5e36382d692cf))) (q (q (w 0x24ca22cc66f08b1 0x35240cb49338ce2 0x27462e886969337 0x18f42d582910a41) (w 0x18f628b855a8523 0x24523d8c7b10c9d 0xcbe2b3832f03b2 0x25d248ac00d1065)) (q (w 0x279e1ba895904ca 0x1d8c3d786811af1 0x28c636686769417 0x1a0e34184e50d3d) (w 0x215251fc529032d 0x2a1e430895192a2 0xcd25c4c147001d 0xca21a8c351069e)))))))) (q (q (q (q (q (q (q (w 0x2c245644b8d822a 0x255a584c6c70bd6 0x9c0074b05960a 0x3cf41948b3302ee) (w 0x20cc26c8159121a 0x328e3628ca2995b 0xa42659c10b1a21 0x19b40f181d91396)) (q (w 0x16d434b8c870ace 0x272e2e08cf68523 0xeea5a8cb511961 0xe1c4294d118d9e) (w 0x141c27f8b509ad3 0xe1c688885296a3 0x21c4096833506fe 0xd5a6bcc05304d6))) (q (q (w 0x70a1abc8530d9e 0xec20e1cd7905ea 0x3c43cf8e151a36 0x59268dc579118e) (w 0x21c26bcc06b01ee 0xdfc13580531a22 0x1c5c7674d8590a6 0x4b46c28d791a22)) (q (w 0x214c40f805310e2 0x1cae395854c8e2f 0x21ea3d1c46b0f45 0x189a6c2c0bf016a) (w 0x32bc473496192c2 0xc240f782589c2b 0x1dc41fd41ef8cc2 0xa14146859e8ee3)))) (q (q (q (w 0x6ac162828a9ccb 0x33b42d6855c9d9f 0x3c1e1f88d328b5b 0x27a227bc18109ed) (w 0x2952243c247090e 0x83c22c49e98616 0x10fc7378e3e88b3 0x23146c887cd126a)) (q (w 0x24d610786610612 0xfc452ac05b034d 0x2a2c21f8e430542 0xff400489ae9c7f) (w 0x390e2b38d3317e6 0x16dc64c85671c7e 0x100429981929c7f 0x37341c8453387fa))) (q (q (w 0x3d163668a9e9b9b 0x373a7a3c1bf073d 0x259655689650cc6 0x144e23f851311c9) (w 0x46457f80271af9 0x239618189448233 0x371a4a2c6d91885 0xb0471a4aff92e2)) (q (w 0x4a45a08e070fae 0xfbc36484c48faf 0x17fc3eb8011001e 0x370475b853d03d6) (w 0xe1c5d28b7316f6 0x48c452866d04be 0x3c8c0948aff107a 0xe1c5d28d81111a))))) (q (q (q (q (w 0x14ec0d7828b1716 0x2c744a384028faf 0x153c27c86af0d16 0x38d430f8b4b0db6) (w 0x1d2c3b287dd080a 0x14f40f582030e86 0x1f5c5b98dc11d6e 0x14ec1d086730a8a)) (q (w 0x4a457f825f0a6e 0x2e941458b8b1e46 0x163c0d78d81070e 0x1ef4282869a8d17) (w 0xdac29e87090e32 0x1a2c384c68111de 0xe1c29b8b8b0b1e 0x36040d7828b04be))) (q (q (w 0x14dc5c587088d17 0x1fe2384c25f070e 0x100c16283eb04ee 0x1d943ee84051c6a) (w 0x443a1874b001e 0x14f40f58e070406 0x2dcc4be8dc11d6e 0x20a45bd87090fae)) (q (w 0x14dc29d88871072 0x4a457f812304be 0x2e941458b8b1e46 0x1a2c0d78d81070e) (w 0x1a2e2978c0c84ef 0xfec6a9871b1bd5 0x1c26326847508ee 0x2c923a5c2b5172d)))) (q (q (q (w 0x288419a47d78ec6 0x181c6668d2e8fbb 0x183c35e836b0e4a 0x20a63408ed3075a) (w 0x3a1241cc0f10ea9 0x17963e983fb0bca 0x1a7a3e9cdd712b1 0x34e340899501a6)) (q (w 0x153a41ec0911455 0x1b1c0394145828a 0x17963ab85e480e7 0x7d45b08c130671) (w 0x148c2ab4947870e 0x18ac1308bb89443 0x4b47284a2b8c4e 0x2c7636183ba95ff))) (q (q (w 0x1662592cd971b29 0x10344ec4b978866 0x7d45cc86bc93b3 0x2bfc70c4b99870e) (w 0x23640ef83289773 0x310e0928c349827 0x1f5a585c8bb1615 0x16d46404d2f803e)) (q (w 0xe2c1ad4d538ace 0x24ea6cac68905f6 0x146c524493b8d8a 0x11a42f884289493) (w 0xb8446c81a48853 0xc446a642e1967e 0x33540074311841e 0x35360a38cd48be3)))))) (q (q (q (q (q (w 0x21ba6ebc2fd1d91 0x23440f4e199e8a 0x3ade1e081829ca3 0x8aa6cec0f91b39) (w 0xa6410f422b862e 0x23f40ae822e843f 0xe2c09281290f06 0x1e0e0fa89830fc2)) (q (w 0x2d023f0c38d1861 0x2e2c1474c3192e2 0x2ece1b68bb29d93 0xcd41a882851a45) (w 0x103c6174285866e 0x1a6447884a89e47 0x15cc61748f189f2 0x23f44f184970042))) (q (q (w 0x386e0fc8e1a9e93 0xca40eb87ab1ac9 0x6fc4ec8c2e8f57 0x1a6c4de84971c3e) (w 0x140c32686451ae2 0x3444b54c2f902e 0x14ac50c8d870af2 0xbe472e496b835a)) (q (w 0x3976607879a9acb 0x21ea4dec0f91379 0x21ba7a6c88700a6 0x2b441db4cd199a2) (w 0x3224568c3970f36 0x3ccc17183b69ea3 0x21ba7aac3970282 0x3d544374f519ea2)))) (q (q (q (w 0x24be49788329eab 0x70431f4f5790ca 0x7ac118822f04ba 0x5040b6834100c2) (w 0x207c4ab850509fa 0x21cc7ab853d12b2 0x21a44378f5118ca 0x3aec59c4f5999a2)) (q (w 0x158c0c1898f1aca 0x19c44e6886710d6 0x2a9431b86330ca6 0xdb41ba82a705c6) (w 0x207c1878f59076e 0x3d5c4d081130d02 0x3d54632887310da 0xe5c7a8886510de))) (q (q (w 0xc245db86dc85c7 0xeda171c86f05c6 0xb8c1cb863385d2 0x3a6c25f42e390de) (w 0x2be443284e301f2 0x19c40aa8ba71066 0x21a4403853b10ce 0x18dc27c82d68c6f)) (q (w 0x2941524637872e 0x99418f42138426 0x207a152c37512b2 0xbb417487ef1b0e) (w 0xb8c40386dd0ca7 0x26864378cd110d2 0x3b427c8397161d 0x233c4354aa59342))))) (q (q (q (q (w 0x11451c800f1e56 0x19c2bc816710ce 0x14f41fd839f0072 0x3bc5528549103e) (w 0x21944d080ed01ea 0x13e4282850309fa 0x3864437863710e6 0xb8c4038cd110d2)) (q (w 0x2e1c0488820919f 0x1d5413d853b04b2 0x1a0434f836d06ea 0x1ba40cb819302fe) (w 0x208601c881f0656 0x69a4d0cac7176d 0x100c27080af02aa 0x25c0bf82590952))) (q (q (w 0x64c5248095005e 0x20840078095832e 0x3e407788651472 0x21cc4348807072e) (w 0x84c20140978c6e 0x3c048809304b2 0x21946c380950fde 0x5fc0c0817d185e)) (q (w 0x268404b81970326 0x21bc31b8873072e 0x201c66888691c32 0x25640f88cf05c6) (w 0x361c3f7809115b9 0x64c0be800f02a2 0x25400880f5032e 0xb8c4038cd110d2)))) (q (q (q (w 0x5440d34095903e 0x4743f7800f0142 0x30bc4328d871472 0x18dc439839701da) (w 0x33444348e1910de 0x25e40f82e3100e 0x62c04281510345 0x2a45a480cb130a)) (q (w 0x14b4201808588c6 0x361c43287ef1492 0x201c4378c2f0ca6 0x2f1c5c340af903e) (w 0x1fbc6d7852b12d6 0xbb4042418b900e 0x292429684030316 0x3d4077831710ca))) (q (q (w 0x1a0434f80af01f2 0x18dc43983970656 0x33444348e1910de 0x207c46782e3100e) (w 0xe5c3198097012a 0x2e9c4e3408590de 0x3344042883310d2 0x2560ee8b8c810b)) (q (w 0x221a04bc5d11329 0x1d3437240af9b0a 0x84e366861a8317 0x298c2c383cd0bf9) (w 0xb8e0f285b70ace 0xbb645b8dbf0b0d 0x13861f788f519a9 0x34b2319c26711ad))))))) (q (q (q (q (q (q (w 0x78c4e64637806a 0x25b42fe83d70b0e 0x94c10b83f107fa 0x159c29085ab0b52) (w 0x399c1518a54842f 0xa8e21f8a8b1e6e 0x186a197c5b7065d 0xff420c82130c82)) (q (w 0x273401a825307ae 0x18ca20cc5851b36 0xda46fd438f871e 0x27541c8812e887f) (w 0x2aa40f78458825f 0x32520f7c5670b6e 0x3632121c2190486 0x6e4006883305e6))) (q (q (w 0x18ce3338e8288b3 0x52c1a2837f12f5 0xd422c8633001e 0x199c31785850b0e) (w 0x20cc2db8567190a 0x21cc4038c9b001a 0x3644339853b1256 0x109464644598b6e)) (q (w 0x159c4e4897307a6 0x3bc70744258b6e 0x1b6464d462f8636 0x116622c83a10a8a) (w 0x28d203dc07b046d 0x94c2b386670d56 0x8de00682e304aa 0x1ea2fec5fd1399)))) (q (q (q (w 0x83c7018d591cde 0x39ba319c5b70ace 0x12d4799464198c6 0x230425ac6a7196a) (w 0x144464d8a230b0e 0x2c2a28aad09ba 0x1164319800d1c16 0x12d2329c5670b6e)) (q (w 0xcf43298c8d0bee 0x19042d78d3307fa 0x199c5568c9b09ba 0x16dc2b38c850a8a) (w 0x12d6420863308b2 0x230430d81e10f89 0x18cc0a08f3314fe 0x159c642800d096a))) (q (q (w 0x78642084590b6e 0x1aa451a89c9001d 0x186c12989cd0d4e 0x269c288847d1baa) (w 0x16dc00686330992 0x219a25ac6670ace 0x3422c86538962 0x32140f08d3f096a)) (q (w 0x210422c85b70ace 0x7864208459071e 0x214a0f7c1ef1c05 0x210421e81e183c2) (w 0x10f62688d90871f 0x32544b98237001d 0x159c1098a8b07fa 0x8de64d86c30b6e))))) (q (q (q (q (w 0xa84537824307e1 0x132411b82150c2e 0x38c2994237955a 0x16dc49a831081c7) (w 0x122427980e28487 0x95435586651742 0x84c1fe84010bfa 0x1514006866715c2)) (q (w 0x159c6428243046e 0x38e2db8c9b0d86 0x7941fe80091e0d 0x3234531896d04ea) (w 0xc462db85670cce 0x2a2c221833b0b5d 0xf442fe82530426 0x159c642800d0cce))) (q (q (w 0x90c64d86c30b6e 0xff453f861a88b3 0xc4422c89af0276 0x2ab42a2800d09ba) (w 0x159c6428243046e 0x38c2db8c9b0d86 0x190419e85ae846f 0x2ab412180e3046e)) (q (w 0x199c642838f03c2 0x38e42085b70ace 0x78664d86cf10d1 0x145211bc4cd10d1) (w 0x100a121c6c1099a 0x8dc556438f87a2 0x30f222cc0e307a3 0x1a4452044b58c8e)))) (q (q (q (w 0x17f400582550912 0xff4200844107ae 0x342698e670622 0x16dc2d582190b52) (w 0x25e2279c5670cce 0x163c27985338db2 0x13ce0f08aad0ad6 0x1aac244833b1969)) (q (w 0x17f44d782550016 0x8541fe84010886 0x159c33385af1a66 0x2e269800d0b6e) (w 0x94c4e684210bf9 0x159c188800b1516 0x13cc299800d0b6e 0x784556856b0b1e))) (q (q (w 0x2e42080e308b2 0x85643280bf1105 0x2c32984d91a7e 0x342db8459155a) (w 0x368a005c84101c6 0x17ac75888d7104a 0x28ba12ac5b70ace 0x345418483650432)) (q (w 0x161a188caa904b2 0x324418885ef1336 0x127c24d849907a6 0x342db85670cce) (w 0x32342e88c3c8623 0x134c42c86810622 0x21cc0f0800d1066 0x1a0461e431184aa)))))) (q (q (q (q (q (w 0xa5219dc83310b2 0x145c0d284030882 0x96419d8bbb032e 0x17442f78d490062) (w 0x32345318b471aea 0x2aa40f0800d0cce 0x95443985670b6e 0x161c31b8d98834b)) (q (w 0x3964761818e83c3 0x7842f785ed04b2 0x199c26686cb0846 0x159c2db8aa9001a) (w 0x2ab418881a510d2 0x2e07188410016 0x210400581ef0c65 0x1f3425b807a8017))) (q (q (w 0x199c1a183410cc2 0x362df8d91041e 0xa84545820f1ce1 0x194c36c407b801a) (w 0x127413685fa81c7 0x1b64071826f0642 0x940c940e389ba 0x52c0cd87e7001e)) (q (w 0x343308d3d02a2 0x16fc1b18d910aa2 0x83c3338d2b01c6 0x3cdc1fe8d9106c6) (w 0x2a2c3e686610cb2 0x16fc005800d0542 0x13422b407b80f6 0x83c03d8e21048e)))) (q (q (q (w 0x2a2c3e686611a7a 0x5042df800d0542 0x2a2c3e686611a7a 0x1ee00685bf0542) (w 0x31d40128023031d 0x340a5819b0fce 0x343c46286670b7e 0x16fc107807b125a)) (q (w 0x1ee2a9800e801b 0x3442040e38c6a 0x66e605819c801b 0x29e43e080ed11e1) (w 0x32e440f41a58382 0x7be006881e83c3 0x32b440342559972 0xa861b98756852b))) (q (q (w 0xb3212ac2550529 0x2c0a14ac8530d9e 0x95414a42cd81da 0x2c43588071082) (w 0xa5625a831a84ab 0x207a0f0c1e110d5 0x3443585d31bc6 0x214a12ac2550016)) (q (w 0x786005800d03c2 0x7843678a6910c9 0x2b6a0f0c2550cce 0xc0c491898702a2) (w 0x78642081e11066 0x31ea12ac4d30625 0x3e443243118d82 0xc4641983110627))))) (q (q (q (q (w 0xc4444284cd1401 0x207c62884b10d82 0x3144006800b100e 0x2cec0f088731082) (w 0x21cc360800d0016 0x784439857d03c2 0x7860e087c2801b 0x7860f084f9144d)) (q (w 0x17c2006c00d10dd 0x14bc58d431194ee 0xd961f484c48677 0xf1403389b916fd) (w 0xbe40d7886517ca 0x13040618efe878b 0x86449b44218cce 0x20ca188c311001e))) (q (q (w 0x2aac18844419312 0x210426881490842 0x30c19e4311900e 0x199c5d083970682) (w 0x293443244219082 0x23441944438cce 0x17541e28a1488af 0x20cc0e080f90f82)) (q (w 0x21ac046c853011a 0x12ac43784430916 0x10840f7800b0622 0x12ac046886e878b) (w 0x10840f7800b0622 0x2c43583c50992 0x5541e284c910ca 0x1e92046c9c71082)))) (q (q (q (w 0x3443441ef872e 0x29b4434400d811a 0x14c4201408d801a 0xf1632988728623) (w 0x32f2210cc830019 0xfa404444439242 0x388400740898c22 0x16ec64285110c62)) (q (w 0x3bfc210808d001a 0x27f421044599082 0x16ec21e4489801a 0x10f64338841001a) (w 0x116224cce7b08ad 0x21041078f3b0cc2 0x201c24c881e841f 0x2c21e8867041e))) (q (q (w 0x2192005c489011a 0x342dd886714be 0x1afc439400b8016 0x2e005800d0842) (w 0x2e005853b0119 0x22fa006c6cf1ac1 0x2fc439808d86e2 0x10861778718841f)) (q (w 0x10f633385bb1461 0x38ca0ffc1ff031d 0x2a2c30d8bf307fa 0x43419344598ace) (w 0xb3c1204327860e 0x132425044898416 0x47c194449b88fa 0x110c5cd449d9066))))))))) (q (q (q (q (q (q (q (q (w 0x14b404c8196893f 0x12861c086b48133 0x16fc2b3896f065d 0x12c648f8cb2865f) (w 0xcec417811d001d 0x199c52288068677 0x3b3225ac8650b7e 0x358c1ac44b7949e)) (q (w 0x2e1225ac867096a 0x8445fd44f3808a 0x201a28bc3ef02a6 0x13cc19945339046) (w 0x2fea279c2f5066a 0x34744cb812303d6 0xa5c2d383c88aa3 0x398440343c99516))) (q (q (w 0x199c33c44b5896a 0x19cc47188690d9e 0x27c464786a08b4f 0x312c304872a8bdf) (w 0x375c19c45f18582 0x35a400545fb866a 0xbd477945fd8b4e 0x13643338c488c37)) (q (w 0x18ce1b8861a8c63 0x21a431888730016 0x20aa31bc8070bfa 0x21a426c86371562) (w 0x306231bc4b5100e 0x2c7c54b46419712 0x48c09c813f001e 0x2c31b88331a4e)))) (q (q (q (w 0x201c2fe886909b2 0x21a41878cac8c6f 0x2bf44134653900e 0x2ab43298833188e) (w 0x18c4439863709b2 0x12d440385fd10d2 0x38222d3c5a710a6 0x18c618c85fd86ea)) (q (w 0x18de320813d1831 0x335a320c4d11d31 0x31a4439465387d2 0x1996429866711be) (w 0x21cc63480bf1255 0x214c33386730cca 0xcac3338e3e8ccb 0x1a4c32084b50016))) (q (q (w 0x19062d38e190c3e 0x38643208b3d10d5 0x214c2d384d711ba 0x2cf42d346418cca) (w 0x1a9e556886b1c32 0x1aa640f81a5162d 0x24144b2811902ed 0x21ac70c86a91066)) (q (w 0x2ab455784b51382 0x199432086a710ca 0x198c2c0411990a6 0x12ea2c0c11f0646) (w 0x185c22c464187d2 0x16dc005832b0cce 0x1a9e12982e28ccb 0x1aa607980fb0bf9))))) (q (q (q (q (w 0x38f208cc119100d 0xe1c319447f88fe 0x219c29d85a68d57 0x1b3608888328d6b) (w 0x201a372c50310c9 0xe842d38545128a 0x46635a86930232 0x14ca395c5451289)) (q (w 0x46635a81190b76 0x21ac35ac5b70a65 0x1f0e79787f08f4b 0x29142d3853b10e9) (w 0x16dc40386670f4a 0x199c33d45a790d6 0x1f162c188728f4b 0x21ac35a85a70232))) (q (q (w 0x1ad608c88728b4f 0x2c0888a751065 0x207c2d38c7901da 0x3c6c35a4111896a) (w 0x444611811110ce 0x3c6c49481118d6a 0x46408884d710e6 0x2c044414111900e)) (q (w 0x199c2c0867a8233 0x16062dd867a896b 0x20ca2d3c26b0231 0x12ac72844b5896a) (w 0x1ad6122811110d2 0x12ac4198e5110d1 0x1f3608882450b6e 0x21cc250c4a11a35)))) (q (q (q (w 0x214c43281af017e 0x1f3408c881f10d2 0x20cc12281110016 0xf7a08cc5b7096a) (w 0x3a9c1188ea919a6 0x20a23e6c12d1af2 0xb0405f8873070e 0x12d4429886f10ca)) (q (w 0x17c443547e78016 0x2b5a2f8c86f10ca 0x1b0466e865b1baa 0x219c2f888730486) (w 0x12d43f388530b6e 0x466122881f0232 0xcc34882570a41 0x26bc18383ff196a))) (q (q (w 0xcac7218567001e 0x11ba019c6670016 0x90e3b98191011e 0x21a208cc1190f49) (w 0x214c40f886f1386 0x239a1ffc00b0222 0x23d46dc44b58d0e 0x2ab435a452187d2)) (q (w 0x169c33386790d9e 0x46455686790d9e 0x20cc12281110cce 0x169e21a88e68233) (w 0x46633385810231 0x4440ac8a6d09b9 0x2fc42b45818232 0xa8c10b45f190aa)))))) (q (q (q (q (q (w 0x326c360832f1c86 0xcac33384dd0b02 0x20cc08881590016 0x46411b85b70232) (w 0x1b7c5f289b6842f 0xe1c37f89d5174a 0x9bc0eb8b928547 0x2dec4798987001e)) (q (w 0x160611b8118865f 0x124a250c1610941 0x1f3403384a116a2 0x128623985d30582) (w 0x1372348c50713f5 0x160408c811102b2 0x12840e1881e8d6b 0x163c005811110de))) (q (q (w 0x1f14433885314da 0x160410b86b510d6 0x21e08c808710ca 0x4840868211001d) (w 0x1224569826f0146 0x78c3b58328821b 0x390c25983ef0066 0xd641d087168067)) (q (w 0x44404388690d9e 0x46426988650016 0x21a4484886710d2 0xcc26e4087810e) (w 0x564005832b0cce 0x21c2a281190222 0x1b0c2db8567087a 0x23ea019c8331936)))) (q (q (q (w 0x70e46c83b71582 0xb3c3308acb090d 0x9bc191800f04ae 0x4340eb811f121a) (w 0x436333843d0b7e 0x21940438a0f0231 0x85e5078864823f 0x21c4198e510221)) (q (w 0xc8e6a0886e84df 0x21a1acc38711dd 0x17fc1ac443d8a76 0x21cc005826f1932) (w 0xc8e21e80870646 0x22d44868517001d 0x21bc2dd84dd0646 0x1514419811102b2))) (q (q (w 0x21c08f81190916 0x281208fce1910a6 0xc8e19a85fb0bb6 0x4440ac810d09b9) (w 0x20cc04385450232 0xd6630387bc821b 0x196433087f70385 0x43445a800f1c5e)) (q (w 0x21c2a286d9121a 0x16fc33388330cee 0x43608f861f0d26 0x2f940e1c74f1d65) (w 0xfbc5a944878dbe 0xe14615448989ba 0xdde3b7875506ee 0xcac01c848917e5))))) (q (q (q (q (w 0x29ba250c54502b2 0xd3412c829d0912 0x125c25080f106ee 0x161c1e0803503be) (w 0x199c2e885db191a 0x26042a2883302b2 0x16dc2b3800b0222 0x9bc2f7881f1932)) (q (w 0x21c08f843d021a 0x267428189950232 0x4360438119087a 0xa762df85b704dd) (w 0x1514137803307fd 0x2fc08f861f010e 0xce086848b10e6 0xe1c4af832f0fdd))) (q (q (w 0x2c019881d10a6 0xa7408f80871066 0xce0868873017e 0x85c019810d0f89) (w 0xa5a019c0870232 0x2db4642408787fa 0x249c2018a610c22 0x6bc1a4812312fa)) (q (w 0x16ec70c86bf10a6 0x26744c086670c3e 0x4440ac830f00ae 0x43626688690066) (w 0x1ba208ccedd12b5 0x21ac6e6811f97ca 0xcc2df85b7103e 0x85e4ce81110016)))) (q (q (q (w 0x1ac416a82a70515 0xc3c1e48c850cb2 0x4440058033035e 0x3cdc663426f8186) (w 0x9bc2b38c990146 0x2984201853107fe 0x25f410b85510186 0xd2409181250252)) (q (w 0x199c42981af117a 0x15c4ce898105ea 0x4440ac8033061e 0x21a4086886f0016) (w 0x95c18640c3899a 0x326422c866504a6 0xcac33385670b6e 0x85e019830f0016))) (q (q (w 0x207c10b8e1f10d5 0x260417a80c3103a 0xc3c02b899d01f2 0x2c019811102b2) (w 0xf142668869021a 0x564019830f0d26 0x3c5c00740c38222 0x30c23e8cbd021b)) (q (w 0xcc187805710ce 0x30c417811102b2 0x2ab202bc8650a5e 0x387c40f42178186) (w 0x30c17a886b048a 0xcc02b821701f2 0x387a02bc00b0222 0x18c419b40c381ea))))))) (q (q (q (q (q (q (w 0x3864429421785ea 0x3754620896284af 0x1904221426f88fa 0x21ca14ec47d0992) (w 0x39ec42942d580ae 0xc3616a80330222 0x11f45cd810b0219 0x12c2085c4c9053a)) (q (w 0x42a072c00f01ca 0xc3442a84c9155a 0x3966ea80e4861b 0x6bc197c3711299) (w 0xb54088800b061a 0x1a9c109430d8066 0x326467184250a42 0xcac33385670b6e))) (q (q (w 0x15c019830f0016 0x84e2648245155e 0x43623e85b10219 0x2e6c08683ef1199) (w 0x84c264847d0cce 0x3e460b410d853a 0xb5401985d310ca 0x21ac70c8111021a)) (q (w 0xd361ba87508427 0xcc18784190b0d 0x326404b85b70ace 0x21c1db43778a06) (w 0x25bc0ea89af11b2 0x15c1bb8681136a 0x187c64c85b70ace 0x84c43285031c32)))) (q (q (q (w 0x21e16a830d021a 0x207c4e087c110d5 0x1b3c006861f19c6 0xcc4348e19099a) (w 0xcc07c805710e6 0x1b3c671410d8222 0x13840724213899a 0x132423e829d048a)) (q (w 0x159c2db821310ee 0x434005832b0cce 0x434085887681cb 0x7a42af410b81ca) (w 0x11f42918b5d053a 0x2fa42ac4213899a 0x1b3c558887d0ba6 0x1b3c1098879099a))) (q (q (w 0x21cc08680e50216 0x133455840e580ae 0x2345df887c8217 0x2c085885306e2) (w 0xcc02b88730222 0x21a4266826f01ca 0x21e433808707a2 0x134c006832f10a5)) (q (w 0x231a006c00b0066 0xcc006886501f2 0x3604381110016 0x21a4072c53b010d) (w 0x36006826a8217 0x2c5410b410d810e 0x70409682f50186 0x84e26981a48187))))) (q (q (q (q (w 0xcc08680c3103d 0x30e04381110016 0x28a086c4d31559 0x15c00482e304a6) (w 0x16dc6c18033061e 0x199c2b380870956 0xcda10bc00b0656 0x21a464c821703d6)) (q (w 0x8846c48865021a 0x21c096803305ea 0x21ac30f800b0222 0x3440f40c38186) (w 0xca006c0870186 0x444043800b1a3e 0x84e10980328187 0x84c434854914f1))) (q (q (w 0x4440438d8910ca 0x2c5c01981c10016 0x84e019800d0ba6 0x16417183931761) (w 0x85c0048acb0142 0x326442987ef1b06 0x43443481af035a 0x84c43585670b6e)) (q (w 0x199c1108d8910ca 0x2c019830f0656 0x21c25580570222 0xd5a006c00d0c3e) (w 0x42c006881f0186 0x1d42006c05710e6 0xbd441a894f095a 0x3554107886480af)))) (q (q (q (w 0x21a442985bb0d96 0x199c0728e1910de 0x21c01981110016 0x123c350400b801a) (w 0x398a006ca070636 0xce314862d0812 0x32ca02ccac31081 0x2a9c00640878a46)) (q (w 0x33342a6400d8ba6 0x15342828e5a8187 0x39630085630a7a 0x1562085c66914e5) (w 0x369425d410d8a46 0x1dbc1bc4111899a 0x84e6028832841f 0x20e210bcb211065))) (q (q (w 0x282a122c1fb03fa 0x39f476f8541071a 0x9be340853f11de 0x192c3248cfd1429) (w 0x1f4c770429d81f2 0xf3c4a4840285ab 0xb8e490808f17f2 0x20ca186c3871195)) (q (w 0x119449d432f9192 0xdde1b88a2886af 0x1de21e4cb0d1065 0xc1c41943cf8142) (w 0x15dc6f8831a860f 0xf461d783b304fe 0x27a41fecc4f0681 0x264c41943ff8282)))))) (q (q (q (q (q (w 0x68c5ac87728813 0x3b7c1fd4419837a 0x1824596862a884b 0xbdc5de862e887b) (w 0x110e3408a4f06da 0x177222ccb710761 0x7d45dc44898d8e 0x12c61328a9a8943)) (q (w 0x12ce4c380a11449 0x20ca25dcacf1065 0x74441941dd83ba 0xc86190883283a3) (w 0x20ca192c3251065 0x22cc41944dd9162 0xca6194883289c3 0x20ca08dc11b1065))) (q (q (w 0x41441941098212 0x45608a8832820b 0x20ca090c1211065 0xc0c41941d783ae) (w 0xc1618288328607 0x20ca0ecc1d91065 0x78c41941df83be 0x79618781e483c7)) (q (w 0x20ca28bc9231065 0xc3c073452193c2 0x1546562883281cf 0x20ca2c0cad51065) (w 0x2b8c41945b194ce 0x16ee56988328b6f 0x20ca2dfcb7b1065 0x303441945dd950a)))) (q (q (q (w 0x18be57d88328bdf 0x20ca318cba71065 0x307441946419412 0x199e59588328ccb) (w 0x20ca353c9ff1065 0x374c41946b59952 0x1c5e63388328d83 0x20ca3d2ce891065)) (q (w 0x2b9441947cd9c6e 0x1f9e6bb88328fa7 0x20ca3fbcae71065 0x2434419481d930e) (w 0x1eb63d688329043 0x20ca412cc4d1065 0x2bcc419482791ee 0x20ae55988329053))) (q (q (w 0x20ca1b3c3671065 0x373c419482f960e 0x22c651d88329073 0x20ca459c90f1065) (w 0x162c41946ed8dda 0x17d62fa88328b17 0x20ca45acf4f1065 0xd8441948b79902)) (q (w 0x20b6416883286c3 0x20ca289c5131065 0x239441942918522 0x1a2e34588329183) (w 0x20ca462cd7d1065 0x1eac41948c7971a 0x232660988328f57 0x20ca193c3271065))))) (q (q (q (q (w 0xc3c1e24095812a 0xf166a98832861f 0x20ca465cb791065 0x12cc41948cd94ca) (w 0xf1c4a08db48967 0x12543268a149067 0x5e00b8015119f 0x1af246bccbf092d)) (q (w 0x5922d3c6810b4e 0x329c18f48dd9682 0x17e474f48df81f6 0x372a472c2f5066e) (w 0xe2c47248f181ea 0x23960df81bb1306 0xe44479caf11815 0x39f461a48bd917a))) (q (q (w 0xd3c5968ed091eb 0x256471686291d8e 0x23de3408edf11de 0x199c19484f9193d) (w 0xc1419246678ba6 0x243626a8b109213 0x364a150c36b0541 0x174c47b41c7838e)) (q (w 0x9be29d826e921f 0x247e199864b16d5 0x107c32e8e590649 0x1b1c4838ac91612) (w 0x39a467d8de0920f 0x2b0c42849239946 0x249e4408897111a 0x2102494c0bf10e5)))) (q (q (q (w 0x24ae43988691ed2 0x24b61c4838d10a6 0x140c24b89d91e91 0x2e447a449358d02) (w 0x7d448f493793c6 0x5d408188ae923f 0x6ec79348af82e2 0x125c20787089277)) (q (w 0x114400c49418926 0x2dfc1cf82cb013e 0x1e543cc87590e0a 0x19c119401988f6) (w 0x1c163638a9e813f 0x260a3ccc6cd1ae5 0x35ca146c289051a 0x1b340bb4945860e))) (q (q (w 0x259626d8b329293 0xbf409a496b801e 0x247c4ad8339008e 0x1d44525871503ea) (w 0xab44c5496d870e 0x25ce0d687f292df 0xc72250c12d0941 0xeba4bcc2251cf2)) (q (w 0x1bfc5ec42d585aa 0xecc28284fd04c2 0x255c61e81af0e3e 0xc52130c68106e2) (w 0x14b460d43158c96 0x26062e88bae92f7 0xaaa4c3c0491c21 0x9a41d6498986d2)))))))) (q (q (q (q (q (q (q (w 0x65a1d6c2bd0c52 0x25d24c5c08f0236 0x2c359425d84ba 0xf040dc88ce8d67) (w 0x233e07c85850b0e 0x1d603a814702d9 0xfca279c0f909e5 0x19a4266810b1a42)) (q (w 0x10f46ef8eec8217 0x3c841d749938c02 0x190c3c38c029337 0x269e54186bd0e9a) (w 0x26be596827d1dd9 0x42e00584010215 0xd4419c81f91785 0x11446841f98252))) (q (q (w 0x107c0ff44019306 0x3dc4bb41ff8846 0x107e2488493080e 0x101e24b84071135) (w 0x3a02248c9df0649 0x1c47708e75055e 0xdec41983d1007a 0x14dc07c834902d2)) (q (w 0x180469d42af835e 0x1a3634688cc87a3 0x3c7207dc0fb1065 0x23944fa483384d2) (w 0x26de005886c9137 0x78c1eb49c390e2 0x10ee21d89f89393 0x381a4e6c1d70651)))) (q (q (q (w 0x1f3c4c149df8802 0x1ba409747cf871a 0x384220412f94a2 0x278661c881e81c3) (w 0x3432171c11d05c5 0x15043c789ab1dc2 0x18043408edf0a7e 0x200636d88009357)) (q (w 0x207a4f1c6011d5d 0x4a42d247ad8f5a 0x279c40c45a5824a 0x301c4214819871a) (w 0x7fe0ff819693d3 0x27c642180531089 0xe3e201838f18bd 0x34924fccdb7025d))) (q (q (w 0x66a4fec6010a8e 0x22f24ffc62b089e 0x22f60d782f513ee 0x281609b800300e1) (w 0xb541508b2d1801 0x286429b878f07f6 0x207a16ac6810362 0x37242f242498492)) (q (w 0x7660ec881e8bcb 0x281e08283070649 0x1fea384c53d0e11 0x3be404147fb943a) (w 0x198c0a18e730aa2 0x219c3668799105e 0x20be08289448107 0x962463c1e3118d))))) (q (q (q (q (w 0x25401683b7053e 0xc140078b3f0aa2 0x1b343cc882b00ea 0xb641788670106) (w 0xb601686cd1051 0x16da03ac0e510d9 0x12ac4b540838292 0x12ec29d88e8853f)) (q (w 0xb4183829f0916 0xa7c41c8d03012a 0xa7e194802d169e 0xb425586c10f55) (w 0x3c05a89648d83 0xeec1828bb70da6 0x77c4648d731a06 0xca401684ab053e))) (q (q (w 0x388a14fc82f0d82 0xeec26d80b50bba 0x154446c8d0302ee 0x12ac14f8095118e) (w 0x35ca04ac6c1005a 0x338440f429f8cba 0x23ec18381848bbb 0x8e446c8d03001e)) (q (w 0xca414f81d1139a 0x21f43338878830b 0x2094439887100a6 0x35743678185005a) (w 0x6161948d73060a 0x69a11cc4d50975 0x3c12c813f0156 0xc1c46381df1192)))) (q (q (q (w 0x6141948d73060a 0xb6016826b0472 0x2e8c0168f450129 0x207a016c6cd005a) (w 0x13646bf407980f2 0x9aa04ac53b10d2 0xeea04ac0950d9e 0x1bc440f8e4706fe)) (q (w 0x9ac367802d012a 0x3a04ac00b10da 0x3cfc6398aab1bde 0x219c055c4d10286) (w 0x4f46394095812a 0x134462d413f89a2 0x25443241858cd2 0x41c08b88fe812b))) (q (q (w 0x2402083c09509ae 0x41c04a84d71b3e 0x45e12a8840820f 0x61211cc09510d2) (w 0x21a204ac09508fa 0x8e4723837f1a22 0x41e083881f005a 0x21b40838095138d)) (q (w 0x44c48640958016 0x6161a78a82820f 0xecc1c182b50ead 0x8e64ea8e75075e) (w 0x302412ac4351495 0x183a1a7c647053f 0x102c25a44bb925a 0x8161028232896b)))))) (q (q (q (q (q (w 0x3fa26bc5d9175d 0x14c3f840ff803a 0x31a333c7f30ffa 0x67c201818708ce) (w 0x13dc19f804f037a 0x67e05086550ca2 0x1e944928dff0965 0x67c1a08bbb0736)) (q (w 0x207440381ab0cce 0x24bc413811b1922 0x194432a867109ee 0x63a19fc6730fce) (w 0x66604785510332 0x46c26e8bbb09c2 0x3c02780c68967 0xd1c5dd80911042))) (q (q (w 0xc0c2598c9109c2 0x32440508a90818f 0x100c4108409001e 0x199c063846108ce) (w 0x201c0d5833f0ce6 0x31e18186650fce 0x9cc58c8daf045d 0x148440f81b9124a)) (q (w 0x31d477189dd001e 0x7ac5dd839b09ba 0x5542df88c109c2 0x1f9c181833f018e) (w 0x1f940d787f4818f 0x6ac0d8880c867f 0xb944f188928967 0x3c2858b191122)))) (q (q (q (w 0x13740488807035e 0x13840f5837f1776 0x19c40aa85bf1182 0x31c259833f0606) (w 0x199456f42e58fce 0x102464845518606 0x6bc2a888828ccf 0x31c3f382e5100e)) (q (w 0x14844928af4818f 0x46c0848091001e 0x145c1a38bbb0736 0x2254172c66b0792) (w 0xb9440a439b8606 0x31c181839b035e 0x199c3f384b3067e 0x119c5b78242818f))) (q (q (w 0x23c4c287a308c2 0x90e00780a70236 0x31c648811b0331 0x2ed43f388068333) (w 0x3a0ccc19905cb 0xcfe5dd84dd1042 0x8746508ef70485 0x1fdc1a080e10caa)) (q (w 0x38640e833f09c2 0x13841a0819f104d 0x28945a78320833f 0x67c5dd86a70e5a) (w 0x240508a911bfe 0x31c0cc82e501c2 0x322443240c78606 0x5f4084819281c3))))) (q (q (q (q (w 0x6662a6886e8213 0x13e41d28eb91329 0x67e223855b1a9e 0x2472121c3db0851) (w 0x247a172c845016a 0x187431c433f87ba 0xe96209854e8737 0xcf21edc52f1649)) (q (w 0x52c77b433d8cae 0x12ce30684f088cf 0xd62278c283135d 0xdc414a43598c12) (w 0x1546340871e852b 0x22b200bc0f7002d 0x1a4c213461d8ac6 0x6960d281e0884f))) (q (q (w 0x207a0f0c5c7103d 0xb7440f42db85b6 0xb7e16f881e85bb 0x207a0e9c1d3103d) (w 0xb3c40f41d183a2 0xb9e173881e859f 0x207a174c2e9103d 0x170c40f45c58b8a)) (q (w 0x16e62dc881e8b87 0x207a2dec5bd103d 0x8d440f42eb85d6 0xb4e169881e846b) (w 0x207a168c2d1103d 0x20440f423b8476 0x1fe03f881e8103 0x207a03ec07d103d)))) (q (q (q (w 0x75c40f407780ee 0x81e103881e83af 0x207a104c209103d 0x84440f420b8416) (w 0x7560ea881e8423 0x207a0edc1db103d 0x83440f423d847a 0x906120881e841b)) (q (w 0x207a11fc23f103d 0x88410d4247848e 0x876110821c8437 0x7920f3c22103cd) (w 0x8842e741e58442 0x173611085cc8b8f 0x9ba110c2210b95 0x97c488426f80a6))) (q (q (w 0x25b22e5c3b1075e 0x24ec4ac45cf85f6 0x9d40f2466786ea 0x91a360c5890b0a) (w 0x276c2d746f185d2 0x1c7e18188388b5f 0x234a2d7c66f0b5d 0x62a396c1e109b2)) (q (w 0x1b2c5344799854a 0x5ee596817a8f47 0xce417d8289069d 0x1a0c0a2434f866a) (w 0x1cea0a2c54f085e 0x1cee30e8c251372 0xe1c6048b65069d 0x5418e434f8d02))))))) (q (q (q (q (q (q (w 0x1d823d5c0f502ca 0x1fc3b04027804e 0x2f7c01f8e4c8ec3 0x1fde3388e448feb) (w 0x1ba23fec9db047d 0x351240fc0f117ae 0x1c62412c54f0a7a 0x141429e8547087a)) (q (w 0x193470f48278d02 0x25442e48298926 0x962417c00b1022 0x732169c2df05a6) (w 0x1b9c09a87350006 0xe441b4836f0dd6 0xcd40fe831b063a 0x7f617a833309e6))) (q (q (w 0x100a41cc1e119ed 0x1b2c6768aa10216 0x13342aa4895899a 0x22b617380cc8aab) (w 0x29c41f8805b0eed 0x32441a0405b8b5e 0x16544d843f1841a 0x1656324812d1962)) (q (w 0x3742463c05310c9 0x1e400748c980fe 0x23ee05a886491a7 0x90247fc01d0399) (w 0x174c0d2490183b6 0x8340ab8340834b 0x5c46378938921b 0x2446555814902ea)))) (q (q (q (w 0x106020804702c9 0x8723fbc9db0fed 0xbac124491d9bda 0x159c0ed8a1e924b) (w 0xf4c52d41db8b72 0x12f474e81a69277 0x25966088a9c928b 0x36424b5c3d30b01)) (q (w 0xf7454c49af8b8a 0x1d824e6c6691926 0x1e44a9476193b6 0x25524eec17102ea) (w 0x28260b8817500f2 0xd2a2bfc57f001d 0x91a507c387135a 0x263a50cc9db0b7a))) (q (q (w 0x28761568c4b0512 0x287e010801f11f9 0xfea155c36d0555 0x1ef42ec8ea11e8e) (w 0x8f4503800e9447 0x3a8a11ec07900fe 0xad615a879f0266 0x281e4ed85b91bb1)) (q (w 0x6a20d9c36b0365 0x1dc60f41a983c2 0x2492517c091144f 0x1834477492580fa) (w 0x3bc45e84a318712 0x158c54686bd11b6 0xba41df48db8d02 0x8bc0328bce946b))))) (q (q (q (q (w 0x28ee7758c2880cb 0x1a8a2d4c3e90b51 0x2152520c5bd0416 0xd40f24a458162) (w 0x17ac48a8290806b 0x294616d825883cb 0x161a52dc37f1df9 0x3a0eac5f703aa)) (q (w 0x92203cc07900fe 0x1482138c27104ea 0x41428b427583a2 0x8340ab88c0820b) (w 0x230675a83fa82af 0xc92530c25f1de9 0x207400782f303ae 0x16fc0918153066a))) (q (q (w 0xdc42818144866b 0x125c07681fe828b 0x7fe28183c10846 0x20aa273c4e709d1) (w 0x29420144e983b2 0x29679480cb0126 0x9160ad82450671 0x24da531c81d0651)) (q (w 0x280a49bc2f51ae2 0x30c40b14a03858a 0xaac622829494cb 0x18741f28d5694cf) (w 0xf0c6e24a6d8ac6 0x10c4210862c94df 0x198424844219d0a 0x10c62c685870782)))) (q (q (q (w 0x246419244918ba2 0x140c4c688168b1b 0x2f2418b8c169233 0x29ce17383b6931b) (w 0x23f4155837517a5 0x106c2364a79929e 0x24406680c504f2 0x27044c6800c818b)) (q (w 0x1e2006c86f10d6 0x1fda09cc1770272 0xf0445c41778606 0x7642c385890ba2) (w 0x242412c42798ace 0xf140ec8a410ed6 0xc8220dc5bd0ace 0x2dc1d8446d860a))) (q (q (w 0xfec3c78b950266 0x33205bc1af0896 0x2da066c09105ba 0x16e413c40b788a2) (w 0x1dc0a98f4a8267 0x290a13cc3ef0422 0x7ac10889b112aa 0xa6e14d821c8897)) (q (w 0x244a2c4c22511f9 0x1d42342c36d0d0a 0x1fde5f089b91766 0x2e3c2f48c2d1685) (w 0x18ac314844904d2 0x46c57683248bd3 0x3c2718cea9173 0x1dae2dd876a9213)))))) (q (q (q (q (q (w 0x28921b0c81d06c1 0xc14347498d84da 0x77c2fb835c8d1f 0xbf423b864e944b) (w 0x57439a8e169483 0xa6a0aec8bb0b4a 0x3c4c6e1405580aa 0x31c594429b80d6)) (q (w 0xec2521cf4106e6 0xf2a53fcafd018e 0xbe424a8e1f0a02 0xc079847717c2) (w 0x2a161e584949507 0x1a82270c14909c1 0xf862818d5f07c2 0xf447c80f9126d))) (q (q (w 0x26c41188be11eb6 0x1a145f0883507be 0xf7e2818f5b05ea 0x1a1617e80d1066d) (w 0x140c60b8f23092d 0x246400f8d5e8d43 0x1a742838c44803f 0x9a434d48358d3e)) (q (w 0xb440742698d3e 0xea4727845a8d3f 0x1b9c3d087cb07c2 0xf862818be30eaa) (w 0x1ba407881251985 0xafc15483e08f97 0x17ea1f0c503173e 0x246400f80fd01a2)))) (q (q (q (w 0x126422d83a70752 0x15ac5d5870b0f42 0xf845f187510eaa 0x2e7c02982bf0552) (w 0x1a7c42d401f8a06 0x3f646e875081a3 0xe141c0837100ad 0xe160a98cfe8703)) (q (w 0x6421d3c2dd1761 0x24c03b807d18b2 0x1f61758d290a5a 0x100c0078093144d) (w 0x379c7a1419185c6 0x3a7452a83f285c7 0x116e265863687c3 0x26c224ccb310a9d))) (q (q (w 0x474795469f9682 0xe061c086328e17 0x3a319c74717f1 0x225a46eca77122e) (w 0x131247cc3711a02 0x19c41f5820d049a 0xec42788e74849b 0x245e2bb8ee1075e)) (q (w 0x153c281897d10e5 0x25f43698ab49233 0x1514339819b10a6 0x100c48c87fb10de) (w 0x210248cc86f15e2 0x9340d3805f14b6 0x43c00783eb015a 0x36b403c81751ce6))))) (q (q (w 0x17e2a784f90286 0x50c06688d90379 0x1fec040819b10a6 0x2bc448c805f088e) (w 0x17e432880710de 0x2d0442086711cb9 0x138c0cd8b7f10a6 0x21bc2a2867302b2)) (w 0x2bc40b480170246 0x219443780f90692 0x2fc05f015b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,2040039),(6,8855464044821612240949),(9,17593863946245),(11,382835107062423557),(12,686630594547140366885602475698557094481823822532596350982),(15,20771641883029240753533376015639126057),(19,7932924201697455186054),(21,14765211781),(22,12953264180),(25,279807093676073700546348187692),(26,887303695665373225),(27,7231862348606625349765),(32,39034340671495),(41,8120885333),(42,126455045546025),(43,309503145848709327832360493081),(44,123709488275510),(45,4706091024657542326580500145471528),(47,4868310683173888871411851471421472),(50,18610490158819311523253458271117541383),(57,1139543209829449914),(58,8486065285989000814678),(59,79723788034088),(60,84122438541352),(61,120960574341252),(62,8892290022958508941352),(63,84121834528808),(64,84122371432488),(65,9076766458802043297844),(66,106115153993840),(67,123709555384467),(68,8892375605649576943782),(70,4612068860133533720601),(74,16711688345),(75,15905824860),(76,117111747092628),(79,216195324518277127),(81,74357793388417197140197542),(82,8043717261626612711559),(85,16711868569),(86,594276206441751294407352778777),(87,139103657705574),(88,16980385985),(90,16980287575),(91,1967616586453945731687391428812817),(95,16979255381),(97,309519165702374333741468598316),(98,72543814110951425541546120),(99,100609676443681),(104,1026875694917255192),(105,4612100384781706362926),(106,3173218328681709666325),(107,155037179535383),(110,8560329629548272869401),(111,563006032876912693),(112,14363033721),(113,120960574431366),(114,4612194981816908390486),(115,100067571884085),(120,1824004580007124998),(125,55531041890309),(126,143617668984422439949571260420),(127,3099219650765100589062),(128,4501496501875354517541),(130,100615582801972),(131,15101239449),(132,14765154356),(133,136904298946775),(134,140752589619413),(136,1153058408905760981),(138,84122639835188),(139,1121520016569147446),(140,2068966729309031234143860690321414),(141,10000310324),(143,122406875367138913148878854),(144,117107988668468),(151,19647000108274715887550470),(152,140754468700353),(153,69823915254531130474790952),(156,972861642286202920),(157,100615582834820),(159,136903627317395),(162,4612122914324849532960),(171,968374534258720808),(174,247604632505741808273891450901),(175,3726683684792017559557),(187,8523364136589279526952),(189,36876369830154420143587344),(193,463926291520200745),(194,7382474811),(197,2361467000100808409132),(200,539806844750470899864488255528),(204,131949784768604),(205,4169401051608017969184),(206,1819516376227160096),(207,77379554053181517744054305),(210,65289853135177458309832745),(212,1139547611433148456),(217,2535538904591296874710678026518544),(218,14295408692),(222,113812205387921),(225,1012754941159232024917066170372),(227,4612194981816908029997),(232,95118829191208),(233,95118829854760),(234,9335097462319832473640),(235,90718635196456),(236,125905154768936),(237,1040457422299242536),(238,95118829854772),(239,125905692565556),(240,136905372803112),(241,125905155432500),(242,626470506440724837014913581108),(243,1026915284114505769),(244,125358352932996),(247,106115154362503),(251,12483657775),(252,158475065629483205501621837831),(254,140212952265871653763376019686322193367064),(255,76170591731938091172896853),(258,88859811120687052333850660),(259,100617059360808),(260,96218475716648),(261,127005338427432),(262,100616522227752),(263,14905527693099577851948),(264,127004801294376),(265,959382182504931380),(266,1139533865390080096),(267,11946467380),(269,819750800901324841),(270,1035923583015108649),(271,1035932929870848134),(272,1080992019110461481),(275,77380587498685011130130452),(277,18438074320190232779202568),(282,97317987590184),(283,136903762042976),(284,1842007985279541280),(285,128104984256552),(286,1049422835011190824),(287,792724804889280552),(288,1044931881714614312),(289,5132046385739697410853281790525572),(290,2089298657723290842374773225496597),(291,1044931881714384936),(292,1044931881580167208),(296,220455974060076),(298,4132570628148563394604),(299,16711024704),(302,270246217769164845),(304,563003284097769497),(307,9335137995816192155860),(308,68727664771117),(309,1835095),(311,4612231016112089391159),(312,1067480666646577192),(314,100616924201000),(315,36573769616018470957547545),(316,1040449721154461736),(322,37479061866044756433608726),(323,30239925592079),(325,35737819283488),(326,61026586763311),(328,4888650045273899197649841059971124),(329,8818584112559428124822),(330,563009331411722260),(331,131957436039345),(333,3209981193195998093317),(334,454917993894682649),(335,302091223272010553594334265388),(336,1842040971433844782),(337,309510701893336331348498186265),(338,68723033874452),(341,68723436593172),(343,4561052333271029293459263997725620335481782297),(346,14905261975772955222054),(347,6715299436706505596949),(349,292766964148019217),(358,118759537975317),(359,106114751782952),(360,97318524297256),(361,132503634845736),(362,563003284970283025),(363,1139543211641413822),(364,1085481871150817420),(365,106114751766568),(366,97318390079528),(367,132503030833192),(368,106114751537294),(369,8113265932381745713306870464438290),(370,139102583701558),(371,106114751537192),(372,132504104607784),(373,132503030603816),(374,8560320698772324827284),(375,68725181653069),(376,508966136890007593),(383,122105234316143551899140102),(384,495452589698260999),(385,12282388532),(386,12550823988),(387,12013690932),(390,60477502054422),(391,1040449171868319797),(392,139103053758670),(393,116551789518869),(394,454900949316952085),(400,11946721332),(401,309519165370229344977742381060),(402,97867541938228),(403,117108995416116),(404,11007066164),(407,123709488275508),(410,7932780029327392014376),(413,9335174016365934321798),(414,968382783818195111),(415,896272954856759337),(416,104465886920854),(420,382835107532316694),(421,4612190477665109000252),(422,14610384289870383587374),(423,37783064393052364340650006),(424,33539064520726),(425,414377898989232148),(426,562985691240636436),(427,1139543211977146573),(428,4612194986215491715130),(430,1062946280693858449),(431,864791195691434126),(432,15369027636),(433,140754200363191),(434,9076838533990616522902),(435,9113736533434378256436),(443,563000535318700052),(445,454899300049461268),(446,563003834994483255),(448,4611978782643293855769),(450,1108003719927685255),(455,72846340952475784269037701),(456,1819489987679658030),(457,869292044929081486),(461,633898146602654646518383493294),(463,224851335888900),(466,490945691066671136),(467,779202459658682408),(469,9482765964655509372982),(470,508967235394977837),(476,454910295165779973),(482,1085494519158644788),(484,1121500773102043188),(487,7084369476753495826567),(488,34155954874798553921396768),(493,1153060607123554452),(495,2535578528344883076646627797499945),(496,126457663250622),(504,855784543575113768),(507,1567320846489067604),(509,224306412503116),(510,7969849224387309518994),(511,1121515067223236761),(512,34088551882759),(515,27808430162463454560198676),(516,12282011700),(520,9076838540037728886919),(524,1013428676166074513),(525,74357830277400644479778856),(527,247615816471723975772302065689),(528,309519165960628739777614954540),(529,14228693133),(530,123315045836211887536816206),(531,1080994217461973117),(532,76473450412173454421926028),(534,56631426162767),(536,71335183677927803335647284),(540,8486475169637432737926),(541,9076843046387410673871),(542,67077793251375),(543,382841706414252057),(544,12282019892),(545,37783101092859337825787910),(549,69821627984390967299317800),(553,508967238280781841),(555,8412152194057900466201),(556,508950742720446496),(557,1040449725718012036),(563,115461003051155),(566,12550701108),(573,14351972260597132320786),(575,120411020501140),(579,123627312153226566145671193),(580,1139543211641413805),(584,70126146885084519554785332),(588,37480279454750158468251680),(589,1121517267924459716),(590,14295531572),(591,8412688192243150471316),(592,463918594066292761),(594,8597155632980245651604),(598,982941922646356913473246666773),(600,508963385963290661),(601,56631627276335),(602,4538389987274263240782),(603,2535603291982183741980529763196974),(605,558513431587323951),(606,118761685827734),(608,9076770979995400216723),(609,3285287),(619,563012082741149773),(622,11610923060),(624,9076766462650870865972),(627,53882311630898),(628,125904349462568),(630,8388993063),(631,1085494519158989007),(632,6912614447),(633,3173222820734921252885),(634,9298267022916855414939),(635,137454054760658),(645,1040449723704950919),(647,4575211414528975290444),(648,8560329705974398378119),(649,1013430326977044532),(650,1153060607929049304),(651,12282134580),(652,139103053717710),(654,4169464099250867585028),(655,1085491219684565185),(656,12282265652),(658,1153060609002840280),(661,436871705521209361),(665,136904768675864),(666,56631627382820),(668,1153060609606852781),(678,68727060865116),(680,68723839303727),(681,14765695123),(682,9187564039927376830671),(690,213861857525859),(692,9224480048822248685746),(694,16577446075),(699,292763115857379348),(700,391835709717291015),(702,139104932864213),(703,837764098489966724),(704,968391031027605556),(705,16980295765),(708,2029380561430907093001),(709,8707894651364148551732),(710,7969961822625069170740),(714,3800475183379724541977),(720,2398355985746165424149),(722,1751930493294796804),(723,4612118413475410706494),(724,74357719601440902302326991),(726,1153045214296473799),(727,8560329705973257527336),(728,1153060604707446836),(731,1107986125392363572),(732,128108608659496),(733,15235055668),(734,132506789404712),(735,14429610036),(737,132506789388328),(738,136904835899432),(739,1117024664621449257),(741,2398355982997856133142),(742,1117024664621465641),(743,152464945163502311546574480529446278602776),(750,1121531562515169320),(753,37480832969673354212917292),(754,20771662165439751099645084773223088172),(755,123314603001751481291939888),(756,20605326119328444036092139734431039492),(759,990910129817288756),(760,1139528367697559616),(762,76473007717344430653481012),(764,30240126918697),(765,2287643987311497232388),(766,309503447969474753250602401796),(769,9335137992517053268172),(770,508963389318815791),(775,67077793103919),(778,3800421126440300519446),(781,2398355985748178935849),(782,463926289104052231),(786,4575283472122811891761),(791,1026941675615436852),(792,118210453495860),(793,69219120722232883017269396),(794,120960574431365),(795,1040450275608043652),(797,1139534415213011127),(798,140752589643984),(799,33853944789827131569438764),(800,9445872497402301284404),(809,1040450275608486041),(818,14295646260),(819,562979093499682824),(831,60480052248614),(833,8389353532),(834,30239120072723),(837,1139528917520515124),(838,139101174456372),(839,9076816018191838306356),(840,4612235519711112765517),(842,16643711061),(843,1085497268072390852),(847,14646962521644497838084),(848,309518863434079988979635224580),(849,74357830281905344559308966),(850,27808430148951558582378502),(851,125906363719732),(852,309510701745762383706624155669),(853,562985691240636457),(857,76473413590757196571574464),(858,125906027847732),(864,70126147164355527891656745),(868,9076870067984168173734),(870,10268876852),(878,12953510064),(879,247720521641435143),(880,216055242866692),(881,9335137965575863828625),(882,116556621946973),(883,213858904293420),(884,222652312633348),(885,3318039),(886,1031430430359216180),(887,968378385771675814),(888,8892375584755567099944),(890,3252489),(891,3318025),(892,3350793),(893,37480832969669508069965873),(894,3219725),(895,68723839295520),(896,3186959),(898,16980517057),(899,563012082606833700),(900,240186362662805820942515011608),(901,1031445275377049733),(902,1130522268155822230),(903,792729751416569992),(904,144128933447737351),(906,3252503),(907,972861641883426868),(908,3320765255823988736044),(909,3350807),(910,722987208486467894123423760388),(911,117110270533684),(914,4612077873380773568558),(915,3350811),(917,76171514195252466318254177),(918,1121528813467148328),(919,441397847553171511),(920,3318049),(921,3350817),(923,3219749),(924,3252517),(925,2535556246633323030260554492166148),(926,120957957210257),(927,722987208043732522256977526788),(928,3186983),(930,3252519),(931,1031444175731146949),(933,562985690569449504),(934,216057927548972),(935,1842018978516606982),(936,217707194990636),(937,972894627769270406),(938,222105241501740),(939,224854020571180),(942,3285297),(944,69823399006939383589814312),(945,213861052039244),(946,216060075294796),(947,220458121805900),(949,8560320691075139412020),(952,174278633439308),(953,13826097307),(954,37480832969660160073408558),(955,1040435979809554582),(956,864791195892760718),(957,3219781),(958,3252549),(959,12953567281),(960,118757524668432),(961,463901001746030617),(962,3187015),(964,3252551),(965,3318087),(967,222657145061452),(968,14942268070955837972498),(969,217709342736460),(970,14647120165776485146642),(971,14757800630218742456338),(972,309504354959009894547738443796),(973,118210453495986),(974,508966138433347621),(975,1819489987478298665),(976,3318097),(977,1121531563320549589),(978,16577232948),(979,224307217989731),(980,216060880781411),(981,238718269719232517),(982,125906362728488),(984,302088200883787143912926838834),(985,3318109),(989,3318111),(990,37783101318059662709833774),(992,486444288650321940),(993,64078381538763922316124201),(994,14362312789),(995,18135842856281025699545094),(996,563017027993190445),(997,1002760751408522934170427637764),(998,1031424930250530868),(999,67073900716079),(1001,9335183005420361007156),(1002,62129655259183),(1003,3320792278522472734724),(1004,140754468700371),(1006,391851654649405462),(1007,1139543212379906212),(1008,56628540227631),(1009,32946549349750620708782124),(1011,12282175540),(1012,3800421122591875735577),(1018,31133566480214698580189191),(1019,309512818251381413798393987076),(1021,131951059804241),(1022,8523220017553651859496),(1024,5132063720527172443470060849627160),(1035,563003285440184340),(1036,1819522973162725429),(1037,140754468831445),(1038,10000318516),(1039,14942277077601376845828),(1040,1204276),(1041,136904768675993),(1042,1837521979986018336),(1043,37783101264018117254135852),(1044,3726656680787848798228),(1045,11007107124),(1046,9335083949869669654580),(1047,136896043286552),(1048,609139043400997663483308130470),(1049,55529901105197),(1050,2535603291679657116643798167175212),(1051,9445872499604612448308),(1052,1121528813467656232),(1053,138003206561942),(1054,1085481871016599694),(1098,136905372737751),(1101,3136194219649939062809),(1109,139105000063189),(1110,7674714809115245346856),(1111,118757524684945),(1112,1040435979809398836),(1113,14295392308),(1114,1031422182813761588),(1115,8892375604550803234868),(1116,120958225522740),(1117,22542538678277),(1118,34155733455305279984279577),(1119,382838957366747161),(1120,34155475169369098644045873),(1121,418881500093194260),(1122,116009483796532),(1123,14228070487),(1124,1013427024415465512),(1125,990910679573217332),(1126,137451907014708),(1127,71335183677961887726084121),(1128,34088551882774),(1129,689131016531509288),(1130,10268893316),(1131,309519165112001952843047542804),(1132,12953575596),(1133,37782732347149391365619756),(1134,9076766462650870710404),(1135,46733271146501),(1136,119307280253024),(1137,119305065463832),(1138,2029380561430840123417),(1139,432395048022818892),(1140,119307280056404),(1141,119307280056406),(1142,1040437629076840593),(1143,8389509182),(1144,238718270792998917),(1145,1824019978002276384),(1146,2231320088674351436269122761146372),(1147,68727060938860),(1148,554662125221656728397125492789),(1149,16979255380),(1150,30240126828564),(1151,10773348923201055662101),(1152,8560320671284064198696),(1153,117108257234996),(1154,84122639433780),(1155,76473450452709699157786676),(1156,5030646715912721625483677503996036),(1157,140754200232119),(1158,968378385771323432),(1159,68727060938853),(1160,972895729294188694),(1161,563017030140862524),(1162,127008962437172),(1163,123627570488713889735507988),(1165,1153060607593160878),(1166,8486475169635084066857),(1167,463909248687333417),(1168,14832804046),(1169,1139543211977138389),(1170,8892375568811239186472),(1171,9297717512285738139702),(1172,8322211925),(1173,106111194366006),(1174,68176163889199),(1175,14295687220),(1176,9297843613625530097688),(1177,534855083744675554286755438690),(1178,309518863323345464849779228692),(1179,37783064348007571302817812),(1180,84122639843460),(1181,8449581681490282053765),(1182,140754468642868),(1183,16980353230),(1184,2211010453760302005698900166639636),(1185,84122706968597),(1186,1035946675980976278),(1187,7969961770391622311977),(1188,118757524570164),(1189,454896551270359060),(1190,35738154885152),(1191,32989040254996),(1192,963886881375723584),(1193,117108257235078),(1194,10268876934),(1195,8389361724),(1196,8389492796),(1197,35737819299878),(1198,118757524570245),(1199,508960088569397265),(1200,2515298598550835377058386100469804),(1201,136903963369685),(1202,7969961796233367183422),(1203,29139474259987),(1204,70126147164355522254413862),(1205,8449577176787116400692),(1206,152464945163502311546685179008287045394456),(1207,508963388110790697),(1208,247727118711201797),(1209,7895855035226115022873),(1210,32989040255012),(1211,3689754181594427990020),(1212,255031667983396377978766172164),(1213,117111746887825),(1214,16980336855),(1215,9335097462319832735908),(1216,130299712036944),(1217,34088551882790),(1218,936845489248256133),(1219,21460573363691889757585447),(1220,35738087759892),(1221,120956010930228),(1222,936843841323016334),(1223,454892702644117542),(1224,9076653868811292082326),(1225,62129319837743),(1226,8389492828),(1227,35737819324454),(1228,54431530385428),(1229,35738289020960),(1230,136903760986196),(1231,486444289657053225),(1232,1085488469428805780),(1233,118210251858055),(1234,8855464076159572877366),(1235,33249260456033939540525100),(1236,508942495712092192),(1237,563012082741207105),(1238,563012080190849079),(1239,1121522215793647656),(1240,30240126844950),(1241,4612100396326712680473),(1242,70126147164337935236415580),(1243,2039910),(1244,218254266122244),(1245,140750441799847),(1246,414377898519330841),(1247,12752216214),(1248,131956697178221),(1249,983142),(1250,1427703210793713745),(1251,1753185),(1252,8449563661043385016372),(1253,1121528813736173783),(1254,616559429491437867761891336293),(1255,508967237811183693),(1256,1085494519158833261),(1257,8892402627796626964589),(1258,35737282355232),(1259,127004800630824),(1260,68727664648261),(1261,127005875298344),(1262,972894627769270312),(1263,2068959300762027352157247196250116),(1264,80274080735272),(1265,62129319690278),(1266,106115154362521),(1267,68723168157741),(1268,9298113876332685008950),(1269,1040435979809603719),(1270,869261805875994673),(1271,486444291670548557),(1272,963886880704634934),(1273,990898032773046412),(1274,382836208453320729),(1275,508942495712141344),(1276,255035295092896613544600215570),(1277,563017031214735452),(1278,4169428084752533430313),(1279,34156213124694391826808864),(1280,140754468741336),(1281,508967237542486033),(1282,5639163528149804608873601035214854),(1283,1040457421293019176),(1284,118757524684840),(1285,2535581003922877761965156278419502),(1286,4169419059958408093734),(1287,563006032876896311),(1288,382843355278901268),(1289,508963386433019926),(1290,382835108740366361),(1291,17181450294),(1292,8892371075659052679208),(1293,1475820599486753849348),(1294,4612194980714175127593),(1295,37936842579973),(1296,123709555384528),(1297,20771479616322655425964912011175411718),(1298,9335083922380335226932),(1299,792713258406567976),(1300,563000534983155732),(1301,279807697290302658488111005712),(1302,1031445275444158597),(1303,792728651904901160),(1304,68726389481519),(1305,68725651284021),(1306,140753663172648),(1307,945853788350218387),(1308,14295687315),(1309,1067478470777938068),(1310,72543814246061062355009672),(1311,139103321620620),(1312,549493036313665555),(1313,6752071343057886617641),(1314,1139534415010627648),(1315,9335178533160573640852),(1316,14698586260),(1317,33854018585804027250196524),(1318,1108004270019092630),(1319,563017031214342189),(1320,869296994543583272),(1321,436884902009708561),(1323,1040437629076816017),(1324,1013430876934627527),(1326,9445818456959310561487),(1327,136904768676053),(1328,62127776178221),(1329,11006951476),(1330,14646962521644095184916),(1331,2535578529251208416403032958664724),(1332,1153058410315129045),(1333,67077793480751),(1334,54172004111704972054859675352659394585),(1335,508962289807433805),(1336,106115691372716),(1337,106115623952424),(1338,454893802491289620),(1340,309515234996215998633901981700),(1341,1085494518219399313),(1342,79167588868105),(1343,55312968442330208312623145),(1344,60480052568102),(1345,11953927055660445671443),(1346,97926681120450758465191940),(1347,1117010369560707136),(1348,727939572700690847966047551493),(1349,131957435981998),(1351,120957957406868),(1353,495452588557656105),(1354,62129320009766),(1356,62129320009798),(1357,62129655570480),(1361,1153045214162190541),(1365,118757524684933),(1370,17181450385),(1371,8781474434586324025489),(1372,9335178527112722858190),(1373,16980287540),(1374,83568588398613),(1375,140750441865361),(1377,123709488275639),(1382,1842001386330562566),(1384,132505581134007),(1388,8892371100950437871782),(1396,1080943079768596521),(1397,12282355862),(1399,56631627399206),(1400,508960089911697440),(1402,792725353370058887),(1403,131951059410985),(1404,139104395894977),(1407,499947391085232153),(1410,1153045214161510460),(1413,25389360857959355314749446),(1417,508929300297359377),(1419,4612194980714644938793),(1421,1121517267924459668),(1422,139104932602046),(1425,109408789782566),(1427,14429642884),(1428,508942496047636512),(1430,8187682863),(1431,3136320334185749331972),(1433,118757524668551),(1434,382843355748802580),(1435,140754200223957),(1436,31131979875570177766735876),(1440,1787959290313760772),(1442,508963389520142377),(1445,1837530776884428881),(1446,25994783133577488414113798),(1450,139104060407987),(1451,283760315320401964),(1453,9445602229194433814629),(1454,1121520016569286852),(1455,4021822604766240997454),(1456,463909248888660009),(1457,119860458823823),(1458,563017030409134125),(1459,1139543212245393585),(1460,56631425687559),(1463,15101305038),(1465,4575067281746565644332),(1466,4501460462632102674469),(1467,100616992293014),(1470,2287643990609495269397),(1471,26575904844),(1472,549501283858915383),(1473,864759855516016695),(1475,3173083187703512612868),(1477,3691388975),(1479,37480722248671019093557292),(1482,15089819488501457166344),(1483,60480052543567),(1484,495452588222111785),(1486,15053052124237241425952),(1489,16175079617),(1490,34088551653395),(1492,391851654649405465),(1493,68726255427661),(1494,1153060609002799278),(1497,68725651234869),(1501,12819292332),(1502,68727060865084),(1504,463926291654434857),(1505,2361457992901419450412),(1506,3542180230654153293840),(1509,414377896640176147),(1510,7583948848),(1513,30225285519868054475153412),(1514,1787975784867209222),(1515,50583239294995),(1517,292768063391211537),(1518,139104060407995),(1519,56631627014151),(1520,50583239565331),(1521,68725651284027),(1522,382828510462550021),(1523,59380540940324),(1525,72542264476329302475374645),(1526,6913015887),(1527,436895898266763281),(1528,1153054008711561361),(1530,1639378441399312433),(1531,59380540940356),(1532,990910129817288852),(1533,8560329699925943435414),(1534,1153060609002873019),(1535,55531578957860),(1537,12027772588649064611918),(1540,67077591801911),(1541,27179884620),(1543,1108004270018814102),(1546,508960090381033489),(1547,563009333559468052),(1549,120960037585041),(1552,131957436063918),(1553,16980295893),(1555,67076786708530),(1561,463906499438460975),(1562,2089231806845254059076751080964100),(1563,508942496047505425),(1565,454914145603756037),(1566,563017030878896181),(1567,62129320009773),(1569,2089231806845254059076751081005060),(1572,1139547611433017560),(1573,563012083211083824),(1577,292756517445337105),(1578,9445872513900143747292),(1579,17181450423),(1581,1108004270019068057),(1582,1108009217821393049),(1584,855784546259615879),(1588,1139547611432943809),(1589,105011749986407),(1590,1139547611433148632),(1592,508966138030718993),(1594,9076694401208206639236),(1595,118757524643975),(1596,118761685459092),(1598,1139548160047939757),(1599,1002760449472315026431040233493),(1603,1085497268072390820),(1604,14362288213),(1605,84122707042437),(1608,12282159236),(1611,1139547611433148645),(1614,106115624288401),(1618,104464813047943),(1621,8523368657785120546951),(1622,136904298405940),(1623,6107602964),(1627,35737819299862),(1628,4612194980714980483113),(1629,1121520017039098049),(1630,990910679573217413),(1632,9076870068535266394247),(1634,175654130839355399),(1636,1153054010859290769),(1637,15089684372816524361732),(1638,37782363340203724858834988),(1639,118209782317201),(1640,123708011634800),(1641,68726725025851),(1644,127008694263961),(1645,990910675546194053),(1647,136903627808918),(1650,69823915677937673894011027),(1651,436884902143926289),(1652,8449622214436684669076),(1653,1108004270019068039),(1654,140752589619405),(1655,972895730904801415),(1656,118761685901447),(1657,136903627808903),(1658,1108012516356276359),(1660,9335137996365948010660),(1664,139102651064473),(1665,12953452716),(1666,113812205387911),(1667,138003206561927),(1668,1013428677710069908),(1669,1085491220020134093),(1670,68727060881470),(1671,8781695141205171814550),(1672,136904298733758),(1673,123709488152729),(1674,72846340961463739788607638),(1675,972861642083852297),(1676,35738154885168),(1678,35737819324438),(1679,391848905400557593),(1681,4575080794195117850661),(1682,508967236401635369),(1684,1085480221950484616),(1687,3320792278522472734741),(1688,1108005919353659542),(1690,272377942098587928078928166956),(1691,7932955736241568268438),(1692,126457663250599),(1697,139105000063069),(1698,1837521980522930254),(1699,30829748465705265861550086),(1701,4575080795294830805029),(1702,8523368657784918974599),(1704,224307687694414),(1706,9445854497302006997205),(1707,88859848212345678522023942),(1709,1139543212715376833),(1714,549493036447866899),(1715,4612194980714175078420),(1717,1013428126947401881),(1718,1769943792292634630),(1719,508967235126427693),(1721,11946590260),(1724,382828509992763397),(1725,215426956565512051909910904836),(1728,436884902009823257),(1731,436871705521192977),(1733,9335178527112722571438),(1735,819711761392771113),(1736,136904768684215),(1738,32989308706842),(1739,1130524467044843668),(1742,4612122914324513988633),(1744,1139532215988297893),(1745,1139547611097506004),(1747,1139534415213011092),(1748,125357547167876),(1749,139104396026081),(1750,14765203603),(1751,83572547723273),(1752,9445872508401713119380),(1753,15053092659383337893938),(1754,454892702778163205),(1755,463893304023654407),(1757,47833453633555),(1758,100616857895054),(1760,33539064520742),(1761,391843405828882440),(1763,19647295310230786880356356),(1764,563017029335531597),(1773,139105000063201),(1774,140753663434957),(1775,62127776063527),(1778,307043285955912527111399260236),(1779,1801487135586017298),(1780,563017029805154349),(1781,84023517582450822507331602),(1785,60477300727830),(1786,140754468872417),(1787,382851053470777349),(1788,391854952915779628),(1789,382838957635182617),(1790,689133216293077137),(1791,123709689569425),(1792,9335174030110970544343),(1794,1139547611097399511),(1795,30829305680793252013326340),(1798,885524789128048197636),(1801,139104932864215),(1802,3542162218454667067412),(1804,16711688304),(1805,30240126918663),(1806,56628540252207),(1807,454892702778335252),(1810,972895727280881799),(1811,968389931113570457),(1812,1121528813736173784),(1813,37782363340203725060235317),(1814,7584186447),(1816,1918569482702643314692),(1818,13503521126143398363185),(1820,130307229155533),(1821,391847256133115929),(1824,1153060608197492909),(1827,463904850171043881),(1828,29140346839060),(1829,118207768879236),(1831,563003285440143392),(1833,3431445720266246045740),(1834,7969952822022145548340),(1835,508929300431577105),(1839,53881573204018),(1842,56629546967087),(1845,972895729294295190),(1846,463918594737496105),(1849,118207768854664),(1850,1842007985816510510),(1851,562985691240636464),(1852,31131795439656287464644612),(1853,4612122914324849532953),(1854,7382458423),(1855,25993934493259411985842180),(1856,436884902143983641),(1858,68726725238869),(1859,292756517445353489),(1861,563003285440045109),(1862,1153045214430617745),(1863,463906499438485545),(1864,563012082741026871),(1865,162179173105668),(1866,118761551241366),(1867,34156176249234388490338350),(1870,15436669071),(1872,68723436593188),(1874,123709488275664),(1876,382819713698390024),(1877,127008090284164),(1878,454917444138770437),(1883,887265758219247657),(1885,37936372719621),(1886,140752589529285),(1887,563017030879060045),(1888,283753167957860360),(1890,508942496182009897),(1891,8389492827),(1892,4058562949632722518030),(1893,68726724976693),(1895,508942495711961105),(1897,563012080190865453),(1898,124807321936022),(1899,12550570124),(1900,83017490423861),(1901,4575224926977527496773),(1902,30829748429675369062522886),(1903,563017031214809165),(1904,222105711403052),(1905,118211594469559),(1906,62129319690299),(1907,210474894029341685010047090692),(1908,136903896260761),(1909,120959500714117),(1910,67627347927078),(1911,4575080794195117850668),(1912,56631426015279),(1917,936832844864520327),(1918,91813382119477),(1919,118209782268051),(1920,391835709247488007),(1921,1040437629076996246),(1922,1040450275608510614),(1924,508942496181723153),(1925,14295408774),(1926,9076667379610442629270),(1927,47834259382294),(1928,136903627808917),(1929,26391030702085),(1930,7305658334849832984711),(1932,139104931807316),(1935,27203708975708465048772612),(1938,292763115857453076),(1941,8449599695888791535749),(1942,1567320846489067599),(1943,436884901674164241),(1944,68725584339004),(1945,127005875339414),(1946,37480242588286357860892692),(1948,17181450412),(1950,9999646744),(1951,118761685459080),(1957,7305658333200229924999),(1958,1035945576267456614),(1961,16980353120),(1965,382836208453361669),(1972,139103321989303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695898 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a066c3971219 0x93c6e08e7d0c02 0x21044a78a6106f2 0x3b44aa8039019a) (w 0x140c6d680791ce6 0x2dfc3a2854f09f2 0x66c4298c0b0ede 0x24c456424d880a)) (q (w 0x93422387fb0102 0x21bc202819b10a6 0x17c43280ad100e 0x2b63638a3480bf) (w 0x253a126c14902d9 0x5ea202c8fd1a46 0x32a0bdc6ff05aa 0x2fc2065cd2916c6))) (q (q (w 0x286443642d58d8e 0x3b45bb891705be 0xb7e0a1824d15d6 0xec41d78b8b0721) (w 0x214c16f8841070e 0x21cc6058079015a 0x13e428185011b5a 0x119a456c54f104a)) (q (w 0xb7c03c84850206 0xbd41c38dea85bf 0xfec38a82df1082 0x201c2558b7f1816) (w 0xbac06542df8a7a 0xb7c22887ef0102 0x14dc0a2887312fa 0x22b42a38be1088e)))) (q (q (q (w 0x1f3c38c4145900e 0x1a044f382ef1766 0x2b436e88731082 0x151c0a2885305d2) (w 0x201c29b853d115a 0x2141578852828b 0x1df424a88410796 0x2dfc6058b2f024a)) (q (w 0x209428086f9073e 0xabe29e80f90a9e 0x14f41578547080d 0x5c01e834901f2) (w 0x51407c834902d2 0x5e02f861f10ca 0x34a406584630805 0x24e4126405f85d6))) (q (q (w 0x932065c0811916 0xc2c03c800f021e 0x516338890d068a 0xe9a126c77f0c55) (w 0x5140658bbb0142 0x179a065c0810286 0x125c1a9871b0752 0x14dc279853d1bd6)) (q (w 0x32c42082f5070e 0x17c437854917c2 0x1fbc439808112fa 0x201c25581b11d16) (w 0x5241cb81448197 0x5c0658853100e 0xdfc35d824c828b 0x125c50f86e0849b))))) (q (q (q (q (w 0x10046f584f30e26 0xeda157cbe105ea 0x9340bf886f05a6 0x50c157837f0346) (w 0x152442984ab0a96 0x51442088070196 0x180470340cb802e 0x10140948dc11cfa)) (q (w 0xb520a2c2f5050a 0x24d443986e311b2 0x27ec53c42d390de 0x287c3e782d3028a) (w 0x2f8424984970c8a 0x27d413181b90a92 0xb9c36e8841117e 0x6b407c88530fde))) (q (q (w 0x219400b80cb035e 0x24457a821c802f 0x3c341a38395076a 0x333a065c6611daa) (w 0x161c2c28da11c82 0x2a6c69285d10ff6 0x21bc43682c10c02 0x1b6c00b85cd1082)) (q (w 0x5162a286730742 0x3a740d385391775 0x204c42681491dc6 0x3b8a169c6590cbe) (w 0x21b4300859907ba 0x197c2b082d31082 0x19cc1d086db028a 0x2e7443741458a8a)))) (q (q (q (w 0x5140d785370472 0x3b45084145802e 0x14c44bf8c1b0372 0x32c36083c107ae) (w 0x19c40a48abf1916 0xb4e2fb8cce8197 0x21bc57b87fb0c55 0xb4c2b088ce85ab)) (q (w 0x138c0aa83971266 0x180416a80cb100e 0x214c420886f10da 0x5c2e68545028a) (w 0x214a065c8730ce6 0x1a4c74586d3142e 0x32e2a286730196 0x2ce20a2c1851ddd))) (q (q (w 0x387c18c80f3030a 0x30fc07d8a811cf2 0x21b443586010382 0x32e00b80cb10de) (w 0x1ab2079c29906bd 0x1aec50142998cb6 0xa6426242df99ce 0xb4c359893f07d2)) (q (w 0x214c36d82df0fde 0x21bc33685450ce6 0x6240308e728533 0x7ac0d18d8b0462) (w 0xd0457b82530cba 0xe5c4768f030f36 0xa620c4c1490532 0x361c3f7815514ae)))))) (q (q (q (q (q (w 0x5c0c4880701f2 0x3a2c62b88528313 0x21040c486d310e6 0x62606585450ce6) (w 0x3834379877b1505 0x6bc097406f80de 0x8cc01f806f12ce 0x7041608a0d05be)) (q (w 0x7ac687406f81f6 0xb0c16a898f0bfe 0x1fba0d1c86f0166 0x68e0a481a311da) (w 0x3bbc1bc89c50879 0x13ec2eb864705ee 0x26f43e08a15063e 0x214c0d1880701f2))) (q (q (w 0x21ac00681c100de 0x6242e3884110de 0x3606580170ce6 0x118c054883d1b79) (w 0x174771406f82aa 0xd141a3839d043a 0x176338865b0cba 0x14f42a482391a89)) (q (w 0x306c77d89548197 0x1bc201809308d2 0x32c429418992fa 0xfea0d1c61f010a) (w 0x6c411c854f08a2 0x62210ec5370a7a 0x6264be806f0622 0x21cc0c4821d0fdd)))) (q (q (q (w 0x214a0c4c1a31d16 0x34420818915a2 0x24c2144189802e 0x1bc43984030a62) (w 0xf040aa8d310d42 0x6ec0e081bf0fde 0x3e44de8d87092e 0x68c0c4880709c6)) (q (w 0x151433988410ce2 0x36006861f002e 0x391c2008b2f0f61 0x1014344838b0a7a) (w 0x13ec2818f5b05ea 0x69a0c4c5f90a02 0x29e39e80a70286 0x50c05381bd127d))) (q (q (w 0x181c74b87b0814f 0xb5463886b70c02 0x201c0538af70fde 0x101407680f9091a) (w 0x13ec17a837f0716 0x32c437850310e6 0x6220d1c5f90a02 0x68c279418994ea)) (q (w 0x68e25580cb0312 0x17442f5899f10d5 0x62424781a31ab6 0x140c43980cb10a6) (w 0x10046e340cb89f2 0x6262fc83870c36 0x17f420788e50e11 0x124c20282a5182e))))) (q (q (q (q (w 0x17e44a788fd092e 0x68e7ad8be10312 0x302a10ec6bb05a9 0x21cc4ca88190bb2) (w 0x3e4403821d014e 0xdfc1c581a301da 0x29e065886f0956 0x23f424b82230bcd)) (q (w 0x13cc29b853d073e 0x21bc05384011306 0x3d6c0658be10956 0x1ce4df8072814f) (w 0x1aa418b80650fed 0x21cc4ab89e707be 0x3e4403814300e6 0x12ac1bf838b0346))) (q (q (w 0x187c0c488530bf2 0x3d6c0658be1014e 0x21cc3ef886a80cb 0x23f449b8a750372) (w 0x19472384f310da 0x12ac06580a70c3e 0xc72006c017001a 0x2192032c31b1a96)) (q (w 0x14040cd4073801a 0x3cfa065c1af014f 0x3cfa040c08109a2 0x25da0d1c13f00f2) (w 0x2043f7421d8042 0x21c405381b1100e 0x6a2040c86f0196 0x20604088710cd2)))) (q (q (q (w 0x2cd418f837b0439 0xbac0378190814f 0xa0c525406f9472 0x7844ce86748197) (w 0x19a404084ab0d7e 0x204432419190e2 0x21b44e6886a8103 0x132400583cd02a6)) (q (w 0xf642e28a5e843b 0x32f419d886f043a 0x20423e849b0992 0x20627c88710322) (w 0x2cda0c8c1e11c01 0x8761d085450db2 0x1b92111c5c50ced 0x21cc0408871043a))) (q (q (w 0x78452f421d8102 0x87443888650473 0x2eec4c8421d8a06 0x20410e88728507) (w 0x21c44b188648103 0x233a10ec4f90a06 0xa662b385b50bd6 0x2192161c4d11221)) (q (w 0xb5627c80ed1636 0x219416fc4f912c5 0xb0e0a482c285d7 0x25e44c742ef9082) (w 0x1f02188cbe502d2 0xda418882a90eea 0x7040d7831f06de 0x2044fe886e8623))))))) (q (q (q (q (q (q (w 0xd42c2435f9386 0xd662a865919f2 0xe564408eb70935 0xb541ca86bf044d) (w 0x87443889c306be 0x2202113c4f90102 0x21e216ac4f912c6 0xb5470284c91b46)) (q (w 0x89c10e887106be 0x17042f58034844f 0x2eb4129886b0d7e 0xd643984f90d7e) (w 0x140455e8311100d 0x363a01ac0350c3e 0xd426886bf1216 0x3a3c161885085ab))) (q (q (w 0xd7c113803505aa 0x20410e88711386 0x100c2328aa2806b 0x2062aa86cb0216) (w 0x3b644b2421d899a 0xc40624227870e 0x289c0be89e1001e 0xb74129873d032a)) (q (w 0xd443440318122 0xe6a0cace13006b 0x11a404985ed05b2 0xc4626881a285ab) (w 0x20626684f90101 0x12f452c8d391cd5 0xd7e266800b02aa 0x200c15b8c530fd5)))) (q (q (q (w 0x42c6ff8ae91cee 0x204266855706be 0xbac0ca887309f2 0x253c4204081806a) (w 0xfcc71280ed0217 0xdc40058d1314b2 0x20427c82c3099a 0x20601a819510e6)) (q (w 0x210215bc37117d5 0xd7c10e82b71d22 0x2044046884a843b 0x68c005835f043a) (w 0x21cc01a84cd0102 0xd627c82eb032a 0x2063628ddd0c05 0x13da01ac03510e1))) (q (q (w 0x2362418d310ca2 0xd5c28a8a5d0805 0x187c12b41958d8a 0x216428188628347) (w 0x122446c82d6843b 0xb0e168870e856f 0x19a400582210ced 0x13e409842d78d86)) (q (w 0xd442981318d86 0x22a4281887c85d7 0xd7e372887286af 0x26721cac9311011) (w 0x1dc10f439b8956 0x6e453982410492 0x18aa10fc2e713ea 0xd7c43442b38566))))) (q (q (q (q (w 0xb7e43882eb05be 0x3a175c3990779 0x2fe21afcf0b1e56 0xe66785800f1dd6) (w 0xc241038c7d04b1 0x5543cd83410cba 0xa45fc439f872e 0xa0c5aa8271004a)) (q (w 0x23744ed82070b92 0x5543cd80cd0682 0xe4a012c671072e 0x19b467a40298142) (w 0x55416d8776819b 0x2402103c6dd072e 0x16ac1f4800f052e 0x276c2d785111dfe))) (q (q (w 0x9c62dc86710ace 0xa5e1df82db14e1 0x13e443884cd1975 0xd601a885305be) (w 0x214a16fc31110e1 0x29641f04311812a 0x3b221d3c37f1a26 0xa1e1c682871bbe)) (q (w 0x34d2012c39f0049 0xb3c141439f8c0a 0x19c436e815505b6 0x100c28d80e28797) (w 0xf5e6058754879b 0x246a1a6c36d0699 0xc466742d185a2 0x2f2c09b40318a5e)))) (q (q (q (w 0xd240ce803d0dd6 0xd2607c81af02d2 0x27ca037c97d00dd 0xe4c06080a91242) (w 0x198c02a8d368183 0x1560d38e9d1dc6 0x5f42628e9d0341 0x1e21ecc143090a)) (q (w 0x19540a18e73146e 0x1e44ae43df8cae 0x4f6504813d1c96 0x9621f0c4cf19dd) (w 0x312161c2c31dae 0x23c16182dd03a6 0xefc16d8f38811f 0x74e42986c3018b))) (q (q (w 0xd22161c39b10e1 0x12ac40382dd917a 0xb0e01a82c310de 0xbd45d2843f1869) (w 0x133416188688693 0x74e43881d310e2 0x1fba161c3cb1095 0x1d5447981ad043e)) (q (w 0x253c70e836d06ea 0x21ac2e283cb1082 0x214c43980f901ca 0x2194255880710da) (w 0xf5a10fc00b0992 0x253c70e836d06ea 0x21c410f886e8737 0x201c4d98872843f)))))) (q (q (q (q (q (w 0x132401a821f10ca 0x133443481d310e2 0x1b0c55a41d390e2 0x6bc16089fe843f) (w 0x87e10f87ee8853 0x10a442980f91b0e 0x2194403886d0c02 0x1c62228c00b0992)) (q (w 0x135c29e853712de 0x1560aa805488d3 0xe6c4208483872e 0x11a4227886d01f2) (w 0xe6e6ce836d06ea 0x10a4429845110e6 0x2c403886d0c02 0x10a643784c910ca))) (q (q (w 0x21a2228c1f51135 0x21c40e984cd0852 0xcec0a98a4c83a7 0x214a19dc8710cd2) (w 0xcec4328c6905ba 0x74c33480350956 0xb764378871100e 0x39419dc5dd10d5)) (q (w 0x19a425582dd10e6 0x21c4005886d03a6 0x1144420442990de 0x53449d800e88a3) (w 0x19a46798a4d1e16 0x5341cd8864829b 0x3944358a3310a6 0x201c005886d0956)))) (q (q (q (w 0x10a416e887310de 0x5360e98871006a 0xa5e36782970775 0x3124439854d0675) (w 0xd4434886f0cd2 0xb760a681d310e2 0x44219dc37f1289 0x3a3c02c41118d9e)) (q (w 0x21b4434811110a6 0x242c22841118016 0x2c43688070d9e 0x53470988688737) (w 0xddc43943bb90e2 0x3e41cd88530776 0x201c434811110ca 0xb740a681d3006a))) (q (q (w 0x53616f811190e2 0x3a0e9c5ad1a25 0xbba16ecc771556 0x214c005886d1d1e) (w 0x21c4088814d012a 0x44609483e4812b 0x14dc6058b4b09ad 0x24ec5938cde829b)) (q (w 0x25216fcf110992 0x21c2177c8710346 0x170452f439b9c32 0x39ec0d488728777) (w 0x21ca214c66910ca 0x19a44328e7b192e 0x272c43443bb8776 0x10a21ddc8070776))))) (q (q (q (q (w 0x8dc0c844298472 0x20e443b41918852 0x8e40c888731366 0x2520c8c8070852) (w 0x8de43884c91c0a 0x8dc11cca3310e5 0x20a211bc2ef006a 0xeec435886501f2)) (q (w 0xd443880950322 0x64640382ef046e 0x13443348c6d0471 0x1b2c0e942378622) (w 0x64211ccee909a2 0xd44388095046e 0x25607384f4806b 0x16ac129861700b5))) (q (q (w 0x16e433789db0146 0x1a0425b405b8ace 0x92c156803281cf 0x26e2019c0e7049e) (w 0xc6c18f82f9037e 0x3e478080330d32 0xce28384ff0f26 0xdc468680a71dc1)) (q (w 0x16aa053c78f01f2 0x39e2b389db0b72 0x1c420c8cd651869 0x2d7c34e4237835a) (w 0x3452177c68112ae 0xaec77043bb93b6 0x1b4c0624429875e 0x1142234c69308a3)))) (q (q (q (w 0x1e40b644898a8a 0xbc6cb8a46891b 0x1232017c19703b6 0x123e08981411472) (w 0x1cf210cc2191e95 0x9ac433449b8a5e 0x1a1c3c744b7806a 0x4e609c8a088993)) (q (w 0x219226bc035138d 0x146e43384f79252 0x21c425b857d10e5 0xd4433892910ca) (w 0x14e601a88668a63 0x312188c311100d 0x171433e45558d9e 0x2d7465e81e88ac3))) (q (q (w 0x1b3c2af8a690caa 0x1b3c2b0852309a6 0x21c425b885309a6 0xd4748888683d3) (w 0x347c29888710016 0xe0c4c3455f83d2 0x2a646868a950712 0x21044d7886b038e)) (q (w 0x134c298855f136e 0x71e0f48871096e 0x71c0f4c107100d 0x1fa44e141c7896e) (w 0x214a2afc1c70a72 0x157c43884b7022e 0xdc461b87ee822f 0x15840a884188ac3)))))))) (q (q (q (q (q (q (q (w 0x28b40078d0d06fe 0x32e44e1884110d6 0x148c298855f022e 0x71c25b84d3010e) (w 0x21bc25b81e910e2 0x15040198492822f 0x45c432403388e6 0xdfc71d8840822f)) (q (w 0xc444298d11052e 0x71e25b88710a72 0x3e429c8033136d 0x71c08b853110e2) (w 0x29a019c8710622 0x15044d984ff0a0e 0xcc4388117136e 0x201a053c5390a62))) (q (q (w 0xdfc471884107fe 0x15144e18e911a1a 0x21c401984b70a62 0x68c019c86f014e) (w 0x14e468f80a790e2 0xcc0f083631082 0x1b2c25b411790e2 0x45e0198871022e)) (q (w 0x210a0d1c4d30219 0x211c49488730afa 0x24a478c8872838f 0xffe2a887c6852f) (w 0x68a20cc96713f1 0x135c01988690d96 0x18f420141a390e2 0x68c43242d585aa)))) (q (q (q (w 0x11ac2e082d48347 0x1fbc43586cb1d1a 0x21c44a5800b10d2 0x13e462984d70066) (w 0x45c07c83711452 0x14e40d18929014e 0x1aac3964117900e 0x12dc0198871022e)) (q (w 0x219c0d18929014e 0xb344a542d5806a 0xb544208e2910d6 0x21c408b872d09b2) (w 0x29c1b884b70066 0xd443381a31252 0x18cc208835e8067 0x7542978a8f0aa6))) (q (q (w 0x19b452485670b72 0x26c17383bc806b 0x64c0c788d90a5a 0xd4369809505da) (w 0xcc339847d0cda 0x2562b381db0b72 0x370204dc6bb04dd 0xde43a1824f0406)) (q (w 0x169409287690dc2 0x1a7a053c263050a 0x36a208bc7511dba 0xa34143418f805e) (w 0x38b43c741a385ea 0x174c3aa850509fa 0x3b720eac36d0a9a 0x168418d41db8802))))) (q (q (q (q (w 0x5e45a08720850f 0xe2c1ad853711a2 0x3bc4ba801d0d12 0x1e72146c2f50636) (w 0x740778c3504ca 0x7617a89750636 0x11ea132c25f1add 0x1cd42b2864f09d6)) (q (w 0x19bc07342cd839a 0x16e138805a85ab 0xd040f58b230679 0x18041cb879b02aa) (w 0x15e146805684e3 0xbb61568ec10c1d 0x3c2a057c0af1149 0x215a19ecda71956))) (q (q (w 0x4940c444118162 0x197463e44739a3a 0x11ee3378f33068e 0xc7a07ec2ab01f9) (w 0x2202258ce490962 0x2f4c18f44b7948a 0x261c2cd44d79bf6 0x1e3c10745058b32)) (q (w 0x1046208888c841f 0x12c630082650961 0x14b62088da7096d 0x14c63a28a891371) (w 0xc2429cc2cf14a1 0xc261cb8343076e 0x34341528e650315 0x131c19e455f8556)))) (q (q (q (w 0x1586066800e867b 0x15960c5825511dd 0x233c32d85a30989 0x14a41698c7d08f6) (w 0x11ee66785670cda 0x2564770841318fd 0xdc406f89570cce 0x11f465e8eaa8afb)) (q (w 0xf6a2c2c523098e 0x1b1c297881b1476 0x25f404043db8fbe 0x142a2c3c5290103) (w 0x90401385110cc2 0x276c2de82e90de2 0x25f404c8402804f 0xcc006887a8133))) (q (q (w 0x3d407782cc8a17 0xdd42f08958859b 0x221c161885c86eb 0x1c2c066807a8587) (w 0x1ee23e84ef1242 0x1a0459684ed0461 0x147e28f88528b43 0x168e7658b5f1765)) (q (w 0x3a021b6c36d0519 0xa1a278c4f10712 0xe1c65b84011b8e 0x3bc07a82f50fc2) (w 0xbd46198c42850f 0xb9617288508b4b 0x16b64a7826311f9 0x47432c8511001d)))))) (q (q (q (q (q (w 0x17cc51c80991156 0xe1c27940998776 0xdbc12e8d18823b 0x100408e80fe84bb) (w 0xe1c68e835512ea 0x13b44c7411d86e2 0x31821aac681165a 0x1c2c6c5800f073a)) (q (w 0x253a1ceca390a5e 0x3bbc1ddc97511fe 0x189c6a88c1489db 0x81c44245119456) (w 0x210433780e70b5f 0x14442e4c5ff01cf 0x113c77783bb0586 0x1d4439c83d707ea))) (q (q (w 0x1e4439743bb8eae 0x1d242a487a9092e 0x25c450f80f50e86 0x260c2008e070406) (w 0xe2c1468537174a 0xc64166831a851b 0xb3634482f71bf6 0xb340a285c90585)) (q (w 0x13b2166c3bb051a 0x227a1ddc7510e72 0x21b21ebc88f1ed2 0x13b642083d705aa) (w 0x21041eb805b10d9 0x16e16683bb0c3e 0x193c2a184751bcd 0x1d2426187a90f76)))) (q (q (q (w 0x260c20082030e86 0xe2c73e8435174a 0x21a21ddc68905ee 0x249c07684c38a5a) (w 0x17fc0c28dfb0636 0x16c17b83bb09da 0x113c5c7405b859a 0x68c343853d0c52)) (q (w 0x61630487cf1716 0x2a2c4208a070b5d 0x187c0c282c301ce 0x239a073c05b04f6) (w 0x68c3148bcd0816 0x1eaa0c2c6091716 0x281c1eb41a3826e 0x13b430c8a8b1082))) (q (q (w 0x39c25d8687030a 0x16e30f805b04f6 0x36d40328401014d 0x19617a88fd129e) (w 0x18b2073c9df1305 0x302a166ce971696 0xe2c3aa86bb139e 0x19407a80ef01ce)) (q (w 0xb1c2068c148777 0x1c6474b82cd0aea 0x14dc3a6875b0eae 0xf5e777831b0c96) (w 0x36c24c829d0c9d 0xf4038813708aa 0x13b66da816302d2 0x1406d807102c9))))) (q (q (q (q (w 0x125c002c64f0f2e 0xb1c31685730ade 0x13b40d685490a96 0x1d9c37a87150eb2) (w 0xc746da87930ec6 0x1843fe884089db 0x15c4002451182d2 0x1bdc04584170786)) (q (w 0x1d6c3af875d0dfa 0x14440d68549058e 0x113c2ea862d054e 0xb0c0dc853709da) (w 0xbdc3448db5063a 0x181c02d83bb07ae 0x105402180ba800b 0x6b460a8063046e))) (q (q (w 0x1c645a582cd058e 0x14dc3a6875b0eae 0xd6a045c7550dd2 0x18840bc857b062e) (w 0x1d9c3eb84990e46 0x9443240bb85ee 0x13e4420830f10e6 0x19cc05d844f0a9e)) (q (w 0x12a05dc0330c3e 0x27610083e3013a 0x1d143c489b90e06 0x2720bcc7930eca) (w 0x35b438087410f0a 0x18b4163875b0eb2 0x6b42a581790baa 0x3e405d816102b6)))) (q (q (q (w 0x3bc04582c30d12 0xeec303800501ea 0x1629b86bb00b6 0xc6c17b853d07ad) (w 0xb1c2b78628813b 0x143c3af864f182a 0xc6429b8c0b01aa 0x273c04582f70d12)) (q (w 0x27407780f501f2 0x16c002853d028a 0x1c6474b8452800b 0x189c05c86288117) (w 0x1a1c06a864e813b 0x1e4472f408b8116 0x17542b7808b07f2 0x59c0db86bb013a))) (q (q (w 0x2d044ba89b1007e 0x1d4408b8eef0e62 0x3bc073838b0eaa 0xbd403280f901ea) (w 0x27601e81688117 0x58a05cc1010639 0x40418c409d813a 0x35626188728177)) (q (w 0x24aa080c4111105 0x16002805b0116 0x352045c4b710ed 0xaca06ac0ed01f2) (w 0xde418d417988aa 0x14dc3c786470ede 0x806127853d0c1e 0x36d4325854b02bd))))))) (q (q (q (q (q (q (w 0x5a404e807082bf 0x57c5bf854b0dea 0x273c100827f0c56 0xa3a038c60902f2) (w 0xa3a021c0450086 0x10c0b3803f0076 0x12a01dc49917ea 0x152c6ef862b0502)) (q (w 0xf8c01d816102b6 0x15d43e88acd0f12 0x190c3c783fb0f26 0x14f430785371a5e) (w 0xee07c8609139e 0xc541bc86b90175 0x1e4c697876f0f2a 0x14dc07780f90f1e))) (q (q (w 0x9fc314862b0892 0x93c4e780710076 0x94420403b8c12 0x125404589270a32) (w 0x10ac21786270ae6 0x40430f80330ce6 0x17544f78626804b 0xc74012820e8087)) (q (w 0x10c06a805b0636 0x190c3228687030a 0x182401d84bb0c8e 0x214c02d8005049e) (w 0xb1422a8458800b 0x5a404e8a04804b 0xb54435403b82c6 0x17fc420886d0087)))) (q (q (q (w 0x210401887ee8097 0x189a018c87310ca 0x12c0cd844f074a 0x1fac24d88428097) (w 0x16e4ed820b10a2 0x14bc24d82d1156d 0x21d4422888d0fe6 0x17fc436805b0062)) (q (w 0x16c4e7819a80b7 0xec07680f90096 0x67437b86eb004a 0x15140d782770db6) (w 0xcc1d0861f0ce6 0xe1c0ed89968097 0x10e021884080b7 0x1c6420833d10d1))) (q (q (w 0x2ee493886710ca 0x2ec14e8a6f1c29 0x21b42ff86070086 0x2e422684c88087) (w 0x18a4315871d0baa 0xb1403482f901b6 0x1bac37b803b026e 0x1ce404e816902c6)) (q (w 0xfd421789608173 0x35605d8caf0a86 0x14345e683a906a5 0xa745378caf0f1e) (w 0x10c05c80d50176 0x1d443da87bf00b6 0x21b44c487570eaa 0xe1c07340438096))))) (q (q (q (q (w 0x12c05d886c8173 0x3d407780b901f2 0xc0d140438086 0x183c74084b48097) (w 0x18241c4862b179a 0x10c05cc2b10faa 0xa342024005800a 0x1c1442d404380ca)) (q (w 0x10c70d80a70392 0x23f44a781b90fbe 0xf6c429404385ea 0x3bbc032c9750372) (w 0x3d407680e70716 0x21bc436804301de 0xde403240bb800a 0x93c70d80070eda))) (q (q (w 0x3b407a80ef0176 0x14436886f0086 0x214c0138840800f 0x215c0428844804f) (w 0x21bc003802700cb 0x2194002886d0066 0x10c439400790e6 0x34032404381f2)) (q (w 0xcc43780430916 0x1e002886d000e 0x223a021c92310d1 0x29c07d885b0162) (w 0x27d414c82850252 0xbd4021808b117e 0x212a021c87310da 0x10c013885d010a)))) (q (q (q (w 0x21bc01980070202 0x55404c4007800a 0x5c42089d70112 0x219c2de803310e6) (w 0xcc13b886f10da 0x21a47a980808087 0x10c433886f10e6 0x2ba002c007000a)) (q (w 0x142558007861e 0x65c01a818e800b 0x14bc42984a7056e 0x3e4432825d08fa) (w 0x214a01ac5ad01da 0x1fba021c841040e 0x10c1b782bb199e 0x21b401a884104b6))) (q (q (w 0x160038873000a 0x154c01ac0cd0731 0x21a4039847d0a5e 0xcc43688530162) (w 0xbd447884728087 0xd2021c0050086 0x21b4297847d1472 0x21a403980431082)) (q (w 0x10c42080331ed2 0x3c1f78218806b 0x48c0308a390c6a 0x14bc0d7816302d2) (w 0x8aa032cc530fde 0x59c52982bf008a 0x126c0978a7d0fde 0x94c03280ed01de)))))) (q (q (q (q (q (w 0x1c40d781551e66 0x27c6a340459082 0xb0405c81c1141a 0x20423d886f10d6) (w 0x10fc255884102aa 0x3d4c07c8c530fde 0x114432800d10d2 0x10c002803510a6)) (q (w 0x1dc201ac86d0066 0x19627d83790a7a 0x81404f806b1d25 0x6ec12582b90466) (w 0x3c94022831280e3 0x2104038808510a6 0x21b40dd803312ce 0x21cc01a8043000a))) (q (q (w 0xbdc2068064800b 0xc744de8a11063e 0x14003403581f2 0x26c42c48dc2800b) (w 0x9940a24007825a 0x1f843008e7d003a 0x2be4437401d85ea 0x21200ec853003a)) (q (w 0x5c00e884104e2 0x14019886710a6 0x10e49488fa803b 0x163c241401d803a) (w 0x743c188531082 0x2d44338045800a 0x1c6039803280cb 0x192c11485e90635)))) (q (q (q (w 0x18041e88af102d2 0x1ce0df81c101f2 0xab44c9844f0bd1 0xd4a040c601028a) (w 0x6fc03980810a92 0x3e425880350382 0xb94042853b10ea 0x1943c1804512a2)) (q (w 0x760028033003a 0x9741d783690b49 0x6bc4b883871a3a 0x187c0128030806b) (w 0x7401a81af0a8a 0x29b2012c48b000a 0xbe438e856317da 0x1d1401d813700d2))) (q (q (w 0x1bdc375878b0e72 0x5a404e87550ea2 0x6bc4c4857702c6 0x3cac1c2800e8063) (w 0x10a201dc47d0e8e 0x187429a86e9062e 0x1fbc1e0803b10d6 0x119c037897d17f2)) (q (w 0x210443786710a5e 0x3bc07a80ed08fa 0x12ac0d784f10062 0x1400e8025006a) (w 0x146a012c033002e 0xe72012c0251846 0x2104435815500ba 0x10640e080710b1e))))) (q (q (q (q (w 0x740028e8f035e 0x21a200ec9c7004a 0x2bba012c8530162 0xc607c80410fea) (w 0x18340f8892d0cfd 0xfec3438c26806b 0x182c2c9845d082e 0x2e5a022c99705ea)) (q (w 0xe1c60489a70c86 0x1140d5897080cb 0xfdc03286010bc6 0x1ecc50f8db50036) (w 0xe4473a86e90f42 0x1f845d284011312 0x97414388fd129e 0x9425582f5070e))) (q (q (w 0x355c30583e4808b 0x1eac325806f8a0a 0x1bac0018001026e 0x1d343a187550f16) (w 0x33142ce40739312 0x1ba4040c04116d2 0x1cc38e864b05f2 0x26243aa86e70e6a)) (q (w 0x2e1c50d816480e7 0x192c17c81c50102 0xdbc0d5831b063e 0x1ba039c0730aee) (w 0x1d343a187550f16 0x12ac022807280df 0x369c4324081804a 0x204042c0ed10d2)))) (q (q (q (w 0x59401f8aee8103 0xdec0378bdf0082 0x158c01284ab1312 0x740228081010a) (w 0x1e243dc4045800a 0x16642198c030a86 0xe2435e86430d0e 0x11d42a140818c1a)) (q (w 0x8430587bb092a 0x27d41a480650eaa 0x3e4040838704ba 0xdec0374021887e) (w 0x1cc2b1803100df 0x11407c843f0042 0x7401284ab0102 0x26240374045800a))) (q (q (w 0x23ec433406f8ac6 0x1cc018806e810b 0x14c07c80210102 0x940198045010a) (w 0x2102010c005003a 0x3a3c43488650c76 0x1743584045804a 0x1fbc435815505a6)) (q (w 0x3e462988411ea6 0x163c0128e8f008a 0xc44b386e880bb 0x1740e085631d5a) (w 0x3e421f8f250eaa 0xc60128035008a 0x840188c89010a 0x21cc0198005003a))))))))) (q (q (q (q (q (q (q (q (w 0x3c2c04a886a800b 0x5c2a2861f03aa 0x38a00ec2070066 0x744378a7b1242) (w 0x29940d687ef04f2 0x253c1a68017054a 0x214c10388410f9e 0x219c43680330d02)) (q (w 0x2d0401f89b0803b 0xd34155811701fa 0x209c4ca4021929e 0xc6477853706b2) (w 0xef200ec01d0009 0x1a4c339861f0da6 0xf3201ac0330a8a 0xd4437807d14f6))) (q (q (w 0x8dc1bf87ef05ce 0x45c01c84010252 0x219c4368853002e 0x1a043e7836d13ce) (w 0x3d407680050066 0xf2c420401d803a 0x7401ac86710a6 0xfe1558798803b)) (q (w 0x14130853b0039 0x11617483b6803b 0x23bc5d282e31305 0x534437804506fe) (w 0x9443ab87550916 0x1a044338853002e 0xdb44f382f50fc2 0x1400e80350066)))) (q (q (q (w 0x7629d800504c2 0xa9434087cf0041 0xd2022c0350043 0x116002804512e2) (w 0xc3d38de70c9d 0x846da875704a2 0xa9434082f50f9e 0x8450f88d70556)) (q (w 0x1760028035129e 0x9e433802710d9 0x38ac21784370179 0x6dc1648de7126e) (w 0x1e9c39887590c9e 0x94400180150036 0x36d43ab87550dce 0x253c47e87cf0042))) (q (q (w 0xaac152868105ea 0x11402e886f004e 0x2192001c01d000a 0x219200dc8670b0a) (w 0x9e43380218a3e 0x11623e84c71a11 0x176433886510d2 0x1be437802710d1)) (q (w 0x3b407c801d00b9 0x10cc1f240038006 0x1eac3c583310b3e 0x1f8453c88190002) (w 0x12c0e6405d85ea 0x1e3418e87370e36 0x3bc41f2864b0f0e 0x157c01f84330082))))) (q (q (q (q (w 0x174c68682a500ba 0x21a2020c60111ee 0x1b441de40218042 0xdfc434885305d2) (w 0x24dc27f85070b4e 0x10443788670042 0x387447a4021806a 0x1804527803505ea)) (q (w 0x8407780f50d02 0x1bc0018005003a 0x14001802101f2 0x19bc1844003803a) (w 0x214c4eb88410043 0x276c010403590da 0x214c66888408043 0xcc04d8e3a8083))) (q (q (w 0xd60028003006a 0x21a4025cba310a5 0x106020886880bb 0x7401a805d10dd) (w 0xe2c3d58190806b 0x4b42ca8e1d13ce 0x17634082f51c76 0x12bc32587ab0e7d)) (q (w 0x2b343ab855f1de2 0x1e4c1fd84430e72 0x23dc76f83010ba6 0x343429f8601149e) (w 0x1be02e85410d02 0x1ce4ec85df17ed 0xd4037805d0081 0xe00e80050006)))) (q (q (q (w 0xbba01acacd0849 0x1761b885410a7e 0xc00e803300a6 0x114432406f800a) (w 0x1bc07c80ed10ce 0x135a022c01d10d2 0x2cd418f85730aa2 0xdc446f82a5052a)) (q (w 0x2194561810a80fb 0x1bc03e837110ce 0x21a40028003008a 0xe0402c4003803a) (w 0x934686401d90ce 0x111c675866d10da 0x28b40438557001e 0x148c43781a510d6))) (q (q (w 0x11f400e8853004e 0xc2458867098e 0xb045e6401d800a 0x15440e08a67199a) (w 0x141c1528989063e 0x9e1b880f906ee 0x2392022c4ad0699 0x150a02cc0fd044a)) (q (w 0x23bc3dd8caf0c0e 0x3852037c18b0eaa 0xab43048bcd1dbe 0xa94340804100de) (w 0x1644fa40418556 0x3e41528f5b0bf2 0x219407c80270082 0x140018545003a)))))) (q (q (q (q (q (w 0x36c2af87b0803b 0x26e40b183e505f2 0x14dc5bf854b0f12 0x10f403580671dbe) (w 0xc40c585a10c12 0x14f46b382ab054a 0x28740ea40278d02 0x1063408a4f162e)) (q (w 0x112037c18b0061 0x23f2022c05706da 0x23c44f385f900b2 0x14dc3f1405785ea) (w 0x159429e818317ce 0x7041aa83751d42 0x21ac03d805480b3 0x21041cb886f00b2))) (q (q (w 0xe41af405590a6 0x3b2c27c84fd1446 0x14f4527806f1766 0x3041de40398d02) (w 0x3bc01c82ed14fa 0x10401386d310d6 0xe5c51c80550c3e 0x1a4c339884102aa)) (q (w 0x98442988670d02 0x15a013c03310d2 0xe62fc89e7008a 0x21a401c802700e1) (w 0xc002801d10ce 0x9e1b883fe803b 0x3594374806b0a61 0x1d5c3a88d0d0f4e)))) (q (q (q (w 0x9c155803f0eaa 0x9e3408a4f1e02 0x15040368edf1789 0x9c1768609087a) (w 0x9e6b386810a7e 0x26ac59481610af9 0x14fc2d1403986e2 0xcc2a080530a8a)) (q (w 0x21bc02e804a807f 0x7401980530a8a 0x1c0134041800a 0x2c4c0db40078a8a) (w 0x26e44ac8579062e 0x1b9c3a887bd0e52 0x3d42a08681149e 0xd2013c03901de))) (q (q (w 0x9c176860900ce 0x1504340803f0a7e 0x7402080070a8a 0x7413580050006) (w 0x160838003900e 0x21b44338cd90005 0x1fc4ae400790d2 0x760018a090276)) (q (w 0xa013c1430005 0x19cc2344035827a 0x279201cc61f0066 0x14434403f93b6) (w 0x1064ee8002800b 0x1c029800510c9 0x235402040458066 0x123c42240419192))))) (q (q (q (q (w 0x1d840b940558006 0x254c42080578292 0x154265847d1a9a 0x254c02b40558006) (w 0x11202bc4cb1956 0x15402cc58f0a76 0xc6407f831a80ab 0x126a02ec00302b2)) (q (w 0x1be00187f30226 0x1ee265847d1e09 0x6c403d806f1119 0x16c13d827d0762) (w 0x256c200805d06d2 0xc468812304ba 0xbd4245858f008a 0x163c06f8055070e))) (q (q (w 0x11429d8055070e 0x132c01a40558b1e 0x16e02a8852806b 0x2654308843b13a5) (w 0x19842a984f91242 0x12040be80eb0cae 0x16f403f807911aa 0x176001811305d2)) (q (w 0xc02e844b048d 0x114402d82e90b7a 0x1142a280330ce6 0x17602d86930b1e) (w 0xc05680351119 0x16e02d805d00b2 0xc46a817d0919 0x2234297802f0326)))) (q (q (q (w 0xc089805d00b2 0xbe02d8003006a 0x15e42b8057107d 0xbc02b803f1089) (w 0xd4001805500b2 0x43c46a402f8006 0xd60018a090272 0x1514019867309b6)) (q (w 0x5c017858f008a 0xcc017858f008a 0xdfc77e823e805f 0x21a426a8040807f) (w 0x231c43380030a76 0x3a52020c8670066 0xc022c4cb0286 0x10202bc04100ab))) (q (q (w 0x5e02b8033002e 0x89c43e86c51401 0x1660018877099e 0x1a1c1578f2d1e69) (w 0x1ba43d984771482 0x7f42b183b905fe 0x1004439805909e6 0x56417a83870fc2)) (q (w 0x5c00380570006 0x74a02cc0410956 0xdfc4b283ab0a2a 0x211c2678143128a) (w 0xbc001805910a2 0x1042558017000e 0x341c4c086b080b3 0x6541f9844710be))))))) (q (q (q (q (q (q (w 0xabc27c8a590aae 0x344c0a1894506fe 0x20fc42c8863099e 0xc0ac805910aa) (w 0x5c0038057005e 0x169a02cc0410956 0x104c26784f9074e 0x210c42389571e62)) (q (w 0x56408e8371187a 0x104255802f0006 0x5c02b88530d02 0x13fc2d3405780b2) (w 0xf6403c40598a0e 0x1014076894307be 0xc1d08041005e 0x2b444986011cfa))) (q (q (w 0xd42678897004e 0x1c17a87e10006 0xeda003c0410956 0x250c18e81b9007e) (w 0xf6201fc00305ea 0xfc03c816b07be 0x9c01c889305d2 0xbc0038035099e)) (q (w 0x15c00b80410006 0x211c2678034800f 0x1040018007002e 0x1c475801c800f) (w 0x10425580170006 0x210c3e18854800f 0x210c7478854802f 0xcc003850b001a)))) (q (q (q (w 0x1d4a013c055003b 0x50c001847d1a9a 0x22ba013c0270006 0x9c00680170286) (w 0x9e01980070006 0x125479684e71db5 0x29d423b8bd70f4e 0x1ed47ad8bd50312)) (q (w 0x23e473a875110ee 0x4740f9861b06d2 0x265c2fc8e8f070e 0x211c42c82f504ba) (w 0x1c255800302b2 0x3c1f78f14805f 0xe443758deb019e 0x50c64581eb0c36))) (q (q (w 0xbd44cb85f9070e 0x744218855002e 0xbc01384cb001a 0x12ac003800302b2) (w 0x524526400d8066 0x1c400680030ce2 0x132c038400d90d2 0x23ac0068003002f)) (q (w 0x362558003001a 0xc00684cf18f1 0x100c23286d4803b 0x19cc52c85590aae) (w 0xc68984cf0066 0x100c2938e391bb6 0xf840a3808d1a0e 0x74081810f001e))))) (q (q (q (q (w 0x36001800d099e 0x50c003833b1c8d 0x23aa003c86d0006 0xc00384cb00e2) (w 0x316a003c8410956 0x19b400184cb08fa 0x33644348071000e 0xff2003c003000e)) (q (w 0x5243cd830b002e 0x1c00683970006 0xe5c7138c5d10d2 0xc0038671001a) (w 0x219a003c9c70007 0x1c00240038006 0x144638002800b 0x20f45bb40038066))) (q (q (w 0x100a002c0a908c6 0x3a003ca4912f6 0x19b46a683e90982 0x5e001868e801b) (w 0x360413b8ee516e5 0x147200ec003070e 0x2ea45d283390092 0xa6c0968387061a)) (q (w 0x76424e40278582 0x261410d8830805f 0x334170800f05d6 0xef2019c0a90b7e) (w 0x259201ac5231342 0x18041c3830d0246 0xc33988008073 0xc55d8872807f)))) (q (q (q (w 0xc36d88368083 0x1560018aba8093 0x15e23e83d30ac1 0x15a02dc0031279) (w 0x19b41b2405d8b7e 0xbe001802e80df 0x3a038c00309d1 0x132c4818e25064e)) (q (w 0x1ec21c40798006 0x129471281430c72 0x265403c85ff0ba2 0x39544b5890311de) (w 0xc020847d0996 0xd644504079870e 0x14dc1b5845b128e 0xe1c477899512ae))) (q (q (w 0x11f42658e5512d6 0x219c03c80030082 0x1a4c2a286d7005e 0xdfc19f40798082) (w 0x1e603c885280f7 0xc4a3832f1121 0x3394006874680fb 0x132c23e8d4d001e)) (q (w 0x36001896b0b02 0xbc43384cb00fa 0x1ec4a2407980f2 0x21740a184bd00f7) (w 0x1e442b84cb001a 0x1354510400d805e 0xc289840308be 0x21a426a890319d2)))))) (q (q (q (q (q (w 0x43203cc0030a76 0x1a4c03c86d509aa 0x3429d88690082 0x15fc0d3400d900e) (w 0x194446c81e3119a 0xbcc26288b5064a 0xce419983dd0246 0x16fc0da847d123e)) (q (w 0x341203cc00303ea 0x128c319800f0972 0x13e42f7870b0076 0x1041bf838d01a6) (w 0x6d452485bf08fa 0xb4403403b8006 0xd203fc00300fb 0xd600186d1036a))) (q (q (w 0x156c31c84f9012d 0x32040c8ef0bfe 0x37fc510400d80fe 0x14f40bd8e80810b) (w 0x1a041c381af0f92 0x226001849c810f 0x21b204ac32f10cd 0x3743ee83390b2e)) (q (w 0x4b434083871812 0x1bfc2198b4c8133 0x1d2c4368b6113aa 0x1bfc14f409b8dbe) (w 0x1d2c04ec68113aa 0x26e020809b0b1e 0x1fbc434846b1d49 0x29e0d781ab10ce)))) (q (q (q (w 0x29c444832f1125 0x26a4001809b035e 0xc04a88688137 0xbc04d81af012b) (w 0x16d4436409b801a 0x26602084a10132 0x26c04c802710dd 0x1e2013c02f001a)) (q (w 0x102c31f40798076 0x214c03c886c8133 0x248402e85ee80f3 0x13bc02ec00310ce) (w 0x26e437886700f2 0x1d3419b87870221 0x166c2ed84330c96 0xe2c1c688f70b3e))) (q (q (w 0x221c0fa8d0d0c02 0x1e6020809b00f2 0x48c10980130645 0x17401d805700de) (w 0x1e404d847d0b7e 0x172009c0030082 0x6b436987ef0066 0x159c006832b0a8a)) (q (w 0x19b4020869308fa 0x4c42980950006 0x1e404d861f10ce 0x4e006802f004e) (w 0x244222861704b1 0x1184054817f07da 0x1c0c980e3032e 0x1e00181b50a46))))) (q (q (q (q (w 0xf1443488d90069 0x21bc429886d0a76 0x35ea019c0030942 0x7cc14d8dc30d76) (w 0x1c57f8af714fa 0x122c436886904de 0x1284019853b0c3e 0x4c013802f0082)) (q (w 0xc5854007801a 0x1e0038870801b 0xbc2009c003125d 0x1c42040278f7a) (w 0xce001871e800f 0xee001832f1089 0x204a003c013000d 0x15e40188111702))) (q (q (w 0x17643382df000d 0x1be00185231195 0x1b2c6aa80798caa 0x1c2e0853b10d2) (w 0x134c135409180ba 0x17400380910137 0x21a408380568123 0x174003800b0a76)) (q (w 0x10604880410d02 0x15e09681f50671 0x1fe40da847f0109 0x2c02b88911d0e) (w 0xe1c29d812d000e 0x1c020809b0006 0xbe420802f00ba 0x19e2020c53b00b9)))) (q (q (q (w 0x21a426986cf00f2 0xbc020800710a6 0x10c2003c003125e 0x33e432c80031a86) (w 0x12444ca402f8bd6 0x7642dd8cf88083 0x10202ec0030b86 0x1c0388809072a)) (q (w 0x17443985c303b2 0xa4c2d440798006 0x24fc2b385b90cda 0x20ec01c86af1022) (w 0x1b6c409833509c6 0x200c00383870742 0x343440840858006 0x21443983950266))) (q (q (w 0x200c4048813070e 0x1060018040810b 0x255c4f489ad06ad 0xc41540918d26) (w 0x1e403880848137 0xc2a2800710ce 0x37a429e896c80f3 0x2f8c3408b991462)) (q (w 0x187c43988650a06 0x25a042c86d000e 0x17fc04e82910a92 0x1a041c38c090f92) (w 0xc2c7861f000e 0x2192042c873010a 0x1c6c3c64097800e 0xbf45b483e5026a)))))))) (q (q (q (q (q (q (w 0x256c19c860b0b22 0xe1c0fa8b9916c2 0x2b65ee8258814f 0x1fe42df86cd1bf9) (w 0xc0538f2f11aa 0x79430980ac815f 0x78c0578267015b 0x2142f5809b03be)) (q (w 0x37f2042c003000e 0x2be00186cd1042 0x21603c80851081 0x7fc28189d11329) (w 0x2d62a2800710e6 0x2b2042c08510cd 0xf1405a893f0bd6 0x138c4a3881109de))) (q (q (w 0x21440188091016 0xc03c8545000e 0x23bc5f18358810b 0x21ba056c503132a) (w 0x2443e4836b0062 0x1c43983870d02 0x50c05787ee8123 0x201c03c80b59e5e)) (q (w 0x1c04886930a36 0x3bb203cc841010a 0x2163008b8103ea 0x1f6001807d10a5) (w 0x215a048c02d10a5 0x2e6001880b005a 0x1e4048c0030121 0x151c6f24079900e)))) (q (q (q (w 0x1b8205dc6010a7a 0x124c3c388bb0d0a 0x14f4023864907ca 0x7d45098a930b36) (w 0x14ec03c40478c02 0x170c0ec802e80f3 0x14f471a402f8006 0x1e7c15a8e7d03ea)) (q (w 0x2f63ed81af0516 0x1904328811b1211 0x1c2df86af0fb2 0x180416540c18006) (w 0x1d7c5ca820300d2 0x302c6a287451372 0x39f46e0853d16fe 0x97c281850116e6))) (q (q (w 0x1d7c16540cf8006 0x2dc3a780f11696 0x33c2a7853d080e 0x2e945c5825f0252) (w 0xa2c29b85cb075e 0x25c05bc1af070e 0xa2c16080bc819f 0x1b7c5f287cb035e)) (q (w 0x21040d78097019e 0xc53140bd80f2 0xba41208249009e 0x13e00181d90b86) (w 0x14f42a785370131 0x16ec45b88d88133 0x76443182e9076e 0xbe01780030b86))))) (q (q (q (q (w 0x33e05e80970a06 0x170c0678041005d 0xc05e809703b2 0x14ac5a08b7e805f) (w 0x3562818872819f 0x2f9429e8f1f02c5 0x2d546b980ed0a92 0x13ec28080d50bd6)) (q (w 0xbc03c809709f2 0x19345be402f8006 0x18fc2078dc9092e 0x2d5c04c85370a7a) (w 0x1a044898269132a 0x25c30f856b10e6 0xbe001802f00f2 0xbaa06dc0bd10a5))) (q (q (w 0x77c5fe82590d8e 0x36c4838b670d8e 0x21040018007005e 0x6f43868ab8805f) (w 0xe4c51288d909c6 0x1c4be815307de 0x4244c5800f0142 0xc34640db8006)) (q (w 0x26e475d813281bb 0x1e4c42e86230d4a 0x14dc68688ef03f2 0x176429e8b57174a) (w 0x217c4ab89950bb6 0xc2a2821d10c6 0x2f401780970912 0x2f9406740df80f2)))) (q (q (q (w 0x1a9475d89b8819f 0x21bc2ec86230f26 0x14dc477853d03f2 0x26541348b57174a) (w 0x354439868112ae 0x1e405e802f012e 0x30206ac00301be 0x30600385f10db6)) (q (w 0x13425f897302d1 0x8fc271806113c2 0x1c0ac85450412 0xb3c40e800303b2) (w 0xc1463e804d84b2 0x3b432e8663060e 0x30419483210f4a 0x2fc0ac854509f2))) (q (q (w 0x3a06fc00303b2 0x138c678881d011e 0x1fb449f85bf13c2 0x17c442f8c150182) (w 0x76400381590a8a 0x20b4026408f8006 0xc1c18284970782 0x1e942dd80ed0cc6)) (q (w 0x37c04783290642 0x13600181d9017e 0x78c2df86511211 0x1b6c06086af0fb2) (w 0x23e00180070be2 0x30628081ad019d 0x33e43680db0fdd 0x5642a280c110ce)))))) (q (q (w 0x1a4c28080bb017e 0x21bc27c856b09f6 0x15140ac84f9011e 0x78c08d858c811f) (w 0x138c4368eab07d2 0x11c42980cf127e 0x305405f81590a8a 0xbc026808f10de)) (q (w 0x1e40038097017a 0x3542c1800301aa 0x26d2017c841012e 0xdcc15140478b76) (w 0x11a026c1af129a 0x208c4e340478006 0x1e6403802f0b82 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,8892262989267861684369),(3,1876181),(5,2040039),(6,3099237672860057223174),(9,1745079),(11,1108009767845683387),(12,686630594547140366885602475698557094481823822532596350982),(13,127008693207124),(14,20605488386032005610076356789907292185),(15,20771641883029240753533376015639126057),(16,127006546518056),(18,16979329088),(19,2535581002109120070632992527466537),(20,869292044929081479),(21,14765211781),(22,12953264180),(23,136354811265121),(24,4612194978515755941932),(25,14295687321),(26,1085491219550183614),(27,7231862348606625349765),(28,7969961775891730669623),(29,1013427026361237558),(31,626470203692680014155266072600),(32,8560320664684242632789),(33,16979558487),(34,14430150809),(35,8560320664684242878556),(36,76473708756672925404758112),(37,16175079488),(38,37782510914149167508299801),(39,132506520657960),(41,8120885333),(42,2072789),(43,3800421126440300650521),(44,4612118415124678221886),(45,17181941973),(46,139104396025896),(47,1085487366695616552),(50,33249260456026792245182508),(55,123709555384530),(56,15369183272),(57,563017030543646797),(58,8486065285989000814678),(59,79723788034088),(60,1085493416492277784),(61,569517707998530366920269946921),(62,524312),(63,1581080),(64,77380144830938617752821822),(65,9076766458802043297844),(66,508963387104223273),(67,37783064370514574323286041),(68,1745060),(69,954831297166606400),(70,1013430327178879126),(72,1253440),(74,14294974550),(75,1876052),(76,33853944789830980799397920),(77,1343641),(78,309518863507722833593723330592),(79,216195324518277127),(81,74357793388417197140197542),(82,8043717261626612711559),(83,3800416624489940721688),(85,16711868569),(86,37783101264016467651207230),(87,10268885137),(88,16980385985),(90,7932789055768771354665),(91,3579051192005798723609),(92,117653516058648),(97,309519165702374333741468598316),(98,17181450280),(99,100609676443681),(101,33854018585804027250221100),(102,127008023134343),(104,1026875694917255192),(105,4612100384781706362926),(107,155037179535383),(110,16980123835),(112,14363033721),(114,4612194981816908390486),(120,1824004580007124998),(121,7084410011900062122126),(130,100615582801972),(131,15101239449),(132,14765154356),(138,84122639835188),(140,2068966729309031234143860690321414),(141,10000310324),(143,122406875367138913148878854),(144,117107988668468),(152,139104932601949),(158,118761685458984),(159,136903627317395),(171,968374534258720808),(174,247604632505741808273891450901),(187,8523364136589279526952),(204,131949784768604),(207,77379554053181517744054305),(212,1139547611433148456),(217,2535538904591296874710678026518544),(218,14295408692),(222,113812205387921),(225,1012754941159232024917066170372),(227,9187298272015702220854),(232,95118829191208),(235,90718635196456),(236,125905154768936),(238,95118829854772),(239,125905692565556),(240,136905372803112),(241,125905155432500),(242,626470506440724837014913581108),(243,1026915284114505769),(244,15101239320),(247,106115154362503),(251,12483657775),(252,158475065629483205501621837831),(262,100616522227752),(264,127004801294376),(266,1139533865390080096),(267,11946467380),(269,819750800901324841),(271,139104932601872),(272,1080992019110461481),(273,1153058410315161640),(282,97317987590184),(284,1121528813467656345),(285,128104984256552),(286,1049422835011190824),(287,792724804889280552),(289,5132046385739697410853281790525572),(290,2089298657723290842374773225496597),(298,4132570628148563394604),(299,16711024704),(308,68727664771117),(314,100616924201000),(315,36573769616018470957547545),(316,1040449721154461736),(321,1107986125325435030),(325,35737819283488),(328,4888650045273899197649841059971124),(331,136897519943767),(336,1842040971433844782),(359,106114751782952),(363,76473745650163271981342761),(364,1085481871150817420),(365,106114751766568),(366,972861642219077777),(372,132504104607784),(376,508966136890007593),(385,12282388532),(386,12550823988),(392,16710631448),(400,11946721332),(402,97867541938228),(404,11007066164),(407,123709488275508),(416,104465886920854),(421,4612190477665109000252),(423,37783064393052364340650006),(424,33539064520726),(428,4612194986215491715130),(430,1062946280693858449),(432,15369027636),(433,140754200363191),(435,9113736533434378256436),(446,563003834994483255),(455,72846340952475784269037701),(461,12952993904),(463,2292184663154737345834118323560492),(470,508967235394977837),(482,1085494519158644788),(484,1121500773102043188),(487,7084369476753495826567),(488,34155954874798553921396768),(504,855784543575113768),(509,224306412503116),(516,12282011700),(525,74357830277400644479778856),(527,247615816471723975772302065689),(528,309519165960628739777614954540),(529,14228693133),(531,1080994217461973117),(534,56631426162767),(544,12282019892),(555,8412152194057900466201),(566,12550701108),(579,123627312153226566145671193),(591,8412688192243150471316),(601,56631627276335),(622,11610923060),(624,9076766462650870865972),(628,125904349462568),(631,1085494519158989007),(634,9298267022916855414939),(635,14228095063),(651,12282134580),(653,14363033724),(656,12282265652),(658,1153060609002840280),(665,136904768675864),(668,106115355779112),(678,68727060865116),(682,136904298733608),(692,9224480048822248685746),(694,16577446075),(700,391835709717291015),(707,139104395993303),(709,8707894651364148551732),(728,1153060604707446836),(731,1107986125392363572),(732,128108608659496),(733,15235055668),(735,14429610036),(737,132506789388328),(738,136904835899432),(739,1117024664621449257),(741,2398355982997856133142),(743,152464945163502311546574480529446278602776),(754,20771662165439751099645084773223088172),(762,76473007717344430653481012),(765,2287643987311497232388),(770,508963389318815791),(778,3800421126440300519446),(782,463926289104052231),(786,4575283472122811891761),(791,1026941675615436852),(792,118210453495860),(795,1040450275608043652),(798,140752589643984),(799,33853944789827131569438764),(809,1040450275608486041),(818,14295646260),(831,60480052248614),(833,8389353532),(837,1139528917520515124),(840,4612235519711112765517),(842,16643711061),(843,1085497268072390852),(849,74357830281905344559308966),(851,125906363719732),(858,125906027847732),(868,9076870067984168173734),(870,10268876852),(878,12953510064),(880,216055242866692),(883,213858904293420),(884,222652312633348),(886,1031430430359216180),(887,968378385771675814),(893,37480832969669508069965873),(895,68723839295520),(898,16980517057),(899,563012082606833700),(907,972861641883426868),(908,3320765255823988736044),(914,4612077873380773568558),(915,3350811),(917,76171514195252466318254177),(919,441397847553171511),(921,3350817),(924,3252517),(925,2535556246633323030260554492166148),(933,562985690569449504),(935,1842018978516606982),(936,217707194990636),(938,222105241501740),(939,224854020571180),(949,8560320691075139412020),(953,13826097307),(956,864791195892760718),(958,3252549),(960,118757524668432),(969,217709342736460),(977,1121531563320549589),(978,16577232948),(979,224307217989731),(982,125906362728488),(990,37783101318059662709833774),(994,14362312789),(996,563017027993190445),(998,1031424930250530868),(1001,9335183005420361007156),(1006,391851654649405462),(1011,12282175540),(1035,563003285440184340),(1038,10000318516),(1039,14942277077601376845828),(1040,1204276),(1041,136904768675993),(1047,136896043286552),(1049,55529901105197),(1050,2535603291679657116643798167175212),(1053,138003206561942),(1098,136905372737751),(1112,1040435979809398836),(1113,14295392308),(1116,120958225522740),(1120,34155475169369098644045873),(1121,418881500093194260),(1122,116009483796532),(1126,137451907014708),(1129,689131016531509288),(1132,12953575596),(1133,37782732347149391365619756),(1136,119307280253024),(1137,119305065463832),(1139,432395048022818892),(1140,119307280056404),(1141,119307280056406),(1143,8389509182),(1147,68727060938860),(1153,117108257234996),(1154,84122639433780),(1157,140754200232119),(1159,68727060938853),(1162,127008962437172),(1166,8486475169635084066857),(1170,8892375568811239186472),(1172,8322211925),(1183,16980353230),(1184,2211010453760302005698900166639636),(1187,7969961770391622311977),(1188,118757524570164),(1190,35738154885152),(1195,8389361724),(1196,8389492796),(1197,35737819299878),(1199,508960088569397265),(1204,70126147164355522254413862),(1214,16980336855),(1221,120956010930228),(1222,936843841323016334),(1226,8389492828),(1228,54431530385428),(1229,35738289020960),(1230,136903760986196),(1233,118210251858055),(1234,8855464076159572877366),(1236,508942495712092192),(1244,218254266122244),(1245,140750441799847),(1248,131956697178221),(1251,1753185),(1252,8449563661043385016372),(1258,35737282355232),(1260,68727664648261),(1261,127005875298344),(1264,80274080735272),(1265,62129319690278),(1269,1040435979809603719),(1270,869261805875994673),(1272,963886880704634934),(1275,508942495712141344),(1285,2535581003922877761965156278419502),(1287,563006032876896311),(1289,508963386433019926),(1292,8892371075659052679208),(1301,279807697290302658488111005712),(1303,792728651904901160),(1304,68726389481519),(1310,72543814246061062355009672),(1311,139103321620620),(1313,6752071343057886617641),(1317,33854018585804027250196524),(1324,1013430876934627527),(1333,67077793480751),(1341,1085494518219399313),(1342,79167588868105),(1343,55312968442330208312623145),(1344,60480052568102),(1346,97926681120450758465191940),(1347,1117010369560707136),(1353,495452588557656105),(1377,123709488275639),(1388,8892371100950437871782),(1410,1153045214161510460),(1422,139104932602046),(1428,508942496047636512),(1433,118757524668551),(1442,508963389520142377),(1451,283760315320401964),(1453,9445602229194433814629),(1456,463909248888660009),(1458,563017030409134125),(1463,15101305038),(1465,4575067281746565644332),(1466,4501460462632102674469),(1471,26575904844),(1472,549501283858915383),(1473,864759855516016695),(1477,3691388975),(1482,15089819488501457166344),(1484,495452588222111785),(1490,34088551653395),(1493,68726255427661),(1501,12819292332),(1502,68727060865084),(1504,463926291654434857),(1505,2361457992901419450412),(1510,7583948848),(1517,292768063391211537),(1522,382828510462550021),(1523,59380540940324),(1527,436895898266763281),(1528,1153054008711561361),(1533,8560329699925943435414),(1534,1153060609002873019),(1535,55531578957860),(1540,67077591801911),(1541,27179884620),(1543,1108004270018814102),(1546,508960090381033489),(1552,131957436063918),(1565,454914145603756037),(1567,62129320009773),(1573,563012083211083824),(1589,105011749986407),(1594,9076694401208206639236),(1603,1085497268072390820),(1608,12282159236),(1614,106115624288401),(1618,104464813047943),(1622,136904298405940),(1623,6107602964),(1627,35737819299862),(1632,9076870068535266394247),(1636,1153054010859290769),(1637,15089684372816524361732),(1638,37782363340203724858834988),(1639,118209782317201),(1641,68726725025851),(1645,990910675546194053),(1654,140752589619405),(1664,139102651064473),(1665,12953452716),(1669,1085491220020134093),(1670,68727060881470),(1673,123709488152729),(1675,972861642083852297),(1688,1108005919353659542),(1698,1837521980522930254),(1699,30829748465705265861550086),(1717,1013428126947401881),(1721,11946590260),(1724,382828509992763397),(1736,136904768684215),(1738,32989308706842),(1745,1139547611097506004),(1749,139104396026081),(1751,83572547723273),(1752,9445872508401713119380),(1753,15053092659383337893938),(1755,463893304023654407),(1757,47833453633555),(1760,33539064520742),(1764,563017029335531597),(1774,140753663434957),(1780,563017029805154349),(1785,60477300727830),(1786,140754468872417),(1787,382851053470777349),(1788,391854952915779628),(1791,123709689569425),(1801,139104932864215),(1802,3542162218454667067412),(1804,16711688304),(1812,1121528813736173784),(1814,7584186447),(1816,1918569482702643314692),(1831,563003285440143392),(1833,3431445720266246045740),(1835,508929300431577105),(1846,463918594737496105),(1854,7382458423),(1855,25993934493259411985842180),(1856,436884902143983641),(1858,68726725238869),(1864,563012082741026871),(1876,382819713698390024),(1877,127008090284164),(1878,454917444138770437),(1886,140752589529285),(1887,563017030879060045),(1890,508942496182009897),(1891,8389492827),(1895,508942495711961105),(1897,563012080190865453),(1903,563017031214809165),(1904,222105711403052),(1907,210474894029341685010047090692),(1919,118209782268051),(1924,508942496181723153),(1927,47834259382294),(1929,26391030702085),(1943,436884901674164241),(1950,9999646744),(1957,7305658333200229924999),(1958,1035945576267456614),(1961,16980353120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695898 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b345998717001d 0x1e4437408f8006 0x2ee001846c80f3 0x21ca05ec76b0651) (w 0x2fe01780071b46 0x17040ec8681008d 0x13400180970a06 0x1e405f8257012e)) (q (w 0xa2023c841005e 0x236400783b702a6 0xc41081df03c6 0x11e023886e8053) (w 0x13600180070179 0xba03cc08510d9 0x171402640ab8156 0x201a05ec00303b2))) (q (q (w 0x25c49488670156 0xe8430f872a8157 0x1a4c023802f138e 0xba055c8070156) (w 0xba055c0ab0622 0x11c0d789a9017a 0x21ca05ec8410156 0x87c43940bf8262)) (q (w 0x2fe42980bf182a 0x1fbc01480bb1939 0x1af41bf885310ce 0x2fc2818681182a) (w 0xa604b853b0c02 0x2c741df85b111b1 0x21b205fc0030d86 0x11c017800b0052)))) (q (q (q (w 0x251a014c0bd0156 0x13a47368875099e 0x1c404802d10aa 0x1c01488770006) (w 0x11e26c8e28805f 0xc00384e91011 0x184c0f2851a8157 0x21cc3628bfd04b2)) (q (w 0x2f600183c5000e 0x65c0f6842312d1 0xdac1b980cb1496 0xe1c477834b086a) (w 0x16d42b3802d10aa 0x1b34003887d10f6 0x272434b40c18006 0x149c4ca85d1190e))) (q (q (w 0xa443b80c109f2 0xc003887d10f6 0xbc43d80ab017a 0x1c404887d10ee) (w 0xc0ee402f8052 0x30600183208157 0x1372067c0030649 0xc6b940d58006)) (q (w 0x37e001832881b7 0x452071c0030369 0xc09040e78006 0x3be00181ca81d7) (w 0xc1207ac0030605 0xc0e740f98006 0x3f600181e281f7 0x148207fc0031209))))) (q (q (q (q (w 0xc1e441018006 0x42e00185168207 0x16da086c0030811 0xc2dd410f8006) (w 0x44e00185be8223 0x2dca08ac0030c5d 0xc22b41178006 0x4860018664823b)) (q (w 0x1a9a097c003042d 0xc35a41318006 0x4d600187a48267 0x38c209bc0030f99) (w 0xc3e941398006 0x51600187e68277 0x2f0a0a3c0031039 0xc1b3414d8006))) (q (q (w 0x586001882082bf 0xcba0b2c0030881 0xc458416b8006 0x5e60018b5682e7) (w 0x1bb20bdc0031165 0xc79e417d8006 0x60e001858a82ff 0x24520c2c0030be9)) (q (w 0xc65641898006 0x63e00182908317 0x1a2a069c00301a5 0xc46241918006) (w 0x66e00183c4832b 0x18c20cec0031199 0xc36641a38006 0x69e0018902834b)))) (q (q (q (w 0x262a08dc0030235 0xc0fc41ab8006 0x6ee00181d8836b 0x75a016c0030059) (w 0xc08441bf8006 0x31e00180c68213 0x20a0e0c00303a1 0xc11e40838006)) (q (w 0x72600187ac838b 0x4120e5c0031291 0xc13a41058006 0x55e0018156839b) (w 0xd82068c00301a1 0xc20d41cf8006 0x74e00188b883a3 0x5da0aec00302b9))) (q (q (w 0xc00f41778006 0xe00184e0803f 0x6ec02e809b1025 0x23ac4a3405d90e6) (w 0x854406802d10b2 0x21cc01480071b56 0x75602e802f1252 0x2c4267894710bd)) (q (w 0x75444988131112 0x24a4439802900ba 0x18fc669405d805e 0x10428384ff199a) (w 0x23bc306860b0f92 0x6ec1c386810ad6 0x756017805d0b86 0x1c40ea804f1009)))))) (q (q (q (q (q (w 0x1b2c0af822283ab 0x766014886883af 0x163c689814300f5 0x1f242e7407b899e) (w 0x2e64306860b12b6 0x14c5438681070e 0x21c20edc1f50ce6 0x76c01488e11c52)) (q (w 0x76403d8007005a 0x176017805d03aa 0x1f2432682fb0bc9 0xe1c4ad8a310866) (w 0x1ee34081f516c2 0xef46d782a70461 0xdfc0eac6d117e2 0x21bc02e880683bb))) (q (q (w 0x77e00b81f680bb 0x95205ec0bd10d9 0xd2c477836b06e6 0x8c468b833883c7) (w 0x78c15481ed034a 0x3f41c741e5870e 0x133c0a18d311d56 0x3f633684ef0b6a)) (q (w 0x2f403884cf03c9 0x2172038c05d03b2 0xb402e807101fa 0x6e4067407183b2) (w 0x78c15481ed045a 0x1c443340fd870e 0x13d2038c02f00a6 0x74c0c9800f01d2)))) (q (q (q (w 0x1a8c1f7825901f2 0x16d40cd856715b2 0x11c43840e98cda 0x1c62023c07103b2) (w 0x334c201850703be 0x17b421a89951d0a 0x17fc0c787c90ba2 0x159c003838711de)) (q (w 0x19b427786810336 0x64e00381d080e3 0x16ac66089bb0435 0x5c6ee840283a3) (w 0x19b40e8861304b2 0x1c440281930da2 0x14c40584ef0cda 0x159c0cd85b5102a))) (q (q (w 0x2f402388110016 0x5e0ec805d005e 0x11e0dd85b90099 0x133c0a18cdb0c6d) (w 0x14c444804d8a52 0x229c017881303b2 0x5c02e88a10016 0x3f40918c0e817b)) (q (w 0x4407380470bf6 0x21cc34087c90c6e 0x2224267866d017a 0x229c42f8053070e) (w 0x2284409800b005a 0xbc02e81d9002e 0x5e46184928023 0x9ec6e082630299))))) (q (q (q (q (w 0x7ac10d8959045e 0x63c66085ab0ba2 0x19b42da8567000e 0x1766d58872805f) (w 0x16402040bd83b2 0xe1c014800710ca 0x12ac0dd85c3017a 0xfbc08d800e8083)) (q (w 0x21b202ccad901d2 0x15ac432807100f6 0x764020805d000e 0x1c600380e08083) (w 0x56c03dcdc91c29 0x2f64ad83390c9a 0x75a070c04100e1 0x21c42e181bb000e))) (q (q (w 0x219a074c1d901c2 0x21b41c3801100ae 0x38407488710016 0x13c42940418082) (w 0x36ac431404f8082 0x384058887281c3 0x1ea070c04103b2 0xccc305815d0c9a)) (q (w 0x7d434088ef0672 0x7d404b885303ba 0x1040ec80290ad6 0x4402781590956) (w 0x29f4017407b81c2 0x23bc04085ff08d6 0x7ac02c402f8b6a 0x34c08981d509f2)))) (q (q (q (w 0xe340cd88d90d26 0x214c43686d1005e 0x13c0ac80e100f6 0x4600881d90082) (w 0xe6c0038257150d 0x46020801100e2 0xbe42e800b150d 0x21ba020c0ed01b5)) (q (w 0x198c06640118022 0x13e06f80c1028e 0x239a008c0111081 0x32bc2198649002e) (w 0x5743008a930b36 0x12fa00bc1f51426 0x23ac01c405988e2 0x2c4255880710a6))) (q (q (w 0xa4008887303b2 0x7ec032403990da 0x18041c389e3075a 0x1d3c6fb407b8022) (w 0x150c3db87bf0dc2 0x1a1c2cc843311ce 0x2e9409486430c8a 0x2063008df30d7a)) (q (w 0xa4012c02510e5 0x1422070c4ab00f6 0x5e406987af0d06 0xa447b85db0dce) (w 0x18043408edf1cfa 0x3a60088d0d071a 0x34c4f68bcd1999 0x214c07ec5db0d02))))))) (q (q (q (q (q (q (w 0xe343008e7d11ee 0x1ec07080e91a1a 0x1ee43680110956 0x365439380d7196d) (w 0x1c641fd82fb06d6 0x11e023807a81af 0x1e602380790021 0x5c45280b110b9)) (q (w 0x15ac01c80790116 0x12ac0088029000e 0x21c200bc1d9008e 0x61201cc8070316) (w 0x50c3298eab1a62 0x201c475866d0ace 0x36a045c4ab0052 0x6843bc80c9030e))) (q (q (w 0x33405081530cc6 0x2c64be81cf1bfe 0x22e439808b002d 0x3b3c43980b10fdd) (w 0x5c045801103b2 0x2c43840178742 0x2c60928ea88117 0x5e01480170049)) (q (w 0x21b400d80411c29 0x193c17984ab0052 0xbc42ec835909d6 0xdac150819f0f4e) (w 0x2f343048ec50762 0x15ac33988ef0daa 0xe8434981d90c3e 0x11c5c082c1070e)))) (q (q (q (w 0x6e00880170d02 0x6e00d808b00f1 0x10647786071c29 0xac21381830ee5) (w 0xfa45b78147001e 0xae089856707de 0x19340ae8dc90081 0x10634083330672)) (q (w 0x1040f5802b0b65 0x12ac01488ef0bfe 0xb4403866d0ace 0x1c432801b10a6) (w 0x1ec2b58047002e 0xa6008861f03b2 0x176c3ab8ee71b65 0x16cc6bc85ff11ee))) (q (q (w 0x1a040f58331065a 0x1061c6838b0b1e 0x1fbc0d589a3001d 0x44c01580411cae) (w 0x19b42b380d309f2 0x1c432802d100e 0x214c2b58047002e 0x4430f81d900f6)) (q (w 0xa41c6837f0036 0x21c400dc071002f 0x88c3678b828053 0x2c2e2886d02be) (w 0x6ec04b87c50052 0x5c0ec8011000e 0x4b4509886c8053 0x219c43880390016))))) (q (q (q (q (w 0x76400880290036 0x133c09e4011802e 0x460088840802f 0x3c0a983cf0149) (w 0x25f42948dff0356 0x4200dc11313c2 0x2644ca40298392 0x201c0a280108057)) (q (w 0x153c29e841e8083 0x16441d86b109f2 0x31c29b86710ad6 0x21bc2f580970022) (w 0x5540ac800709c6 0x21a443980110082 0x11e1c181168083 0x106020805d10dd))) (q (q (w 0x7ac1168263008d 0x11e1d8837f0dde 0x31c07a83b313aa 0x10401482c10022) (w 0xae281802a8083 0x15ac01581451019 0x4406380970e96 0x14dc406402b8052)) (q (w 0x10841bf87bd0006 0xac1608a7f179a 0x275437f874b0ce2 0xa400880c7012e) (w 0x11dc2838a848057 0x17607886e9103e 0x6242b588911b6e 0x302a038c0290022)))) (q (q (q (w 0x2f9407d80711c9e 0x1d5439c877d0056 0x1d2c37f89d50ea2 0x4404b80c70ad6) (w 0x31d46b5402b8052 0x4433880f5026e 0xac4038011020a 0x1762b5805c8057)) (q (w 0x36dc04f83a303c5 0x3ec3be875500ba 0x20d45f287510e72 0x1bfc3a586810ad6) (w 0x31c04b802b13aa 0x172038c0290022 0x3ec03882c1013e 0x1d443aa87390efa))) (q (q (w 0x1d2c37f89d517ca 0x25c063856b0056 0xa602080290022 0x40c00881311775) (w 0x4401481550057 0xac008402990ce 0x25c34a80288057 0x52c099800e8053)) (q (w 0xae07a802b02a2 0x2022014c0110052 0xa0a020c855005a 0x19c40aa810f0262) (w 0x2a1a02ec01110ce 0x1742558029000e 0x7bc0a88ca4800f 0x44003817d039e)))))) (q (q (q (q (q (w 0x17a003c0110056 0x28403b81a10302 0x194c24f401182a6 0x132c0d3847d10da) (w 0x1144034029800e 0x6fc469816c8057 0x50c04d8113034a 0x219c0158864808b)) (q (w 0x47404388728057 0x1c435405d800e 0x1bec312854e80bf 0x9dc2c9805f0aea) (w 0x370473e853d035e 0x2e2c29b825f022e 0x6bc08e828b075e 0x64400383c1070e))) (q (q (w 0x21c4420805d0d26 0x47400c405d8056 0x9da00cc007035e 0x14f400c872f0ac6) (w 0x14dc094825f022e 0x172c1d78ba51716 0x17443240199d02 0xe1c043801880bb)) (q (w 0x174422888b110a 0x1c015811d035e 0x3a00cc86910a6 0x2192015c17b025e) (w 0x6fc067405d8026 0x17400c407181d6 0xd04106802a8033 0xae07a81cd1776)))) (q (q (q (w 0x174c7698cd30061 0xc401f88728063 0x187c401880f070e 0x3a44014403f800e) (w 0xfc4208d0110e6 0xaf403240298032 0x9dc4fb8e810c02 0x1c0d7811d070e)) (q (w 0x3a4413b403f9082 0xfc014401d803a 0x2ba014c8710032 0xe1c4af87f10286) (w 0x27dc00e403f9086 0x202408e81af1336 0x21fc4218387007e 0x7600380190052))) (q (q (w 0x2214018805b10e5 0x211443a8007070e 0x6430f86db003a 0x153427c8114803b) (w 0x220c23e8049112e 0x187c00e888f10ee 0x7642980070032 0xb040bb40298026)) (q (w 0x31c4f183b110f6 0xd1c0f5800306fe 0xc633880f50292 0x7ac4ed89e310f5) (w 0x5541a2834706fe 0x21dc0188809023a 0x64338802910aa 0x66003801d01ea))))) (q (q (q (q (w 0xaa014c0331015 0xa408e80711922 0x3d400c88751106 0x201a00cc007003a) (w 0xf409c401d808a 0x7b478983390462 0x7c0f1853d1282 0x1a042818de90d36)) (q (w 0x90a00fc0a7070e 0x100c49f80930356 0x1f94408897d14f6 0x7c43980b51026) (w 0x642458f2f014e 0x21a44208007003a 0x6f40798bfa803f 0x36c449f83e90152))) (q (q (w 0x1c43687ef02fe 0x2b443981430b8e 0x187c36d8045010a 0xe1c29b801f12be) (w 0x210440380070032 0x2dc420401f90d2 0x7c4348007023a 0x6642988710032)) (q (w 0x5e45bf81b51371 0x1a044ab8bab04d2 0x5e45d2401f9876 0x1a044ab8269003e) (w 0xa60a28806803f 0xd1400780d51775 0x19c407a81550226 0xa408e802b82ae)))) (q (q (q (w 0x125200cc0070032 0x58c23b80d916ea 0x8b403380f11372 0x6443440298462) (w 0x2eec1f8401990ce 0xc60e6810d02ca 0x3e412c82cf1a05 0x38c04481c101b6)) (q (w 0xb6c0e0823e8067 0x3c0df80de807f 0x1b4c1748d028093 0x16e04480c50382) (w 0x12202ec01900aa 0x1744324049828e 0x19608e807e80bb 0x21a402e80070032))) (q (q (w 0xe7c2168a2a80bb 0x1de03f801880e3 0x1c200fc503003d 0x181461f8e7d035a) (w 0x1c62b1860107a2 0x2e5403180690385 0x2fbc29e8d4516fe 0x21ca031c1ad182a)) (q (w 0x3b40a98059102e 0x35406f8135001e 0x1b4c1748d030382 0xb42718113018a) (w 0x1c443640598916 0x1c141d0805f10de 0x44c02480091d56 0xb403b84e300b2)))))))) (q (q (q (q (q (q (q (w 0x2600c805d0916 0x6400481a31081 0x1c032400990d2 0x2c4665405990d2) (w 0x121c0db806d1cae 0x1761fd87930e66 0x1961e389991d59 0x2600480590031)) (q (w 0x2e4441811d00b5 0x1c00c83a10012 0x28bc3f9405980aa 0x12429c8d0300c6) (w 0x1b1c0b080dd1112 0x21d400f80c510e6 0x220c08e888500b2 0x641d080090172))) (q (q (w 0xc4422401f800e 0x2e4441811d003e 0x1c00c83a10012 0x3c0df89248013) (w 0x78429940118022 0x12cc5d587188033 0x21b44a6836b06e6 0x187c005825710e6)) (q (w 0x14dc29e899d00be 0x240f086690cf6 0x1fb40898010803f 0x2102008c1af035a) (w 0x640158011003e 0x46433800903c2 0x17c4ce85030331 0x219c334867910e6)))) (q (q (q (w 0x21a400480110db2 0x1de41f58a3c8023 0x27840a980a11e96 0x19fc0f5895f0fde) (w 0x1241c3886f0c02 0x19a40d4802b02c2 0x2104004801110ce 0x2c43688670056)) (q (w 0x4643488530012 0x2c435807510e5 0x240088e19000e 0x4400480bf10d2) (w 0xa2c08588408023 0x23c3f782bf0362 0x201c268813f034a 0x240088853023a))) (q (q (w 0x9b40f34019800e 0x2470c8018803f 0x884411403190d2 0x3445a2882e80b3) (w 0x1c1d0811d00b7 0x18c0d1884880c7 0xc400480110032 0x1c16b4069800e)) (q (w 0x68c072885080db 0x64036806300d2 0x2400880310c3e 0x1a40d1884a80d3) (w 0x24005801900c6 0x162004c0310022 0x2443440118016 0x33a004c53b10ce))))) (q (q (q (q (w 0x70406f401984e6 0x21a2018c1471a06 0x3c3c1f340098012 0x15e409384791b76) (w 0x1a60b5800880c7 0x2e2c14480bd0761 0x10d41c380090a8a 0x2122036c6811812)) (q (w 0x202a038c0070026 0x1d6004816b020e 0x1de36284cf0a49 0x251c03b804d1141) (w 0x204a026c009099e 0x7402680798b0e 0x76004886710e6 0x2132026c0770011))) (q (q (w 0x7403c804d028a 0x76004887310ce 0x39fa026c04510cd 0x8b44ad8015007a) (w 0xaa400ac1ed0462 0xe1c4a381e3069e 0x247201ec05f003a 0xd1c1bf81e30b1e)) (q (w 0x5244ea80030106 0x133c07a80c70ce2 0x133c01e88410012 0xe026801d0012) (w 0x2741a783a90029 0xe1c0ed8a0f03c6 0x743408b650742 0xc43a805f009a)))) (q (q (q (w 0x6943c0401580ea 0x15141d882bf11d6 0x1aec540401d8012 0x5cc1a0888703d6) (w 0x31c0a0801d06fe 0x134001801513e2 0xe403807500be 0x100a00ac1c50395)) (q (w 0x228c3298b6f1a16 0x8e4267808d1782 0x2468983dd0286 0x229a00ec04500be) (w 0x1c022801d0022 0x760d281708023 0x24267884f0292 0x2c11c8058807b))) (q (q (w 0x240228011007a 0x225440a4011800e 0xc43380111026 0x2022001c0910012) (w 0x177c4ca850702d6 0xc40340118012 0x242c388728007 0xdf4122873a807b)) (q (w 0x11d4272856301ee 0x2eac06b81e31c2a 0x10d4004854500da 0x2e9434087c911de) (w 0x1361c3800300be 0x24026816b10c9 0x276c2b4404d807a 0x12140a78eff0276)))))) (q (q (q (q (q (w 0x55c0e6812f001e 0x16600380f50ce2 0x210a036c02b10a1 0x210203ac00902d6) (w 0x207a03bc04d0056 0x2eac30e88db09fe 0x1d4561886480f3 0x2ac1ae40758012)) (q (w 0x44c4f58ccf001e 0x25642e8886d0fde 0xa415382bf0746 0x78c1bf86ef03d6) (w 0x2f943aa875100f2 0x3d406386ff13aa 0x2d9403b80751082 0x1a04026805f0006))) (q (q (w 0x15140124003807a 0x12c00440298012 0xe4338003007b 0x45446c86630031) (w 0x148c0718035032e 0xa9c50c4019800e 0x31c0b383b100c2 0xd0c1bf83470246)) (q (w 0xd607a866f13b6 0x3afa001c00310dd 0x41c432404b8bbe 0x201c001800900a6) (w 0x13401c8008809b 0xe1c30a834e809b 0x1d602f8003025a 0x1b146fa40779082)))) (q (q (q (w 0x1da03cc00910e6 0x37e203bc0790026 0x1bfc7a680731462 0x1dc4f880c7006a) (w 0x1e4340807516ca 0xf402f80030956 0x23ba01ac871009a 0x4b43ee83390b2e)) (q (w 0x21ca01ec003070e 0x13600180438086 0x5ba03bc1e90011 0x3fc118806111d2) (w 0xdac065812303da 0x30241a781e30a82 0x15147368387141e 0x1a045b2800900a6))) (q (q (w 0x72030c05f0006 0x24029854511d2 0x1844f881410006 0x14c25580771012) (w 0x760018035009a 0x1a0402f80731bf1 0x340b440618006 0x1e3403189b900d6)) (q (w 0x15e43ab87511a8e 0x275437f806100a6 0x17c3408b65018e 0x452006c0750006) (w 0x3442040618cc6 0xd4026801d00ea 0x6600c8852801b 0x74c067827303cd))))) (q (q (q (q (w 0x6600c8008803b 0x1c071801d032d 0x3400c8864803b 0x36438800300a6) (w 0x660958127023d 0x59c0b1806701e1 0x1a045b28ee10032 0x6602f80031252)) (q (w 0x3400486730071 0xe62a28296806b 0x2c420803d10d9 0xd436581e106c6) (w 0x24001800d0072 0x21b201cc00d04ae 0xe4006800b00ae 0x210401a83870006))) (q (q (w 0xc12b800c8007 0x242a288e28007 0xb6400240358ce6 0x51c0c6840302a2) (w 0x11ac664810b0c7a 0x645ed87ef1bba 0x242c01a8039018e 0x243d188650d96)) (q (w 0x95c001800d0cd6 0xb440a4003801a 0x184090400590c2 0x21ba006c0070a46) (w 0x6604280038006 0x39c0ba8023147d 0x50c00c886d1d56 0x201c00484cf002e)))) (q (q (q (w 0x11ba00bc87310ce 0xb7452c8a3f083a 0x14a40d281130aae 0x200c26781431a26) (w 0x187c0048017108a 0x2200bc8730006 0x194c2374023960a 0x6cc2e980b31132)) (q (w 0x67c2ae8ced05e2 0xdcc02282c10762 0x3a4447780230c12 0xe1c001861f0a8a) (w 0x1b540038009099e 0xe84001861f0d26 0x210a011c01710ce 0x181c1b58373199a))) (q (q (w 0x23dc4ac803b0c12 0x187c00489a5132a 0xb600380170006 0x181c1b583731ca5) (w 0x23dc4ac80110c12 0x202c40785d3132a 0xc00b802d0046 0x464038145000e)) (q (w 0x187c41182210029 0x219c266800b0006 0x201c00380090022 0xdc75e83d48023) (w 0x9e40a3800f037e 0x20408988a513c2 0x1b543ff816b10ca 0xe8430f80090a8a))))))) (q (q (q (q (q (q (w 0x440018ecf070e 0x6c3f74015800e 0xc76783a10012 0x564208011002a) (w 0x37fc0f380a11319 0x6ac4be804f001e 0x15143f78f530212 0x3c2443680070012)) (q (w 0xc1c3801910e6 0x3e4208011002a 0x1efc2a189c11d8d 0x18243038a0f0542) (w 0x15141c38e9111de 0x3c001861f0012 0x30c4214011800e 0x18241b5837302d6))) (q (q (w 0x269447b89591c5a 0xc30f80091092 0x3e0078011000e 0x46195805900d9) (w 0xb044ea80471651 0x31c07a80030022 0xac0074011801e 0x5e04a8864802b)) (q (w 0xdac4ea805f0186 0xb045e683b31486 0xc0048545002a 0x3e008800f018e) (w 0x460048e1310e5 0x561c38d0d0005 0x3c008800b10da 0x88401540119082)))) (q (q (q (w 0x2c26680111b22 0xc30f8009001e 0x3ba007c867000e 0x92008c6e70e6a) (w 0x660048545001e 0xc300890f10b5 0x3f443c401b800e 0x23dc73e838d00d2)) (q (w 0xc3008d0d1092 0x1c00780190036 0x640018601121e 0x8e08980488037) (w 0x33410883ef0d91 0x23dc2ff866d0046 0x17c00185d310da 0x1f200dc0190036))) (q (q (w 0x3dc0324023801e 0x15140258e8500ba 0x174c716800f0012 0x5c00180190d02) (w 0x17c01180090a8a 0xa00bc8410036 0x68c4294019968a 0x3e4338017001e)) (q (w 0x408c40178086 0x2ffc2ba80110c96 0xdcc3048df913b2 0x26544ac88ef06d6) (w 0x3a44340800f0ba6 0x21ac1c380170006 0x67c0134001800e 0x14fc76283b106d6))))) (q (q (q (q (w 0xb044778bcd0c12 0x3c00483870002 0xc30f83a10daa 0x210433980170d26) (w 0x14c03888788003 0x1c000832b001e 0x29ac5ff87248023 0x3c00b85d30d02)) (q (w 0x6e4080401b8006 0x174c4ca89590036 0x400b80030022 0x14c00688788003) (w 0x46003800f0012 0x24029800d0081 0x2764419401b801e 0x14c2a28a0b029a))) (q (q (w 0x1a045358e2d0012 0xc00780170ba6 0x4096853f06a2 0x5c00185d312b2) (w 0x344f84023801e 0x24008801b0046 0x36000800f0956 0x4c54380211e99)) (q (w 0x442e988f70c02 0x3c33984ab0006 0x4e0068001002e 0x4bc060801f0db9) (w 0x7200dc00701ea 0x6c543401d81ea 0x433984ab003a 0x442a684f9001a)))) (q (q (q (w 0xc00b800f0026 0x1c1a006c8710003 0x12a40ca83c10372 0xc29180e300de) (w 0x21cc006800909a6 0x3a008c05f00aa 0x1824625401389ee 0xc1b587251182)) (q (w 0x2ef4007853f0a82 0x17c00a887b0d22 0x2104340800b0006 0x4e008800d0026) (w 0x4c000803310c1 0xc63583b6802b 0x2f9c0dc80ba8037 0xc2e9801b0a72))) (q (q (w 0x30842ab401b8052 0x1a6c26f85b309f2 0x44409a803f00a2 0xc412981c10422) (w 0x1a04255861f1a06 0x4001889d0ba6 0x760038009001e 0x196411d82350145)) (q (w 0xed40ce856d0176 0x228c00e82cf0a72 0x56400a80c50036 0x187c0028861113a) (w 0xc00980290002 0x2ef40014005800e 0x5341318be6802b 0x5430084b31cfa)))))) (q (q (q (w 0x12ac42d802f0ba6 0x15540038003001e 0x2d6a00ac0290012 0x20fc424884b0d9e) (w 0x140058011002a 0x4c00180090052 0x4c0144005800e 0x14009805a8023)) (q (w 0x56003800d0006 0x4c42d801910b9 0x1c006800b000a 0xc50988988033) (w 0x6e003800f025a 0x1b3c00d8b5b10d9 0x3400580150032 0x2400280030022))) (q (q (w 0x212c5ad81c6800b 0x20fc424800b0d9e 0x15140098005109e 0x400780030012) (w 0x31ac1a14001800e 0x3d43008a8103d6 0xc000800d0cd6 0x21b4003886b002e)) (w 0xd0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h80 h92 h94 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z958 u17 17),(R u101 Z1895 101),(R u63 Z2811 63)⟩,⟨⟨Z184,Z4122,Z184,Z184⟩,(R u21 Z1132 21),(R u121 Z2100 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z484 u14 14),(R Z1256 u17 17),Z2340,Z3382⟩,⟨(R u79 (R u78 Z648 78) 79),Z1554,Z2583,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1937 101),Z2862⟩,⟨⟨(R u79 Z331 79),Z4150,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1170 85),(R Z2164 u122 122),(R (R Z3182 u64 64) u190 190)⟩,⟨Z505,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2367,Z3445⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1606,Z2627,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4053 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1037 u92 92),(R u101 Z1997 101),Z2911⟩,⟨Z382,Z1200,Z2220,Z3302⟩,⟨(R u79 Z544 79),(R Z1388 u92 92),(R u63 (R u47 Z2399 47) 63),Z3498⟩,⟨Z898,Z1712,Z2684,Z3765⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R u21 Z1080 21),Z2046,(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),Z1222,(R Z2274 u100 100),Z3319⟩,⟨Z576,(R u85 Z1488 85),Z2488,Z3551⟩,⟨Z928,Z1785,Z2771,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3929,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,(R u37 Z1907 37),(R u63 Z2815 63)⟩,⟨⟨(R Z193 u100 100),Z4129,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1142 21),(R Z2112 u97 97),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z491 78),(R u121 Z1274 121),(R Z2351 u14 14),Z3412⟩,⟨(R u78 Z704 78),(R u63 Z1562 63),(R Z2591 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,Z1957,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4163,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1187,(R Z2169 u122 122),Z3198⟩,⟨Z520,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u78 Z2371 78),Z3469⟩,⟨(R (R u79 Z776 79) u111 111),Z1620,Z2641,Z3703⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1041 u92 92),Z2019,(R u57 Z2926 57)⟩,⟨(R Z403 u80 80),Z1204,Z2252,Z3306⟩,⟨Z548,(R Z1392 u92 92),(R u47 Z2439 47),Z3505⟩,⟨Z903,(R (R Z1734 u33 33) u36 36),(R Z2694 u100 100),Z3774⟩⟩,⟨⟨⟨Z152,(R (R Z4105 u36 36) u100 100),Z152,Z152⟩,(R u21 Z1085 21),Z2053,(R u121 Z3028 121)⟩,⟨(R u65 Z450 65),Z1226,(R u37 Z2284 37),Z3325⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1501,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3598⟩,⟨(R Z934 u81 81),Z1808,(R Z2778 u53 53),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z972,(R u37 Z1912 37),Z2838⟩,⟨⟨(R u78 Z287 78),Z4134,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z497 78),Z1293,(R Z2355 u14 14),Z3420⟩,⟨(R (R u78 Z719 78) u80 80),Z1580,Z2606,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2894⟩,⟨(R Z349 u69 69),Z1191,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3209 u94 94) u122 122)⟩,⟨Z532,Z1358,(R u78 Z2375 78),Z3473⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2645,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2026,(R u121 Z2935 121)⟩,⟨(R u1 Z408 1),Z1214,Z2259,Z3310⟩,⟨(R u79 Z555 79),(R u21 Z1452 21),Z2473,Z3521⟩,⟨Z920,Z1757,Z2753,Z3816⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4111 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),Z2064,(R u121 Z3041 121)⟩,⟨Z463,Z1231,(R u101 Z2311 101),Z3351⟩,⟨(R (R Z614 u80 80) u92 92),Z1513,Z2551,Z3604⟩,⟨Z943,(R (R Z1813 u97 97) u100 100),Z2793,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4017,(R u1 Z40 1),(R u1 Z40 1)⟩,Z982,(R u101 Z1932 101),(R (R Z2854 u117 117) u127 127)⟩,⟨⟨(R u78 Z293 78),Z4141,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1166 85),Z2145,Z3178⟩,⟨Z501,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2361,Z3428⟩,⟨(R u79 Z761 79),(R u79 Z1587 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z1027,(R u101 Z1985 101),Z2906⟩,⟨Z373,Z1195,Z2206,(R u63 (R u47 Z3227 47) 63)⟩,⟨(R u79 Z539 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u47 Z2387 47),Z3491⟩,⟨Z883,(R (R Z1654 u92 92) u94 94),Z2677,Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2033 u36 36),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),Z1218,Z2268,(R Z3314 u127 127)⟩,⟨Z565,(R u21 Z1461 21),(R (R Z2484 u80 80) u111 111),Z3545⟩,⟨Z924,(R (R Z1761 u97 97) u100 100),Z2767,Z3823⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R (R Z3101 u92 92) u122 122)⟩,⟨Z475,(R u57 Z1245 57),Z2329,Z3359⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1524 u14 14),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3632⟩,⟨Z953,(R u37 Z1879 37),Z2799,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2812⟩,⟨⟨(R Z190 u100 100),Z4124,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u78 Z486 78),(R u121 Z1265 121),Z2341,Z3384⟩,⟨(R u78 Z651 78),(R u63 Z1557 63),Z2586,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z1938 101),Z2863⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,(R u85 Z1171 85),(R Z2166 u122 122),(R (R Z3183 u58 58) u190 190)⟩,⟨Z512,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u78 Z2368 78),Z3446⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z1608,Z2630,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨Z389,Z1201,(R Z2221 u111 111),Z3303⟩,⟨(R u79 Z545 79),(R Z1389 u92 92),(R u47 (R Z2404 u15 15) 47),Z3500⟩,⟨Z899,Z1729,Z2686,Z3767⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,(R u21 Z1081 21),Z2047,(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),Z1223,(R Z2275 u100 100),Z3321⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u57 Z2490 57),Z3557⟩,⟨Z929,(R (R Z1786 u33 33) u36 36),(R Z2775 u53 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u37 Z1908 37),(R u63 Z2823 63)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4130,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1143 21),Z2117,(R u121 Z3137 121)⟩,⟨(R u78 Z492 78),(R u121 Z1277 121),(R Z2352 u14 14),Z3415⟩,⟨(R u78 Z706 78),(R u63 Z1566 63),(R Z2592 u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1010 u28 28) u148 148),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z343 79),Z1188,Z2170,(R Z3205 u122 122)⟩,⟨Z521,Z1341,Z2372,Z3470⟩,⟨Z794,(R (R Z1627 u28 28) u160 160),Z2642,Z3704⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4058,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1044 21),Z2020,(R u57 Z2927 57)⟩,⟨(R Z404 u80 80),Z1205,Z2253,Z3307⟩,⟨(R u79 Z550 79),Z1393,(R u47 Z2444 47),Z3506⟩,⟨(R Z904 u17 17),(R (R Z1735 u33 33) u36 36),(R Z2696 u100 100),Z3810⟩⟩,⟨⟨⟨Z155,(R (R Z4106 u36 36) u100 100),Z155,Z155⟩,(R u21 Z1086 21),Z2057,(R u121 Z3029 121)⟩,⟨Z455,Z1227,(R u47 (R u37 Z2287 37) 47),Z3326⟩,⟨Z606,Z1504,Z2541,Z3601⟩,⟨Z936,Z1809,Z2790,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,(R u37 Z1913 37),Z2839⟩,⟨⟨(R u78 Z288 78),Z4137,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u78 Z498 78),Z1294,Z2356,Z3424⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u79 Z1582 79),Z2607,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4038 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u47 (R u37 Z1969 37) 47),Z2900⟩,⟨Z353,Z1192,Z2198,(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z533 u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2376,Z3475⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2646,Z3747⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4067 u36 36) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),Z2027,(R u121 Z2936 121)⟩,⟨(R u1 Z414 1),Z1215,Z2261,(R Z3311 u127 127)⟩,⟨(R u79 Z556 79),(R u21 Z1455 21),Z2478,Z3522⟩,⟨Z921,Z1758,Z2764,Z3817⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4112 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1108 85),(R u57 Z2067 57),Z3052⟩,⟨Z469,Z1235,(R u101 Z2320 101),Z3352⟩,⟨(R Z615 u92 92),Z1515,Z2560,Z3608⟩,⟨Z944,(R (R Z1814 u97 97) u100 100),Z2794,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z983 u81 81),(R u101 Z1934 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R Z296 u69 69),Z4144,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),Z2154,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3430⟩,⟨(R u79 Z762 79),(R u79 Z1591 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1028,(R u101 Z1987 101),Z2907⟩,⟨(R Z375 u136 136),Z1196,(R Z2217 u111 111),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z541,Z1378,(R u63 (R u47 Z2388 47) 63),Z3493⟩,⟨Z894,(R (R (R Z1655 u80 80) u92 92) u94 94),Z2678,Z3755⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R Z2034 u36 36),(R u121 Z2940 121)⟩,⟨(R u1 Z421 1),Z1219,(R Z2270 u100 100),(R Z3315 u127 127)⟩,⟨Z566,(R Z1470 u157 157),(R (R Z2485 u80 80) u111 111),Z3546⟩,⟨Z925,(R (R Z1762 u97 97) u100 100),Z2768,Z3824⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,Z1129,(R Z2086 u33 33),(R (R Z3102 u92 92) u122 122)⟩,⟨Z479,(R u57 Z1248 57),Z2330,Z3372⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1525 u14 14),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3633⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3925,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z962 u17 17),Z1905,Z2813⟩,⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨Z488,(R u121 Z1268 121),Z2343,Z3385⟩,⟨(R u79 Z656 79),Z1558,(R Z2588 u122 122),Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1939 101),Z2875⟩,⟨⟨Z333,Z4152,Z333,Z333⟩,Z1180,(R Z2167 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z515,(R (R Z1338 u92 92) u122 122),Z2369,Z3447⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z1609,Z2636,Z3697⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u92 92),(R Z2009 u111 111),(R u57 Z2924 57)⟩,⟨(R Z400 u80 80),Z1202,(R Z2222 u111 111),Z3304⟩,⟨Z546,(R Z1390 u92 92),Z2435,Z3501⟩,⟨Z900,Z1730,Z2688,Z3769⟩⟩,⟨⟨⟨Z147,(R (R Z4103 u36 36) u100 100),Z147,Z147⟩,(R u21 Z1083 21),Z2051,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z446 65),Z1224,(R u47 (R u37 Z2278 37) 47),Z3322⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1493 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3560⟩,⟨(R Z930 u81 81),(R (R Z1787 u33 33) u36 36),(R Z2776 u53 53),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u37 Z1910 37),(R u63 Z2824 63)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4131,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1144 21),Z2124,(R u121 Z3138 121)⟩,⟨Z495,(R Z1282 u81 81),(R Z2353 u14 14),Z3417⟩,⟨(R u78 Z715 78),(R u63 Z1571 63),(R Z2593 u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u79 Z344 79),Z1189,(R u47 Z2181 47),(R (R Z3206 u94 94) u122 122)⟩,⟨Z522,Z1352,(R u78 Z2373 78),Z3471⟩,⟨Z795,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2643,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z2021,(R u57 Z2928 57)⟩,⟨(R Z405 u80 80),Z1206,Z2255,Z3308⟩,⟨(R u79 Z551 79),Z1447,Z2450,Z3517⟩,⟨(R Z906 u17 17),Z1755,(R Z2698 u100 100),Z3811⟩⟩,⟨⟨⟨Z158,(R (R Z4107 u36 36) u100 100),Z158,Z158⟩,(R u85 Z1103 85),(R Z2058 u100 100),(R u121 Z3039 121)⟩,⟨Z459,Z1228,(R u47 (R u37 Z2290 37) 47),Z3327⟩,⟨(R (R Z612 u80 80) u92 92),Z1507,Z2547,Z3602⟩,⟨Z941,Z1810,Z2791,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u37 Z1914 37),Z2842⟩,⟨⟨(R u78 Z290 78),Z4138,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3166⟩,⟨Z499,Z1296,Z2358,Z3425⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1584,Z2610,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4039,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u47 (R u37 Z1972 37) 47),Z2902⟩,⟨Z371,Z1193,Z2200,(R u63 (R u47 Z3225 47) 63)⟩,⟨(R Z534 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u47 Z2383 47),Z3488⟩,⟨(R (R Z800 u14 14) u15 15),Z1641,Z2674,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z2031,(R u121 Z2937 121)⟩,⟨(R u1 Z415 1),Z1216,Z2262,(R Z3312 u127 127)⟩,⟨(R u79 Z557 79),(R u21 Z1456 21),(R Z2482 u111 111),Z3524⟩,⟨Z922,(R (R Z1759 u97 97) u100 100),Z2765,Z3820⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R Z3099 u122 122)⟩,⟨Z473,(R u57 Z1239 57),(R u101 Z2322 101),Z3353⟩,⟨(R (R Z616 u80 80) u92 92),Z1518,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3610⟩,⟨Z945,(R u37 Z1873 37),Z2796,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),(R u101 Z1935 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4145,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1168 85),Z2156,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3441⟩,⟨(R u79 Z764 79),(R u79 Z1596 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,(R u101 Z1988 101),Z2908⟩,⟨(R Z376 u136 136),Z1197,(R Z2218 u111 111),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z542,Z1381,(R u63 (R u47 Z2390 47) 63),Z3495⟩,⟨Z896,(R (R Z1656 u80 80) u94 94),Z2680,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R Z2036 u36 36),(R u121 Z2941 121)⟩,⟨(R Z429 u137 137),Z1220,(R Z2271 u100 100),Z3317⟩,⟨Z567,(R u85 Z1484 85),(R (R Z2486 u80 80) u111 111),Z3548⟩,⟨Z926,Z1765,Z2769,Z3825⟩⟩,⟨⟨⟨Z179,Z4120,Z179,Z179⟩,(R u21 Z1130 21),(R u121 Z2093 121),(R (R Z3104 u92 92) u122 122)⟩,⟨(R Z480 u14 14),(R u57 Z1251 57),Z2332,Z3373⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1526 u14 14),Z2579,Z3635⟩,⟨Z956,(R u101 Z1889 101),(R Z2803 u117 117),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3928 u36 36) u100 100),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z967,(R u37 Z1906 37),(R u63 Z2814 63)⟩,⟨⟨(R Z192 u100 100),Z4126,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z489,(R u121 Z1271 121),Z2346,Z3390⟩,⟨(R u78 Z702 78),(R u63 Z1560 63),(R Z2589 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4162,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1182,(R Z2168 u122 122),Z3186⟩,⟨Z516,(R (R Z1339 u94 94) u122 122),(R u78 Z2370 78),Z3449⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z1614,Z2639,Z3701⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1040 u92 92),Z2011,(R u57 Z2925 57)⟩,⟨(R Z401 u80 80),Z1203,Z2250,Z3305⟩,⟨Z547,(R Z1391 u92 92),(R u47 Z2437 47),Z3503⟩,⟨Z901,Z1732,Z2691,Z3773⟩⟩,⟨⟨⟨Z149,(R (R Z4104 u36 36) u100 100),Z149,Z149⟩,(R u21 Z1084 21),Z2052,(R u121 Z3027 121)⟩,⟨(R u65 Z449 65),Z1225,(R u37 Z2281 37),Z3323⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1496 u94 94),(R u121 Z2516 121),Z3561⟩,⟨(R Z932 u81 81),(R (R Z1788 u33 33) u36 36),(R Z2777 u53 53),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3932,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z971,(R u37 Z1911 37),(R Z2829 u53 53)⟩,⟨⟨(R u78 Z284 78),Z4133,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1154 u151 151),Z2135,(R u121 Z3150 121)⟩,⟨(R u78 Z496 78),Z1288,(R Z2354 u14 14),Z3418⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z1574 u15 15),Z2594,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u47 (R u37 Z1960 37) 47),Z2887⟩,⟨(R u79 Z346 79),Z1190,(R u47 Z2188 47),(R (R Z3207 u94 94) u122 122)⟩,⟨Z528,Z1355,(R u78 Z2374 78),Z3472⟩,⟨Z796,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2644,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),Z2025,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z406,Z1213,Z2256,Z3309⟩,⟨Z554,(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z908 u17 17),Z1756,(R Z2699 u100 100),Z3813⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4110 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1105 85),(R Z2060 u100 100),(R u121 Z3040 121)⟩,⟨Z462,Z1230,(R u101 Z2310 101),Z3328⟩,⟨(R Z613 u80 80),Z1511,Z2548,Z3603⟩,⟨Z942,Z1811,Z2792,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R Z1931 u166 166),Z2851⟩,⟨⟨(R u78 Z291 78),Z4139,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨Z500,Z1305,(R u78 Z2359 78),Z3427⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u79 Z1585 79),Z2613,Z3668⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z1021,(R u47 (R u37 Z1973 37) 47),Z2903⟩,⟨Z372,Z1194,Z2205,(R u63 Z3226 63)⟩,⟨(R Z538 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 (R u47 Z2385 47) 63),Z3489⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1653 u80 80) u92 92) u94 94),Z2675,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R Z2032 u36 36),(R u121 Z2938 121)⟩,⟨(R u1 Z417 1),Z1217,Z2265,(R Z3313 u127 127)⟩,⟨Z558,(R u21 Z1458 21),(R (R Z2483 u80 80) u111 111),Z3525⟩,⟨Z923,(R (R Z1760 u97 97) u100 100),Z2766,Z3821⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R u85 Z1112 85),(R u57 Z2074 57),(R (R Z3100 u92 92) u122 122)⟩,⟨Z474,(R u57 Z1242 57),(R Z2325 u111 111),Z3357⟩,⟨(R (R Z617 u80 80) u92 92),(R Z1521 u14 14),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3613⟩,⟨Z946,(R u37 Z1875 37),Z2797,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u81 81),(R u101 Z1936 101),Z2859⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4146,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1169 85),Z2158,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3443⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1601 u127 127),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1036 u92 92),(R u101 Z1996 101),Z2909⟩,⟨(R Z377 u136 136),Z1199,(R Z2219 u111 111),Z3301⟩,⟨(R u79 Z543 79),Z1385,(R u63 (R u47 Z2394 47) 63),Z3496⟩,⟨Z897,(R (R (R Z1658 u80 80) u92 92) u94 94),Z2682,Z3757⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,(R u21 Z1078 21),Z2045,(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),Z1221,(R Z2273 u100 100),Z3318⟩,⟨Z570,(R u85 Z1487 85),(R Z2487 u80 80),Z3550⟩,⟨Z927,Z1782,Z2770,Z3854⟩⟩,⟨⟨⟨Z181,Z4121,Z181,Z181⟩,(R u21 Z1131 21),(R u121 Z2096 121),Z3105⟩,⟨(R Z481 u14 14),(R u57 Z1254 57),Z2335,Z3376⟩,⟨(R u79 (R u78 Z647 78) 79),Z1553,Z2580,Z3637⟩,⟨(R Z957 u17 17),(R u101 Z1891 101),Z2806,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
